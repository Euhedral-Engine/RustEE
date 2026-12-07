//! The Windows engine of `AsyncIo`: I/O completion ports for every operation, and IoRing (a kernel
//! ring, as io_uring is) for file reads and writes where the OS has one.
//!
//! - **One completion port per `AsyncIo`.** Any worker issues overlapped calls; the lattice's
//!   polls dequeue (`GetQueuedCompletionStatusEx` with a zero timeout, so nothing waits). Every
//!   operation ends through a poll: the "skip the port on success" mode is not set, and a handle
//!   that has it set is refused.
//! - **One IoRing per submitting thread**, for file reads and writes, when the OS offers a kernel
//!   ring for both ([`Sys::ring_probe`]: not emulated in user mode, with reads and writes
//!   supported: Windows 11 22H2 and later). A full
//!   submission queue goes to the ring's backlog and is handed over by a later submission or poll.
//!   A file keeps its route: IoRing refuses a handle that belongs to a completion port.
//! - **Open, rename, file length, sync, truncate and unlink** have no asynchronous call. They run
//!   on the OS thread pool and leave their result in a queue the poll drains, so a job that panics
//!   or is dropped still ends its operation, with an error. It is the one place the crate uses
//!   threads it did not create.
//!
//! # Records and identity
//!
//! An operation's state lives in a [`Rec`] in a slab: a record is made once per slot and **never
//! freed while the engine lives**, so a late packet that carries its address can always be read
//! safely. A slot is `Idle`, `Issuing` (its call is being made), `InFlight` (the kernel or the
//! pool has it), or `Busy` (a poll took it and is ending or continuing it). The slot's
//! generation changes at every issue; a ring entry's user data is the slot and the generation,
//! and a pool result carries both. A port packet carries only the `OVERLAPPED`'s address, so it
//! is accepted only for a slot that is `InFlight` on the port route and whose `Internal` is not
//! `STATUS_PENDING` (a packet of an earlier use of the slot meets the new call's pending status).
//!
//! A call returns before its operation can be completed: a poll that meets the packet of an
//! `Issuing` slot leaves it for the next poll. That is what lets the call's caller read the
//! `OVERLAPPED` after the call to tell "failed, no packet" from "failed with a warning status, a
//! packet follows".
//!
//! Every Windows call goes through [`Sys`], so the state machines run on any platform against a
//! simulated `Sys` (`sim`, in the tests). Only [`real`] (Windows) makes the calls.

#![allow(unsafe_code)]
#![cfg_attr(not(windows), allow(dead_code))]

use std::cell::{Cell, RefCell, UnsafeCell};
use std::collections::{BTreeSet, VecDeque};
use std::fmt;
use std::io;
use std::ops::{Deref, DerefMut};
use std::path::PathBuf;
use std::ptr::NonNull;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, Weak};
use std::time::Duration;

use euhedral_core::frames::FrameBox;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::ClaimCell;

use self::handles::{Claim, ClaimToken, HandleStates, RouteState};
use self::slab::{Asked, End, RouteTag, Slab, SlotCell, State};
use self::sys::{
    ACCEPT_BUF, BuildError, Cqe, Handle, IORING_VERSION_3, Overlapped, Packet, STATUS_CANCELLED,
    STATUS_END_OF_FILE, STATUS_PENDING, SockAddr, Sys, WsaBuf, WsaMsg, decode_win_tls_recv,
    decode_win_udp_recv_msg, encode_win_udp_send_cmsg, hresult_error, is_end_of_file,
    is_nt_warning,
};
use super::udp::{UDP_CMSG_BYTES, UDP_CMSG_WORDS};
use super::{
    AsyncIo, AsyncIoOptions, Buf, Cancelled, DirEntry, Engine as EngineTrait, INLINE_IO_SLICES,
    IoBackend, LimitPassed, MAX_PIECE, OpId, OpenSpec, Request, SubmitRefused, Then, TlsRecordType,
    UdpCapabilities, UdpGsoRejected, UdpSendMeta, UdpSocketOptions, VectoredCursor, check_path,
    conclude as conclude_io, conclude_dir_list, conclude_tls_recv, conclude_udp_recv, invalid,
    path_has_nul,
};

mod handles;
#[cfg(all(windows, test))]
#[path = "../../tests/unit/win/live.rs"]
mod live;
#[cfg(windows)]
mod real;
#[cfg(test)]
#[path = "../../tests/unit/win/sim.rs"]
mod sim;
mod slab;
pub(super) mod sys;
#[cfg(test)]
#[path = "../../tests/unit/win/tests.rs"]
mod tests;

/// Maximum rings supported by `win::slab`'s 8-bit ring index field.
const WIN_MAX_RINGS: usize = 256;
/// Bits of a ring entry's user data that name the slot.
const SLOT_BITS: u32 = 20;
/// What the generation of a token keeps (a token is a `usize`): 44 bits on 64-bit targets, but
/// only 12 on 32-bit ones, where a slot's generation wraps after 4096 issues. That is enough: a
/// stale ring completion would need its slot reissued exactly a multiple of 4096 times meanwhile.
const GENERATION_MASK: usize = usize::MAX >> SLOT_BITS;

/// Entries of a chunk of the queues that hand failures and pool results to the poller.
const HAND_OFF_CHUNK: usize = 256;

static NEXT_ID: AtomicUsize = AtomicUsize::new(1);
/// `Engine::next_deadline` when no operation has a limit.
const NO_DEADLINE: u64 = u64::MAX;

thread_local! {
    /// This thread's ring of each engine it submitted to (by id).
    static MINE: RefCell<Vec<(usize, Weak<Ring>)>> = const { RefCell::new(Vec::new()) };
}

/// The completion port, closed with the engine.
struct Port {
    sys: Arc<dyn Sys>,
    handle: Handle,
}

impl Drop for Port {
    fn drop(&mut self) {
        self.sys.close_port(self.handle);
    }
}

/// Scatter-gather `WSABUF` storage owned by one in-flight `SendVectored` `Op` inside its pinned
/// `Rec` slot.
enum WsaBufStorage {
    Inline([WsaBuf; INLINE_IO_SLICES]),
    Heap(Box<[WsaBuf]>),
}

// SAFETY: `WsaBufStorage` is owned exclusively by one `Op` in its `SlotCell<Rec>` and mutated
// only while the slot is `Issuing` or `Busy`; pointers point solely into `Op::buf` (`VectoredBuf`),
// which stays alive until completion (or is leaked on teardown).
unsafe impl Send for WsaBufStorage {}

impl WsaBufStorage {
    fn for_len(len: usize) -> Self {
        if len <= INLINE_IO_SLICES {
            Self::Inline([WsaBuf::default(); INLINE_IO_SLICES])
        } else {
            Self::Heap(vec![WsaBuf::default(); len].into_boxed_slice())
        }
    }

    fn as_mut_slice(&mut self) -> &mut [WsaBuf] {
        match self {
            Self::Inline(arr) => arr,
            Self::Heap(boxed) => boxed,
        }
    }
}

/// Inline Windows `WSAMSG` + `SockAddr` + `WsaBuf` + 256-byte aligned cmsg buffer stored inside
/// the pinned `Rec` slot for one `SendUdp` or `RecvUdp` operation.
struct WinUdpState {
    addr: SockAddr,
    wsabuf: WsaBuf,
    cmsg: [u64; UDP_CMSG_WORDS],
    msg: WsaMsg,
}

// SAFETY: `WinUdpState` is owned exclusively by one `Op` in its pinned `SlotCell<Rec>` and
// mutated only while the slot is `Issuing` or `Busy`; pointers inside `msg` refer only to fields
// of `self` and `Op::buf`.
unsafe impl Send for WinUdpState {}

impl WinUdpState {
    fn new() -> Self {
        Self {
            addr: SockAddr::empty(),
            wsabuf: WsaBuf::default(),
            cmsg: [0u64; UDP_CMSG_WORDS],
            msg: WsaMsg::default(),
        }
    }

    fn prepare_send(&mut self, bytes: &[u8], meta: &UdpSendMeta) -> *const WsaMsg {
        self.addr = SockAddr::new(meta.peer);
        self.wsabuf = WsaBuf {
            len: u32::try_from(bytes.len()).expect("UDP send len fits u32"),
            buf: bytes.as_ptr().cast_mut(),
        };
        let control_len = encode_win_udp_send_cmsg(&mut self.cmsg, meta);
        self.msg = WsaMsg {
            name: self.addr.as_mut_ptr(),
            namelen: self.addr.len(),
            buffers: std::ptr::from_mut(&mut self.wsabuf),
            buffer_count: 1,
            control: WsaBuf {
                len: control_len,
                buf: if control_len > 0 {
                    self.cmsg.as_mut_ptr().cast::<u8>()
                } else {
                    std::ptr::null_mut()
                },
            },
            flags: 0,
        };
        std::ptr::from_ref(&self.msg)
    }

    fn prepare_recv(&mut self, bytes: &mut [u8]) -> *mut WsaMsg {
        self.addr = SockAddr::empty();
        self.cmsg.fill(0);
        self.wsabuf = WsaBuf {
            len: u32::try_from(bytes.len()).expect("UDP recv len fits u32"),
            buf: bytes.as_mut_ptr(),
        };
        self.msg = WsaMsg {
            name: self.addr.as_mut_ptr(),
            namelen: self.addr.len(),
            buffers: std::ptr::from_mut(&mut self.wsabuf),
            buffer_count: 1,
            control: WsaBuf {
                len: UDP_CMSG_BYTES as u32,
                buf: self.cmsg.as_mut_ptr().cast::<u8>(),
            },
            flags: 0,
        };
        std::ptr::from_mut(&mut self.msg)
    }
}

/// Inline kTLS receive metadata storage inside the pinned `Rec` slot.
#[derive(Default)]
struct WinTlsState {
    record_type: u8,
    flags: u32,
}

/// What an operation does, with the handles it uses.
enum Kind {
    Read {
        file: Handle,
        offset: u64,
        piece: usize,
    },
    Write {
        file: Handle,
        offset: u64,
    },
    Send {
        sock: Handle,
        piece: usize,
    },
    SendVectored {
        sock: Handle,
        piece: usize,
        cursor: VectoredCursor,
        wsabufs: WsaBufStorage,
    },
    Recv {
        sock: Handle,
    },
    SendTo {
        sock: Handle,
    },
    SendUdp {
        sock: Handle,
        meta: UdpSendMeta,
        state: WinUdpState,
    },
    RecvUdp {
        sock: Handle,
        state: WinUdpState,
    },
    RecvTls {
        sock: Handle,
        state: WinTlsState,
    },
    SendTlsControl {
        sock: Handle,
        record_type: TlsRecordType,
    },
    Accept {
        listener: Handle,
    },
    Connect {
        sock: Handle,
    },
    Open {
        path: PathBuf,
        spec: OpenSpec,
    },
    Rename {
        from: PathBuf,
        to: PathBuf,
    },
    RenameDurable {
        from: PathBuf,
        to: PathBuf,
    },
    FileLen {
        file: Handle,
    },
    /// Both `sync_data` and `sync_all` flush data and metadata via `FlushFileBuffers` on Windows.
    SyncFile {
        file: Handle,
    },
    Truncate {
        file: Handle,
        len: i64,
    },
    Unlink {
        path: PathBuf,
    },
    ListDir {
        path: PathBuf,
    },
    CreateDir {
        path: PathBuf,
    },
    CreateDirAll {
        path: PathBuf,
    },
}

impl Kind {
    /// Whether this operation's handle is a socket (never served by a file ring).
    fn is_socket(&self) -> bool {
        matches!(
            self,
            Self::Send { .. }
                | Self::SendVectored { .. }
                | Self::Recv { .. }
                | Self::SendTo { .. }
                | Self::SendUdp { .. }
                | Self::RecvUdp { .. }
                | Self::RecvTls { .. }
                | Self::SendTlsControl { .. }
                | Self::Accept { .. }
                | Self::Connect { .. }
        )
    }
}

/// How the operation reaches the kernel.
#[derive(Clone)]
enum Route {
    /// An overlapped call; its end is a packet of the port.
    Port,
    /// A ring entry; its end is a completion of the ring.
    Ring(Arc<Ring>),
    /// The OS thread pool; its end is a result in the engine's queue.
    Pool,
}

/// The socket an accept fills, and the buffer `AcceptEx` writes the two addresses to.
struct Accepting {
    socket: Handle,
    #[allow(dead_code, reason = "written by the kernel")]
    addresses: Box<[u8; ACCEPT_BUF]>,
}

/// An operation in flight.
struct Op {
    kind: Kind,
    route: Route,
    buf: Buf,
    /// Bytes moved so far (reads, writes and sends resubmit the rest).
    moved: usize,
    then: Then,
    /// The destination of a datagram or a connect.
    addr: Option<Box<SockAddr>>,
    accepting: Option<Accepting>,
    /// When the operation's time limit ends, on the engine's clock ([`Sys::now_ns`]).
    deadline: Option<u64>,
    /// The handle whose join to the port the operation waits for, until it is launched.
    awaiting: Option<Handle>,
    /// Why the operation ends at once, without a call: its handle cannot be used.
    refused: Option<io::Error>,
}

impl Op {
    /// The operation waits for `handle` to join the port, if `join` says it is not there yet.
    fn after(mut self, join: Join, handle: Handle) -> Self {
        match join {
            Join::Ready => {}
            Join::Pending => self.awaiting = Some(handle),
            Join::Refused(error) => self.refused = Some(error),
        }
        self
    }

    /// The handle a cancel of this operation's call is made on: a socket operation's.
    fn cancel_target(&self) -> Option<Handle> {
        match (&self.route, &self.kind) {
            (
                Route::Port,
                Kind::Send { sock: handle, .. }
                | Kind::SendVectored { sock: handle, .. }
                | Kind::Recv { sock: handle }
                | Kind::SendTo { sock: handle }
                | Kind::SendUdp { sock: handle, .. }
                | Kind::RecvUdp { sock: handle, .. }
                | Kind::RecvTls { sock: handle, .. }
                | Kind::SendTlsControl { sock: handle, .. }
                | Kind::Accept { listener: handle }
                | Kind::Connect { sock: handle },
            ) => Some(*handle),
            _ => None,
        }
    }
}

impl End {
    /// The error of an operation that ended for this reason after moving `moved` bytes. Neither
    /// has an OS code, so both are told from an operation the OS aborted (`ERROR_OPERATION_ABORTED`,
    /// which `std` reads as `TimedOut`, with its code).
    fn error(self, moved: usize) -> io::Error {
        match self {
            Self::Cancelled => Cancelled::error(moved),
            Self::TimedOut => LimitPassed::error(moved),
        }
    }
}

/// A slot's record. `ov` is first (it is what the kernel is given); the record is never freed
/// while the engine lives.
#[repr(C)]
#[derive(Default)]
struct Rec {
    ov: Overlapped,
    op: Option<Op>,
}

/// An operation a thread holds: its slot is `Issuing` or `Busy` (or `InFlight` on a ring or the
/// pool, until its entry is pushed).
#[derive(Clone, Copy)]
struct Held {
    slot: u32,
    generation: u32,
    serial: u64,
    rec: NonNull<Rec>,
}

/// A ring entry's user data: the slot and the generation of this issue.
fn token(slot: u32, generation: u32) -> usize {
    ((generation as usize & GENERATION_MASK) << SLOT_BITS) | slot as usize
}

fn untoken(token: usize) -> (u32, usize) {
    ((token & ((1 << SLOT_BITS) - 1)) as u32, token >> SLOT_BITS)
}

/// An operation that failed at its call: ends with the error at the next poll.
struct Failed {
    slot: u32,
    generation: u32,
    error: io::Error,
}

/// An operation begun on a handle whose join to the port another thread is still making. It is
/// held, not launched, until that join ends: launched if the handle is on the port, or settled via
/// its own join attempt if the claimer's join failed.
struct Awaiting {
    slot: u32,
    generation: u32,
    handle: Handle,
    socket: bool,
}

/// What a request found when it needed the port to have its handle.
#[derive(Debug)]
enum Join {
    /// The handle is on the port.
    Ready,
    /// Another thread is joining it; its result is not known yet.
    Pending,
    /// The handle cannot be used: the operation is taken and ends with this error.
    Refused(io::Error),
}

/// Payload produced by a thread-pool job.
enum PoolOutcome {
    Int(usize),
    DirList(Vec<DirEntry>),
}

/// What the pool left for an open, rename, file length, or directory operation.
struct PoolDone {
    slot: u32,
    generation: u32,
    result: io::Result<PoolOutcome>,
}

/// Delivers a pool job's result, or, if the job is dropped or panics first, an error.
struct Delivery {
    queue: Producer<PoolDone, Multi>,
    slot: u32,
    generation: u32,
    result: Option<io::Result<PoolOutcome>>,
}

impl Delivery {
    /// The job's result; the delivery then goes out as it is dropped.
    fn deliver(mut self, result: io::Result<usize>) {
        self.result = Some(result.map(PoolOutcome::Int));
    }

    /// A directory listing job's result; the delivery then goes out as it is dropped.
    fn deliver_dir_list(mut self, result: io::Result<Vec<DirEntry>>) {
        self.result = Some(result.map(PoolOutcome::DirList));
    }
}

impl Drop for Delivery {
    fn drop(&mut self) {
        let result = self.result.take().unwrap_or_else(|| {
            Err(io::Error::other(
                "the OS thread pool did not finish the job (it panicked or refused it)",
            ))
        });
        let queued = self.queue.offer(PoolDone {
            slot: self.slot,
            generation: self.generation,
            result,
        });
        debug_assert!(queued.is_ok(), "the unbounded queue refused a pool result");
    }
}

/// The call that starts or continues an operation, with its pointers taken after its slot was
/// marked (nothing of the record is touched after the call is made).
enum Call {
    Read {
        file: Handle,
        buf: *mut u8,
        len: u32,
        ov: *mut Overlapped,
    },
    Write {
        file: Handle,
        buf: *const u8,
        len: u32,
        ov: *mut Overlapped,
    },
    Send {
        sock: Handle,
        buf: *const u8,
        len: u32,
        ov: *mut Overlapped,
    },
    SendVectored {
        sock: Handle,
        bufs: *const WsaBuf,
        count: u32,
        ov: *mut Overlapped,
    },
    Recv {
        sock: Handle,
        buf: *mut u8,
        len: u32,
        ov: *mut Overlapped,
    },
    SendTo {
        sock: Handle,
        buf: *const u8,
        len: u32,
        to: *const SockAddr,
        ov: *mut Overlapped,
    },
    SendUdp {
        sock: Handle,
        msg: *const WsaMsg,
        ov: *mut Overlapped,
    },
    RecvUdp {
        sock: Handle,
        msg: *mut WsaMsg,
        ov: *mut Overlapped,
    },
    RecvTls {
        sock: Handle,
        buf: *mut u8,
        len: u32,
        record_type_out: *mut u8,
        flags_out: *mut u32,
        ov: *mut Overlapped,
    },
    SendTlsControl {
        sock: Handle,
        record_type: u8,
        buf: *const u8,
        len: u32,
        ov: *mut Overlapped,
    },
    Accept {
        listener: Handle,
        accepted: Handle,
        addresses: *mut u8,
        ov: *mut Overlapped,
    },
    Connect {
        sock: Handle,
        to: *const SockAddr,
        ov: *mut Overlapped,
    },
    Pool(Box<dyn FnOnce() + Send>),
    Ring(Arc<Ring>, Entry),
}

/// One submitting thread's ring.
struct Ring {
    sys: Arc<dyn Sys>,
    /// Its place in the engine's rings.
    index: usize,
    handle: Handle,
    /// Building entries, submitting and popping: one thread at a time. A thread that finds it
    /// claimed has left its entry in `incoming`, for the holder (who looks again after it lets go)
    /// or the next poll.
    inner: ClaimCell<RingInner>,
    /// Entries waiting for room in the kernel's queues, the oldest first; submissions only add.
    incoming: Producer<Entry, Multi>,
    /// Entries built and not yet popped; at most the completion queue's size, so it never
    /// overflows.
    in_kernel: AtomicUsize,
    capacity: usize,
    /// A pop failed for good: the ring's operations were ended with that error.
    broken: AtomicBool,
}

struct RingInner {
    /// Entries are built that the kernel has not taken (a submit failed).
    unsubmitted: bool,
    /// The other end of `Ring::incoming`.
    backlog: Consumer<Entry, Single>,
}

impl Drop for Ring {
    fn drop(&mut self) {
        // A ring with operations in flight (or one that broke) leaks: the kernel may still write
        // their buffers.
        if self.in_kernel.load(Ordering::Acquire) == 0 && !self.broken.load(Ordering::Acquire) {
            self.sys.ring_close(self.handle);
        }
    }
}

/// A ring entry waiting to be built.
#[derive(Clone, Copy)]
struct Entry {
    write: bool,
    file: Handle,
    buf: usize,
    len: u32,
    offset: u64,
    user_data: usize,
}

/// The state of the polling thread: the drain sides of the engine's hand-off queues.
struct Poller {
    failed: Consumer<Failed, Single>,
    joining: Consumer<Awaiting, Single>,
    /// The operations that wait for a handle to finish joining the port.
    awaiting: Vec<Awaiting>,
    pool_done: Consumer<PoolDone, Single>,
    /// Packets taken from the port and not yet handled (a poll stops when the caller has room for
    /// no more, and leaves the packets of slots whose call is still returning).
    inbox: VecDeque<Packet>,
    /// The limits of the operations that have one and have not ended: deadline and slot, the
    /// soonest first, so that a poll looks at the head only.
    limits: BTreeSet<(u64, u32)>,
    /// The limits `begin` offered since the last poll.
    new_limits: Consumer<Limit, Single>,
}

/// A limit an operation began with.
struct Limit {
    deadline: u64,
    slot: u32,
}

/// State that only the polling thread touches. The lattice runs one poll at a time (the reaper
/// cell of `Front` admits one), so no claim is needed; a debug build checks it.
struct PollOwned<T> {
    value: UnsafeCell<T>,
    #[cfg(debug_assertions)]
    inside: AtomicBool,
}

// SAFETY: the value is reached only through `enter`, whose caller promises it is the only one
// inside.
unsafe impl<T: Send> Sync for PollOwned<T> {}

struct PollGuard<'a, T>(&'a PollOwned<T>);

impl<T> PollOwned<T> {
    fn new(value: T) -> Self {
        Self {
            value: UnsafeCell::new(value),
            #[cfg(debug_assertions)]
            inside: AtomicBool::new(false),
        }
    }

    /// Enters the state.
    ///
    /// # Safety
    /// No other thread is inside, and this thread is not inside already: the caller is `poll`, which
    /// the lattice does not run twice at once.
    unsafe fn enter(&self) -> PollGuard<'_, T> {
        #[cfg(debug_assertions)]
        assert!(
            !self.inside.swap(true, Ordering::Acquire),
            "two polls are inside one engine"
        );
        PollGuard(self)
    }
}

impl<T> Deref for PollGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        // SAFETY: by `enter`'s contract.
        unsafe { &*self.0.value.get() }
    }
}

impl<T> DerefMut for PollGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: by `enter`'s contract.
        unsafe { &mut *self.0.value.get() }
    }
}

impl<T> Drop for PollGuard<'_, T> {
    fn drop(&mut self) {
        #[cfg(debug_assertions)]
        self.0.inside.store(false, Ordering::Release);
    }
}

pub(super) struct Engine {
    id: usize,
    sys: Arc<dyn Sys>,
    port: Port,
    /// The records of the operations, with their states.
    slab: Slab<Rec>,
    /// The serial of the last operation begun.
    last_serial: AtomicU64,
    /// The limits of new operations, for the poller.
    limits: Producer<Limit, Multi>,
    /// Operations whose call failed at once, to end with that error at the next poll: any thread
    /// offers, the poller drains ([`Poller::failed`]).
    failed: Producer<Failed, Multi>,
    /// What open, rename and file length jobs left: the pool's threads offer, the poller drains
    /// ([`Poller::pool_done`]).
    pool_done: Producer<PoolDone, Multi>,
    /// What only the polling thread touches.
    poller: PollOwned<Poller>,
    /// Each handle's route: joined to the port (or being joined), or served by a ring. The first
    /// claim of a handle decides it, for every thread.
    routes: HandleStates,
    /// Operations that wait for a handle another thread is joining to the port: any thread offers,
    /// the poller drains ([`Poller::joining`]).
    joining: Producer<Awaiting, Multi>,
    /// File reads and writes go through rings (only where the OS has both: a handle that a ring
    /// serves must not belong to a port, and a write has to follow its reads there).
    ring_files: bool,
    /// The rings, by index: a ring is set once, never removed, and made after its index was
    /// reserved in `ring_count` (a poll that finds the index not set yet skips it: the ring has no
    /// operation).
    rings: Box<[OnceLock<Arc<Ring>>]>,
    ring_count: AtomicUsize,
    /// Submission entries per IoRing ([`AsyncIoOptions::ring_entries`]).
    ring_entries: u32,
    /// Maximum packets dequeued per IOCP poll ([`AsyncIoOptions::iocp_batch`]).
    iocp_batch: usize,
    /// Maximum entries submitted in one IoRing flush ([`AsyncIoOptions::ioring_flush_entries`]).
    ioring_flush_entries: usize,
    max_piece: usize,
    /// The most bytes of one piece of a write ([`AsyncIoOptions::write_piece`]).
    write_piece: usize,
    /// The soonest deadline of the limits (`NO_DEADLINE` when there is none): `begin` lowers it, the
    /// poller sets it to the head of its set. A poll before it does nothing for limits.
    next_deadline: AtomicU64,
    /// Packets and completions of no operation (ignored), for tests.
    strays: AtomicUsize,
}

/// What a dequeued packet leads to.
enum Taken {
    /// The operation, now `Busy`, with the status and byte count of its call and why it was asked
    /// to end, if it was (read in the lock that made it `Busy`).
    Op(Held, i32, u32, Option<End>),
    /// Its call is still returning: look again at the next poll.
    Later,
    /// A packet of no operation in flight on the port.
    Stray,
}

impl Engine {
    /// A new unconnected stream socket of `to`'s family, ready for a connect.
    pub(super) fn new_socket(&self, to: std::net::SocketAddr) -> io::Result<usize> {
        let socket = self.sys.new_socket(to)?;
        // The system made the value new: whatever closed with it before is not this socket.
        self.forget(socket);
        Ok(socket)
    }

    /// Sets `IPPROTO_TCP` / `TCP_NODELAY` on `socket`.
    pub(super) fn set_tcp_nodelay(&self, socket: Handle, nodelay: bool) -> io::Result<()> {
        self.sys.set_tcp_nodelay(socket, nodelay)
    }

    /// Creates, configures, probes, and binds an overlapped UDP socket on `bind`.
    pub(super) fn udp_socket_bind(
        &self,
        bind: std::net::SocketAddr,
        opts: UdpSocketOptions,
    ) -> io::Result<(Handle, UdpCapabilities)> {
        let (sock, caps) = self.sys.udp_socket_bind(bind, opts)?;
        self.forget(sock);
        Ok((sock, caps))
    }

    /// An engine over `sys`. Fails if there is no completion port.
    pub(super) fn new(
        sys: Arc<dyn Sys>,
        options: &AsyncIoOptions,
        max_piece: usize,
    ) -> io::Result<Self> {
        Self::with_capacity(sys, options, max_piece, options.max_ops_per_slab)
    }

    pub(super) fn with_capacity(
        sys: Arc<dyn Sys>,
        options: &AsyncIoOptions,
        max_piece: usize,
        max_ops: u32,
    ) -> io::Result<Self> {
        if options.max_rings > WIN_MAX_RINGS {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "max_rings is {}: Windows IoRing supports at most {WIN_MAX_RINGS}",
                    options.max_rings
                ),
            ));
        }
        let handle = sys.create_port()?;
        let port = Port {
            sys: sys.clone(),
            handle,
        };
        // A ring is used only where the OS has a kernel ring: not one emulated in user mode.
        let probe = options
            .windows_ioring
            .then(|| sys.ring_probe())
            .flatten()
            .filter(|probe| !probe.emulated);
        let failed: MpscQueue<Failed> = MpscQueue::with_pool(HAND_OFF_CHUNK, 2);
        let joining: MpscQueue<Awaiting> = MpscQueue::with_pool(HAND_OFF_CHUNK, 2);
        let pool_done: MpscQueue<PoolDone> = MpscQueue::with_pool(HAND_OFF_CHUNK, 2);
        let limits: MpscQueue<Limit> = MpscQueue::with_pool(HAND_OFF_CHUNK, 2);
        Ok(Self {
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            sys,
            port,
            failed: failed.producer(),
            pool_done: pool_done.producer(),
            poller: PollOwned::new(Poller {
                failed: failed.consumer(),
                joining: joining.consumer(),
                awaiting: Vec::new(),
                pool_done: pool_done.consumer(),
                inbox: VecDeque::new(),
                limits: BTreeSet::new(),
                new_limits: limits.consumer(),
            }),
            slab: Slab::new(max_ops),
            last_serial: AtomicU64::new(0),
            limits: limits.producer(),
            routes: HandleStates::default(),
            joining: joining.producer(),
            ring_files: probe.is_some_and(|probe| {
                probe.read && probe.write && probe.version >= IORING_VERSION_3
            }),
            rings: (0..options.max_rings).map(|_| OnceLock::new()).collect(),
            ring_count: AtomicUsize::new(0),
            ring_entries: options.ring_entries,
            iocp_batch: options.iocp_batch,
            ioring_flush_entries: options.ioring_flush_entries,
            max_piece: max_piece.clamp(1, MAX_PIECE),
            write_piece: options.write_piece,
            next_deadline: AtomicU64::new(NO_DEADLINE),
            strays: AtomicUsize::new(0),
        })
    }

    /// Whether file reads and writes go through a ring (for tests).
    #[cfg(test)]
    pub(super) fn ring_use(&self) -> (bool, bool) {
        (self.ring_files, self.ring_files)
    }

    /// The number of bytes of the next piece of `n` left: at most `max_piece`, and a `u32`.
    fn piece(&self, n: usize) -> u32 {
        u32::try_from(n.min(self.max_piece)).unwrap_or(u32::MAX)
    }

    fn stray(&self) {
        self.strays.fetch_add(1, Ordering::Relaxed);
    }

    /// Packets the poller holds back, for tests (no poll runs meanwhile).
    #[cfg(test)]
    fn inbox_len(&self) -> usize {
        // SAFETY: the tests that call this run no poll at the same time.
        unsafe { self.poller.enter() }.inbox.len()
    }

    // ---- the slab

    fn cell(&self, slot: u32) -> &SlotCell<Rec> {
        self.slab.cell(slot).expect("a slot that was made")
    }

    fn held(&self, slot: u32, generation: u32, cell: &SlotCell<Rec>) -> Held {
        Held {
            slot,
            generation,
            serial: cell.serial(),
            rec: NonNull::new(cell.rec()).expect("a record"),
        }
    }
}

/// Why [`Engine::begin`] could not claim a slab slot for an operation, handing `op` back so its
/// continuation, buffer, and any freshly created accept socket stay with the caller.
struct BeginRefused {
    error: io::Error,
    op: Op,
}

impl fmt::Debug for BeginRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeginRefused")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}

impl Engine {
    /// A slot for `op`, in `state`: its record is filled, and nothing else refers to it.
    fn begin(&self, op: Op, state: State) -> Result<Held, Box<BeginRefused>> {
        let Some(slot) = self.slab.alloc() else {
            return Err(Box::new(BeginRefused {
                error: io::Error::other("too many operations in flight"),
                op,
            }));
        };
        let cell = self.cell(slot);
        let serial = self.last_serial.fetch_add(1, Ordering::Relaxed) + 1;
        let (route, ring) = match &op.route {
            Route::Port => (RouteTag::Port, 0),
            Route::Ring(ring) => (RouteTag::Ring, ring.index),
            Route::Pool => (RouteTag::Pool, 0),
        };
        let cancellable = op.cancel_target().is_some();
        let deadline = op.deadline;
        // SAFETY: the slot is idle and ours: no other thread and no kernel call refers to the
        // record.
        unsafe { (*cell.rec()).op = Some(op) };
        let generation = cell.open(state, route, ring, cancellable, serial);
        if let Some(deadline) = deadline {
            // The poller finds the limit before it finds the lowered deadline.
            let queued = self.limits.offer(Limit { deadline, slot });
            debug_assert!(queued.is_ok(), "the unbounded queue refused a limit");
            self.next_deadline.fetch_min(deadline, Ordering::AcqRel);
        }
        Ok(self.held(slot, generation, cell))
    }

    /// A taken operation goes in again: a new issue of the same slot. Not if it was asked to end
    /// meanwhile: that is the reason, and the slot stays as it was.
    fn rebegin(&self, held: Held, state: State) -> Result<Held, End> {
        let generation = self.cell(held.slot).reissue(state)?;
        Ok(Held { generation, ..held })
    }

    /// Moves the slot to `state`. A slot that goes in flight after being asked to end meanwhile
    /// (a cancel or a limit while its call was being made) has its call cancelled now.
    fn set_state(&self, held: Held, state: State) {
        let cell = self.cell(held.slot);
        if cell.arm(state) {
            self.cancel_call(cell);
            cell.unpin();
        }
    }

    /// The slot is free again, and so is its limit.
    fn release(&self, poller: &mut Poller, held: Held, deadline: Option<u64>) {
        self.cell(held.slot).release();
        if let Some(deadline) = deadline {
            self.take_new_limits(poller);
            poller.limits.remove(&(deadline, held.slot));
            self.publish_deadline(poller);
        }
        self.slab.free(held.slot);
    }

    /// The call of an operation in flight is cancelled, on its handle: the kernel then ends it with
    /// `STATUS_CANCELLED`, or with its own result if that came first. Only socket operations are
    /// cancelled. Made while the slot is pinned, which is what keeps the record from being reused
    /// meanwhile: a cancel of a reused `OVERLAPPED` would end another operation's call.
    fn cancel_call(&self, cell: &SlotCell<Rec>) {
        let rec = cell.rec();
        // SAFETY: a slab record, valid while the engine lives; `op` is read while the slot is
        // `InFlight` and pinned, when nothing writes it.
        let target = unsafe { (*rec).op.as_ref().and_then(Op::cancel_target) };
        if let Some(handle) = target {
            // SAFETY: `ov` is the record's `OVERLAPPED` that the call of `handle` was given; the
            // call is cancelled by its address and the handle, and one that has ended is not found.
            unsafe { self.sys.cancel_io(handle, &raw mut (*rec).ov) };
        }
    }

    /// Asks the operation `serial` of `slot` to end early, for `why`; nothing if it has ended.
    fn request_end(&self, slot: u32, serial: u64, why: End) {
        let Some(cell) = self.slab.cell(slot) else {
            return;
        };
        if cell.ask_to_end(serial, why) == Asked::Cancel {
            self.cancel_call(cell);
            cell.unpin();
        }
    }

    /// Makes `next_deadline` the soonest of the limits. The poller's.
    fn publish_deadline(&self, poller: &Poller) {
        let soonest = poller
            .limits
            .first()
            .map_or(NO_DEADLINE, |&(deadline, _)| deadline);
        self.next_deadline.store(soonest, Ordering::Release);
    }

    /// The limits operations began with since the last poll go into the set.
    fn take_new_limits(&self, poller: &mut Poller) {
        let Poller {
            limits, new_limits, ..
        } = poller;
        new_limits.drain_all(|limit| {
            limits.insert((limit.deadline, limit.slot));
        });
    }

    /// Asks every operation whose limit has passed to end, as `request_end` does. A poll's work, so
    /// that no timer and no thread is needed: a limit ends at the first poll after it passed.
    fn expire_limits(&self, poller: &mut Poller) {
        if !poller.new_limits.is_empty() {
            self.take_new_limits(poller);
            self.publish_deadline(poller);
        }
        if self.next_deadline.load(Ordering::Acquire) == NO_DEADLINE {
            return;
        }
        let now = self.sys.now_ns();
        if now < self.next_deadline.load(Ordering::Acquire) {
            return;
        }
        while let Some(&(deadline, slot)) = poller.limits.first() {
            if deadline > now {
                break;
            }
            poller.limits.pop_first();
            // The limit is in the set until its operation is released, by this thread: the slot is
            // still that operation's.
            let cell = self.cell(slot);
            self.request_end(slot, cell.serial(), End::TimedOut);
        }
        self.publish_deadline(poller);
    }

    /// The operation whose `OVERLAPPED` is at the packet's address, if it is in flight on the port
    /// and its call finished: its slot becomes `Busy`. The call's status and byte count are read
    /// from the `OVERLAPPED`, and the packet's count must agree with it.
    fn take_packet(&self, packet: &Packet) -> Taken {
        let Some(slot) = self.slab.slot_at(packet.overlapped) else {
            return Taken::Stray;
        };
        let cell = self.cell(slot);
        let mut status = 0;
        let taken = cell.take(|word| {
            match word.state() {
                State::Idle | State::Busy => return Err(Taken::Stray),
                // The call is still returning: its caller has not looked at the record yet.
                State::Issuing => return Err(Taken::Later),
                State::InFlight => {}
            }
            // A cancel is in the call: the slot is left for the next poll, so that it is not
            // reused while the cancel names its record.
            if word.pinned() {
                return Err(Taken::Later);
            }
            if word.route() != RouteTag::Port {
                return Err(Taken::Stray);
            }
            let rec = cell.rec();
            // SAFETY: a slab record, valid while the engine lives. The kernel writes `Internal` and
            // `InternalHigh` at completion, so they are loaded as atomics. Only this thread takes an
            // `InFlight` slot of the port.
            let (internal, high) = unsafe {
                (
                    Overlapped::load_internal(&raw const (*rec).ov),
                    Overlapped::load_internal_high(&raw const (*rec).ov),
                )
            };
            status = internal as u32 as i32;
            // A packet of an earlier use of the slot, while the new call is pending (or whose
            // count is not this call's).
            if status == STATUS_PENDING || high != packet.bytes as usize {
                return Err(Taken::Stray);
            }
            Ok(())
        });
        match taken {
            Err(other) => other,
            Ok(word) => Taken::Op(
                self.held(slot, word.generation(), cell),
                status,
                packet.bytes,
                word.end(),
            ),
        }
    }

    /// The operation a ring completion (`ring`) or a pool result (`None`) names, if its slot is
    /// `InFlight` on that route with that generation: the slot becomes `Busy`.
    fn take_token(&self, slot: u32, generation: usize, ring: Option<&Arc<Ring>>) -> Option<Held> {
        let cell = self.slab.cell(slot)?;
        let word = cell
            .take(|word| {
                let route_ok = match (word.route(), ring) {
                    (RouteTag::Pool, None) => true,
                    (RouteTag::Ring, Some(ring)) => word.ring() == ring.index,
                    _ => false,
                };
                if word.state() == State::InFlight
                    && (word.generation() as usize) & GENERATION_MASK
                        == generation & GENERATION_MASK
                    && route_ok
                {
                    Ok(())
                } else {
                    Err(())
                }
            })
            .ok()?;
        Some(self.held(slot, word.generation(), cell))
    }

    /// The operation that failed at its call (a `Busy` slot of that generation).
    fn take_failed(&self, failed: &Failed) -> Option<Held> {
        let cell = self.slab.cell(failed.slot)?;
        let word = cell.load();
        (word.state() == State::Busy && word.generation() == failed.generation)
            .then(|| self.held(failed.slot, failed.generation, cell))
    }

    /// The operation fails at its call: it ends with `error` at the next poll.
    fn fail(&self, held: Held, error: io::Error) {
        self.set_state(held, State::Busy);
        self.offer_failed(Failed {
            slot: held.slot,
            generation: held.generation,
            error,
        });
    }

    /// Hands a failure to the poller.
    fn offer_failed(&self, failed: Failed) {
        let queued = self.failed.offer(failed);
        debug_assert!(queued.is_ok(), "the unbounded queue refused a failure");
    }

    /// A ring entry ends its operation with `error`, if the operation is still in flight. With
    /// `leak`, the entry may have been handed to the kernel (it cannot be known), so the buffer is
    /// leaked rather than returned, as `break_ring` leaks the buffers of what it ends.
    fn fail_token(&self, user_data: usize, error: io::Error, leak: bool) {
        let (slot, generation) = untoken(user_data);
        let Some(cell) = self.slab.cell(slot) else {
            return;
        };
        let taken = cell.take(|word| {
            if word.state() == State::InFlight
                && (word.generation() as usize) & GENERATION_MASK == generation & GENERATION_MASK
            {
                Ok(())
            } else {
                Err(())
            }
        });
        let Ok(word) = taken else {
            return;
        };
        if leak {
            // SAFETY: the slot is `Busy` now: ours.
            if let Some(op) = unsafe { (*cell.rec()).op.as_mut() } {
                op.buf.leak();
            }
        }
        self.offer_failed(Failed {
            slot,
            generation: word.generation(),
            error,
        });
    }

    /// A ring that broke meanwhile has no one to hand its backlog over (`break_ring` may have
    /// cleared it before the entry was pushed): the operation ends here, unless `break_ring`
    /// already ended it. A concurrent flush may have built the entry before the ring broke, so
    /// the kernel may own the buffer: it is leaked.
    fn end_if_broken(&self, ring: &Ring, user_data: usize) {
        // One half of a store-buffer pair with `break_ring`: this side wrote the slot's state
        // (`InFlight`) and reads `broken`; that side writes `broken` and reads the slots' words.
        // The fences make at least one of them see the other's write.
        fence(Ordering::SeqCst);
        if ring.broken.load(Ordering::SeqCst) {
            self.fail_token(user_data, ring_failed(), true);
        }
    }

    // ---- rings

    /// The calling thread's ring, made on first use; `None` if there is none to be had.
    fn ring(&self) -> Option<Arc<Ring>> {
        MINE.with_borrow_mut(|mine| {
            mine.retain(|(_, ring)| ring.strong_count() > 0);
            if let Some(ring) = mine
                .iter()
                .find(|(id, _)| *id == self.id)
                .and_then(|(_, ring)| ring.upgrade())
            {
                if !ring.broken.load(Ordering::Acquire) {
                    return Some(ring);
                }
                mine.retain(|(id, _)| *id != self.id);
            }
            let max_rings = self.rings.len();
            if self.ring_count.load(Ordering::Acquire) >= max_rings {
                return None;
            }
            let handle = self.sys.ring_create(self.ring_entries).ok()?;
            // Another thread may have taken the last index meanwhile.
            let Ok(index) = self
                .ring_count
                .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                    (n < max_rings).then_some(n + 1)
                })
            else {
                self.sys.ring_close(handle);
                return None;
            };
            let backlog: MpscQueue<Entry> = MpscQueue::with_pool(HAND_OFF_CHUNK, 2);
            let ring = Arc::new(Ring {
                sys: self.sys.clone(),
                index,
                handle,
                inner: ClaimCell::new(RingInner {
                    unsubmitted: false,
                    backlog: backlog.consumer(),
                }),
                incoming: backlog.producer(),
                in_kernel: AtomicUsize::new(0),
                capacity: 2 * self.ring_entries as usize,
                broken: AtomicBool::new(false),
            });
            // Each index is reserved by one thread, which sets it once.
            let _ = self.rings[index].set(ring.clone());
            mine.push((self.id, Arc::downgrade(&ring)));
            Some(ring)
        })
    }

    /// Hands what waits in the ring's backlog (or was built and not submitted) to the kernel,
    /// unless another thread is doing so right now.
    fn flush_ring(&self, ring: &Ring) {
        loop {
            let Some(mut claim) = ring.inner.try_claim() else {
                // The holder looks for what was offered before it lets go.
                return;
            };
            let drained = self.flush_claimed(ring, &mut claim);
            // An entry offered after the holder's last look finds the claim held; letting go with
            // a full fence makes the holder see it, or the offerer win the claim.
            claim.release_seq_cst();
            if !drained || ring.incoming.is_empty() {
                return;
            }
        }
    }

    /// The flush, by the holder of the claim. `true` if it left nothing waiting that it could have
    /// built (it did not stop for room).
    fn flush_claimed(&self, ring: &Ring, inner: &mut RingInner) -> bool {
        if ring.broken.load(Ordering::Acquire) {
            // Nothing is handed to a ring that cannot be read; its entries were ended.
            inner.backlog.drain_all(drop);
            return true;
        }
        let sys = &*self.sys;
        let mut built = 0;
        let mut drained = true;
        while built < self.ioring_flush_entries
            && ring.in_kernel.load(Ordering::Acquire) < ring.capacity
        {
            let Some(entry) = inner.backlog.peek().copied() else {
                break;
            };
            // SAFETY: the entry's pointer is into its record's buffer, which stays untouched
            // until its completion is popped; the file is overlapped.
            let built_now = unsafe {
                if entry.write {
                    sys.ring_write(
                        ring.handle,
                        entry.file,
                        entry.buf as *const u8,
                        entry.len,
                        entry.offset,
                        entry.user_data,
                    )
                } else {
                    sys.ring_read(
                        ring.handle,
                        entry.file,
                        entry.buf as *mut u8,
                        entry.len,
                        entry.offset,
                        entry.user_data,
                    )
                }
            };
            match built_now {
                Ok(()) => {
                    inner.backlog.poll();
                    ring.in_kernel.fetch_add(1, Ordering::AcqRel);
                    built += 1;
                }
                Err(BuildError::Full) => {
                    drained = false;
                    break;
                }
                Err(BuildError::Other(error)) => {
                    inner.backlog.poll();
                    // Not built: the kernel never had the buffer.
                    self.fail_token(entry.user_data, error, false);
                }
            }
        }
        if built >= self.ioring_flush_entries
            || ring.in_kernel.load(Ordering::Acquire) >= ring.capacity
        {
            drained = false;
        }
        if built > 0 || inner.unsubmitted {
            inner.unsubmitted = sys.ring_submit(ring.handle).is_err();
        }
        drained
    }

    /// The next completion of `ring`, if the ring is not busy. A ring that cannot be read ends
    /// its operations with the error.
    fn pop(&self, ring: &Arc<Ring>) -> Option<Cqe> {
        let claim = ring.inner.try_claim()?;
        let popped = self.sys.ring_pop(ring.handle);
        drop(claim);
        match popped {
            Ok(Some(cqe)) => {
                ring.in_kernel.fetch_sub(1, Ordering::AcqRel);
                Some(cqe)
            }
            Ok(None) => None,
            Err(error) => {
                self.break_ring(ring, &error);
                None
            }
        }
    }

    /// The ring cannot be read: every operation routed through it ends with `error`. Their
    /// buffers are leaked, since the kernel may still write them.
    fn break_ring(&self, ring: &Arc<Ring>, error: &io::Error) {
        if ring.broken.swap(true, Ordering::SeqCst) {
            return;
        }
        // The other half of the pair with `end_if_broken`.
        fence(Ordering::SeqCst);
        let mut failed = Vec::new();
        for slot in 0..self.slab.made() {
            // A slot counted as made may have no chunk yet: its operation is not in flight.
            let Some(cell) = self.slab.cell(slot) else {
                continue;
            };
            let word = cell.load();
            if word.state() != State::InFlight
                || word.route() != RouteTag::Ring
                || word.ring() != ring.index
            {
                continue;
            }
            if let Ok(word) = cell.take(|word| {
                if word.state() == State::InFlight
                    && word.route() == RouteTag::Ring
                    && word.ring() == ring.index
                {
                    Ok(())
                } else {
                    Err(())
                }
            }) {
                failed.push((slot, word.generation(), cell.rec()));
            }
        }
        for (slot, generation, rec) in failed {
            // SAFETY: the slot is `Busy` now: ours.
            let op = unsafe { (*rec).op.as_mut() };
            if let Some(op) = op {
                op.buf.leak();
            }
            self.offer_failed(Failed {
                slot,
                generation,
                error: ring_failed_with(error),
            });
        }
        // The backlog is cleared by the holder of the claim. A flush that holds it clears it as it
        // finds the ring broken.
        if let Some(mut inner) = ring.inner.try_claim() {
            inner.backlog.drain_all(drop);
        }
    }

    // ---- starting operations

    /// A handle that would block the worker, or that completes without a packet, is refused.
    fn check_handle(&self, handle: Handle, socket: bool) -> io::Result<()> {
        let mode = self.sys.handle_mode(handle, socket)?;
        if mode.synchronous {
            return Err(invalid(
                "a handle opened without overlapped I/O would block the worker",
            ));
        }
        if mode.skips_port_on_success {
            return Err(invalid(
                "a handle that skips the completion port on success would never complete",
            ));
        }
        Ok(())
    }

    /// Forgets a handle value: the OS gives a closed handle's value to a new handle, which is not the one this
    /// engine joined. The engine calls this itself for every handle it makes (a socket, an accepted socket, an
    /// opened file); for a handle the caller made, the caller says so before it closes it, with nothing in flight
    /// on it. Without it, a new handle of the same value that sits on another port would pass for ours (the OS's
    /// refusal would be taken for "already joined"), and a new file would be kept off a ring.
    pub(super) fn forget(&self, handle: Handle) {
        self.routes.clear(handle);
    }

    /// Records that the handle joined the port by a call the test made itself.
    #[cfg(test)]
    fn mark_joined(&self, handle: Handle) {
        self.routes.claim(handle, RouteState::Joined);
    }

    /// Joins the handle to the engine's port. A handle already on a port is refused by the OS
    /// with `ERROR_INVALID_PARAMETER`: that is fine only for a handle this engine joined.
    ///
    /// The handle's first claim is recorded before the call with a per-claim token, so one thread
    /// makes the call and its guard only advances or clears that exact claim. A concurrent
    /// `forget` leaves an active `Joining` claim intact; if `settle` still returns `false`,
    /// `Joined` is claimed only when the slot is empty so neither joined state nor another
    /// thread's claim is corrupted. A thread that finds a join in flight never waits: its
    /// operation is `Pending`, and the poller launches or settles it once the claim ends.
    fn join_port(&self, handle: Handle, socket: bool) -> Join {
        match self.routes.claim(handle, RouteState::Joining) {
            Claim::Won(token) => {
                // A refusal, an error or a panic in the call clears only this token's claim.
                let claim = JoinClaim {
                    routes: &self.routes,
                    handle,
                    token,
                    settled: false,
                };
                match self.sys.associate(self.port.handle, handle) {
                    Ok(()) => {
                        if !claim.settle() {
                            // The claim was already cleared or superseded: record the handle as
                            // joined if nothing else holds the slot, without touching another
                            // thread's claim.
                            let _ = self.routes.claim(handle, RouteState::Joined);
                        }
                        Join::Ready
                    }
                    Err(error) if error.raw_os_error() == Some(87) => Join::Refused(another_port()),
                    Err(error) => Join::Refused(error),
                }
            }
            // The record may be of an earlier handle of the same value, which closed without
            // `forget`: the call tells (it is refused for a handle that is on our port already).
            Claim::Held(RouteState::Joined) => match self.sys.associate(self.port.handle, handle) {
                Ok(()) => Join::Ready,
                Err(error) if error.raw_os_error() == Some(87) => Join::Ready,
                Err(error) => Join::Refused(error),
            },
            Claim::Held(RouteState::Joining) => Join::Pending,
            // A socket is never served by a ring: the record is an earlier file's.
            Claim::Held(RouteState::Ring) if socket => {
                self.routes.clear_if(handle, RouteState::Ring);
                self.join_port(handle, false)
            }
            Claim::Held(RouteState::Ring) => Join::Refused(ring_served()),
            Claim::Full => Join::Refused(io::Error::other("too many handles")),
        }
    }

    /// The route of a file operation: a ring if the OS has them for files and one can be had,
    /// otherwise the port, which the handle then joins. A file keeps its route: IoRing refuses a
    /// handle that belongs to a port (`ERROR_INVALID_PARAMETER`), so a handle that joined the
    /// port stays on it, and one a ring serves is never joined. Whichever thread claims the
    /// handle first decides, and the others follow that route.
    fn file_route(&self, handle: Handle) -> (Route, Join) {
        if self.ring_files {
            match self.routes.get(handle) {
                Some(RouteState::Ring) => {
                    return match self.ring() {
                        Some(ring) => (Route::Ring(ring), Join::Ready),
                        None => (Route::Port, Join::Refused(ring_served())),
                    };
                }
                Some(_) => {}
                None => {
                    if let Some(ring) = self.ring() {
                        match self.routes.claim(handle, RouteState::Ring) {
                            Claim::Won(_) | Claim::Held(RouteState::Ring) => {
                                return (Route::Ring(ring), Join::Ready);
                            }
                            // Another thread's claim of the port came first.
                            Claim::Held(_) | Claim::Full => {}
                        }
                    }
                }
            }
        }
        (Route::Port, self.join_port(handle, false))
    }

    fn op(kind: Kind, route: Route, buf: Buf, then: Then) -> Op {
        Op {
            kind,
            route,
            buf,
            moved: 0,
            then,
            addr: None,
            accepting: None,
            deadline: None,
            awaiting: None,
            refused: None,
        }
    }

    /// Starts the operation: its slot, then its call. The slot stays `Issuing` until the call is
    /// made (or, on a ring or the pool, until the entry or the job is handed over), so nothing
    /// that completes or fails operations touches the record while it is being filled.
    fn start(&self, mut op: Op, taken: &Cell<bool>) -> Result<OpId, Box<BeginRefused>> {
        let awaiting = op.awaiting;
        let socket = op.kind.is_socket();
        let refused = op.refused.take();
        let held = self.begin(op, State::Issuing)?;
        // The table has the operation: from here on a panic is not a refusal.
        taken.set(true);
        let id = OpId::new(self.id as u64, held.slot, held.serial);
        match awaiting {
            _ if refused.is_some() => {
                if let Some(error) = refused {
                    self.fail(held, error);
                }
            }
            // Its slot stays `Issuing`, as it is until the call is made.
            Some(handle) => {
                let queued = self.joining.offer(Awaiting {
                    slot: held.slot,
                    generation: held.generation,
                    handle,
                    socket,
                });
                debug_assert!(queued.is_ok(), "the unbounded queue refused an operation");
            }
            None => self.launch(held),
        }
        Ok(id)
    }

    /// Makes the call for the record's next piece. Nothing of the record is touched once the call
    /// is made.
    fn launch(&self, held: Held) {
        let call = self.call(held);
        let sys = &*self.sys;
        let made = match call {
            Call::Read { file, buf, len, ov } => {
                // SAFETY: the file is overlapped, joined to the port, and its mode checked; `buf`
                // points into the record's buffer and `ov` into the record, which stay untouched
                // until the packet is dequeued.
                unsafe { sys.read_file(file, buf, len, ov) }
            }
            Call::Write { file, buf, len, ov } => {
                // SAFETY: as for a read.
                unsafe { sys.write_file(file, buf, len, ov) }
            }
            Call::Send { sock, buf, len, ov } => {
                // SAFETY: as for a read, on a connected socket.
                unsafe { sys.send(sock, buf, len, ov) }
            }
            Call::SendVectored {
                sock,
                bufs,
                count,
                ov,
            } => {
                // SAFETY: the socket is overlapped and joined to the port; `bufs` (`count`
                // entries) live inside the pinned slot record (or its heap slice) and reference
                // live `VectoredBuf` slices until completion or teardown.
                unsafe { sys.send_vectored(sock, bufs, count, ov) }
            }
            Call::Recv { sock, buf, len, ov } => {
                // SAFETY: as for a read, on a connected socket.
                unsafe { sys.recv(sock, buf, len, ov) }
            }
            Call::SendTo {
                sock,
                buf,
                len,
                to,
                ov,
            } => {
                // SAFETY: as for a read; `to` points at the record's boxed address.
                unsafe { sys.send_to(sock, buf, len, to, ov) }
            }
            Call::SendUdp { sock, msg, ov } => {
                // SAFETY: the UDP socket is overlapped and joined to the port; `msg` and its
                // inline address, `WsaBuf`, and cmsg storage live inside the pinned record until
                // completion.
                unsafe { sys.send_udp(sock, msg, ov) }
            }
            Call::RecvUdp { sock, msg, ov } => {
                // SAFETY: as for `SendUdp`, with writable payload, address, and cmsg buffers.
                unsafe { sys.recv_udp(sock, msg, ov) }
            }
            Call::RecvTls {
                sock,
                buf,
                len,
                record_type_out,
                flags_out,
                ov,
            } => {
                // SAFETY: `buf`, `record_type_out`, `flags_out`, and `ov` live inside the pinned
                // slot record until completion.
                unsafe { sys.recv_tls(sock, buf, len, record_type_out, flags_out, ov) }
            }
            Call::SendTlsControl {
                sock,
                record_type,
                buf,
                len,
                ov,
            } => {
                // SAFETY: `buf` (`len` readable bytes) and `ov` stay valid until completion.
                unsafe { sys.send_tls_control(sock, record_type, buf, len, ov) }
            }
            Call::Accept {
                listener,
                accepted,
                addresses,
                ov,
            } => {
                // SAFETY: as for a read; `accepted` is a fresh socket the record owns, and
                // `addresses` is the record's `ACCEPT_BUF`-byte block.
                unsafe { sys.accept(listener, accepted, addresses, ov) }
            }
            Call::Connect { sock, to, ov } => {
                // SAFETY: as for a read; the socket is bound and `to` is the record's boxed
                // address.
                unsafe { sys.connect(sock, to, ov) }
            }
            Call::Pool(job) => {
                // The record is not touched again: the job's result may come at once.
                self.set_state(held, State::InFlight);
                // A job the pool refuses is dropped, and its delivery ends the operation with an
                // error.
                let _ = sys.run_on_pool(job);
                return;
            }
            Call::Ring(ring, entry) => {
                // The record is not touched again: the entry may complete as soon as it is built.
                self.set_state(held, State::InFlight);
                let queued = ring.incoming.offer(entry);
                debug_assert!(queued.is_ok(), "the unbounded queue refused an entry");
                self.end_if_broken(&ring, entry.user_data);
                if !ring.broken.load(Ordering::Acquire) {
                    self.flush_ring(&ring);
                }
                return;
            }
        };
        match made {
            // A packet follows. Its slot may be completed from now on.
            Ok(()) => self.set_state(held, State::InFlight),
            // The call failed at once and no packet follows: end it with the error.
            Err(error) => self.fail(held, error),
        }
    }

    /// The call for the record's next piece.
    fn call(&self, held: Held) -> Call {
        // SAFETY: the slot is `Issuing` or ours (`InFlight` with nothing issued): no other thread
        // and no kernel call refers to the record. The reference ends before the call is made;
        // the pointers taken from it are what the kernel gets.
        let rec = unsafe { &mut *held.rec.as_ptr() };
        let ov: *mut Overlapped = &raw mut rec.ov;
        let op = rec.op.as_mut().expect("a started operation");
        let moved = op.moved;
        let user_data = token(held.slot, held.generation);
        match &mut op.kind {
            Kind::Read {
                file,
                offset,
                piece,
            } => {
                let file = *file;
                let at = *offset + moved as u64;
                // Pieces of at most the caller's size, each piece's completion submitting the
                // next.
                let rest = &mut op.buf.bytes_mut()[moved..];
                let len = self.piece(rest.len().min(*piece));
                let buf = rest.as_mut_ptr();
                if let Route::Ring(ring) = &op.route {
                    let entry = Entry {
                        write: false,
                        file,
                        buf: buf as usize,
                        len,
                        offset: at,
                        user_data,
                    };
                    return Call::Ring(ring.clone(), entry);
                }
                reset(ov, at);
                Call::Read { file, buf, len, ov }
            }
            Kind::Write { file, offset } => {
                let file = *file;
                let at = *offset + moved as u64;
                // Pieces of at most the write piece: a write that extends a file is synchronous on
                // NTFS (the call returns when the data is written), so its size is the worker's
                // wait.
                let rest = &op.buf.write_bytes()[moved..];
                let len = self.piece(rest.len().min(self.write_piece));
                let buf = rest.as_ptr();
                if let Route::Ring(ring) = &op.route {
                    let entry = Entry {
                        write: true,
                        file,
                        buf: buf as usize,
                        len,
                        offset: at,
                        user_data,
                    };
                    return Call::Ring(ring.clone(), entry);
                }
                reset(ov, at);
                Call::Write { file, buf, len, ov }
            }
            Kind::Send { sock, piece } => {
                let sock = *sock;
                let bytes = &op.buf.write_bytes()[moved..];
                let len = self.piece(bytes.len().min(*piece));
                let buf = bytes.as_ptr();
                reset(ov, 0);
                Call::Send { sock, buf, len, ov }
            }
            Kind::SendVectored {
                sock,
                piece,
                cursor,
                wsabufs,
            } => {
                let sock = *sock;
                let Buf::Vectored(vbuf) = &op.buf else {
                    unreachable!("Kind::SendVectored always carries Buf::Vectored");
                };
                let window = (*piece).min(self.max_piece);
                let slice = wsabufs.as_mut_slice();
                let mut count = 0usize;
                cursor.for_each_window_segment(vbuf, window, |ptr, len| {
                    slice[count] = WsaBuf {
                        len: u32::try_from(len).expect("window segment fits u32"),
                        buf: ptr.cast_mut(),
                    };
                    count += 1;
                });
                debug_assert!(count > 0, "vectored send window must cover at least 1 byte");
                let bufs = slice.as_ptr();
                let count = u32::try_from(count).expect("vectored slice count fits u32");
                reset(ov, 0);
                Call::SendVectored {
                    sock,
                    bufs,
                    count,
                    ov,
                }
            }
            Kind::Recv { sock } => {
                let sock = *sock;
                let bytes = op.buf.bytes_mut();
                let len = self.piece(bytes.len());
                let buf = bytes.as_mut_ptr();
                reset(ov, 0);
                Call::Recv { sock, buf, len, ov }
            }
            Kind::SendTo { sock } => {
                let sock = *sock;
                let bytes = op.buf.write_bytes();
                let len = self.piece(bytes.len());
                let buf = bytes.as_ptr();
                let to: *const SockAddr = op.addr.as_deref().expect("a datagram's address");
                reset(ov, 0);
                Call::SendTo {
                    sock,
                    buf,
                    len,
                    to,
                    ov,
                }
            }
            Kind::SendUdp { sock, meta, state } => {
                let sock = *sock;
                let bytes = op.buf.write_bytes();
                let msg = state.prepare_send(bytes, meta);
                reset(ov, 0);
                Call::SendUdp { sock, msg, ov }
            }
            Kind::RecvUdp { sock, state } => {
                let sock = *sock;
                let bytes = op.buf.bytes_mut();
                let msg = state.prepare_recv(bytes);
                reset(ov, 0);
                Call::RecvUdp { sock, msg, ov }
            }
            Kind::RecvTls { sock, state } => {
                let sock = *sock;
                state.record_type = 0;
                state.flags = 0;
                let bytes = op.buf.bytes_mut();
                let len = self.piece(bytes.len());
                let buf = bytes.as_mut_ptr();
                let record_type_out = std::ptr::from_mut(&mut state.record_type);
                let flags_out = std::ptr::from_mut(&mut state.flags);
                reset(ov, 0);
                Call::RecvTls {
                    sock,
                    buf,
                    len,
                    record_type_out,
                    flags_out,
                    ov,
                }
            }
            Kind::SendTlsControl { sock, record_type } => {
                let sock = *sock;
                let record_type = record_type.0;
                let bytes = op.buf.write_bytes();
                let len = self.piece(bytes.len());
                let buf = bytes.as_ptr();
                reset(ov, 0);
                Call::SendTlsControl {
                    sock,
                    record_type,
                    buf,
                    len,
                    ov,
                }
            }
            Kind::Accept { listener } => {
                let listener = *listener;
                let accepting = op.accepting.as_mut().expect("an accept's socket");
                let accepted = accepting.socket;
                let addresses = accepting.addresses.as_mut_ptr();
                reset(ov, 0);
                Call::Accept {
                    listener,
                    accepted,
                    addresses,
                    ov,
                }
            }
            Kind::Connect { sock } => {
                let sock = *sock;
                let to: *const SockAddr = op.addr.as_deref().expect("a connect's address");
                reset(ov, 0);
                Call::Connect { sock, to, ov }
            }
            Kind::Open { path, spec } => {
                let (path, spec) = (path.clone(), *spec);
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver(sys.open_file(&path, spec));
                }))
            }
            Kind::FileLen { file } => {
                let file = *file;
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver(sys.file_len(file).and_then(|len| {
                        usize::try_from(len).map_err(|_| io::Error::from_raw_os_error(534))
                    }));
                }))
            }
            Kind::Rename { from, to } => {
                let (from, to) = (from.clone(), to.clone());
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver(sys.rename(&from, &to).map(|()| 0));
                }))
            }
            Kind::SyncFile { file } => {
                let file = *file;
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver(sys.sync_file(file).map(|()| 0));
                }))
            }
            Kind::Truncate { file, len } => {
                let (file, len) = (*file, *len);
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver(sys.truncate_file(file, len).map(|()| 0));
                }))
            }
            Kind::Unlink { path } => {
                let path = path.clone();
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver(sys.unlink(&path).map(|()| 0));
                }))
            }
            Kind::RenameDurable { from, to } => {
                let (from, to) = (from.clone(), to.clone());
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver(sys.rename_durable(&from, &to).map(|()| 0));
                }))
            }
            Kind::ListDir { path } => {
                let path = path.clone();
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver_dir_list(sys.list_dir(&path));
                }))
            }
            Kind::CreateDir { path } => {
                let path = path.clone();
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver(sys.create_dir(&path).map(|()| 0));
                }))
            }
            Kind::CreateDirAll { path } => {
                let path = path.clone();
                let sys = self.sys.clone();
                let delivery = self.delivery(held);
                Call::Pool(Box::new(move || {
                    delivery.deliver(sys.create_dir_all(&path).map(|()| 0));
                }))
            }
        }
    }

    fn delivery(&self, held: Held) -> Delivery {
        Delivery {
            queue: self.pool_done.clone(),
            slot: held.slot,
            generation: held.generation,
            result: None,
        }
    }

    // ---- ending operations

    /// What a finished piece means for its operation: the rest goes in again, or it ended and its
    /// continuation's frame comes out. The slot is `Busy`.
    fn advance(
        &self,
        poller: &mut Poller,
        held: Held,
        result: io::Result<usize>,
        partial: usize,
    ) -> Option<FrameBox> {
        // SAFETY: the slot is `Busy`: this thread has the record.
        let rec = unsafe { &mut *held.rec.as_ptr() };
        let op = rec.op.as_mut().expect("an operation in flight");
        let piecewise = matches!(
            op.kind,
            Kind::Read { .. } | Kind::Write { .. } | Kind::Send { .. } | Kind::SendVectored { .. }
        );
        let total = match op.kind {
            Kind::Read { .. } => op.buf.len(),
            _ => op.buf.write_len(),
        };
        // A read at the end of the data is a read of no bytes.
        let result = match (&op.kind, result) {
            (Kind::Read { .. }, Err(error)) if is_end_of_file(&error) => Ok(0),
            (_, result) => result,
        };
        // A file the engine just opened has a value the system gave anew.
        if let (Kind::Open { .. }, Ok(file)) = (&op.kind, &result) {
            self.forget(*file);
        }
        let ended = match (&mut op.kind, result) {
            (kind, Ok(n)) if piecewise && n > 0 => {
                op.moved += n;
                if op.moved < total {
                    if let Kind::SendVectored { cursor, .. } = kind {
                        let Buf::Vectored(vbuf) = &op.buf else {
                            unreachable!("Kind::SendVectored always carries Buf::Vectored");
                        };
                        cursor.advance(vbuf, n);
                    }
                    match self.rebegin(held, State::Issuing) {
                        Ok(held) => {
                            self.launch(held);
                            return None;
                        }
                        // Asked to end between two pieces: the rest does not go in.
                        Err(why) => Err(why.error(op.moved)),
                    }
                } else {
                    Ok(op.moved)
                }
            }
            (Kind::Read { .. }, Ok(0)) => {
                if op.moved == 0 {
                    Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "the read is at or past the end of the file",
                    ))
                } else {
                    Ok(op.moved)
                }
            }
            (Kind::Write { .. }, Ok(0)) => Err(io::Error::from(io::ErrorKind::WriteZero)),
            (
                Kind::Send { .. } | Kind::SendVectored { .. } | Kind::SendTlsControl { .. },
                Ok(0),
            ) if op.buf.write_len() > 0 => Err(io::Error::from(io::ErrorKind::WriteZero)),
            (_, other) => other,
        };
        let ended = match &op.kind {
            Kind::Accept { listener } => {
                let listener = *listener;
                let accepting = op.accepting.take().expect("an accept's socket");
                let accepted = ended.and_then(|_| {
                    self.sys.update_accept(accepting.socket, listener)?;
                    Ok(accepting.socket)
                });
                match accepted {
                    Ok(socket) => Ok(socket),
                    Err(error) => {
                        self.sys.close_socket(accepting.socket);
                        Err(error)
                    }
                }
            }
            Kind::Connect { sock } => {
                let sock = *sock;
                ended.and_then(|_| {
                    self.sys.update_connect(sock)?;
                    Ok(0)
                })
            }
            Kind::SendUdp { meta, .. } => match ended {
                Err(error)
                    if meta.gso_stride.is_some()
                        && matches!(error.raw_os_error(), Some(10022 | 31)) =>
                {
                    Err(UdpGsoRejected::error())
                }
                other => other,
            },
            _ => ended,
        };
        if let Kind::RecvUdp { ref state, .. } = op.kind {
            let udp_res = ended
                .and_then(|n| decode_win_udp_recv_msg(&state.addr, &state.cmsg, &state.msg, n));
            let mut op = rec.op.take().expect("an operation in flight");
            if udp_res.is_err() && partial > 0 {
                let filled = (op.moved + partial).min(op.buf.len());
                op.buf.set_filled(filled);
            }
            self.release(poller, held, op.deadline);
            return Some(conclude_udp_recv(op.buf, op.then, udp_res));
        }
        if let Kind::RecvTls { ref state, .. } = op.kind {
            let tls_res =
                ended.and_then(|n| decode_win_tls_recv(state.record_type, state.flags, n));
            let mut op = rec.op.take().expect("an operation in flight");
            if tls_res.is_err() && partial > 0 {
                let filled = (op.moved + partial).min(op.buf.len());
                op.buf.set_filled(filled);
            }
            self.release(poller, held, op.deadline);
            return Some(conclude_tls_recv(op.buf, op.then, tls_res));
        }
        let mut op = rec.op.take().expect("an operation in flight");
        // A receive or read that failed with a warning (`ERROR_MORE_DATA`, `WSAEMSGSIZE`) still
        // moved bytes: they are in the buffer, and `filled` says how many.
        if ended.is_err() && partial > 0 && matches!(op.kind, Kind::Read { .. } | Kind::Recv { .. })
        {
            let filled = (op.moved + partial).min(op.buf.len());
            op.buf.set_filled(filled);
        }
        self.release(poller, held, op.deadline);
        Some(conclude(op, ended))
    }

    /// The result of a finished call, from its `NTSTATUS` and byte count, and the bytes a warning
    /// status delivered anyway.
    fn packet_result(&self, kind: &Kind, status: i32, bytes: u32) -> (io::Result<usize>, usize) {
        if status >= 0 {
            return (Ok(bytes as usize), 0);
        }
        if status == STATUS_END_OF_FILE && matches!(kind, Kind::Read { .. }) {
            return (Ok(0), 0);
        }
        let socket = !matches!(kind, Kind::Read { .. } | Kind::Write { .. });
        // A warning (`ERROR_MORE_DATA`, `WSAEMSGSIZE`) is a failure that moved bytes.
        let partial = if is_nt_warning(status) {
            bytes as usize
        } else {
            0
        };
        (Err(self.sys.status_error(status, socket)), partial)
    }

    /// Ends the operations of `batch`, handing frames to `offer`. Packets of slots whose call is
    /// still returning go to `later`. `Some(progress)`: whether any packet was not `Later`;
    /// `None` once `offer` kept a frame back.
    fn process_packets(
        &self,
        poller: &mut Poller,
        batch: &mut VecDeque<Packet>,
        later: &mut VecDeque<Packet>,
        room: &mut dyn FnMut() -> bool,
        offer: &mut dyn FnMut(FrameBox) -> bool,
    ) -> Option<bool> {
        let mut progress = false;
        while let Some(packet) = batch.pop_front() {
            if !room() {
                batch.push_front(packet);
                break;
            }
            match self.take_packet(&packet) {
                Taken::Stray => {
                    progress = true;
                    self.stray();
                }
                Taken::Later => later.push_back(packet),
                Taken::Op(held, status, bytes, end) => {
                    progress = true;
                    let (result, partial) = {
                        // SAFETY: the slot is `Busy`: this thread has the record.
                        let rec = unsafe { &*held.rec.as_ptr() };
                        let op = rec.op.as_ref().expect("an operation in flight");
                        let (result, partial) = self.packet_result(&op.kind, status, bytes);
                        // A call that was cancelled for a reason ends with it.
                        match end {
                            Some(why) if status == STATUS_CANCELLED => {
                                (Err(why.error(op.moved)), partial)
                            }
                            _ => (result, partial),
                        }
                    };
                    if let Some(frame) = self.advance(poller, held, result, partial)
                        && !offer(frame)
                    {
                        return None;
                    }
                }
            }
        }
        Some(progress)
    }

    fn dequeue(&self) -> VecDeque<Packet> {
        let mut taken = Vec::new();
        // An error leaves nothing taken: the next poll asks again.
        let _ = self
            .sys
            .dequeue(self.port.handle, &mut taken, self.iocp_batch);
        taken.into()
    }

    /// Packets of the port: ends operations, hands frames to `offer`. `false` once `offer` kept a
    /// frame back.
    fn poll_port(
        &self,
        poller: &mut Poller,
        room: &mut dyn FnMut() -> bool,
        offer: &mut dyn FnMut(FrameBox) -> bool,
    ) -> bool {
        let mut batch: VecDeque<Packet> = std::mem::take(&mut poller.inbox);
        let from_inbox = !batch.is_empty();
        if !from_inbox {
            batch = self.dequeue();
        }
        // Packets of slots whose call is still returning wait for the next poll.
        let mut later = VecDeque::new();
        let mut go_on = true;
        match self.process_packets(poller, &mut batch, &mut later, room, offer) {
            None => go_on = false,
            // The inbox held only packets of calls still returning: a preempted issuer must not
            // stall the completions behind them, so look at the port as well.
            Some(false) if from_inbox && batch.is_empty() && room() => {
                let mut fresh = self.dequeue();
                if self
                    .process_packets(poller, &mut fresh, &mut later, room, offer)
                    .is_none()
                {
                    go_on = false;
                }
                batch.extend(fresh);
            }
            Some(_) => {}
        }
        later.extend(batch);
        poller.inbox = later;
        go_on
    }

    /// Operations that waited for another thread's join of their handle: those whose handle is on
    /// the port now are launched; those whose claimer failed and cleared the handle attempt
    /// [`join_port`](Self::join_port) themselves so they receive the real verdict or OS error
    /// rather than assuming `ERROR_INVALID_PARAMETER`; and the rest wait for a later poll.
    fn poll_joins(&self, poller: &mut Poller) {
        while let Some(awaiting) = poller.joining.poll() {
            poller.awaiting.push(awaiting);
        }
        for awaiting in std::mem::take(&mut poller.awaiting) {
            let join = match self.routes.get(awaiting.handle) {
                Some(RouteState::Joining) => Join::Pending,
                Some(RouteState::Joined) => Join::Ready,
                Some(RouteState::Ring) if !awaiting.socket => Join::Refused(ring_served()),
                None | Some(RouteState::Ring) => self.join_port(awaiting.handle, awaiting.socket),
            };
            match join {
                Join::Pending => poller.awaiting.push(awaiting),
                Join::Ready => {
                    let cell = self.cell(awaiting.slot);
                    let held = self.held(awaiting.slot, awaiting.generation, cell);
                    self.launch(held);
                }
                Join::Refused(error) => {
                    let cell = self.cell(awaiting.slot);
                    let held = self.held(awaiting.slot, awaiting.generation, cell);
                    self.fail(held, error);
                }
            }
        }
    }

    /// Operations whose call failed at once, or whose ring broke.
    fn poll_failed(
        &self,
        poller: &mut Poller,
        room: &mut dyn FnMut() -> bool,
        offer: &mut dyn FnMut(FrameBox) -> bool,
    ) -> bool {
        while room() {
            let Some(failed) = poller.failed.poll() else {
                break;
            };
            let Some(held) = self.take_failed(&failed) else {
                self.stray();
                continue;
            };
            if let Some(frame) = self.advance(poller, held, Err(failed.error), 0)
                && !offer(frame)
            {
                return false;
            }
        }
        true
    }
}

/// Takes back the claim of a handle's join, unless it was settled: a refused or failed call, or a
/// panic in it, leaves the handle without a route. The per-claim token ensures this guard only
/// advances or clears its own `Joining` claim.
struct JoinClaim<'a> {
    routes: &'a HandleStates,
    handle: Handle,
    token: ClaimToken,
    settled: bool,
}

impl JoinClaim<'_> {
    /// Advances this claim from `Joining` to `Joined` and disarms the guard. Returns `false` if
    /// this token's claim was no longer active.
    fn settle(mut self) -> bool {
        self.settled = true;
        self.routes.advance(
            self.handle,
            self.token,
            RouteState::Joining,
            RouteState::Joined,
        )
    }
}

impl Drop for JoinClaim<'_> {
    fn drop(&mut self) {
        if !self.settled {
            self.routes
                .clear_token(self.handle, self.token, RouteState::Joining);
        }
    }
}

fn another_port() -> io::Error {
    invalid(
        "the handle already belongs to another completion port (a handle serves one AsyncIo, ever)",
    )
}

fn ring_served() -> io::Error {
    io::Error::other(
        "this file handle is served by IoRing, and no ring is available to this thread",
    )
}

/// The error of an operation on a ring that cannot be read.
fn ring_failed() -> io::Error {
    io::Error::other("the IoRing failed")
}

fn ring_failed_with(error: &io::Error) -> io::Error {
    io::Error::new(error.kind(), format!("the IoRing failed: {error}"))
}

/// Clears the `OVERLAPPED` for a new call at `offset`.
fn reset(ov: *mut Overlapped, offset: u64) {
    // SAFETY: `ov` points at the record's `OVERLAPPED`, which no kernel call refers to between
    // calls, and which this thread has (its slot is `Issuing`, or ours).
    unsafe { (*ov).reset(offset) };
}

/// The continuation's frame for an ended operation.
fn conclude(op: Op, result: io::Result<usize>) -> FrameBox {
    let Op {
        kind,
        mut buf,
        moved,
        then,
        ..
    } = op;
    let fills = matches!(kind, Kind::Read { .. } | Kind::Recv { .. });
    if matches!(kind, Kind::Write { .. }) {
        buf.set_owned_filled(moved);
    }
    conclude_io(buf, then, fills, result)
}

impl EngineTrait for Engine {
    fn submit(
        &self,
        request: Request,
        buf: Buf,
        then: Then,
        limit: Option<Duration>,
        taken: &Cell<bool>,
    ) -> Result<OpId, SubmitRefused> {
        let mut op = match request {
            Request::Read {
                file,
                offset,
                piece,
            } => {
                if let Err(error) = self.check_handle(file, false) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let (route, join) = self.file_route(file);
                Self::op(
                    Kind::Read {
                        file,
                        offset,
                        piece,
                    },
                    route,
                    buf,
                    then,
                )
                .after(join, file)
            }
            Request::Write { file, offset } => {
                if let Err(error) = self.check_handle(file, false) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let (route, join) = self.file_route(file);
                Self::op(Kind::Write { file, offset }, route, buf, then).after(join, file)
            }
            Request::Send { sock, piece } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(sock, true);
                Self::op(Kind::Send { sock, piece }, Route::Port, buf, then).after(join, sock)
            }
            Request::SendVectored { sock, piece } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(sock, true);
                let slice_count = match &buf {
                    Buf::Vectored(vbuf) => vbuf.len(),
                    _ => unreachable!("Request::SendVectored always carries Buf::Vectored"),
                };
                Self::op(
                    Kind::SendVectored {
                        sock,
                        piece,
                        cursor: VectoredCursor::default(),
                        wsabufs: WsaBufStorage::for_len(slice_count),
                    },
                    Route::Port,
                    buf,
                    then,
                )
                .after(join, sock)
            }
            Request::Recv { sock } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(sock, true);
                Self::op(Kind::Recv { sock }, Route::Port, buf, then).after(join, sock)
            }
            Request::SendTo { sock, to } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(sock, true);
                let mut op =
                    Self::op(Kind::SendTo { sock }, Route::Port, buf, then).after(join, sock);
                op.addr = Some(Box::new(SockAddr::new(to)));
                op
            }
            Request::SendUdp { sock, meta } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(sock, true);
                Self::op(
                    Kind::SendUdp {
                        sock,
                        meta,
                        state: WinUdpState::new(),
                    },
                    Route::Port,
                    buf,
                    then,
                )
                .after(join, sock)
            }
            Request::RecvUdp { sock } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(sock, true);
                Self::op(
                    Kind::RecvUdp {
                        sock,
                        state: WinUdpState::new(),
                    },
                    Route::Port,
                    buf,
                    then,
                )
                .after(join, sock)
            }
            Request::RecvTls { sock } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(sock, true);
                Self::op(
                    Kind::RecvTls {
                        sock,
                        state: WinTlsState::default(),
                    },
                    Route::Port,
                    buf,
                    then,
                )
                .after(join, sock)
            }
            Request::SendTlsControl { sock, record_type } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(sock, true);
                Self::op(
                    Kind::SendTlsControl { sock, record_type },
                    Route::Port,
                    buf,
                    then,
                )
                .after(join, sock)
            }
            Request::Accept { listener } => {
                if let Err(error) = self.check_handle(listener, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(listener, true);
                let socket = match self.sys.accept_socket(listener) {
                    Ok(socket) => socket,
                    Err(error) => return Err(SubmitRefused { error, buf, then }),
                };
                self.forget(socket);
                let mut op = Self::op(Kind::Accept { listener }, Route::Port, buf, then)
                    .after(join, listener);
                op.accepting = Some(Accepting {
                    socket,
                    addresses: Box::new([0; ACCEPT_BUF]),
                });
                op
            }
            Request::Connect { sock, to } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitRefused { error, buf, then });
                }
                let join = self.join_port(sock, true);
                // `ConnectEx` needs a bound socket.
                if !matches!(join, Join::Refused(_))
                    && let Err(error) = self.sys.bind_any(sock, &SockAddr::unspecified(to))
                {
                    return Err(SubmitRefused { error, buf, then });
                }
                let mut op =
                    Self::op(Kind::Connect { sock }, Route::Port, buf, then).after(join, sock);
                op.addr = Some(Box::new(SockAddr::new(to)));
                op
            }
            Request::Open { path, spec } => {
                Self::op(Kind::Open { path, spec }, Route::Pool, buf, then)
            }
            Request::Rename { from, to } => {
                Self::op(Kind::Rename { from, to }, Route::Pool, buf, then)
            }
            Request::RenameDurable { from, to } => {
                Self::op(Kind::RenameDurable { from, to }, Route::Pool, buf, then)
            }
            Request::FileLen { file } => Self::op(Kind::FileLen { file }, Route::Pool, buf, then),
            Request::SyncData { file } | Request::SyncAll { file } => {
                Self::op(Kind::SyncFile { file }, Route::Pool, buf, then)
            }
            Request::Truncate { file, len } => {
                let Ok(len) = i64::try_from(len) else {
                    return Err(SubmitRefused {
                        error: io::Error::new(
                            io::ErrorKind::InvalidInput,
                            format!(
                                "truncate length {len} exceeds maximum supported file length ({})",
                                i64::MAX
                            ),
                        ),
                        buf,
                        then,
                    });
                };
                Self::op(Kind::Truncate { file, len }, Route::Pool, buf, then)
            }
            Request::Unlink { path } => {
                if path_has_nul(&path) {
                    return Err(SubmitRefused {
                        error: invalid("a path with a NUL byte"),
                        buf,
                        then,
                    });
                }
                Self::op(Kind::Unlink { path }, Route::Pool, buf, then)
            }
            Request::ListDir { path } => {
                if let Err(error) = check_path(&path) {
                    return Err(SubmitRefused { error, buf, then });
                }
                Self::op(Kind::ListDir { path }, Route::Pool, buf, then)
            }
            Request::CreateDir { path } => {
                if let Err(error) = check_path(&path) {
                    return Err(SubmitRefused { error, buf, then });
                }
                Self::op(Kind::CreateDir { path }, Route::Pool, buf, then)
            }
            Request::CreateDirAll { path } => {
                if let Err(error) = check_path(&path) {
                    return Err(SubmitRefused { error, buf, then });
                }
                Self::op(Kind::CreateDirAll { path }, Route::Pool, buf, then)
            }
            #[cfg(any(target_os = "linux", target_os = "android"))]
            Request::OpenAt { .. } => {
                return Err(SubmitRefused {
                    error: invalid("open_file is not available here"),
                    buf,
                    then,
                });
            }
        };
        op.deadline = limit.map(|limit| {
            self.sys
                .now_ns()
                .saturating_add(u64::try_from(limit.as_nanos()).unwrap_or(u64::MAX))
        });
        match self.start(op, taken) {
            Ok(id) => Ok(id),
            Err(refused) => {
                let BeginRefused { error, op } = *refused;
                // An accept's socket made above is closed if no slot can be had.
                if let Some(accepting) = op.accepting {
                    self.sys.close_socket(accepting.socket);
                }
                Err(SubmitRefused {
                    error,
                    buf: op.buf,
                    then: op.then,
                })
            }
        }
    }

    fn cancel(&self, id: OpId) {
        if id.engine() == self.id as u64 {
            self.request_end(id.lane(), id.token(), End::Cancelled);
        }
    }

    fn poll(&self, room: &mut dyn FnMut() -> bool, offer: &mut dyn FnMut(FrameBox) -> bool) {
        // SAFETY: the lattice runs one poll at a time (the reaper cell admits one).
        let mut poller = unsafe { self.poller.enter() };
        let poller = &mut *poller;
        self.expire_limits(poller);
        self.poll_joins(poller);
        if !self.poll_failed(poller, room, offer) {
            return;
        }
        // What open, rename, file length, and directory jobs left.
        while room() {
            let Some(done) = poller.pool_done.poll() else {
                break;
            };
            let Some(held) = self.take_token(done.slot, done.generation as usize, None) else {
                self.stray();
                continue;
            };
            let frame = match done.result {
                Ok(PoolOutcome::Int(n)) => self.advance(poller, held, Ok(n), 0),
                Err(error) => self.advance(poller, held, Err(error), 0),
                Ok(PoolOutcome::DirList(entries)) => {
                    // SAFETY: the slot is `Busy`: this thread has the record.
                    let rec = unsafe { &mut *held.rec.as_ptr() };
                    let op = rec.op.take().expect("an operation in flight");
                    self.release(poller, held, op.deadline);
                    Some(conclude_dir_list(op.then, Ok(entries)))
                }
            };
            if let Some(frame) = frame
                && !offer(frame)
            {
                return;
            }
        }
        if !self.poll_port(poller, room, offer) {
            return;
        }
        let made = self
            .ring_count
            .load(Ordering::Acquire)
            .min(self.rings.len());
        for ring in self.rings[..made].iter().filter_map(OnceLock::get) {
            self.flush_ring(ring);
            while room() {
                let Some(cqe) = self.pop(ring) else {
                    break;
                };
                let (slot, generation) = untoken(cqe.user_data);
                let Some(held) = self.take_token(slot, generation, Some(ring)) else {
                    self.stray();
                    continue;
                };
                let result = if cqe.result >= 0 {
                    Ok(cqe.info)
                } else {
                    Err(hresult_error(cqe.result))
                };
                if let Some(frame) = self.advance(poller, held, result, 0)
                    && !offer(frame)
                {
                    self.flush_ring(ring);
                    return;
                }
            }
            // Room freed in the completion queue may let the backlog in.
            self.flush_ring(ring);
        }
        // Operations of a ring that broke during this poll, and those that failed to build.
        self.poll_failed(poller, room, offer);
    }

    fn backend(&self) -> IoBackend {
        if self.ring_files {
            IoBackend::IoRing
        } else {
            IoBackend::Iocp
        }
    }
}

impl AsyncIo {
    /// Asynchronous I/O on this machine: IoRing for file reads and writes where the OS has a
    /// kernel ring, and completion ports for the rest.
    #[cfg(windows)]
    pub fn open() -> io::Result<Arc<Self>> {
        Self::open_with_options(AsyncIoOptions::default())
    }

    /// As [`open`](Self::open), with options.
    #[cfg(windows)]
    pub fn open_with_options(options: AsyncIoOptions) -> io::Result<Arc<Self>> {
        options.check()?;
        let sys: Arc<dyn Sys> = Arc::new(real::RealSys::new());
        let engine = Engine::new(sys, &options, MAX_PIECE)?;
        Ok(Self::from_engine_with(engine, options))
    }
}
