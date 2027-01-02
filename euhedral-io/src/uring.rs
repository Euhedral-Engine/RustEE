//! Linux and Android `io_uring` transport implementing [`crate::transport::Transport`].
//!
//! Every hot-path structure is lock-free:
//! - [`UringTransport::rings`] is a fixed `OnceLock` table indexed by ring lane, read during
//!   polling with zero allocations and no locks.
//! - [`Ring::sq`] uses a [`ClaimCell`] over exclusive submission-queue access; contended or full
//!   submissions return [`SubmitPrimitiveError::Busy`] untouched for `StageGraph` promotion.
//! - [`Ring::cq`] uses a [`SourceCell`] enforcing single-poller access to completions.
//! - [`Ring::ops`] is a chunked, generation-tagged [`OpSlab`] coordinating submission,
//!   cancellation, and reaping through one atomic state word per slot (no private cancel queue).
//!
//! Every `unsafe` block carries a `// SAFETY:` comment naming the invariant that makes it sound.
#![allow(unsafe_code)]

mod ops;

use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::fmt;
use std::io;
use std::os::fd::RawFd;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock, Weak};
use std::time::Duration;

use euhedral_core::generics::{SourceCell, contain_completion_panic};
use euhedral_data_structures::sync::ClaimCell;
use euhedral_graph::{Gate, Timeline};
use io_uring::{IoUring, Probe, Submitter, opcode, squeue, types};

use self::ops::{CancelAction, LinkState, OpCell, OpSlab, unpack_user_data};
use super::ktls::{self, TLS_CMSG_BYTES, TLS_CMSG_WORDS, TlsRecordType};
use super::linux::read_dir_chunk_linux;
use super::transport::{
    BlockingStepResult, CancelBinder, CompletionTarget, DirectCompletion, IoTimeline, PollEmit,
    PrimitiveOp, StepCompletion, StepOutcome, StepResultCell, SubmitPrimitiveError, Transport,
};
use super::udp::{self, UDP_CMSG_BYTES, UDP_CMSG_WORDS, UdpSendMeta};
use super::{
    AsyncIoOptions, Buf, Cancelled, Create, DEFAULT_CQ_MULTIPLIER, INLINE_IO_SLICES, IoBackend,
    LimitPassed, MAX_PIECE, OpId, OpenSpec, VectoredBuf, VectoredCursor, note_stray,
};

/// Replaces `io_uring_enter`: the native call, or a test stand-in.
type Enter = dyn Fn(&Submitter<'_>) -> io::Result<usize> + Send + Sync;

#[repr(u8)]
enum SocketRecovery {
    Disabled = 0,
    Enabled = 1,
    Closed = 2,
}

/// The `io_uring` transport: one kernel ring per submitting thread, implementing [`Transport`].
///
/// Thread safe: submissions, cancellations, and partition polls may run concurrently from any
/// worker thread without blocking.
pub(crate) struct UringTransport {
    id: usize,
    socket_recovery: AtomicU8,
    /// Per-thread rings by lane index; each slot initializes once after reserving its index in
    /// `ring_count`.
    rings: Box<[OnceLock<Arc<Ring>>]>,
    ring_count: AtomicUsize,
    /// Monotonic CQE completion counters shared with `StageGraph`'s `LanePool` (`len >= 1`).
    timelines: Box<[Arc<IoTimeline>]>,
    /// Auxiliary kernel entries (CQEs from `LinkTimeout` and `AsyncCancel`) currently in
    /// flight across all rings.
    aux_in_kernel: AtomicUsize,
    enter: Box<Enter>,
    ring_entries: u32,
    cq_multiplier: u32,
    cancel_reserve_divisor: u32,
    max_ops_per_slab: u32,
    slab_min_chunk: u32,
    slab_max_chunk: u32,
    /// Upper clamp on single-SQE byte length (lowered in tests to force short transfers).
    max_piece: usize,
    /// Whether this kernel supports `IORING_OP_FTRUNCATE` (Linux 6.9+).
    supports_ftruncate: bool,
}

impl fmt::Debug for UringTransport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UringTransport")
            .field("id", &self.id)
            .field("ring_count", &self.ring_count.load(Ordering::Relaxed))
            .field("ring_entries", &self.ring_entries)
            .field("supports_ftruncate", &self.supports_ftruncate)
            .finish_non_exhaustive()
    }
}

/// Cancellation acknowledgments have no user operation.
const IGNORED: u64 = u64::MAX;
/// Outside the 20-bit slab index. The upper 32 bits still identify the generation.
const LINK_TIMEOUT: u64 = 1 << 31;

static NEXT_ID: AtomicUsize = AtomicUsize::new(1);

thread_local! {
    /// Calling thread's ring for each live `UringTransport` (keyed by `id`).
    static MINE: RefCell<Vec<RingLease>> = const { RefCell::new(Vec::new()) };
}

/// Thread exit releases registration without pinning a closed engine or replacing its slab.
struct RingLease {
    engine: usize,
    ring: Weak<Ring>,
}

impl Drop for RingLease {
    fn drop(&mut self) {
        if let Some(ring) = self.ring.upgrade() {
            ring.registered.store(false, Ordering::Release);
        }
    }
}

/// One submitting thread's kernel ring and in-flight operation slab.
///
/// Field drop order is DMA-safety critical: `uring` drops BEFORE `ops`, and `OpSlab::drop` leaks
/// any chunk with an active cell so the kernel can never write into freed memory during teardown.
struct Ring {
    uring: IoUring,
    /// Lane index in `UringTransport::rings`.
    index: u32,
    /// Monotonic CQE completion counter advanced on every reaped CQE.
    timeline: Arc<IoTimeline>,
    /// One submitting thread per registration. Pollers and cancellers still share the SQ.
    registered: AtomicBool,
    /// Exclusive non-blocking access to the submission queue.
    sq: ClaimCell<Vec<QueuedLink>>,
    /// Set while the kernel may still have published SQEs to consume.
    unsubmitted: AtomicBool,
    /// Dekker flag indicating one or more slots in `ops` have `CANCEL_NEEDED` set.
    has_pending_cancels: AtomicBool,
    cq: SourceCell<Reaper>,
    /// Lock-free generation-tagged table of active kernel operations on this ring.
    ops: OpSlab<Op>,
    /// Reserved CQ credits, including interrupted operations awaiting resubmission.
    in_kernel: AtomicUsize,
    capacity: usize,
    /// Completion-queue entries reserved exclusively for `IORING_OP_ASYNC_CANCEL`.
    reserve: usize,
}

#[derive(Default)]
struct Reaper {
    /// The CQ reader keeps one interrupted token across SQ contention.
    interrupted: Option<u64>,
    /// A timeout may still be on the SQ after its main slot has been reused.
    trailing_limits: HashMap<u64, Arc<Limit>>,
    /// Only rejected timeouts whose main operation is still outstanding.
    detached: HashMap<u64, DetachedTimeout>,
}

enum DetachedTimeout {
    Armed(u64),
    Fired,
}

impl Reaper {
    /// Offer one cancel at the original deadline, unless the caller already cancelled.
    fn expire_detached(&mut self, ring: &Ring) -> bool {
        if self.detached.is_empty() {
            return false;
        }
        let now = monotonic_ns();
        let mut offered = false;
        self.detached.retain(|&token, timeout| {
            if let DetachedTimeout::Armed(deadline) = timeout
                && now >= *deadline
            {
                if ring.ops.request_cancel(token) != CancelAction::OfferCancel {
                    return false;
                }
                *timeout = DetachedTimeout::Fired;
                offered = true;
            }
            true
        });
        if offered {
            ring.has_pending_cancels.store(true, Ordering::SeqCst);
        }
        offered
    }
}

/// The empty path for `statx(2)` with `AT_EMPTY_PATH`.
static EMPTY_PATH: &CStr = c"";

/// Allocates a zeroed `libc::statx` result block on the heap so its address stays stable across
/// `io_uring` submissions.
fn zeroed_statx() -> Box<libc::statx> {
    // SAFETY: `libc::statx` is plain integers; all zeros is a valid value.
    Box::new(unsafe { std::mem::zeroed() })
}

/// Scatter-gather `iovec` backing for `IORING_OP_SENDMSG`, stored inline up to
/// [`INLINE_IO_SLICES`] and heap-allocated for overflow counts (`9..=MAX_IO_SLICES`).
enum IovecStorage {
    Inline([libc::iovec; INLINE_IO_SLICES]),
    Heap(Box<[libc::iovec]>),
}

impl IovecStorage {
    fn for_len(len: usize) -> Self {
        let zero = libc::iovec {
            iov_base: std::ptr::null_mut(),
            iov_len: 0,
        };
        if len <= INLINE_IO_SLICES {
            Self::Inline([zero; INLINE_IO_SLICES])
        } else {
            Self::Heap(vec![zero; len].into_boxed_slice())
        }
    }

    fn as_mut_slice(&mut self) -> &mut [libc::iovec] {
        match self {
            Self::Inline(arr) => arr,
            Self::Heap(boxed) => boxed,
        }
    }
}

/// `msghdr` and `iovec` storage owned exclusively by one in-flight `SendVectored` `Op`.
struct SendMsgBuf {
    iovecs: IovecStorage,
    msghdr: libc::msghdr,
}

// SAFETY: `SendMsgBuf` is owned exclusively by one `Op` inside its `OpCell`; its pointers are set
// only once `Op` rests at its stable `OpCell` address and refer only to `self.iovecs` and `Op::buf`.
unsafe impl Send for SendMsgBuf {}

impl SendMsgBuf {
    fn new(slice_count: usize) -> Self {
        Self {
            iovecs: IovecStorage::for_len(slice_count),
            // SAFETY: `libc::msghdr` is a C POD struct; all zeros is valid.
            msghdr: unsafe { std::mem::zeroed() },
        }
    }

    fn prepare(
        &mut self,
        buf: &VectoredBuf,
        cursor: VectoredCursor,
        window_limit: usize,
    ) -> *const libc::msghdr {
        let iov_slice = self.iovecs.as_mut_slice();
        let mut count = 0usize;
        cursor.for_each_window_slice(buf, window_limit, |seg| {
            iov_slice[count] = libc::iovec {
                iov_base: seg.as_ptr().cast_mut().cast(),
                iov_len: seg.len(),
            };
            count += 1;
        });
        debug_assert!(count > 0, "vectored send window must cover at least 1 byte");
        self.msghdr.msg_iov = iov_slice.as_mut_ptr();
        self.msghdr.msg_iovlen = count as _;
        std::ptr::from_ref(&self.msghdr)
    }
}

/// Inline address, `iovec`, aligned `cmsg`, and `msghdr` storage for one UDP `sendmsg`/`recvmsg`.
struct UdpMsgBuf {
    addr: libc::sockaddr_storage,
    iovec: libc::iovec,
    cmsg: [u64; UDP_CMSG_WORDS],
    msghdr: libc::msghdr,
}

// SAFETY: `UdpMsgBuf` is owned exclusively by one `Op` inside its `OpCell`; its raw pointers are
// populated only once `Op` rests at its stable `OpCell` address and refer only to `self` and `Op::buf`.
unsafe impl Send for UdpMsgBuf {}

impl UdpMsgBuf {
    fn new() -> Self {
        // SAFETY: `sockaddr_storage`, `iovec`, and `msghdr` are C POD structs; all zeros is valid.
        unsafe {
            Self {
                addr: std::mem::zeroed(),
                iovec: std::mem::zeroed(),
                cmsg: [0u64; UDP_CMSG_WORDS],
                msghdr: std::mem::zeroed(),
            }
        }
    }

    fn prepare_send(&mut self, bytes: &[u8], meta: &UdpSendMeta) -> *const libc::msghdr {
        let (addr, addr_len) = udp::unix::sockaddr_from_addr(meta.peer);
        self.addr = addr;
        self.iovec = libc::iovec {
            iov_base: bytes.as_ptr().cast_mut().cast(),
            iov_len: bytes.len(),
        };
        // SAFETY: `libc::msghdr` is a C POD struct; all zeros is valid.
        self.msghdr = unsafe { std::mem::zeroed() };
        self.msghdr.msg_name = std::ptr::from_mut(&mut self.addr).cast();
        self.msghdr.msg_namelen = addr_len;
        self.msghdr.msg_iov = std::ptr::from_mut(&mut self.iovec);
        self.msghdr.msg_iovlen = 1 as _;
        udp::unix::encode_send_cmsgs(&mut self.msghdr, &mut self.cmsg, meta);
        std::ptr::from_ref(&self.msghdr)
    }

    fn prepare_recv(&mut self, bytes: &mut [u8]) -> *mut libc::msghdr {
        // SAFETY: `sockaddr_storage` and `msghdr` are C POD structs; all zeros is valid.
        unsafe {
            self.addr = std::mem::zeroed();
            self.msghdr = std::mem::zeroed();
        }
        self.cmsg.fill(0);
        self.iovec = libc::iovec {
            iov_base: bytes.as_mut_ptr().cast(),
            iov_len: bytes.len(),
        };
        self.msghdr.msg_name = std::ptr::from_mut(&mut self.addr).cast();
        self.msghdr.msg_namelen = size_of::<libc::sockaddr_storage>() as libc::socklen_t;
        self.msghdr.msg_iov = std::ptr::from_mut(&mut self.iovec);
        self.msghdr.msg_iovlen = 1 as _;
        self.msghdr.msg_control = self.cmsg.as_mut_ptr().cast();
        self.msghdr.msg_controllen = UDP_CMSG_BYTES as _;
        std::ptr::from_mut(&mut self.msghdr)
    }
}

/// Inline `iovec`, aligned `cmsg`, and `msghdr` storage for one kTLS `sendmsg`/`recvmsg`.
struct TlsMsgBuf {
    iovec: libc::iovec,
    cmsg: [u64; TLS_CMSG_WORDS],
    msghdr: libc::msghdr,
}

// SAFETY: `TlsMsgBuf` is owned exclusively by one `Op` inside its `OpCell`; its raw pointers are
// populated only once `Op` rests at its stable `OpCell` address and refer only to `self` and `Op::buf`.
unsafe impl Send for TlsMsgBuf {}

impl TlsMsgBuf {
    fn new() -> Self {
        // SAFETY: `iovec` and `msghdr` are C POD structs; all zeros is valid.
        unsafe {
            Self {
                iovec: std::mem::zeroed(),
                cmsg: [0u64; TLS_CMSG_WORDS],
                msghdr: std::mem::zeroed(),
            }
        }
    }

    fn prepare_recv(&mut self, bytes: &mut [u8]) -> *mut libc::msghdr {
        // SAFETY: `msghdr` is a C POD struct; all zeros is valid.
        self.msghdr = unsafe { std::mem::zeroed() };
        self.cmsg.fill(0);
        self.iovec = libc::iovec {
            iov_base: bytes.as_mut_ptr().cast(),
            iov_len: bytes.len(),
        };
        self.msghdr.msg_iov = std::ptr::from_mut(&mut self.iovec);
        self.msghdr.msg_iovlen = 1 as _;
        self.msghdr.msg_control = self.cmsg.as_mut_ptr().cast();
        self.msghdr.msg_controllen = TLS_CMSG_BYTES as _;
        std::ptr::from_mut(&mut self.msghdr)
    }

    fn prepare_send_control(
        &mut self,
        bytes: &[u8],
        record_type: TlsRecordType,
    ) -> *const libc::msghdr {
        // SAFETY: `msghdr` is a C POD struct; all zeros is valid.
        self.msghdr = unsafe { std::mem::zeroed() };
        self.iovec = libc::iovec {
            iov_base: bytes.as_ptr().cast_mut().cast(),
            iov_len: bytes.len(),
        };
        self.msghdr.msg_iov = std::ptr::from_mut(&mut self.iovec);
        self.msghdr.msg_iovlen = 1 as _;
        ktls::unix::encode_tls_set_record_type(&mut self.msghdr, &mut self.cmsg, record_type);
        std::ptr::from_ref(&self.msghdr)
    }
}

/// Single primitive kernel operation stored inside an [`OpSlab`] cell while in flight.
enum OpKind {
    Read {
        fd: RawFd,
        offset: u64,
        buf_offset: usize,
        len: usize,
    },
    Write {
        fd: RawFd,
        offset: u64,
        buf_offset: usize,
        len: usize,
    },
    Send {
        fd: RawFd,
        buf_offset: usize,
        len: usize,
    },
    SendVectored {
        fd: RawFd,
        buf_offset: usize,
        len: usize,
        msg: SendMsgBuf,
    },
    Recv {
        fd: RawFd,
    },
    Accept {
        fd: RawFd,
    },
    OpenAt {
        path: CString,
        flags: i32,
        mode: libc::mode_t,
    },
    RenameAt {
        from: CString,
        to: CString,
    },
    Statx {
        fd: RawFd,
        out: Box<libc::statx>,
    },
    SyncData {
        fd: RawFd,
    },
    SyncAll {
        fd: RawFd,
    },
    Close {
        fd: RawFd,
    },
    Ftruncate {
        fd: RawFd,
        len: u64,
    },
    UnlinkAt {
        path: CString,
        flags: i32,
    },
    MkDirAt {
        path: CString,
        mode: libc::mode_t,
    },
    ReadDirChunk {
        fd: RawFd,
    },
    SendTo {
        fd: RawFd,
        addr: Box<libc::sockaddr_storage>,
        len: libc::socklen_t,
    },
    SendUdp {
        fd: RawFd,
        meta: UdpSendMeta,
        msg: UdpMsgBuf,
    },
    RecvUdp {
        fd: RawFd,
        msg: UdpMsgBuf,
    },
    RecvTls {
        fd: RawFd,
        msg: TlsMsgBuf,
    },
    SendTlsControl {
        fd: RawFd,
        record_type: TlsRecordType,
        msg: TlsMsgBuf,
    },
    Connect {
        fd: RawFd,
        addr: Box<libc::sockaddr_storage>,
        len: libc::socklen_t,
    },
}

impl OpKind {
    // A negative result moved no bytes or accepted no descriptor. A connect can still
    // be in progress on the socket after interruption.
    fn can_rearm(&self) -> bool {
        matches!(
            self,
            Self::Accept { .. }
                | Self::Recv { .. }
                | Self::RecvUdp { .. }
                | Self::RecvTls { .. }
                | Self::Send { .. }
                | Self::SendVectored { .. }
                | Self::SendTo { .. }
                | Self::SendUdp { .. }
                | Self::SendTlsControl { .. }
        )
    }

    fn moved_before(&self) -> usize {
        match self {
            Self::Read { buf_offset, .. }
            | Self::Write { buf_offset, .. }
            | Self::Send { buf_offset, .. }
            | Self::SendVectored { buf_offset, .. } => *buf_offset,
            _ => 0,
        }
    }
}

/// Owned completion destination stored with an in-flight [`Op`].
enum OpTarget {
    Direct(DirectCompletion),
    Stepped {
        slot: Arc<StepResultCell>,
        gate: Gate,
    },
}

/// One primitive operation in flight in the kernel.
struct Op {
    kind: OpKind,
    buf: Buf,
    target: OpTarget,
    limit: Option<Arc<Limit>>,
}

/// Monotonic deadline passed to `IORING_OP_LINK_TIMEOUT` (`spec` stays heap-pinned until reap).
struct Limit {
    spec: types::Timespec,
    at_ns: u64,
    /// Set only if the kernel consumed the operation and left this timeout at the SQ head.
    split: AtomicBool,
}

fn monotonic_ns() -> u64 {
    let mut now = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `now` is a valid `timespec` for `clock_gettime` to write.
    unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &raw mut now) };
    (now.tv_sec as u64)
        .saturating_mul(1_000_000_000)
        .saturating_add(now.tv_nsec as u64)
}

impl Limit {
    fn after(limit: Duration) -> Arc<Self> {
        let at_ns =
            monotonic_ns().saturating_add(u64::try_from(limit.as_nanos()).unwrap_or(u64::MAX));
        let spec = types::Timespec::new()
            .sec((at_ns / 1_000_000_000).min(i64::MAX as u64))
            .nsec((at_ns % 1_000_000_000) as u32);
        Arc::new(Self {
            spec,
            at_ns,
            split: AtomicBool::new(false),
        })
    }

    fn passed(&self) -> bool {
        monotonic_ns() >= self.at_ns
    }
}

struct QueuedLink {
    offset: usize,
    limit: Arc<Limit>,
}

/// Account for kernel progress even if the enter hook unwinds after consuming a prefix.
struct Submission<'a> {
    ring: &'a Ring,
    links: &'a mut Vec<QueuedLink>,
    published: usize,
}

impl Drop for Submission<'_> {
    fn drop(&mut self) {
        // SAFETY: the SQ claim is exclusive and no publishing view is live.
        let remaining = unsafe { self.ring.uring.submission_shared() }.len();
        if remaining == 0 {
            self.links.clear();
        } else if !self.links.is_empty() {
            let consumed = self.published - remaining;
            self.links.retain_mut(|link| {
                if link.offset == consumed {
                    link.limit.split.store(true, Ordering::Release);
                }
                if link.offset <= consumed {
                    return false;
                }
                link.offset -= consumed;
                true
            });
        }
        self.ring
            .unsubmitted
            .store(remaining != 0, Ordering::Release);
    }
}

/// One or two stack-allocated SQEs prepared inside `OpSlab::open`.
enum BuiltSqe {
    One(squeue::Entry),
    Linked([squeue::Entry; 2], Arc<Limit>),
}

impl BuiltSqe {
    /// # Safety
    /// The caller reserved SQ room and keeps the operation pinned until reap.
    unsafe fn push(self, sq: &mut squeue::SubmissionQueue<'_>, links: &mut Vec<QueuedLink>) {
        let ok = match self {
            // SAFETY: every pointer targets the pinned operation or its owned buffer.
            Self::One(entry) => unsafe { sq.push(&entry) }.is_ok(),
            Self::Linked(pair, limit) => {
                limit.split.store(false, Ordering::Relaxed);
                links.push(QueuedLink {
                    offset: sq.len() + 1,
                    limit,
                });
                // SAFETY: the timeout also lives in the pinned operation.
                unsafe { sq.push_multiple(&pair) }.is_ok()
            }
        };
        assert!(ok, "SQ push failed after room check");
    }
}

impl Op {
    fn build_sqes(&mut self, user_data: u64, max_piece: usize) -> BuiltSqe {
        let entry = self.entry(user_data, max_piece);
        match &self.limit {
            None => BuiltSqe::One(entry),
            Some(limit) => {
                let timeout = opcode::LinkTimeout::new(&raw const limit.spec)
                    .flags(types::TimeoutFlags::ABS)
                    .build()
                    .user_data(user_data | LINK_TIMEOUT);
                BuiltSqe::Linked(
                    [entry.flags(squeue::Flags::IO_LINK), timeout],
                    Arc::clone(limit),
                )
            }
        }
    }

    fn entry(&mut self, user_data: u64, max_piece: usize) -> squeue::Entry {
        let piece = |n: usize| u32::try_from(n.min(max_piece)).unwrap_or(u32::MAX);
        let entry = match &mut self.kind {
            OpKind::Read {
                fd,
                offset,
                buf_offset,
                len,
            } => {
                let rest = &mut self.buf.bytes_mut()[*buf_offset..];
                let n = piece(rest.len().min(*len));
                opcode::Read::new(types::Fd(*fd), rest.as_mut_ptr(), n)
                    .offset(*offset)
                    .build()
            }
            OpKind::Write {
                fd,
                offset,
                buf_offset,
                len,
            } => {
                let rest = &self.buf.write_bytes()[*buf_offset..];
                let n = piece(rest.len().min(*len));
                opcode::Write::new(types::Fd(*fd), rest.as_ptr(), n)
                    .offset(*offset)
                    .build()
            }
            OpKind::Send {
                fd,
                buf_offset,
                len,
            } => {
                let rest = &self.buf.write_bytes()[*buf_offset..];
                let n = piece(rest.len().min(*len));
                opcode::Send::new(types::Fd(*fd), rest.as_ptr(), n)
                    .flags(libc::MSG_NOSIGNAL)
                    .build()
            }
            OpKind::SendVectored {
                fd,
                buf_offset,
                len,
                msg,
            } => {
                let Buf::Vectored(vbuf) = &self.buf else {
                    unreachable!("OpKind::SendVectored always carries Buf::Vectored");
                };
                let mut cursor = VectoredCursor::default();
                if *buf_offset > 0 {
                    cursor.advance(vbuf, *buf_offset);
                }
                let window = (*len).min(max_piece);
                let msghdr_ptr = msg.prepare(vbuf, cursor, window);
                opcode::SendMsg::new(types::Fd(*fd), msghdr_ptr)
                    .flags(libc::MSG_NOSIGNAL as u32)
                    .build()
            }
            OpKind::Recv { fd } => {
                let bytes = self.buf.bytes_mut();
                opcode::Recv::new(types::Fd(*fd), bytes.as_mut_ptr(), piece(bytes.len())).build()
            }
            OpKind::Accept { fd } => {
                opcode::Accept::new(types::Fd(*fd), std::ptr::null_mut(), std::ptr::null_mut())
                    .flags(libc::SOCK_CLOEXEC)
                    .build()
            }
            OpKind::OpenAt { path, flags, mode } => {
                opcode::OpenAt::new(types::Fd(libc::AT_FDCWD), path.as_ptr())
                    .flags(*flags | libc::O_CLOEXEC)
                    .mode(*mode)
                    .build()
            }
            OpKind::RenameAt { from, to } => opcode::RenameAt::new(
                types::Fd(libc::AT_FDCWD),
                from.as_ptr(),
                types::Fd(libc::AT_FDCWD),
                to.as_ptr(),
            )
            .build(),
            OpKind::Statx { fd, out } => {
                opcode::Statx::new(types::Fd(*fd), EMPTY_PATH.as_ptr(), (&raw mut **out).cast())
                    .flags(libc::AT_EMPTY_PATH)
                    .mask(libc::STATX_SIZE)
                    .build()
            }
            OpKind::SyncData { fd } => opcode::Fsync::new(types::Fd(*fd))
                .flags(types::FsyncFlags::DATASYNC)
                .build(),
            OpKind::SyncAll { fd } => opcode::Fsync::new(types::Fd(*fd)).build(),
            OpKind::Close { fd } => opcode::Close::new(types::Fd(*fd)).build(),
            OpKind::Ftruncate { fd, len } => opcode::Ftruncate::new(types::Fd(*fd), *len).build(),
            OpKind::UnlinkAt { path, flags } => {
                opcode::UnlinkAt::new(types::Fd(libc::AT_FDCWD), path.as_ptr())
                    .flags(*flags)
                    .build()
            }
            OpKind::MkDirAt { path, mode } => {
                opcode::MkDirAt::new(types::Fd(libc::AT_FDCWD), path.as_ptr())
                    .mode(*mode)
                    .build()
            }
            OpKind::ReadDirChunk { .. } => opcode::Nop::new().build(),
            OpKind::SendTo { fd, addr, len } => {
                let bytes = self.buf.write_bytes();
                opcode::Send::new(types::Fd(*fd), bytes.as_ptr(), piece(bytes.len()))
                    .flags(libc::MSG_NOSIGNAL)
                    .dest_addr(std::ptr::from_ref(&**addr).cast())
                    .dest_addr_len(*len)
                    .build()
            }
            OpKind::SendUdp { fd, meta, msg } => {
                let bytes = self.buf.write_bytes();
                let msghdr_ptr = msg.prepare_send(bytes, meta);
                opcode::SendMsg::new(types::Fd(*fd), msghdr_ptr)
                    .flags(libc::MSG_NOSIGNAL as u32)
                    .build()
            }
            OpKind::RecvUdp { fd, msg } => {
                let bytes = self.buf.bytes_mut();
                let msghdr_ptr = msg.prepare_recv(bytes);
                opcode::RecvMsg::new(types::Fd(*fd), msghdr_ptr).build()
            }
            OpKind::RecvTls { fd, msg } => {
                let bytes = self.buf.bytes_mut();
                let msghdr_ptr = msg.prepare_recv(bytes);
                opcode::RecvMsg::new(types::Fd(*fd), msghdr_ptr).build()
            }
            OpKind::SendTlsControl {
                fd,
                record_type,
                msg,
            } => {
                let bytes = self.buf.write_bytes();
                let msghdr_ptr = msg.prepare_send_control(bytes, *record_type);
                opcode::SendMsg::new(types::Fd(*fd), msghdr_ptr)
                    .flags(libc::MSG_NOSIGNAL as u32)
                    .build()
            }
            OpKind::Connect { fd, addr, len } => {
                opcode::Connect::new(types::Fd(*fd), std::ptr::from_ref(&**addr).cast(), *len)
                    .build()
            }
        };
        entry.user_data(user_data)
    }

    /// Converts a kernel CQE `result` into a [`StepOutcome`] while `self` still rests at its
    /// stable `OpCell` address (required for `msghdr.msg_control` / `msg_name` pointers).
    fn reap_result(
        &mut self,
        result: i32,
        cancelled: bool,
        aborted_cancel: bool,
    ) -> io::Result<StepOutcome> {
        let moved = self.kind.moved_before();
        if aborted_cancel {
            return Err(Cancelled::error(moved));
        }
        if (result == -libc::ECANCELED || result == -libc::EINTR) && cancelled {
            return Err(Cancelled::error(moved));
        }
        if (result == -libc::ECANCELED || result == -libc::EINTR)
            && self.limit.as_ref().is_some_and(|l| l.passed())
        {
            return Err(LimitPassed::error(moved));
        }
        if result < 0 {
            return match &self.kind {
                OpKind::SendUdp { meta, .. } => Err(udp::unix::map_send_error(
                    io::Error::from_raw_os_error(-result),
                    meta.gso_stride.is_some(),
                )),
                // On Linux, `close(2)` releases the descriptor even on `EINTR`.
                OpKind::Close { .. } if result == -libc::EINTR => Ok(StepOutcome::Unit),
                _ => Err(io::Error::from_raw_os_error(-result)),
            };
        }
        match &self.kind {
            OpKind::Read { .. }
            | OpKind::Write { .. }
            | OpKind::Send { .. }
            | OpKind::SendVectored { .. }
            | OpKind::Recv { .. }
            | OpKind::SendTo { .. }
            | OpKind::SendUdp { .. } => Ok(StepOutcome::Bytes(result as usize)),
            OpKind::SendTlsControl { .. } => {
                if result == 0 && self.buf.write_len() > 0 {
                    Err(io::Error::from(io::ErrorKind::WriteZero))
                } else {
                    Ok(StepOutcome::Bytes(result as usize))
                }
            }
            OpKind::Accept { .. } | OpKind::OpenAt { .. } => {
                Ok(StepOutcome::Handle(result as usize))
            }
            OpKind::RenameAt { .. }
            | OpKind::SyncData { .. }
            | OpKind::SyncAll { .. }
            | OpKind::Close { .. }
            | OpKind::Ftruncate { .. }
            | OpKind::UnlinkAt { .. }
            | OpKind::MkDirAt { .. }
            | OpKind::Connect { .. } => Ok(StepOutcome::Unit),
            OpKind::Statx { out, .. } => {
                if out.stx_mask & libc::STATX_SIZE == 0 {
                    Err(io::Error::other("the file system gave no size"))
                } else {
                    Ok(StepOutcome::Len(out.stx_size))
                }
            }
            OpKind::RecvUdp { msg, .. } => {
                udp::unix::decode_recv_msg(&msg.addr, &msg.msghdr, result as usize)
                    .map(StepOutcome::UdpRecv)
            }
            OpKind::RecvTls { msg, .. } => {
                ktls::unix::decode_tls_recv_msg(&msg.msghdr, result as usize)
                    .map(|(n, rt)| StepOutcome::TlsRecv(n, rt))
            }
            OpKind::ReadDirChunk { fd } => read_dir_chunk_linux(*fd),
        }
    }
}

/// Builds a kernel `IoUring` with `ring_entries` SQ entries and `cq_multiplier` CQ sizing.
fn build_uring(ring_entries: u32, cq_multiplier: u32) -> io::Result<IoUring> {
    let mut builder = IoUring::builder();
    builder.setup_clamp();
    if cq_multiplier != DEFAULT_CQ_MULTIPLIER {
        let cq_entries = ring_entries.checked_mul(cq_multiplier).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "ring_entries ({ring_entries}) * cq_multiplier ({cq_multiplier}) overflows u32"
                ),
            )
        })?;
        // The smallest power of two that holds a linked pair and its cancel.
        builder.setup_cqsize(cq_entries.max(4));
    }
    builder.build(ring_entries)
}

impl Ring {
    fn from_uring(
        uring: IoUring,
        index: u32,
        timeline: Arc<IoTimeline>,
        cancel_reserve_divisor: u32,
        max_ops_per_slab: u32,
        slab_min_chunk: u32,
        slab_max_chunk: u32,
    ) -> Self {
        let capacity = uring.params().cq_entries() as usize;
        // Even silent peers must be cancellable without first completing an operation.
        let reserve = if cancel_reserve_divisor == 0 {
            1
        } else {
            (capacity / cancel_reserve_divisor as usize)
                .max(1)
                .min(capacity.saturating_sub(2))
        };
        debug_assert!(
            capacity - reserve >= 2,
            "a ring too small for a linked pair"
        );
        Self {
            uring,
            index,
            timeline,
            registered: AtomicBool::new(true),
            sq: ClaimCell::new(Vec::new()),
            unsubmitted: AtomicBool::new(false),
            has_pending_cancels: AtomicBool::new(false),
            cq: SourceCell::default(),
            ops: OpSlab::with_chunks(max_ops_per_slab, slab_min_chunk, slab_max_chunk),
            in_kernel: AtomicUsize::new(0),
            capacity,
            reserve,
        }
    }

    fn has_cancel_room(&self, sq_len: usize, sq_cap: usize) -> bool {
        self.in_kernel.load(Ordering::Acquire) < self.capacity && sq_len < sq_cap
    }

    fn has_op_room(&self, needed: usize, sq_len: usize, sq_cap: usize) -> bool {
        self.in_kernel.load(Ordering::Acquire) + needed <= self.capacity - self.reserve
            && sq_cap.saturating_sub(sq_len) >= needed
    }

    /// The caller holds `self.sq` and has dropped the publishing SQ view.
    fn submit_sq(&self, links: &mut Vec<QueuedLink>, enter: &Enter) {
        let published = if links.is_empty() {
            0
        } else {
            // SAFETY: the SQ claim is exclusive and no publishing view is live.
            unsafe { self.uring.submission_shared() }.len()
        };
        self.unsubmitted.store(true, Ordering::Release);
        let _submission = Submission {
            ring: self,
            links,
            published,
        };
        let _ = enter(&self.uring.submitter());
    }

    /// Drains `CANCEL_NEEDED` slots from `self.ops` into `sq` while room exists.
    ///
    /// Caller holds `self.sq`. Returns whether any cancel SQEs were pushed.
    fn drain_cancels_locked(
        &self,
        sq: &mut squeue::SubmissionQueue<'_>,
        aux_in_kernel: &AtomicUsize,
    ) -> bool {
        let sq_cap = sq.capacity();
        if !self.has_cancel_room(sq.len(), sq_cap) {
            self.has_pending_cancels.store(true, Ordering::SeqCst);
            return false;
        }
        self.has_pending_cancels.store(false, Ordering::SeqCst);
        let mut pushed = false;
        let hit_full = self.ops.drain_cancel_needed(
            sq,
            |sq| self.has_cancel_room(sq.len(), sq_cap),
            |sq, target| {
                let cancel = opcode::AsyncCancel::new(target).build().user_data(IGNORED);
                // SAFETY: `AsyncCancel` reads no user-space buffer; room was verified above.
                let ok = unsafe { sq.push(&cancel) }.is_ok();
                debug_assert!(ok, "cancel SQ push failed after room check");
                self.in_kernel.fetch_add(1, Ordering::AcqRel);
                aux_in_kernel.fetch_add(1, Ordering::AcqRel);
                pushed = true;
            },
        );
        if hit_full {
            self.has_pending_cancels.store(true, Ordering::SeqCst);
        }
        pushed
    }

    /// Whether pending cancels can make immediate forward progress after releasing `self.sq`
    /// (SQ submission succeeded and CQ still has cancel headroom).
    fn can_retry_cancel_drain(&self) -> bool {
        self.has_pending_cancels.load(Ordering::SeqCst)
            && !self.unsubmitted.load(Ordering::Acquire)
            && self.in_kernel.load(Ordering::Acquire) < self.capacity
    }

    /// Claims `sq` without blocking to flush unsubmitted SQEs and drain pending kernel cancels,
    /// re-checking after `release_seq_cst` whenever cancels remain and both SQ and CQ have room.
    fn flush_cancels_and_unsubmitted(&self, enter: &Enter, aux_in_kernel: &AtomicUsize) {
        loop {
            let Some(mut guard) = self.sq.try_claim() else {
                return;
            };
            let mut pushed = false;
            if self.has_pending_cancels.load(Ordering::Acquire) {
                let was_unsubmitted = self.unsubmitted.load(Ordering::Acquire);
                // SAFETY: `guard` holds exclusive access to `self.sq`.
                let mut sq = unsafe { self.uring.submission_shared() };
                if was_unsubmitted && sq.len() == sq.capacity() {
                    drop(sq);
                    self.submit_sq(&mut guard, enter);
                    // SAFETY: `guard` still holds exclusive access to `self.sq`.
                    sq = unsafe { self.uring.submission_shared() };
                }
                pushed = self.drain_cancels_locked(&mut sq, aux_in_kernel);
                if pushed {
                    sq.sync();
                }
            }
            if pushed || self.unsubmitted.load(Ordering::Acquire) {
                self.submit_sq(&mut guard, enter);
            }
            guard.release_seq_cst();
            if !self.can_retry_cancel_drain() {
                return;
            }
        }
    }
}

pub(super) fn c_path(path: &Path) -> io::Result<CString> {
    use std::os::unix::ffi::OsStrExt;
    CString::new(path.as_os_str().as_bytes())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "a path with a NUL byte"))
}

pub(super) fn socket_address(
    to: std::net::SocketAddr,
) -> (Box<libc::sockaddr_storage>, libc::socklen_t) {
    // SAFETY: `sockaddr_storage` is plain old data; all zeros is valid.
    let mut storage: Box<libc::sockaddr_storage> = Box::new(unsafe { std::mem::zeroed() });
    let len = match to {
        std::net::SocketAddr::V4(v4) => {
            let addr = libc::sockaddr_in {
                sin_family: libc::AF_INET as libc::sa_family_t,
                sin_port: v4.port().to_be(),
                sin_addr: libc::in_addr {
                    s_addr: u32::from_ne_bytes(v4.ip().octets()),
                },
                sin_zero: [0; 8],
            };
            // SAFETY: `sockaddr_storage` is larger than and aligned for every socket address type.
            unsafe {
                std::ptr::from_mut(&mut *storage)
                    .cast::<libc::sockaddr_in>()
                    .write(addr)
            };
            size_of::<libc::sockaddr_in>()
        }
        std::net::SocketAddr::V6(v6) => {
            let addr = libc::sockaddr_in6 {
                sin6_family: libc::AF_INET6 as libc::sa_family_t,
                sin6_port: v6.port().to_be(),
                sin6_flowinfo: v6.flowinfo(),
                sin6_addr: libc::in6_addr {
                    s6_addr: v6.ip().octets(),
                },
                sin6_scope_id: v6.scope_id(),
            };
            // SAFETY: as above.
            unsafe {
                std::ptr::from_mut(&mut *storage)
                    .cast::<libc::sockaddr_in6>()
                    .write(addr)
            };
            size_of::<libc::sockaddr_in6>()
        }
    };
    (
        storage,
        libc::socklen_t::try_from(len).expect("a socket address length"),
    )
}

/// `open(2)` flags for an [`OpenSpec`].
pub(super) fn open_flags(spec: OpenSpec) -> i32 {
    let access = match (spec.read, spec.write) {
        (_, false) => libc::O_RDONLY,
        (false, true) => libc::O_WRONLY,
        (true, true) => libc::O_RDWR,
    };
    let create = match spec.create {
        Create::Never => 0,
        Create::IfMissing => libc::O_CREAT,
        Create::New => libc::O_CREAT | libc::O_EXCL,
        Create::Truncate => libc::O_CREAT | libc::O_TRUNC,
    };
    access | create
}

/// Returns whether the kernel backing `uring` advertises support for `op` via
/// `IORING_REGISTER_PROBE`.
fn probe_opcode(uring: &IoUring, op: u8) -> bool {
    let mut probe = Probe::new();
    uring
        .submitter()
        .register_probe(&mut probe)
        .is_ok_and(|()| probe.is_supported(op))
}

/// Truncates `fd` to `len` bytes when the kernel lacks `IORING_OP_FTRUNCATE`.
fn ftruncate_fallback(fd: RawFd, len: u64) -> io::Result<()> {
    // SAFETY: `fd` is the caller's open descriptor and `len <= i64::MAX as u64` was validated at
    // entry.
    let rc = unsafe { libc::ftruncate64(fd, len as libc::off64_t) };
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

impl UringTransport {
    /// Creates a native `io_uring` transport, proving both `io_uring_setup` and `io_uring_enter`.
    pub(crate) fn native(options: &AsyncIoOptions, partitions: usize) -> io::Result<Self> {
        Self::probed_with_options(
            Box::new(|submitter: &Submitter<'_>| submitter.submit()),
            MAX_PIECE,
            options,
            partitions,
        )
    }

    fn probed_with_options(
        enter: Box<Enter>,
        max_piece: usize,
        options: &AsyncIoOptions,
        partitions: usize,
    ) -> io::Result<Self> {
        let probe: IoUring = IoUring::builder().setup_clamp().build(2)?;
        {
            // SAFETY: `probe` is exclusively owned by this function.
            let mut sq = unsafe { probe.submission_shared() };
            let nop = opcode::Nop::new().build().user_data(IGNORED);
            // SAFETY: a `Nop` entry reads no memory.
            if unsafe { sq.push(&nop) }.is_err() {
                return Err(io::Error::other("the probe ring has no room"));
            }
            sq.sync();
        }
        enter(&probe.submitter())?;
        drop(probe);
        Self::with_options(enter, max_piece, options, partitions)
    }

    /// Builds a transport with `enter`, `max_piece`, and the validated settings of `options`.
    pub(crate) fn with_options(
        enter: Box<Enter>,
        max_piece: usize,
        options: &AsyncIoOptions,
        partitions: usize,
    ) -> io::Result<Self> {
        let probe_ring = build_uring(options.ring_entries, options.cq_multiplier)?;
        let supports_ftruncate = probe_opcode(&probe_ring, opcode::Ftruncate::CODE);
        drop(probe_ring);
        let timeline_count = partitions.max(1).min(options.max_rings);
        let timelines = (0..timeline_count)
            .map(|i| Arc::new(IoTimeline::new(format!("io-uring-{i}"))))
            .collect();
        Ok(Self {
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            socket_recovery: AtomicU8::new(SocketRecovery::Disabled as u8),
            rings: (0..options.max_rings).map(|_| OnceLock::new()).collect(),
            ring_count: AtomicUsize::new(0),
            timelines,
            aux_in_kernel: AtomicUsize::new(0),
            enter,
            ring_entries: options.ring_entries,
            cq_multiplier: options.cq_multiplier,
            cancel_reserve_divisor: options.cancel_reserve_divisor,
            max_ops_per_slab: options.max_ops_per_slab,
            slab_min_chunk: options.slab_min_chunk,
            slab_max_chunk: options.slab_max_chunk,
            max_piece: max_piece.clamp(1, MAX_PIECE),
            supports_ftruncate,
        })
    }

    pub(super) fn preserve_socket_operations_on_thread_exit(&self) {
        let _ = self.socket_recovery.compare_exchange(
            SocketRecovery::Disabled as u8,
            SocketRecovery::Enabled as u8,
            Ordering::Release,
            Ordering::Relaxed,
        );
    }

    fn recovers_sockets(&self) -> bool {
        self.socket_recovery.load(Ordering::Acquire) == SocketRecovery::Enabled as u8
    }

    /// Whether the kernel advertises `IORING_OP_FTRUNCATE`.
    pub(crate) fn supports_ftruncate(&self) -> bool {
        self.supports_ftruncate
    }

    /// Calling thread's ring, created lazily on first use without locking.
    fn ring(&self) -> io::Result<Arc<Ring>> {
        MINE.with_borrow_mut(|mine| {
            mine.retain(|lease| lease.ring.strong_count() > 0);
            if let Some(ring) = mine
                .iter()
                .find(|lease| lease.engine == self.id)
                .and_then(|lease| lease.ring.upgrade())
            {
                return Ok(ring);
            }
            let ring = self.register_ring()?;
            mine.push(RingLease {
                engine: self.id,
                ring: Arc::downgrade(&ring),
            });
            Ok(ring)
        })
    }

    #[cold]
    fn register_ring(&self) -> io::Result<Arc<Ring>> {
        let count = self.ring_count.load(Ordering::Acquire);
        for ring in self.rings[..count].iter().filter_map(OnceLock::get) {
            if ring
                .registered
                .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
            {
                return Ok(ring.clone());
            }
        }
        let max_rings = self.rings.len();
        if count >= max_rings {
            return Err(io::Error::other("too many threads submit to this AsyncIo"));
        }
        // Build the kernel ring before reserving a slot so setup failure never wastes a slot.
        let uring = build_uring(self.ring_entries, self.cq_multiplier)?;
        let Ok(index) = self
            .ring_count
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                (n < max_rings).then_some(n + 1)
            })
        else {
            return Err(io::Error::other("too many threads submit to this AsyncIo"));
        };
        let timeline = self.timelines[index % self.timelines.len()].clone();
        let ring = Arc::new(Ring::from_uring(
            uring,
            index as u32,
            timeline,
            self.cancel_reserve_divisor,
            self.max_ops_per_slab,
            self.slab_min_chunk,
            self.slab_max_chunk,
        ));
        let installed = self.rings[index].set(ring.clone());
        debug_assert!(installed.is_ok(), "reserved ring slot already initialized");
        Ok(ring)
    }

    fn prepare_kind(&self, op: &PrimitiveOp, slice_count: usize) -> io::Result<OpKind> {
        Ok(match op {
            PrimitiveOp::ReadPiece {
                file,
                offset,
                buf_offset,
                len,
            } => OpKind::Read {
                fd: *file as RawFd,
                offset: *offset,
                buf_offset: *buf_offset,
                len: *len,
            },
            PrimitiveOp::WritePiece {
                file,
                offset,
                buf_offset,
                len,
            } => OpKind::Write {
                fd: *file as RawFd,
                offset: *offset,
                buf_offset: *buf_offset,
                len: *len,
            },
            PrimitiveOp::SendPiece {
                sock,
                buf_offset,
                len,
            } => OpKind::Send {
                fd: *sock as RawFd,
                buf_offset: *buf_offset,
                len: *len,
            },
            PrimitiveOp::SendVectoredPiece {
                sock,
                buf_offset,
                len,
            } => OpKind::SendVectored {
                fd: *sock as RawFd,
                buf_offset: *buf_offset,
                len: *len,
                msg: SendMsgBuf::new(slice_count),
            },
            PrimitiveOp::Recv { sock } => OpKind::Recv { fd: *sock as RawFd },
            PrimitiveOp::Accept { listener } => OpKind::Accept {
                fd: *listener as RawFd,
            },
            PrimitiveOp::Connect { sock, to } => {
                let (addr, len) = socket_address(*to);
                OpKind::Connect {
                    fd: *sock as RawFd,
                    addr,
                    len,
                }
            }
            PrimitiveOp::SendTo { sock, to } => {
                let (addr, len) = socket_address(*to);
                OpKind::SendTo {
                    fd: *sock as RawFd,
                    addr,
                    len,
                }
            }
            PrimitiveOp::SendUdp { sock, meta } => OpKind::SendUdp {
                fd: *sock as RawFd,
                meta: *meta,
                msg: UdpMsgBuf::new(),
            },
            PrimitiveOp::RecvUdp { sock } => OpKind::RecvUdp {
                fd: *sock as RawFd,
                msg: UdpMsgBuf::new(),
            },
            PrimitiveOp::RecvTls { sock } => OpKind::RecvTls {
                fd: *sock as RawFd,
                msg: TlsMsgBuf::new(),
            },
            PrimitiveOp::SendTlsControl { sock, record_type } => OpKind::SendTlsControl {
                fd: *sock as RawFd,
                record_type: *record_type,
                msg: TlsMsgBuf::new(),
            },
            PrimitiveOp::Open { path, spec } => OpKind::OpenAt {
                path: c_path(path)?,
                flags: open_flags(*spec),
                mode: spec.unix_mode as libc::mode_t,
            },
            PrimitiveOp::OpenRaw { path, flags, mode } => OpKind::OpenAt {
                path: c_path(path)?,
                flags: *flags,
                mode: *mode as libc::mode_t,
            },
            PrimitiveOp::OpenParentDir { path } | PrimitiveOp::OpenDir { path } => OpKind::OpenAt {
                path: c_path(path)?,
                flags: libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
                mode: 0,
            },
            PrimitiveOp::Rename { from, to } => OpKind::RenameAt {
                from: c_path(from)?,
                to: c_path(to)?,
            },
            PrimitiveOp::SyncDir { dir_fd } => OpKind::SyncAll {
                fd: *dir_fd as RawFd,
            },
            PrimitiveOp::CloseFd { fd } => OpKind::Close { fd: *fd as RawFd },
            PrimitiveOp::Mkdir { path, unix_mode } => OpKind::MkDirAt {
                mode: *unix_mode as libc::mode_t,
                path: c_path(path)?,
            },
            PrimitiveOp::ReadDirChunk { dir_fd } => OpKind::ReadDirChunk {
                fd: *dir_fd as RawFd,
            },
            PrimitiveOp::Ftruncate { file, len } => OpKind::Ftruncate {
                fd: *file as RawFd,
                len: *len,
            },
            PrimitiveOp::FileLen { file } => OpKind::Statx {
                fd: *file as RawFd,
                out: zeroed_statx(),
            },
            PrimitiveOp::SyncFile { file, data_only } => {
                if *data_only {
                    OpKind::SyncData { fd: *file as RawFd }
                } else {
                    OpKind::SyncAll { fd: *file as RawFd }
                }
            }
            PrimitiveOp::Rmdir { path } => OpKind::UnlinkAt {
                path: c_path(path)?,
                flags: libc::AT_REMOVEDIR,
            },
            PrimitiveOp::Unlink { path } => OpKind::UnlinkAt {
                flags: 0,
                path: c_path(path)?,
            },
            PrimitiveOp::JoinHandle { .. } | PrimitiveOp::WinPoolOp { .. } => {
                return Err(io::Error::new(
                    io::ErrorKind::Unsupported,
                    "operation is not supported on io_uring",
                ));
            }
        })
    }

    /// The CQ reader owns the interrupted slot and retains its CQ credits. A full or
    /// contended SQ leaves it Busy for the next visit, still cancellable by the same id.
    fn rearm(&self, ring: &Ring, token: u64) -> Rearm {
        let cell = ring.ops.interrupted(token);
        // SAFETY: the CQ reader owns this Busy slot and both linked entries have ended.
        let (expired, linked) = unsafe {
            cell.with_op_mut(|op| {
                (
                    op.limit.as_ref().is_some_and(|l| l.passed()),
                    op.limit.is_some(),
                )
            })
        };
        if !self.recovers_sockets() {
            return Rearm::Busy;
        }
        if expired || cell.is_cancelled() {
            return Rearm::Ended(1 + usize::from(linked));
        }
        let Some(mut guard) = ring.sq.try_claim() else {
            return Rearm::Busy;
        };
        if cell.link_failed() {
            // SAFETY: the CQ reader still owns the Busy slot. The SQ claim observes the split.
            let split = unsafe {
                cell.with_op_mut(|op| {
                    op.limit
                        .as_ref()
                        .is_some_and(|l| l.split.load(Ordering::Acquire))
                })
            };
            if !split {
                return Rearm::Ended(1 + usize::from(linked));
            }
        }
        // SAFETY: guard grants exclusive SQ access.
        let mut sq = unsafe { ring.uring.submission_shared() };
        if sq.capacity() - sq.len() < 1 + usize::from(linked) {
            return Rearm::Busy;
        }
        // SAFETY: the Busy slot stays pinned and building ends before publication.
        let built = unsafe { cell.with_op_mut(|op| op.build_sqes(token, self.max_piece)) };
        let (_, generation) = unpack_user_data(token);
        let Ok(piece) = cell.begin_resubmit(generation) else {
            return Rearm::Ended(1 + usize::from(linked));
        };
        // SAFETY: same slot, buffer and absolute deadline. We reserved both SQ and CQ room.
        unsafe { built.push(&mut sq, &mut guard) };
        if linked {
            self.aux_in_kernel.fetch_add(1, Ordering::AcqRel);
        }
        if cell.finish_issue(generation, piece) {
            ring.has_pending_cancels.store(true, Ordering::SeqCst);
        }
        drop(sq);
        ring.submit_sq(&mut guard, &*self.enter);
        guard.release_seq_cst();
        if ring.can_retry_cancel_drain() {
            ring.flush_cancels_and_unsubmitted(&*self.enter, &self.aux_in_kernel);
        }
        Rearm::Submitted
    }
}

enum Rearm {
    Busy,
    Submitted,
    Ended(usize),
}

impl Ring {
    /// Only a parked token has retired all its SQEs. Other slots can still be in DMA.
    fn abandon_interrupted(&self) {
        let Some(mut reaper) = self.cq.try_enter() else {
            return;
        };
        let Some(token) = reaper.interrupted.take() else {
            return;
        };
        let cell = self.ops.interrupted(token);
        let (slot, _) = unpack_user_data(token);
        let op = self.ops.complete(slot, cell);
        self.in_kernel
            .fetch_sub(1 + usize::from(op.limit.is_some()), Ordering::AcqRel);
        drop(reaper);
        contain_completion_panic(|| drop(op));
    }

    fn finish(
        &self,
        token: u64,
        cell: &OpCell<Op>,
        result: i32,
        credits: usize,
        reaper: &mut Reaper,
        sink: &mut dyn PollEmit,
    ) {
        self.in_kernel.fetch_sub(credits, Ordering::AcqRel);
        let aborted = cell.is_aborted_cancel();
        let expired = !reaper.detached.is_empty()
            && matches!(reaper.detached.remove(&token), Some(DetachedTimeout::Fired));
        // SAFETY: the CQ reader exclusively owns the Busy slot until complete takes the op.
        let outcome = unsafe {
            cell.with_op_mut(|op| op.reap_result(result, cell.is_cancelled() && !expired, aborted))
        };
        let (slot, _) = unpack_user_data(token);
        let op = self.ops.complete(slot, cell);
        if credits == 1
            && !aborted
            && let Some(limit) = op.limit
        {
            reaper.trailing_limits.insert(token, limit);
        }
        match op.target {
            OpTarget::Direct(direct) => direct.finish(op.buf, outcome, sink),
            OpTarget::Stepped { slot, gate } => {
                slot.write(StepCompletion {
                    buf: Some(op.buf),
                    result: outcome,
                });
                gate.release();
            }
        }
    }
}

impl Transport for UringTransport {
    fn backend(&self) -> IoBackend {
        IoBackend::IoUring
    }

    fn timelines(&self) -> Vec<Arc<dyn Timeline>> {
        self.timelines
            .iter()
            .map(|tl| Arc::clone(tl) as Arc<dyn Timeline>)
            .collect()
    }

    fn try_submit_primitive<'a>(
        &self,
        op: PrimitiveOp,
        buf: Buf,
        limit: Option<Duration>,
        binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        if matches!(target, CompletionTarget::Host { .. }) {
            return Err(SubmitPrimitiveError::Io {
                error: io::Error::new(
                    io::ErrorKind::Unsupported,
                    "io_uring transport does not accept host completion targets",
                ),
                op,
                buf,
                target,
            });
        }
        let slice_count = match &buf {
            Buf::Vectored(vbuf) => vbuf.len(),
            _ => 0,
        };
        let kind = match self.prepare_kind(&op, slice_count) {
            Ok(kind) => kind,
            Err(error) => {
                return Err(SubmitPrimitiveError::Io {
                    error,
                    op,
                    buf,
                    target,
                });
            }
        };
        let ring = match self.ring() {
            Ok(ring) => ring,
            Err(error) => {
                return Err(SubmitPrimitiveError::Io {
                    error,
                    op,
                    buf,
                    target,
                });
            }
        };
        let Some(mut guard) = ring.sq.try_claim() else {
            return Err(SubmitPrimitiveError::Busy { op, buf, target });
        };

        let needed = if limit.is_some() { 2 } else { 1 };
        let mut pushed_cancel = false;
        let has_room = {
            // SAFETY: `guard` holds exclusive access to `ring.sq`.
            let mut sq = unsafe { ring.uring.submission_shared() };
            if ring.has_pending_cancels.load(Ordering::Acquire) {
                if ring.unsubmitted.load(Ordering::Acquire)
                    && !ring.has_cancel_room(sq.len(), sq.capacity())
                {
                    drop(sq);
                    ring.submit_sq(&mut guard, &*self.enter);
                    // SAFETY: `guard` still holds exclusive access to `ring.sq`.
                    sq = unsafe { ring.uring.submission_shared() };
                }
                pushed_cancel = ring.drain_cancels_locked(&mut sq, &self.aux_in_kernel);
                if pushed_cancel {
                    sq.sync();
                }
            }
            if ring.unsubmitted.load(Ordering::Acquire)
                && !ring.has_op_room(needed, sq.len(), sq.capacity())
            {
                drop(sq);
                ring.submit_sq(&mut guard, &*self.enter);
                // SAFETY: `guard` still holds exclusive access to `ring.sq`.
                sq = unsafe { ring.uring.submission_shared() };
            }
            ring.has_op_room(needed, sq.len(), sq.capacity())
        };
        if !has_room {
            if pushed_cancel || ring.unsubmitted.load(Ordering::Acquire) {
                ring.submit_sq(&mut guard, &*self.enter);
            }
            guard.release_seq_cst();
            if ring.can_retry_cancel_drain() {
                ring.flush_cancels_and_unsubmitted(&*self.enter, &self.aux_in_kernel);
            }
            return Err(SubmitPrimitiveError::Busy { op, buf, target });
        }

        let Some(slot) = ring.ops.alloc() else {
            if pushed_cancel || ring.unsubmitted.load(Ordering::Acquire) {
                ring.submit_sq(&mut guard, &*self.enter);
            }
            guard.release_seq_cst();
            if ring.can_retry_cancel_drain() {
                ring.flush_cancels_and_unsubmitted(&*self.enter, &self.aux_in_kernel);
            }
            return Err(SubmitPrimitiveError::Busy { op, buf, target });
        };

        // Committed: mint any Stepped gate only now that submission cannot return `Busy` or `Io`.
        let op_target = match target {
            CompletionTarget::Direct(direct) => OpTarget::Direct(direct),
            CompletionTarget::Stepped { slot, gate } => OpTarget::Stepped {
                slot,
                gate: gate.take(),
            },
            CompletionTarget::Host { .. } => unreachable!("host target rejected above"),
        };
        let op_record = Op {
            kind,
            buf,
            target: op_target,
            limit: limit.map(Limit::after),
        };
        if let Some(limit) = &op_record.limit {
            ring.ops.set_deadline(slot, limit.at_ns);
        }
        let (user_data, generation, _piece, built) =
            ring.ops.open(slot, op_record, |user_data, rec| {
                rec.build_sqes(user_data, self.max_piece)
            });

        // Bind transport OpId into CancelTable strictly BEFORE pushing the SQE to the kernel SQ.
        let tid = OpId::new(self.id as u64, ring.index, user_data);
        let raced_cancel = binder.is_some_and(|b| b.bind(tid));

        {
            // SAFETY: `guard` holds exclusive access to `ring.sq`.
            let mut sq = unsafe { ring.uring.submission_shared() };
            if raced_cancel {
                ring.ops.mark_aborted_cancel(slot, generation);
                let nop = opcode::Nop::new().build().user_data(user_data);
                // SAFETY: a `Nop` reads no user-space memory; SQ room >= `needed >= 1`.
                let ok = unsafe { sq.push(&nop) }.is_ok();
                debug_assert!(ok, "Nop SQ push failed after room check");
                ring.in_kernel.fetch_add(1, Ordering::AcqRel);
            } else {
                // SAFETY: the slot stays pinned through reap and we checked SQ room.
                unsafe { built.push(&mut sq, &mut guard) };
                ring.in_kernel.fetch_add(needed, Ordering::AcqRel);
                if needed == 2 {
                    self.aux_in_kernel.fetch_add(1, Ordering::AcqRel);
                }
                if ring.ops.finish_issue(slot, generation, 0) {
                    if ring.has_cancel_room(sq.len(), sq.capacity())
                        && ring.ops.clear_cancel_needed(user_data)
                    {
                        let cancel = opcode::AsyncCancel::new(user_data)
                            .build()
                            .user_data(IGNORED);
                        // SAFETY: `AsyncCancel` reads no user-space buffer.
                        let pushed = unsafe { sq.push(&cancel) }.is_ok();
                        debug_assert!(pushed, "raced cancel SQ push failed after room check");
                        ring.in_kernel.fetch_add(1, Ordering::AcqRel);
                        self.aux_in_kernel.fetch_add(1, Ordering::AcqRel);
                    } else {
                        ring.has_pending_cancels.store(true, Ordering::SeqCst);
                    }
                }
            }
            sq.sync();
        }

        ring.submit_sq(&mut guard, &*self.enter);
        guard.release_seq_cst();
        if ring.can_retry_cancel_drain() {
            ring.flush_cancels_and_unsubmitted(&*self.enter, &self.aux_in_kernel);
        }
        Ok(tid)
    }

    fn cancel(&self, id: OpId) {
        if id.engine() != self.id as u64 {
            return;
        }
        let Some(ring) = self.rings.get(id.lane() as usize).and_then(OnceLock::get) else {
            return;
        };
        let target = id.token();
        if ring.ops.request_cancel(target) != CancelAction::OfferCancel {
            return;
        }
        if let Some(mut guard) = ring.sq.try_claim() {
            let mut pushed = false;
            {
                // SAFETY: `guard` holds exclusive access to `ring.sq`.
                let mut sq = unsafe { ring.uring.submission_shared() };
                if ring.unsubmitted.load(Ordering::Acquire)
                    && !ring.has_cancel_room(sq.len(), sq.capacity())
                {
                    drop(sq);
                    ring.submit_sq(&mut guard, &*self.enter);
                    // SAFETY: `guard` still holds exclusive access to `ring.sq`.
                    sq = unsafe { ring.uring.submission_shared() };
                }
                if ring.has_cancel_room(sq.len(), sq.capacity()) {
                    if ring.ops.clear_cancel_needed(target) {
                        let cancel = opcode::AsyncCancel::new(target).build().user_data(IGNORED);
                        // SAFETY: `AsyncCancel` reads no user-space buffer.
                        let ok = unsafe { sq.push(&cancel) }.is_ok();
                        debug_assert!(ok, "cancel SQ push failed after room check");
                        ring.in_kernel.fetch_add(1, Ordering::AcqRel);
                        self.aux_in_kernel.fetch_add(1, Ordering::AcqRel);
                        pushed = true;
                    }
                } else {
                    ring.has_pending_cancels.store(true, Ordering::SeqCst);
                }
                if ring.has_pending_cancels.load(Ordering::Acquire) {
                    pushed |= ring.drain_cancels_locked(&mut sq, &self.aux_in_kernel);
                }
                if pushed {
                    sq.sync();
                }
            }
            if pushed || ring.unsubmitted.load(Ordering::Acquire) {
                ring.submit_sq(&mut guard, &*self.enter);
            }
            guard.release_seq_cst();
            if ring.can_retry_cancel_drain() {
                ring.flush_cancels_and_unsubmitted(&*self.enter, &self.aux_in_kernel);
            }
        } else {
            ring.has_pending_cancels.store(true, Ordering::SeqCst);
            ring.flush_cancels_and_unsubmitted(&*self.enter, &self.aux_in_kernel);
        }
    }

    fn abandon_all(&self) {
        // Pair with the reader's release and recheck if it is parking a token.
        if self
            .socket_recovery
            .swap(SocketRecovery::Closed as u8, Ordering::SeqCst)
            == SocketRecovery::Enabled as u8
        {
            for ring in self.rings.iter().filter_map(OnceLock::get) {
                ring.abandon_interrupted();
            }
        }
    }

    fn has_aux_pending(&self) -> bool {
        if self.aux_in_kernel.load(Ordering::Acquire) > 0 {
            return true;
        }
        let count = self
            .ring_count
            .load(Ordering::Acquire)
            .min(self.rings.len());
        for slot in &self.rings[..count] {
            if let Some(ring) = slot.get()
                && (ring.unsubmitted.load(Ordering::Acquire)
                    || ring.has_pending_cancels.load(Ordering::Acquire))
            {
                return true;
            }
        }
        false
    }

    fn poll_partition(&self, partition: usize, limit: u64, sink: &mut dyn PollEmit) -> usize {
        if limit == 0 {
            return 0;
        }
        let count = self
            .ring_count
            .load(Ordering::Acquire)
            .min(self.rings.len());
        if count == 0 {
            return 0;
        }
        let start = partition % count;
        let mut reaped = 0usize;
        for offset in 0..count {
            if reaped as u64 >= limit {
                break;
            }
            let idx = (start + offset) % count;
            let Some(ring) = self.rings[idx].get() else {
                continue;
            };
            if ring.unsubmitted.load(Ordering::Acquire)
                || ring.has_pending_cancels.load(Ordering::Acquire)
            {
                ring.flush_cancels_and_unsubmitted(&*self.enter, &self.aux_in_kernel);
            }
            let Some(mut reaper) = ring.cq.try_enter() else {
                continue;
            };
            let mut cqe_count = 0u64;
            while (reaped as u64) < limit {
                if let Some(token) = reaper.interrupted.take() {
                    match self.rearm(ring, token) {
                        Rearm::Busy => {
                            reaper.interrupted = Some(token);
                            break;
                        }
                        Rearm::Submitted => break,
                        Rearm::Ended(credits) => {
                            let cell = ring.ops.interrupted(token);
                            ring.finish(token, cell, -libc::ECANCELED, credits, &mut reaper, sink);
                            reaped += 1;
                            continue;
                        }
                    }
                }
                let next = {
                    // SAFETY: `ring.cq` is entered via `SourceCell`, so this is the only
                    // `CompletionQueue` reader of the ring; dropping publishes the new CQ head
                    // before any callback or continuation runs.
                    let mut cq = unsafe { ring.uring.completion_shared() };
                    cq.next().map(|cqe| (cqe.user_data(), cqe.result()))
                };
                let Some((user_data, result)) = next else {
                    break;
                };
                cqe_count += 1;
                if user_data == IGNORED {
                    ring.in_kernel.fetch_sub(1, Ordering::AcqRel);
                    self.aux_in_kernel.fetch_sub(1, Ordering::AcqRel);
                    continue;
                }
                if user_data & LINK_TIMEOUT != 0 {
                    self.aux_in_kernel.fetch_sub(1, Ordering::AcqRel);
                    let token = user_data & !LINK_TIMEOUT;
                    // A rejected link in the same submission can itself cancel the operation.
                    let cancelled = result == -libc::ECANCELED || result == -libc::EINTR;
                    match ring.ops.reap_link(token, cancelled) {
                        LinkState::Retired => {
                            reaper.trailing_limits.remove(&token);
                            ring.in_kernel.fetch_sub(1, Ordering::AcqRel);
                        }
                        LinkState::InFlight(deadline) => {
                            if result < 0 && !cancelled && result != -libc::ETIME {
                                reaper
                                    .detached
                                    .insert(token, DetachedTimeout::Armed(deadline));
                            }
                        }
                        LinkState::Interrupted => reaper.interrupted = Some(token),
                    }
                    continue;
                }
                let Some((_, _, cell)) = ring.ops.take_busy(user_data) else {
                    ring.in_kernel.fetch_sub(1, Ordering::AcqRel);
                    note_stray("a completion", user_data);
                    continue;
                };
                let link_reaped = cell.link_reaped();
                if (result == -libc::ECANCELED || result == -libc::EINTR)
                    && self.recovers_sockets()
                    && !cell.is_cancelled()
                {
                    // SAFETY: the main CQE handed the Busy slot to this reader.
                    let (eligible, linked) =
                        unsafe { cell.with_op_mut(|op| (op.kind.can_rearm(), op.limit.is_some())) };
                    if eligible {
                        // The other CQE may arrive first. Never rebuild a linked pair until
                        // both entries have retired and both CQ credits are ours again.
                        if !linked || link_reaped {
                            // A parked socket has nothing in flight to cancel. Rearm checks its deadline.
                            reaper.detached.remove(&user_data);
                            reaper.interrupted = Some(user_data);
                        }
                        continue;
                    }
                }
                ring.finish(
                    user_data,
                    cell,
                    result,
                    1 + usize::from(link_reaped),
                    &mut reaper,
                    sink,
                );
                reaped += 1;
            }
            let expired = reaper.expire_detached(ring);
            if reaper.interrupted.is_some() {
                reaper.release_seq_cst();
                if !self.recovers_sockets() {
                    ring.abandon_interrupted();
                }
            }
            if cqe_count > 0 {
                ring.timeline.advance(cqe_count);
            }
            if (expired || cqe_count > 0)
                && (ring.has_pending_cancels.load(Ordering::Acquire)
                    || ring.unsubmitted.load(Ordering::Acquire))
            {
                ring.flush_cancels_and_unsubmitted(&*self.enter, &self.aux_in_kernel);
            }
        }
        reaped
    }

    fn execute_blocking_step(
        &self,
        op: &PrimitiveOp,
        _buf: Option<&mut Buf>,
    ) -> BlockingStepResult {
        match op {
            PrimitiveOp::CloseFd { fd } => {
                // SAFETY: `fd` is an open descriptor owned by the staged workflow's cleanup path.
                unsafe { libc::close(*fd as RawFd) };
                BlockingStepResult::Done(StepOutcome::Unit)
            }
            PrimitiveOp::Ftruncate { file, len } => {
                match ftruncate_fallback(*file as RawFd, *len) {
                    Ok(()) => BlockingStepResult::Done(StepOutcome::Unit),
                    Err(err) if err.raw_os_error() == Some(libc::EINTR) => {
                        BlockingStepResult::WouldBlock
                    }
                    Err(err) => BlockingStepResult::Error(err),
                }
            }
            PrimitiveOp::ReadDirChunk { dir_fd } => match read_dir_chunk_linux(*dir_fd as RawFd) {
                Ok(outcome) => BlockingStepResult::Done(outcome),
                Err(err) => BlockingStepResult::Error(err),
            },
            _ => BlockingStepResult::Error(io::Error::new(
                io::ErrorKind::Unsupported,
                "operation is not a blocking step on io_uring",
            )),
        }
    }
}

/// Tests of the `io_uring` transport and Linux backends.
#[cfg(test)]
#[path = "../tests/unit/uring.rs"]
mod tests;
