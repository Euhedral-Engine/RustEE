//! Windows [`Transport`] over I/O completion ports, IoRing, and the OS thread pool.
//!
//! - **One completion port per `AsyncIo`.** Any worker issues overlapped calls; readiness polls
//!   dequeue via `GetQueuedCompletionStatusEx` with zero timeout. A handle configured to skip the
//!   completion port on synchronous success is refused.
//! - **One IoRing per submitting thread** for file reads and writes where the OS exposes a native
//!   kernel ring (`IORING_VERSION_3`, non-emulated). Contention or a full submission/completion
//!   queue returns `Busy` so `IoStageEngine` retries when the ring's [`IoTimeline`] advances.
//! - **OS thread pool** (`TrySubmitThreadpoolCallback`) for metadata and directory operations,
//!   writing straight into `StepResultCell` and firing `HostFire` with zero hand-off queue.
//! - **DMA-safe slab**: [`Rec`] slots live in never-moved chunks that leak if dropped while any
//!   slot is non-idle. A 1-word atomic `ARRIVED` bit on [`SlotCell`] bridges IOCP packets that
//!   arrive while `Issuing` or `PIN` is still up, eliminating any poller inbox queue.

#![allow(unsafe_code)]
#![cfg_attr(not(windows), allow(dead_code))]

use std::cell::RefCell;
use std::io;
use std::net::SocketAddr;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, OnceLock, Weak};
use std::time::Duration;

use euhedral_core::generics::SourceCell;
use euhedral_data_structures::sync::ClaimCell;
use euhedral_graph::{Gate, HostFire, Timeline};

use self::handles::{Claim, ClaimToken, HandleStates, RouteState};
use self::slab::{Asked, End, RecordArrived, RouteTag, Slab, SlotCell, State};
use self::sys::{
    ACCEPT_BUF, BuildError, Cqe, Handle, IORING_VERSION_3, Overlapped, Packet, STATUS_CANCELLED,
    STATUS_END_OF_FILE, STATUS_PENDING, SockAddr, Sys, WsaBuf, WsaMsg, decode_win_tls_recv,
    decode_win_udp_recv_msg, encode_win_udp_send_cmsg, hresult_error, is_end_of_file,
    is_nt_warning,
};
use super::stages::{DirectSubmitResult, IoQuantum, IoStageEngine};
use super::transport::{
    BlockingStepResult, CancelBinder, CompletionTarget, DirectCompletion, DirectKind, IoTimeline,
    MultiPieceKind, PollEmit, PrimitiveOp, StepCompletion, StepOutcome, StepResultCell,
    SubmitPrimitiveError, Transport, WinPoolOpKind,
};
use super::udp::{UDP_CMSG_BYTES, UDP_CMSG_WORDS};
use super::{
    AsyncIoOptions, Buf, Cancelled, INLINE_IO_SLICES, IoBackend, MAX_PIECE, OpId, Request,
    SubmitRefused, Then, UdpCapabilities, UdpGsoRejected, UdpSendMeta, UdpSocketOptions,
    VectoredCursor, check_path, invalid, path_has_nul,
};

mod handles;
#[cfg(all(windows, test))]
#[path = "../../tests/unit/win/live.rs"]
mod live;
#[cfg(windows)]
pub(super) mod real;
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
/// Maximum IoRing timelines exposed to `LanePool` (leaves room for the IOCP timeline within 64).
const MAX_RING_TIMELINES: usize = 63;
/// Bits of a ring entry's user data that name the slab slot.
const SLOT_BITS: u32 = 20;
const GENERATION_MASK: usize = usize::MAX >> SLOT_BITS;

static NEXT_ID: AtomicUsize = AtomicUsize::new(1);

thread_local! {
    /// This thread's ring for each transport it submitted to (by transport id).
    static MINE: RefCell<Vec<(usize, Weak<Ring>)>> = const { RefCell::new(Vec::new()) };
}

/// Completion port handle closed when the transport drops.
struct Port {
    sys: Arc<dyn Sys>,
    handle: Handle,
}

impl Drop for Port {
    fn drop(&mut self) {
        self.sys.close_port(self.handle);
    }
}

/// Scatter-gather `WSABUF` storage owned by one in-flight `SendVectoredPiece` inside its pinned
/// `Rec` slot.
enum WsaBufStorage {
    Inline([WsaBuf; INLINE_IO_SLICES]),
    Heap(Box<[WsaBuf]>),
}

// SAFETY: owned exclusively by one `Op` in its `SlotCell<Rec>` and mutated only while `Issuing`
// or `Busy`; pointers refer solely to `Op::buf` (`VectoredBuf`), which stays alive until completion.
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

/// Inline Windows `WSAMSG`, address, `WsaBuf`, and cmsg buffer inside a pinned `Rec` slot.
struct WinUdpState {
    addr: SockAddr,
    wsabuf: WsaBuf,
    cmsg: [u64; UDP_CMSG_WORDS],
    msg: WsaMsg,
}

// SAFETY: owned exclusively by one `Op` in its `SlotCell<Rec>` and mutated only while `Issuing`
// or `Busy`; pointers inside `msg` refer only to fields of `self` and `Op::buf`.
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

/// Inline kTLS receive metadata inside a pinned `Rec` slot.
#[derive(Default)]
struct WinTlsState {
    record_type: u8,
    flags: u32,
}

/// Socket and address block held during an `AcceptEx` call.
struct Accepting {
    socket: Handle,
    #[allow(dead_code, reason = "written by the kernel during AcceptEx")]
    addresses: Box<[u8; ACCEPT_BUF]>,
}

/// Per-slot kernel operation metadata.
enum OpKind {
    Read {
        buf_offset: usize,
    },
    Write,
    Send {
        sock: Handle,
    },
    SendVectored {
        sock: Handle,
        #[allow(dead_code, reason = "referenced by WSASend until completion")]
        wsabufs: WsaBufStorage,
    },
    Recv {
        sock: Handle,
    },
    SendTo {
        sock: Handle,
        #[allow(dead_code, reason = "referenced by WSASendTo until completion")]
        addr: Box<SockAddr>,
    },
    SendUdp {
        sock: Handle,
        meta: UdpSendMeta,
        #[allow(dead_code, reason = "referenced by WSASendMsg until completion")]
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
    },
    Accept {
        listener: Handle,
        accepting: Option<Accepting>,
    },
    Connect {
        sock: Handle,
        #[allow(dead_code, reason = "referenced by ConnectEx until completion")]
        addr: Box<SockAddr>,
    },
}

impl OpKind {
    fn cancel_target(&self) -> Option<Handle> {
        match *self {
            Self::Send { sock }
            | Self::SendVectored { sock, .. }
            | Self::Recv { sock }
            | Self::SendTo { sock, .. }
            | Self::SendUdp { sock, .. }
            | Self::RecvUdp { sock, .. }
            | Self::RecvTls { sock, .. }
            | Self::SendTlsControl { sock }
            | Self::Accept { listener: sock, .. }
            | Self::Connect { sock, .. } => Some(sock),
            Self::Read { .. } | Self::Write => None,
        }
    }

    fn is_socket(&self) -> bool {
        !matches!(self, Self::Read { .. } | Self::Write)
    }
}

/// Owned completion destination installed into `Op` only after OS acceptance.
enum OwnedTarget {
    Direct(DirectCompletion),
    Stepped {
        slot: Arc<StepResultCell>,
        gate: Gate,
    },
}

impl OwnedTarget {
    fn from_target(target: CompletionTarget<'_>) -> Self {
        match target {
            CompletionTarget::Direct(direct) => Self::Direct(direct),
            CompletionTarget::Stepped { slot, gate } => Self::Stepped {
                slot,
                gate: gate.take(),
            },
            CompletionTarget::Host { .. } => {
                unreachable!("Host targets belong to WinPoolOp, not slab slots")
            }
        }
    }
}

/// One in-flight kernel operation owned by a [`SlotCell<Rec>`].
struct Op {
    kind: OpKind,
    buf: Buf,
    target: Option<OwnedTarget>,
}

/// Pinned slab record. `ov` is first so its address equals the [`SlotCell`] address.
#[repr(C)]
#[derive(Default)]
struct Rec {
    ov: Overlapped,
    op: Option<Op>,
}

struct PortOutcome {
    status: i32,
    bytes: u32,
    end: Option<End>,
}

#[derive(Clone, Copy)]
struct Held {
    slot: u32,
    rec: NonNull<Rec>,
}

fn token(slot: u32, generation: u32) -> usize {
    ((generation as usize & GENERATION_MASK) << SLOT_BITS) | slot as usize
}

fn untoken(token: usize) -> (u32, usize) {
    ((token & ((1 << SLOT_BITS) - 1)) as u32, token >> SLOT_BITS)
}

/// Delivers an OS thread-pool job directly into `StepResultCell` + `HostFire`, including on
/// callback panic or OS thread-pool refusal.
struct PoolDelivery {
    slot: Arc<StepResultCell>,
    fire: Option<HostFire>,
    buf: Option<Buf>,
    result: Option<io::Result<StepOutcome>>,
}

impl PoolDelivery {
    fn deliver(mut self, result: io::Result<StepOutcome>) {
        self.result = Some(result);
    }
}

impl Drop for PoolDelivery {
    fn drop(&mut self) {
        let result = self.result.take().unwrap_or_else(|| {
            Err(io::Error::other(
                "the OS thread pool did not finish the job (it panicked or refused it)",
            ))
        });
        self.slot.write(StepCompletion {
            buf: self.buf.take(),
            result,
        });
        if let Some(fire) = self.fire.take() {
            fire.fire();
        }
    }
}

/// One submitting thread's kernel IoRing.
struct Ring {
    sys: Arc<dyn Sys>,
    index: usize,
    handle: Handle,
    inner: ClaimCell<RingInner>,
    in_kernel: AtomicUsize,
    capacity: usize,
    broken: AtomicBool,
    broken_error: OnceLock<io::Error>,
    timeline: Arc<IoTimeline>,
}

struct RingInner {
    unsubmitted: bool,
}

impl Ring {
    fn broken_err(&self) -> io::Error {
        match self.broken_error.get() {
            Some(err) => ring_failed_with(err),
            None => ring_failed(),
        }
    }
}

impl Drop for Ring {
    fn drop(&mut self) {
        // Leak any ring with operations still in flight or broken so kernel DMA remains valid.
        if self.in_kernel.load(Ordering::Acquire) == 0 && !self.broken.load(Ordering::Acquire) {
            self.sys.ring_close(self.handle);
        }
    }
}

/// Reusable scratch owned exclusively by the active poller inside [`SourceCell`].
struct Poller {
    packets: Vec<Packet>,
}

/// Route resolution result when an operation needs the completion port.
#[derive(Debug)]
enum Join {
    Ready,
    Pending,
    Refused(io::Error),
}

/// File route choice before submission.
enum FileRoute {
    Ring(Arc<Ring>),
    Port(Join),
}

/// Windows [`Transport`] backed by IOCP, optional per-thread IoRings, and the OS thread pool.
///
/// Thread safe: submissions, cancellations, and `forget` calls may run concurrently from any
/// worker while `poll_partition` guards the poller through [`SourceCell`].
pub(crate) struct WinTransport {
    id: usize,
    sys: Arc<dyn Sys>,
    port: Port,
    slab: Slab<Rec>,
    last_serial: AtomicU64,
    arrived_count: AtomicUsize,
    poller: SourceCell<Poller>,
    routes: Arc<HandleStates>,
    ring_files: bool,
    rings: Box<[OnceLock<Arc<Ring>>]>,
    ring_count: AtomicUsize,
    ring_entries: u32,
    iocp_batch: usize,
    ioring_flush_entries: usize,
    max_piece: usize,
    write_piece: usize,
    iocp_timeline: Arc<IoTimeline>,
    ring_timelines: Box<[Arc<IoTimeline>]>,
    broken_rings: AtomicUsize,
    strays: AtomicUsize,
}

impl WinTransport {
    /// Builds a transport over `sys` using validated `options`. Refuses `max_rings > 256`.
    pub(crate) fn new(
        sys: Arc<dyn Sys>,
        options: &AsyncIoOptions,
        max_piece: usize,
    ) -> io::Result<Self> {
        Self::with_capacity(sys, options, max_piece, options.max_ops_per_slab)
    }

    pub(crate) fn with_capacity(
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
        let probe = options
            .windows_ioring
            .then(|| sys.ring_probe())
            .flatten()
            .filter(|probe| !probe.emulated);
        let ring_files = probe
            .is_some_and(|probe| probe.read && probe.write && probe.version >= IORING_VERSION_3);
        let ring_tl_count = if ring_files {
            options.max_rings.min(MAX_RING_TIMELINES)
        } else {
            0
        };
        let ring_timelines: Box<[Arc<IoTimeline>]> = (0..ring_tl_count)
            .map(|i| Arc::new(IoTimeline::new(format!("win-ioring-{i}"))))
            .collect();
        Ok(Self {
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            sys,
            port,
            slab: Slab::new(max_ops),
            last_serial: AtomicU64::new(0),
            arrived_count: AtomicUsize::new(0),
            poller: SourceCell::new(Poller {
                packets: Vec::with_capacity(options.iocp_batch.min(1024)),
            }),
            routes: Arc::new(HandleStates::default()),
            ring_files,
            rings: (0..options.max_rings).map(|_| OnceLock::new()).collect(),
            ring_count: AtomicUsize::new(0),
            ring_entries: options.ring_entries,
            iocp_batch: options.iocp_batch,
            ioring_flush_entries: options.ioring_flush_entries,
            max_piece: max_piece.clamp(1, MAX_PIECE),
            write_piece: options.write_piece,
            iocp_timeline: Arc::new(IoTimeline::new("win-iocp")),
            ring_timelines,
            broken_rings: AtomicUsize::new(0),
            strays: AtomicUsize::new(0),
        })
    }

    /// Creates an unconnected overlapped stream socket for `to`'s address family.
    pub(crate) fn new_socket(&self, to: SocketAddr) -> io::Result<usize> {
        let socket = self.sys.new_socket(to)?;
        self.forget(socket);
        Ok(socket)
    }

    /// Sets `IPPROTO_TCP` / `TCP_NODELAY` on `socket`.
    pub(crate) fn set_tcp_nodelay(&self, socket: Handle, nodelay: bool) -> io::Result<()> {
        self.sys.set_tcp_nodelay(socket, nodelay)
    }

    /// Creates, configures, probes, and binds an overlapped UDP socket on `bind`.
    pub(crate) fn udp_socket_bind(
        &self,
        bind: SocketAddr,
        opts: UdpSocketOptions,
    ) -> io::Result<(Handle, UdpCapabilities)> {
        let (sock, caps) = self.sys.udp_socket_bind(bind, opts)?;
        self.forget(sock);
        Ok((sock, caps))
    }

    /// Forgets a handle value before it is closed so OS handle reuse never aliases a prior route.
    pub(crate) fn forget(&self, handle: Handle) {
        self.routes.clear(handle);
    }

    /// Stray completion count observed by this transport (for tests).
    #[cfg(test)]
    pub(crate) fn stray_count(&self) -> usize {
        self.strays.load(Ordering::Relaxed)
    }

    /// Whether file reads and writes route through IoRing (for tests).
    #[cfg(test)]
    pub(crate) fn ring_use(&self) -> (bool, bool) {
        (self.ring_files, self.ring_files)
    }

    /// Records that a handle joined the port externally (for tests).
    #[cfg(test)]
    fn mark_joined(&self, handle: Handle) {
        self.routes.claim(handle, RouteState::Joined);
    }

    fn piece_u32(&self, n: usize) -> u32 {
        u32::try_from(n.min(self.max_piece)).unwrap_or(u32::MAX)
    }

    fn stray(&self, what: &'static str, id: u64) {
        self.strays.fetch_add(1, Ordering::Relaxed);
        crate::note_stray(what, id);
    }

    fn cell(&self, slot: u32) -> &SlotCell<Rec> {
        self.slab.cell(slot).expect("allocated slab slot")
    }

    fn held(&self, slot: u32, cell: &SlotCell<Rec>) -> Held {
        Held {
            slot,
            rec: NonNull::new(cell.rec()).expect("slab record"),
        }
    }

    fn release_slot(&self, slot: u32) {
        self.cell(slot).release();
        self.slab.free(slot);
    }

    fn cancel_call(&self, cell: &SlotCell<Rec>) {
        let rec = cell.rec();
        // SAFETY: slab record stays valid for the transport's lifetime; `op` is immutable while
        // `InFlight` and `PIN` prevents slot reuse.
        let target = unsafe { (*rec).op.as_ref().and_then(|op| op.kind.cancel_target()) };
        if let Some(handle) = target {
            // SAFETY: `ov` is the record's `OVERLAPPED` passed to the overlapped call on `handle`.
            unsafe { self.sys.cancel_io(handle, &raw mut (*rec).ov) };
        }
    }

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

    fn join_port(&self, handle: Handle, socket: bool) -> Join {
        match self.routes.claim(handle, RouteState::Joining) {
            Claim::Won(token) => {
                let claim = JoinClaim {
                    routes: &self.routes,
                    handle,
                    token,
                    settled: false,
                };
                match self.sys.associate(self.port.handle, handle) {
                    Ok(()) => {
                        if !claim.settle() {
                            let _ = self.routes.claim(handle, RouteState::Joined);
                        }
                        Join::Ready
                    }
                    Err(error) if error.raw_os_error() == Some(87) => Join::Refused(another_port()),
                    Err(error) => Join::Refused(error),
                }
            }
            Claim::Held(RouteState::Joined) => match self.sys.associate(self.port.handle, handle) {
                Ok(()) => Join::Ready,
                Err(error) if error.raw_os_error() == Some(87) => Join::Ready,
                Err(error) => Join::Refused(error),
            },
            Claim::Held(RouteState::Joining) => Join::Pending,
            Claim::Held(RouteState::Ring) if socket => {
                self.routes.clear_if(handle, RouteState::Ring);
                self.join_port(handle, false)
            }
            Claim::Held(RouteState::Ring) => Join::Refused(ring_served()),
            Claim::Full => Join::Refused(io::Error::other("too many handles")),
        }
    }

    fn file_route(&self, handle: Handle) -> FileRoute {
        if self.ring_files {
            match self.routes.get(handle) {
                Some(RouteState::Ring) => {
                    return match self.ring() {
                        Some(ring) => FileRoute::Ring(ring),
                        None => FileRoute::Port(Join::Refused(ring_served())),
                    };
                }
                Some(_) => {}
                None => {
                    if let Some(ring) = self.ring() {
                        match self.routes.claim(handle, RouteState::Ring) {
                            Claim::Won(_) | Claim::Held(RouteState::Ring) => {
                                return FileRoute::Ring(ring);
                            }
                            Claim::Held(_) | Claim::Full => {}
                        }
                    }
                }
            }
        }
        FileRoute::Port(self.join_port(handle, false))
    }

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
            let Ok(index) = self
                .ring_count
                .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                    (n < max_rings).then_some(n + 1)
                })
            else {
                self.sys.ring_close(handle);
                return None;
            };
            let timeline = if self.ring_timelines.is_empty() {
                self.iocp_timeline.clone()
            } else {
                self.ring_timelines[index % self.ring_timelines.len()].clone()
            };
            let ring = Arc::new(Ring {
                sys: self.sys.clone(),
                index,
                handle,
                inner: ClaimCell::new(RingInner { unsubmitted: false }),
                in_kernel: AtomicUsize::new(0),
                capacity: 2 * self.ring_entries as usize,
                broken: AtomicBool::new(false),
                broken_error: OnceLock::new(),
                timeline,
            });
            let _ = self.rings[index].set(ring.clone());
            mine.push((self.id, Arc::downgrade(&ring)));
            Some(ring)
        })
    }

    #[allow(
        clippy::result_large_err,
        clippy::too_many_arguments,
        reason = "returns Buf inline on Busy or refusal without heap allocation"
    )]
    fn submit_ring_piece<'a>(
        &self,
        ring: &Arc<Ring>,
        write: bool,
        file: Handle,
        offset: u64,
        buf_offset: usize,
        len: usize,
        orig_op: PrimitiveOp,
        mut buf: Buf,
        binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        if ring.broken.load(Ordering::Acquire) {
            return Err(SubmitPrimitiveError::CompletedError {
                error: ring.broken_err(),
                buf,
                target,
            });
        }
        let Some(mut claim) = ring.inner.try_claim() else {
            return Err(SubmitPrimitiveError::Busy {
                op: orig_op,
                buf,
                target,
            });
        };
        if ring.broken.load(Ordering::Acquire) {
            drop(claim);
            return Err(SubmitPrimitiveError::CompletedError {
                error: ring.broken_err(),
                buf,
                target,
            });
        }
        if ring.in_kernel.load(Ordering::Acquire) >= ring.capacity {
            if claim.unsubmitted {
                claim.unsubmitted = self.sys.ring_submit(ring.handle).is_err();
            }
            drop(claim);
            return Err(SubmitPrimitiveError::Busy {
                op: orig_op,
                buf,
                target,
            });
        }
        let Some(slot) = self.slab.alloc() else {
            drop(claim);
            return Err(SubmitPrimitiveError::Io {
                error: io::Error::other("too many operations in flight"),
                op: orig_op,
                buf,
                target,
            });
        };
        let cell = self.cell(slot);
        let serial = self.last_serial.fetch_add(1, Ordering::Relaxed) + 1;
        let generation = cell.open(State::Issuing, RouteTag::Ring, ring.index, false, serial);
        let tid = OpId::new(self.id as u64, slot, serial);
        if let Some(binder) = binder
            && binder.bind(tid)
        {
            let _ = cell.abort_issuing();
            self.release_slot(slot);
            drop(claim);
            return Err(SubmitPrimitiveError::CompletedError {
                error: Cancelled::error(0),
                buf,
                target,
            });
        }

        let (ptr_addr, piece_len) = if write {
            let slice = &buf.write_bytes()[buf_offset..];
            let n = self.piece_u32(slice.len().min(len));
            (slice.as_ptr() as usize, n)
        } else {
            let slice = &mut buf.bytes_mut()[buf_offset..];
            let n = self.piece_u32(slice.len().min(len));
            (slice.as_mut_ptr() as usize, n)
        };
        let op_kind = if write {
            OpKind::Write
        } else {
            OpKind::Read { buf_offset }
        };
        // SAFETY: slot is `Issuing` and exclusively ours; no kernel call refers to it yet.
        unsafe {
            (*cell.rec()).op = Some(Op {
                kind: op_kind,
                buf,
                target: None,
            });
        }
        let user_data = token(slot, generation);
        // SAFETY: pointer refers into `rec.op.buf`, which stays untouched until popped or leaked.
        let built = unsafe {
            if write {
                self.sys.ring_write(
                    ring.handle,
                    file,
                    ptr_addr as *const u8,
                    piece_len,
                    offset,
                    user_data,
                )
            } else {
                self.sys.ring_read(
                    ring.handle,
                    file,
                    ptr_addr as *mut u8,
                    piece_len,
                    offset,
                    user_data,
                )
            }
        };
        match built {
            Ok(()) => {
                let owned_target = OwnedTarget::from_target(target);
                // SAFETY: slot is still `Issuing` and we hold `ring.inner`, so `ring_pop` cannot
                // observe this completion before `arm(InFlight)` publishes `target`.
                unsafe {
                    (*cell.rec()).op.as_mut().expect("slot op populated").target =
                        Some(owned_target);
                }
                let _ = cell.arm(State::InFlight);
                ring.in_kernel.fetch_add(1, Ordering::AcqRel);
                claim.unsubmitted = self.sys.ring_submit(ring.handle).is_err();
                drop(claim);
                Ok(tid)
            }
            Err(BuildError::Full) => {
                // SAFETY: slot is `Issuing` and entry was not built; reclaim `buf`.
                let buf = unsafe { (*cell.rec()).op.take().expect("slot op").buf };
                let _ = cell.abort_issuing();
                self.release_slot(slot);
                if claim.unsubmitted {
                    claim.unsubmitted = self.sys.ring_submit(ring.handle).is_err();
                }
                drop(claim);
                Err(SubmitPrimitiveError::Busy {
                    op: orig_op,
                    buf,
                    target,
                })
            }
            Err(BuildError::Other(error)) => {
                // SAFETY: slot is `Issuing` and entry was not built; reclaim `buf`.
                let buf = unsafe { (*cell.rec()).op.take().expect("slot op").buf };
                let _ = cell.abort_issuing();
                self.release_slot(slot);
                drop(claim);
                Err(SubmitPrimitiveError::CompletedError { error, buf, target })
            }
        }
    }

    #[allow(
        clippy::result_large_err,
        clippy::too_many_arguments,
        reason = "returns Buf inline on refusal or immediate error without heap allocation"
    )]
    fn submit_port_op<'a>(
        &self,
        kind: OpKind,
        buf: Buf,
        orig_op: PrimitiveOp,
        binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
        issue: impl FnOnce(&mut Rec, *mut Overlapped) -> io::Result<()>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        let Some(slot) = self.slab.alloc() else {
            if let OpKind::Accept {
                accepting: Some(accepting),
                ..
            } = kind
            {
                self.sys.close_socket(accepting.socket);
            }
            return Err(SubmitPrimitiveError::Io {
                error: io::Error::other("too many operations in flight"),
                op: orig_op,
                buf,
                target,
            });
        };
        let cell = self.cell(slot);
        let serial = self.last_serial.fetch_add(1, Ordering::Relaxed) + 1;
        let cancellable = kind.cancel_target().is_some();
        // SAFETY: slot is idle and exclusively ours.
        unsafe {
            (*cell.rec()).op = Some(Op {
                kind,
                buf,
                target: None,
            });
        }
        cell.open(State::Issuing, RouteTag::Port, 0, cancellable, serial);
        let tid = OpId::new(self.id as u64, slot, serial);
        if let Some(binder) = binder
            && binder.bind(tid)
        {
            let _ = cell.abort_issuing();
            // SAFETY: slot is `Busy` and never submitted to the kernel.
            let op = unsafe { (*cell.rec()).op.take().expect("slot op") };
            if let OpKind::Accept {
                accepting: Some(accepting),
                ..
            } = op.kind
            {
                self.sys.close_socket(accepting.socket);
            }
            self.release_slot(slot);
            return Err(SubmitPrimitiveError::CompletedError {
                error: Cancelled::error(0),
                buf: op.buf,
                target,
            });
        }

        let rec_ptr = cell.rec();
        let ov_ptr = {
            // SAFETY: slot is `Issuing`; poller cannot take `rec` while `Issuing`.
            unsafe { &raw mut (*rec_ptr).ov }
        };
        // SAFETY: slot is `Issuing`; mutable reference ends before `arm(InFlight)`.
        let made = unsafe { issue(&mut *rec_ptr, ov_ptr) };
        match made {
            Ok(()) => {
                let owned_target = OwnedTarget::from_target(target);
                // SAFETY: slot is still `Issuing`; poller leaves it untouched until `arm(InFlight)`.
                unsafe {
                    (*rec_ptr).op.as_mut().expect("slot op populated").target = Some(owned_target);
                }
                if cell.arm(State::InFlight) {
                    self.cancel_call(cell);
                    cell.unpin();
                }
                Ok(tid)
            }
            Err(error) => {
                if cell.abort_issuing() {
                    // A misbehaving or warning-status call queued a packet while Issuing; clear it
                    // and count it as stray without touching poller thread-local state.
                    self.arrived_count.fetch_sub(1, Ordering::AcqRel);
                    self.strays.fetch_add(1, Ordering::Relaxed);
                }
                // SAFETY: slot is `Busy` and exclusively ours.
                let op = unsafe { (*rec_ptr).op.take().expect("slot op") };
                if let OpKind::Accept {
                    accepting: Some(accepting),
                    ..
                } = op.kind
                {
                    self.sys.close_socket(accepting.socket);
                }
                self.release_slot(slot);
                Err(SubmitPrimitiveError::CompletedError {
                    error,
                    buf: op.buf,
                    target,
                })
            }
        }
    }

    #[allow(
        clippy::result_large_err,
        reason = "returns Buf inline on error without heap allocation"
    )]
    fn submit_pool_op<'a>(
        &self,
        kind: WinPoolOpKind,
        buf: Buf,
        binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        let serial = self.last_serial.fetch_add(1, Ordering::Relaxed) + 1;
        let tid = OpId::new(self.id as u64, u32::MAX, serial);
        if let Some(binder) = binder
            && binder.bind(tid)
        {
            return Err(SubmitPrimitiveError::CompletedError {
                error: Cancelled::error(0),
                buf,
                target,
            });
        }
        let CompletionTarget::Host { slot, fire } = target else {
            unreachable!("WinPoolOp always uses CompletionTarget::Host");
        };
        let delivery = PoolDelivery {
            slot,
            fire: Some(fire),
            buf: Some(buf),
            result: None,
        };
        let sys = self.sys.clone();
        let routes = self.routes.clone();
        let job: Box<dyn FnOnce() + Send> = match kind {
            WinPoolOpKind::Open { path, spec } => Box::new(move || {
                let res = sys.open_file(&path, spec).map(|handle| {
                    routes.clear(handle);
                    StepOutcome::Handle(handle)
                });
                delivery.deliver(res);
            }),
            WinPoolOpKind::FileLen { file } => Box::new(move || {
                let res = sys.file_len(file).and_then(|len| {
                    usize::try_from(len)
                        .map(|_| StepOutcome::Len(len))
                        .map_err(|_| io::Error::from_raw_os_error(534))
                });
                delivery.deliver(res);
            }),
            WinPoolOpKind::Rename { from, to } => Box::new(move || {
                delivery.deliver(sys.rename(&from, &to).map(|()| StepOutcome::Unit));
            }),
            WinPoolOpKind::RenameDurable { from, to } => Box::new(move || {
                delivery.deliver(sys.rename_durable(&from, &to).map(|()| StepOutcome::Unit));
            }),
            WinPoolOpKind::SyncFile { file, .. } => Box::new(move || {
                delivery.deliver(sys.sync_file(file).map(|()| StepOutcome::Unit));
            }),
            WinPoolOpKind::Truncate { file, len } => {
                let len = i64::try_from(len).expect("validated truncate length fits i64");
                Box::new(move || {
                    delivery.deliver(sys.truncate_file(file, len).map(|()| StepOutcome::Unit));
                })
            }
            WinPoolOpKind::Unlink { path } => Box::new(move || {
                delivery.deliver(sys.unlink(&path).map(|()| StepOutcome::Unit));
            }),
            WinPoolOpKind::ListDir { path } => Box::new(move || {
                delivery.deliver(sys.list_dir(&path).map(StepOutcome::DirEntries));
            }),
            WinPoolOpKind::CreateDir { path } => Box::new(move || {
                delivery.deliver(sys.create_dir(&path).map(|()| StepOutcome::Unit));
            }),
            WinPoolOpKind::CreateDirAll { path } => Box::new(move || {
                delivery.deliver(sys.create_dir_all(&path).map(|()| StepOutcome::Unit));
            }),
        };
        // If `run_on_pool` refuses the job, `job` drops immediately and `PoolDelivery::drop` writes
        // the refusal error into `slot` and fires `HostFire`.
        let _ = self.sys.run_on_pool(job);
        Ok(tid)
    }

    fn packet_result(&self, kind: &OpKind, status: i32, bytes: u32) -> (io::Result<usize>, usize) {
        if status >= 0 {
            return (Ok(bytes as usize), 0);
        }
        if status == STATUS_END_OF_FILE && matches!(kind, OpKind::Read { .. }) {
            return (Ok(0), 0);
        }
        let partial = if is_nt_warning(status) {
            bytes as usize
        } else {
            0
        };
        (
            Err(self.sys.status_error(status, kind.is_socket())),
            partial,
        )
    }

    fn finish_held(
        &self,
        held: Held,
        result: io::Result<usize>,
        partial: usize,
        sink: &mut dyn PollEmit,
        reaped: &mut usize,
        emitted: &mut u64,
    ) {
        // SAFETY: slot is `Busy` and exclusively owned by the poller.
        let mut op = unsafe { (*held.rec.as_ptr()).op.take().expect("slot op in flight") };
        let result = match (&op.kind, result) {
            (OpKind::Read { .. }, Err(error)) if is_end_of_file(&error) => Ok(0),
            (OpKind::SendTlsControl { .. }, Ok(0)) if op.buf.write_len() > 0 => {
                Err(io::Error::from(io::ErrorKind::WriteZero))
            }
            (_, other) => other,
        };
        let step_result: io::Result<StepOutcome> = match &mut op.kind {
            OpKind::Accept {
                listener,
                accepting,
            } => {
                let listener = *listener;
                let accepting = accepting.take().expect("accept socket");
                match result.and_then(|_| {
                    self.sys.update_accept(accepting.socket, listener)?;
                    Ok(accepting.socket)
                }) {
                    Ok(sock) => Ok(StepOutcome::Handle(sock)),
                    Err(error) => {
                        self.sys.close_socket(accepting.socket);
                        Err(error)
                    }
                }
            }
            OpKind::Connect { sock, .. } => {
                let sock = *sock;
                result.and_then(|_| {
                    self.sys.update_connect(sock)?;
                    Ok(StepOutcome::Unit)
                })
            }
            OpKind::SendUdp { meta, .. } => match result {
                Ok(n) => Ok(StepOutcome::Bytes(n)),
                Err(error)
                    if meta.gso_stride.is_some()
                        && matches!(error.raw_os_error(), Some(10022 | 31)) =>
                {
                    Err(UdpGsoRejected::error())
                }
                Err(error) => Err(error),
            },
            OpKind::RecvUdp { state, .. } => {
                let res = result
                    .and_then(|n| decode_win_udp_recv_msg(&state.addr, &state.cmsg, &state.msg, n));
                if res.is_err() && partial > 0 {
                    let filled = partial.min(op.buf.len());
                    op.buf.set_filled(filled);
                }
                res.map(StepOutcome::UdpRecv)
            }
            OpKind::RecvTls { state, .. } => {
                let res =
                    result.and_then(|n| decode_win_tls_recv(state.record_type, state.flags, n));
                if res.is_err() && partial > 0 {
                    let filled = partial.min(op.buf.len());
                    op.buf.set_filled(filled);
                }
                res.map(|(n, rt)| StepOutcome::TlsRecv(n, rt))
            }
            OpKind::Read { buf_offset } => {
                if result.is_err() && partial > 0 {
                    let filled = (*buf_offset + partial).min(op.buf.len());
                    op.buf.set_filled(filled);
                }
                result.map(StepOutcome::Bytes)
            }
            OpKind::Recv { .. } => {
                if result.is_err() && partial > 0 {
                    let filled = partial.min(op.buf.len());
                    op.buf.set_filled(filled);
                }
                result.map(StepOutcome::Bytes)
            }
            OpKind::Write
            | OpKind::Send { .. }
            | OpKind::SendVectored { .. }
            | OpKind::SendTo { .. }
            | OpKind::SendTlsControl { .. } => result.map(StepOutcome::Bytes),
        };
        self.release_slot(held.slot);
        *reaped += 1;
        match op.target.expect("armed slot always has a target") {
            OwnedTarget::Direct(direct) => {
                *emitted += 1;
                direct.finish(op.buf, step_result, sink);
            }
            OwnedTarget::Stepped { slot, gate } => {
                slot.write(StepCompletion {
                    buf: Some(op.buf),
                    result: step_result,
                });
                gate.release();
            }
        }
    }

    fn finish_port_packet(
        &self,
        held: Held,
        outcome: PortOutcome,
        sink: &mut dyn PollEmit,
        reaped: &mut usize,
        emitted: &mut u64,
    ) {
        let (result, partial) = {
            // SAFETY: slot is `Busy` and exclusively owned by the poller.
            let rec = unsafe { &*held.rec.as_ptr() };
            let op = rec.op.as_ref().expect("slot op in flight");
            let (result, partial) = self.packet_result(&op.kind, outcome.status, outcome.bytes);
            match outcome.end {
                Some(_) if outcome.status == STATUS_CANCELLED => {
                    (Err(Cancelled::error(0)), partial)
                }
                _ => (result, partial),
            }
        };
        self.finish_held(held, result, partial, sink, reaped, emitted);
        self.iocp_timeline.advance(1);
    }

    fn verify_overlapped(cell: &SlotCell<Rec>, bytes: u32) -> Result<i32, ()> {
        let rec = cell.rec();
        // SAFETY: slab record stays valid while the transport lives; kernel writes `Internal` and
        // `InternalHigh` at completion, loaded atomically.
        let (internal, high) = unsafe {
            (
                Overlapped::load_internal(&raw const (*rec).ov),
                Overlapped::load_internal_high(&raw const (*rec).ov),
            )
        };
        let status = internal as u32 as i32;
        if status == STATUS_PENDING || high != bytes as usize {
            Err(())
        } else {
            Ok(status)
        }
    }

    fn drain_arrived_slots(
        &self,
        limit: u64,
        reaped: &mut usize,
        emitted: &mut u64,
        sink: &mut dyn PollEmit,
    ) {
        let made = self.slab.made();
        for slot in 0..made {
            if *emitted >= limit || self.arrived_count.load(Ordering::Acquire) == 0 {
                break;
            }
            let Some(cell) = self.slab.cell(slot) else {
                continue;
            };
            let word = cell.load();
            if !word.arrived() || word.state() != State::InFlight || word.pinned() {
                continue;
            }
            let mut status = 0i32;
            let mut stale = false;
            let taken = cell.take_arrived(|w, bytes| {
                if !w.arrived() || w.state() != State::InFlight || w.pinned() {
                    return Err(());
                }
                if w.route() != RouteTag::Port {
                    stale = true;
                    return Err(());
                }
                match Self::verify_overlapped(cell, bytes) {
                    Ok(st) => {
                        status = st;
                        Ok(())
                    }
                    Err(()) => {
                        stale = true;
                        Err(())
                    }
                }
            });
            match taken {
                Ok((w, bytes)) => {
                    self.arrived_count.fetch_sub(1, Ordering::AcqRel);
                    let held = self.held(slot, cell);
                    self.finish_port_packet(
                        held,
                        PortOutcome {
                            status,
                            bytes,
                            end: w.end(),
                        },
                        sink,
                        reaped,
                        emitted,
                    );
                }
                Err(()) if stale => {
                    if cell.clear_arrived() {
                        self.arrived_count.fetch_sub(1, Ordering::AcqRel);
                        self.stray("packet", cell.rec() as u64);
                    }
                }
                Err(()) => {}
            }
        }
    }

    fn poll_port(
        &self,
        poller: &mut Poller,
        limit: u64,
        reaped: &mut usize,
        emitted: &mut u64,
        sink: &mut dyn PollEmit,
    ) {
        let remaining = limit - *emitted;
        if remaining == 0 {
            return;
        }
        let batch = remaining.min(self.iocp_batch as u64) as usize;
        poller.packets.clear();
        let _ = self
            .sys
            .dequeue(self.port.handle, &mut poller.packets, batch);
        let mut idx = 0usize;
        while idx < poller.packets.len() {
            let packet = poller.packets[idx];
            idx += 1;
            let Some(slot) = self.slab.slot_at(packet.overlapped) else {
                self.stray("packet", packet.overlapped as u64);
                continue;
            };
            let cell = self.cell(slot);
            let mut status = 0i32;
            let mut defer = false;
            let taken = cell.take(|word| {
                if word.route() != RouteTag::Port {
                    return Err(());
                }
                match word.state() {
                    State::Idle | State::Busy => return Err(()),
                    State::Issuing => {
                        defer = true;
                        return Err(());
                    }
                    State::InFlight => {}
                }
                if word.pinned() {
                    defer = true;
                    return Err(());
                }
                if word.arrived() {
                    return Err(());
                }
                match Self::verify_overlapped(cell, packet.bytes) {
                    Ok(st) => {
                        status = st;
                        Ok(())
                    }
                    Err(()) => Err(()),
                }
            });
            match taken {
                Ok(word) => {
                    let held = self.held(slot, cell);
                    self.finish_port_packet(
                        held,
                        PortOutcome {
                            status,
                            bytes: packet.bytes,
                            end: word.end(),
                        },
                        sink,
                        reaped,
                        emitted,
                    );
                }
                Err(()) if defer => {
                    // Increment before publishing `ARRIVED` so `abort_issuing` cannot observe
                    // `ARRIVED` before `arrived_count >= 1`.
                    self.arrived_count.fetch_add(1, Ordering::AcqRel);
                    match cell.record_arrived(packet.bytes) {
                        RecordArrived::Recorded => {}
                        RecordArrived::ReadyNow => {
                            self.arrived_count.fetch_sub(1, Ordering::AcqRel);
                            // Issuer/canceller finished right between `take` and `record_arrived`;
                            // re-process this packet immediately without a queue.
                            idx -= 1;
                        }
                        RecordArrived::AlreadySet | RecordArrived::Stray => {
                            self.arrived_count.fetch_sub(1, Ordering::AcqRel);
                            self.stray("packet", packet.overlapped as u64);
                        }
                    }
                }
                Err(()) => {
                    self.stray("packet", packet.overlapped as u64);
                }
            }
        }
        poller.packets.clear();
    }

    fn take_ring_token(&self, slot: u32, generation: usize, ring: &Ring) -> Option<Held> {
        let cell = self.slab.cell(slot)?;
        cell.take(|word| {
            if word.state() == State::InFlight
                && word.route() == RouteTag::Ring
                && word.ring() == ring.index
                && (word.generation() as usize) & GENERATION_MASK == generation & GENERATION_MASK
            {
                Ok(())
            } else {
                Err(())
            }
        })
        .ok()?;
        Some(self.held(slot, cell))
    }

    fn pop_ring(&self, ring: &Arc<Ring>) -> Option<Cqe> {
        let mut claim = ring.inner.try_claim()?;
        if ring.broken.load(Ordering::Acquire) {
            return None;
        }
        if claim.unsubmitted {
            claim.unsubmitted = self.sys.ring_submit(ring.handle).is_err();
        }
        let popped = self.sys.ring_pop(ring.handle);
        drop(claim);
        match popped {
            Ok(Some(cqe)) => {
                ring.in_kernel.fetch_sub(1, Ordering::AcqRel);
                ring.timeline.advance(1);
                Some(cqe)
            }
            Ok(None) => None,
            Err(error) => {
                self.break_ring(ring, error);
                None
            }
        }
    }

    fn break_ring(&self, ring: &Arc<Ring>, error: io::Error) {
        let _ = ring.broken_error.set(error);
        if ring.broken.swap(true, Ordering::SeqCst) {
            return;
        }
        fence(Ordering::SeqCst);
        self.broken_rings.fetch_add(1, Ordering::AcqRel);
        ring.timeline.advance(1);
    }

    fn drain_broken_rings(
        &self,
        limit: u64,
        reaped: &mut usize,
        emitted: &mut u64,
        sink: &mut dyn PollEmit,
    ) {
        let made_rings = self
            .ring_count
            .load(Ordering::Acquire)
            .min(self.rings.len());
        let made_slots = self.slab.made();
        let mut any_remaining = false;
        for slot in 0..made_slots {
            let Some(cell) = self.slab.cell(slot) else {
                continue;
            };
            let word = cell.load();
            if word.state() != State::InFlight || word.route() != RouteTag::Ring {
                continue;
            }
            let ridx = word.ring();
            if ridx >= made_rings {
                continue;
            }
            let Some(ring) = self.rings[ridx].get() else {
                continue;
            };
            if !ring.broken.load(Ordering::Acquire) {
                continue;
            }
            if *emitted >= limit {
                any_remaining = true;
                break;
            }
            let taken = cell.take(|w| {
                if w.state() == State::InFlight && w.route() == RouteTag::Ring && w.ring() == ridx {
                    Ok(())
                } else {
                    Err(())
                }
            });
            if taken.is_ok() {
                let held = self.held(slot, cell);
                // SAFETY: slot is `Busy` and exclusively owned; leak buffer because kernel DMA may
                // still reference it on a broken ring.
                if let Some(op) = unsafe { (*held.rec.as_ptr()).op.as_mut() } {
                    op.buf.leak();
                }
                let err = ring.broken_err();
                self.finish_held(held, Err(err), 0, sink, reaped, emitted);
            }
        }
        if !any_remaining {
            self.broken_rings.store(0, Ordering::Release);
        }
    }

    fn poll_rings(
        &self,
        limit: u64,
        reaped: &mut usize,
        emitted: &mut u64,
        sink: &mut dyn PollEmit,
    ) {
        let made = self
            .ring_count
            .load(Ordering::Acquire)
            .min(self.rings.len());
        for ring in self.rings[..made].iter().filter_map(OnceLock::get) {
            if ring.broken.load(Ordering::Acquire) {
                continue;
            }
            let mut popped_here = 0usize;
            while *emitted < limit && popped_here < self.ioring_flush_entries {
                let Some(cqe) = self.pop_ring(ring) else {
                    break;
                };
                popped_here += 1;
                let (slot, generation) = untoken(cqe.user_data);
                let Some(held) = self.take_ring_token(slot, generation, ring) else {
                    self.stray("cqe", cqe.user_data as u64);
                    continue;
                };
                let result = if cqe.result >= 0 {
                    Ok(cqe.info)
                } else {
                    Err(hresult_error(cqe.result))
                };
                self.finish_held(held, result, 0, sink, reaped, emitted);
            }
        }
    }
}

/// Drops an active `Joining` claim unless [`settle`](Self::settle) moved it to `Joined`.
struct JoinClaim<'a> {
    routes: &'a HandleStates,
    handle: Handle,
    token: ClaimToken,
    settled: bool,
}

impl JoinClaim<'_> {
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

fn ring_failed() -> io::Error {
    io::Error::other("the IoRing failed")
}

fn ring_failed_with(error: &io::Error) -> io::Error {
    io::Error::new(error.kind(), format!("the IoRing failed: {error}"))
}

fn reset_ov(ov: *mut Overlapped, offset: u64) {
    // SAFETY: `ov` belongs to an `Issuing` slot exclusively owned by the caller.
    unsafe { (*ov).reset(offset) };
}

impl Transport for WinTransport {
    fn backend(&self) -> IoBackend {
        if self.ring_files {
            IoBackend::IoRing
        } else {
            IoBackend::Iocp
        }
    }

    fn timelines(&self) -> Vec<Arc<dyn Timeline>> {
        let mut out: Vec<Arc<dyn Timeline>> = Vec::with_capacity(1 + self.ring_timelines.len());
        out.push(self.iocp_timeline.clone());
        for tl in &self.ring_timelines {
            out.push(tl.clone());
        }
        out
    }

    fn needs_host_deadlines(&self) -> bool {
        true
    }

    fn join_completes_outside_poll(&self) -> bool {
        true
    }

    fn try_submit_primitive<'a>(
        &self,
        op: PrimitiveOp,
        buf: Buf,
        _limit: Option<Duration>,
        binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        match op {
            PrimitiveOp::JoinHandle { handle } => {
                let CompletionTarget::Stepped { slot, gate } = target else {
                    unreachable!("JoinHandle always uses CompletionTarget::Stepped");
                };
                self.routes.park_join_waiter(handle, slot, gate.take());
                Ok(OpId::new(self.id as u64, u32::MAX, 0))
            }
            PrimitiveOp::WinPoolOp { kind } => self.submit_pool_op(kind, buf, binder, target),
            PrimitiveOp::ReadPiece {
                file,
                offset,
                buf_offset,
                len,
            } => {
                if let Err(error) = self.check_handle(file, false) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.file_route(file) {
                    FileRoute::Ring(ring) => self.submit_ring_piece(
                        &ring, false, file, offset, buf_offset, len, op, buf, binder, target,
                    ),
                    FileRoute::Port(Join::Pending) => Err(SubmitPrimitiveError::PendingJoin {
                        handle: file,
                        op,
                        buf,
                        target,
                    }),
                    FileRoute::Port(Join::Refused(error)) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    FileRoute::Port(Join::Ready) => self.submit_port_op(
                        OpKind::Read { buf_offset },
                        buf,
                        op,
                        binder,
                        target,
                        |rec, ov| {
                            let op = rec.op.as_mut().expect("slot op");
                            let rest = &mut op.buf.bytes_mut()[buf_offset..];
                            let n = self.piece_u32(rest.len().min(len));
                            let ptr = rest.as_mut_ptr();
                            reset_ov(ov, offset);
                            // SAFETY: overlapped file joined to port; `ptr` and `ov` stay valid.
                            unsafe { self.sys.read_file(file, ptr, n, ov) }
                        },
                    ),
                }
            }
            PrimitiveOp::WritePiece {
                file,
                offset,
                buf_offset,
                len,
            } => {
                if let Err(error) = self.check_handle(file, false) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.file_route(file) {
                    FileRoute::Ring(ring) => self.submit_ring_piece(
                        &ring, true, file, offset, buf_offset, len, op, buf, binder, target,
                    ),
                    FileRoute::Port(Join::Pending) => Err(SubmitPrimitiveError::PendingJoin {
                        handle: file,
                        op,
                        buf,
                        target,
                    }),
                    FileRoute::Port(Join::Refused(error)) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    FileRoute::Port(Join::Ready) => {
                        self.submit_port_op(OpKind::Write, buf, op, binder, target, |rec, ov| {
                            let op = rec.op.as_mut().expect("slot op");
                            let rest = &op.buf.write_bytes()[buf_offset..];
                            let n = self.piece_u32(rest.len().min(len));
                            let ptr = rest.as_ptr();
                            reset_ov(ov, offset);
                            // SAFETY: overlapped file joined to port; `ptr` and `ov` stay valid.
                            unsafe { self.sys.write_file(file, ptr, n, ov) }
                        })
                    }
                }
            }
            PrimitiveOp::SendPiece {
                sock,
                buf_offset,
                len,
            } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(sock, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: sock,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => self.submit_port_op(
                        OpKind::Send { sock },
                        buf,
                        op,
                        binder,
                        target,
                        |rec, ov| {
                            let op = rec.op.as_mut().expect("slot op");
                            let rest = &op.buf.write_bytes()[buf_offset..];
                            let n = self.piece_u32(rest.len().min(len));
                            let ptr = rest.as_ptr();
                            reset_ov(ov, 0);
                            // SAFETY: overlapped socket joined to port; `ptr` and `ov` stay valid.
                            unsafe { self.sys.send(sock, ptr, n, ov) }
                        },
                    ),
                }
            }
            PrimitiveOp::SendVectoredPiece {
                sock,
                buf_offset,
                len,
            } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(sock, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: sock,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => {
                        let slice_count = match &buf {
                            Buf::Vectored(vbuf) => vbuf.len(),
                            _ => unreachable!("SendVectoredPiece always carries Buf::Vectored"),
                        };
                        let wsabufs = WsaBufStorage::for_len(slice_count);
                        self.submit_port_op(
                            OpKind::SendVectored { sock, wsabufs },
                            buf,
                            op,
                            binder,
                            target,
                            |rec, ov| {
                                let op = rec.op.as_mut().expect("slot op");
                                let Buf::Vectored(vbuf) = &op.buf else {
                                    unreachable!("SendVectoredPiece always carries Buf::Vectored");
                                };
                                let OpKind::SendVectored { wsabufs, .. } = &mut op.kind else {
                                    unreachable!();
                                };
                                let mut cursor = VectoredCursor::default();
                                if buf_offset > 0 {
                                    cursor.advance(vbuf, buf_offset);
                                }
                                let window = len.min(self.max_piece);
                                let slice = wsabufs.as_mut_slice();
                                let mut count = 0usize;
                                cursor.for_each_window_segment(vbuf, window, |ptr, seg_len| {
                                    slice[count] = WsaBuf {
                                        len: u32::try_from(seg_len)
                                            .expect("window segment fits u32"),
                                        buf: ptr.cast_mut(),
                                    };
                                    count += 1;
                                });
                                let bufs = slice.as_ptr();
                                let count = u32::try_from(count).expect("slice count fits u32");
                                reset_ov(ov, 0);
                                // SAFETY: `bufs` lives inside the pinned slot record until completion.
                                unsafe { self.sys.send_vectored(sock, bufs, count, ov) }
                            },
                        )
                    }
                }
            }
            PrimitiveOp::Recv { sock } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(sock, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: sock,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => self.submit_port_op(
                        OpKind::Recv { sock },
                        buf,
                        op,
                        binder,
                        target,
                        |rec, ov| {
                            let op = rec.op.as_mut().expect("slot op");
                            let bytes = op.buf.bytes_mut();
                            let n = self.piece_u32(bytes.len());
                            let ptr = bytes.as_mut_ptr();
                            reset_ov(ov, 0);
                            // SAFETY: overlapped socket joined to port; `ptr` and `ov` stay valid.
                            unsafe { self.sys.recv(sock, ptr, n, ov) }
                        },
                    ),
                }
            }
            PrimitiveOp::SendTo { sock, to } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(sock, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: sock,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => self.submit_port_op(
                        OpKind::SendTo {
                            sock,
                            addr: Box::new(SockAddr::new(to)),
                        },
                        buf,
                        op,
                        binder,
                        target,
                        |rec, ov| {
                            let op = rec.op.as_mut().expect("slot op");
                            let bytes = op.buf.write_bytes();
                            let n = self.piece_u32(bytes.len());
                            let ptr = bytes.as_ptr();
                            let OpKind::SendTo { addr, .. } = &op.kind else {
                                unreachable!();
                            };
                            let to_ptr: *const SockAddr = addr.as_ref();
                            reset_ov(ov, 0);
                            // SAFETY: `ptr`, `to_ptr`, and `ov` stay valid until completion.
                            unsafe { self.sys.send_to(sock, ptr, n, to_ptr, ov) }
                        },
                    ),
                }
            }
            PrimitiveOp::SendUdp { sock, meta } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(sock, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: sock,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => self.submit_port_op(
                        OpKind::SendUdp {
                            sock,
                            meta,
                            state: WinUdpState::new(),
                        },
                        buf,
                        op,
                        binder,
                        target,
                        |rec, ov| {
                            let op = rec.op.as_mut().expect("slot op");
                            let bytes = op.buf.write_bytes();
                            let OpKind::SendUdp { meta, state, .. } = &mut op.kind else {
                                unreachable!();
                            };
                            let msg = state.prepare_send(bytes, meta);
                            reset_ov(ov, 0);
                            // SAFETY: `msg` and its inline buffers live inside the pinned slot.
                            unsafe { self.sys.send_udp(sock, msg, ov) }
                        },
                    ),
                }
            }
            PrimitiveOp::RecvUdp { sock } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(sock, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: sock,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => self.submit_port_op(
                        OpKind::RecvUdp {
                            sock,
                            state: WinUdpState::new(),
                        },
                        buf,
                        op,
                        binder,
                        target,
                        |rec, ov| {
                            let op = rec.op.as_mut().expect("slot op");
                            let bytes = op.buf.bytes_mut();
                            let OpKind::RecvUdp { state, .. } = &mut op.kind else {
                                unreachable!();
                            };
                            let msg = state.prepare_recv(bytes);
                            reset_ov(ov, 0);
                            // SAFETY: `msg` and its inline buffers live inside the pinned slot.
                            unsafe { self.sys.recv_udp(sock, msg, ov) }
                        },
                    ),
                }
            }
            PrimitiveOp::RecvTls { sock } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(sock, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: sock,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => self.submit_port_op(
                        OpKind::RecvTls {
                            sock,
                            state: WinTlsState::default(),
                        },
                        buf,
                        op,
                        binder,
                        target,
                        |rec, ov| {
                            let op = rec.op.as_mut().expect("slot op");
                            let bytes = op.buf.bytes_mut();
                            let n = self.piece_u32(bytes.len());
                            let ptr = bytes.as_mut_ptr();
                            let OpKind::RecvTls { state, .. } = &mut op.kind else {
                                unreachable!();
                            };
                            state.record_type = 0;
                            state.flags = 0;
                            let rt_out = std::ptr::from_mut(&mut state.record_type);
                            let fl_out = std::ptr::from_mut(&mut state.flags);
                            reset_ov(ov, 0);
                            // SAFETY: `ptr`, `rt_out`, `fl_out`, and `ov` live inside the pinned slot.
                            unsafe { self.sys.recv_tls(sock, ptr, n, rt_out, fl_out, ov) }
                        },
                    ),
                }
            }
            PrimitiveOp::SendTlsControl { sock, record_type } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(sock, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: sock,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => self.submit_port_op(
                        OpKind::SendTlsControl { sock },
                        buf,
                        op,
                        binder,
                        target,
                        |rec, ov| {
                            let op = rec.op.as_mut().expect("slot op");
                            let bytes = op.buf.write_bytes();
                            let n = self.piece_u32(bytes.len());
                            let ptr = bytes.as_ptr();
                            reset_ov(ov, 0);
                            // SAFETY: `ptr` and `ov` stay valid until completion.
                            unsafe { self.sys.send_tls_control(sock, record_type.0, ptr, n, ov) }
                        },
                    ),
                }
            }
            PrimitiveOp::Accept { listener } => {
                if let Err(error) = self.check_handle(listener, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(listener, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: listener,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => {
                        let socket = match self.sys.accept_socket(listener) {
                            Ok(socket) => socket,
                            Err(error) => {
                                return Err(SubmitPrimitiveError::Io {
                                    error,
                                    op,
                                    buf,
                                    target,
                                });
                            }
                        };
                        self.forget(socket);
                        self.submit_port_op(
                            OpKind::Accept {
                                listener,
                                accepting: Some(Accepting {
                                    socket,
                                    addresses: Box::new([0; ACCEPT_BUF]),
                                }),
                            },
                            buf,
                            op,
                            binder,
                            target,
                            |rec, ov| {
                                let op = rec.op.as_mut().expect("slot op");
                                let OpKind::Accept { accepting, .. } = &mut op.kind else {
                                    unreachable!();
                                };
                                let acc = accepting.as_mut().expect("accept socket");
                                let accepted = acc.socket;
                                let addresses = acc.addresses.as_mut_ptr();
                                reset_ov(ov, 0);
                                // SAFETY: `accepted` and `addresses` live inside the pinned slot.
                                unsafe { self.sys.accept(listener, accepted, addresses, ov) }
                            },
                        )
                    }
                }
            }
            PrimitiveOp::Connect { sock, to } => {
                if let Err(error) = self.check_handle(sock, true) {
                    return Err(SubmitPrimitiveError::Io {
                        error,
                        op,
                        buf,
                        target,
                    });
                }
                match self.join_port(sock, true) {
                    Join::Pending => Err(SubmitPrimitiveError::PendingJoin {
                        handle: sock,
                        op,
                        buf,
                        target,
                    }),
                    Join::Refused(error) => {
                        Err(SubmitPrimitiveError::CompletedError { error, buf, target })
                    }
                    Join::Ready => {
                        if let Err(error) = self.sys.bind_any(sock, &SockAddr::unspecified(to)) {
                            return Err(SubmitPrimitiveError::Io {
                                error,
                                op,
                                buf,
                                target,
                            });
                        }
                        self.submit_port_op(
                            OpKind::Connect {
                                sock,
                                addr: Box::new(SockAddr::new(to)),
                            },
                            buf,
                            op,
                            binder,
                            target,
                            |rec, ov| {
                                let op = rec.op.as_mut().expect("slot op");
                                let OpKind::Connect { addr, .. } = &op.kind else {
                                    unreachable!();
                                };
                                let to_ptr: *const SockAddr = addr.as_ref();
                                reset_ov(ov, 0);
                                // SAFETY: `to_ptr` and `ov` stay valid until completion.
                                unsafe { self.sys.connect(sock, to_ptr, ov) }
                            },
                        )
                    }
                }
            }
            other => Err(SubmitPrimitiveError::Io {
                error: io::Error::new(
                    io::ErrorKind::Unsupported,
                    "operation not supported on Windows transport",
                ),
                op: other,
                buf,
                target,
            }),
        }
    }

    fn cancel(&self, id: OpId) {
        if id.engine() != self.id as u64 {
            return;
        }
        let slot = id.lane();
        if slot == u32::MAX {
            return;
        }
        let Some(cell) = self.slab.cell(slot) else {
            return;
        };
        if cell.ask_to_end(id.token(), End::Cancelled) == Asked::Cancel {
            self.cancel_call(cell);
            cell.unpin();
        }
    }

    fn poll_partition(&self, _partition: usize, limit: u64, sink: &mut dyn PollEmit) -> usize {
        if limit == 0 {
            return 0;
        }
        let Some(mut poller) = self.poller.try_enter() else {
            return 0;
        };
        let mut reaped = 0usize;
        let mut emitted = 0u64;

        if self.broken_rings.load(Ordering::Acquire) > 0 && emitted < limit {
            self.drain_broken_rings(limit, &mut reaped, &mut emitted, sink);
        }
        if self.arrived_count.load(Ordering::Acquire) > 0 && emitted < limit {
            self.drain_arrived_slots(limit, &mut reaped, &mut emitted, sink);
        }
        if emitted < limit {
            self.poll_port(&mut poller, limit, &mut reaped, &mut emitted, sink);
        }
        if emitted < limit {
            self.poll_rings(limit, &mut reaped, &mut emitted, sink);
        }
        if self.broken_rings.load(Ordering::Acquire) > 0 && emitted < limit {
            self.drain_broken_rings(limit, &mut reaped, &mut emitted, sink);
        }
        reaped
    }

    fn execute_blocking_step(
        &self,
        _op: &PrimitiveOp,
        _buf: Option<&mut Buf>,
    ) -> BlockingStepResult {
        BlockingStepResult::Error(io::Error::new(
            io::ErrorKind::Unsupported,
            "blocking steps are not used by WinTransport",
        ))
    }
}

/// Submits a high-level [`Request`] onto [`IoStageEngine<WinTransport>`], routing overlapped and
/// IoRing ops through the one-hop direct path and OS pool ops through `Workflow::WinPool`.
#[allow(
    clippy::result_large_err,
    reason = "SubmitRefused returns Buf inline on refusal without heap allocation"
)]
pub(crate) fn submit_request(
    engine: &IoStageEngine<WinTransport>,
    request: Request,
    buf: Buf,
    then: Then,
    limit: Option<Duration>,
) -> Result<OpId, SubmitRefused> {
    let transport = engine.transport();
    let deadline = limit.map(|d| engine.clock().now() + d);
    match request {
        Request::Read {
            file,
            offset,
            piece,
        } => {
            let total = buf.len();
            let piece_size = piece.clamp(1, transport.max_piece);
            let first_len = total.min(piece_size);
            engine
                .submit_direct(
                    PrimitiveOp::ReadPiece {
                        file,
                        offset,
                        buf_offset: 0,
                        len: first_len,
                    },
                    buf,
                    DirectKind::Transfer {
                        kind: MultiPieceKind::Read { file, offset },
                        total,
                        piece_size,
                    },
                    then,
                    limit,
                    None,
                )
                .map(DirectSubmitResult::op_id)
        }
        Request::Write { file, offset } => {
            let total = buf.write_len();
            let piece_size = transport.write_piece.clamp(1, transport.max_piece);
            let first_len = total.min(piece_size);
            engine
                .submit_direct(
                    PrimitiveOp::WritePiece {
                        file,
                        offset,
                        buf_offset: 0,
                        len: first_len,
                    },
                    buf,
                    DirectKind::Transfer {
                        kind: MultiPieceKind::Write { file, offset },
                        total,
                        piece_size,
                    },
                    then,
                    limit,
                    None,
                )
                .map(DirectSubmitResult::op_id)
        }
        Request::Send { sock, piece } => {
            let total = buf.write_len();
            let piece_size = piece.clamp(1, transport.max_piece);
            let first_len = total.min(piece_size);
            engine
                .submit_direct(
                    PrimitiveOp::SendPiece {
                        sock,
                        buf_offset: 0,
                        len: first_len,
                    },
                    buf,
                    DirectKind::Transfer {
                        kind: MultiPieceKind::Send { sock },
                        total,
                        piece_size,
                    },
                    then,
                    limit,
                    None,
                )
                .map(DirectSubmitResult::op_id)
        }
        Request::SendVectored { sock, piece } => {
            let total = buf.write_len();
            let piece_size = piece.clamp(1, transport.max_piece);
            let first_len = total.min(piece_size);
            engine
                .submit_direct(
                    PrimitiveOp::SendVectoredPiece {
                        sock,
                        buf_offset: 0,
                        len: first_len,
                    },
                    buf,
                    DirectKind::Transfer {
                        kind: MultiPieceKind::SendVectored { sock },
                        total,
                        piece_size,
                    },
                    then,
                    limit,
                    None,
                )
                .map(DirectSubmitResult::op_id)
        }
        Request::Recv { sock } => engine
            .submit_direct(
                PrimitiveOp::Recv { sock },
                buf,
                DirectKind::SingleFills,
                then,
                limit,
                None,
            )
            .map(DirectSubmitResult::op_id),
        Request::SendTo { sock, to } => engine
            .submit_direct(
                PrimitiveOp::SendTo { sock, to },
                buf,
                DirectKind::Single,
                then,
                limit,
                None,
            )
            .map(DirectSubmitResult::op_id),
        Request::SendUdp { sock, meta } => engine
            .submit_direct(
                PrimitiveOp::SendUdp { sock, meta },
                buf,
                DirectKind::Single,
                then,
                limit,
                None,
            )
            .map(DirectSubmitResult::op_id),
        Request::RecvUdp { sock } => engine
            .submit_direct(
                PrimitiveOp::RecvUdp { sock },
                buf,
                DirectKind::Single,
                then,
                limit,
                None,
            )
            .map(DirectSubmitResult::op_id),
        Request::RecvTls { sock } => engine
            .submit_direct(
                PrimitiveOp::RecvTls { sock },
                buf,
                DirectKind::Single,
                then,
                limit,
                None,
            )
            .map(DirectSubmitResult::op_id),
        Request::SendTlsControl { sock, record_type } => engine
            .submit_direct(
                PrimitiveOp::SendTlsControl { sock, record_type },
                buf,
                DirectKind::Single,
                then,
                limit,
                None,
            )
            .map(DirectSubmitResult::op_id),
        Request::Accept { listener } => engine
            .submit_direct(
                PrimitiveOp::Accept { listener },
                buf,
                DirectKind::Single,
                then,
                limit,
                None,
            )
            .map(DirectSubmitResult::op_id),
        Request::Connect { sock, to } => engine
            .submit_direct(
                PrimitiveOp::Connect { sock, to },
                buf,
                DirectKind::Single,
                then,
                limit,
                None,
            )
            .map(DirectSubmitResult::op_id),
        Request::Open { path, spec } => start_pool(
            engine,
            WinPoolOpKind::Open { path, spec },
            buf,
            deadline,
            then,
        ),
        Request::Rename { from, to } => start_pool(
            engine,
            WinPoolOpKind::Rename { from, to },
            buf,
            deadline,
            then,
        ),
        Request::RenameDurable { from, to } => start_pool(
            engine,
            WinPoolOpKind::RenameDurable { from, to },
            buf,
            deadline,
            then,
        ),
        Request::FileLen { file } => {
            start_pool(engine, WinPoolOpKind::FileLen { file }, buf, deadline, then)
        }
        Request::SyncData { file } => start_pool(
            engine,
            WinPoolOpKind::SyncFile {
                file,
                data_only: true,
            },
            buf,
            deadline,
            then,
        ),
        Request::SyncAll { file } => start_pool(
            engine,
            WinPoolOpKind::SyncFile {
                file,
                data_only: false,
            },
            buf,
            deadline,
            then,
        ),
        Request::Truncate { file, len } => {
            if i64::try_from(len).is_err() {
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
            }
            start_pool(
                engine,
                WinPoolOpKind::Truncate { file, len },
                buf,
                deadline,
                then,
            )
        }
        Request::Unlink { path } => {
            if path_has_nul(&path) {
                return Err(SubmitRefused {
                    error: invalid("a path with a NUL byte"),
                    buf,
                    then,
                });
            }
            start_pool(engine, WinPoolOpKind::Unlink { path }, buf, deadline, then)
        }
        Request::ListDir { path } => {
            if let Err(error) = check_path(&path) {
                return Err(SubmitRefused { error, buf, then });
            }
            start_pool(engine, WinPoolOpKind::ListDir { path }, buf, deadline, then)
        }
        Request::CreateDir { path } => {
            if let Err(error) = check_path(&path) {
                return Err(SubmitRefused { error, buf, then });
            }
            start_pool(
                engine,
                WinPoolOpKind::CreateDir { path },
                buf,
                deadline,
                then,
            )
        }
        Request::CreateDirAll { path } => {
            if let Err(error) = check_path(&path) {
                return Err(SubmitRefused { error, buf, then });
            }
            start_pool(
                engine,
                WinPoolOpKind::CreateDirAll { path },
                buf,
                deadline,
                then,
            )
        }
        #[cfg(any(target_os = "linux", target_os = "android"))]
        Request::OpenAt { .. } => Err(SubmitRefused {
            error: invalid("open_file is not available here"),
            buf,
            then,
        }),
    }
}

#[allow(
    clippy::result_large_err,
    reason = "SubmitRefused returns Buf inline on refusal without heap allocation"
)]
fn start_pool(
    engine: &IoStageEngine<WinTransport>,
    kind: WinPoolOpKind,
    buf: Buf,
    deadline: Option<std::time::Instant>,
    then: Then,
) -> Result<OpId, SubmitRefused> {
    let quantum = IoQuantum::win_pool(kind, buf, deadline, then);
    engine.start_quantum(quantum, None).map_err(|refused| {
        let (buf, then) = refused.into_refused_parts();
        let error = if engine.is_closing() || engine.is_complete() {
            io::Error::other("this AsyncIo is complete")
        } else {
            io::Error::other("operation table is full")
        };
        SubmitRefused { error, buf, then }
    })
}
