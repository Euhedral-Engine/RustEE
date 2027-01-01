//! HTTP frame dispatch, four-shape communication methods, responders, stream handles, and
//! per-stream `LatticeSource` integration.
//!
//! [`HttpFrame<C>`] carries an explicit `#[repr(C)]` layout so the 16-byte [`HttpFrameHot`]
//! dispatch prefix and a thin context handle (`size_of::<C>() <= 8`) share the first 64-byte L1
//! cache line with `euhedral_core::frames::FrameHead` (40 bytes). Pooled frames are checked out
//! directly through [`FrameManager::get`] via [`checkout_http_frame`] (overwriting `FrameHeader`
//! on every reuse so unordered randomization never sticks to subsequent ordered streams).

use euhedral_data_structures::sync::Callback;
use std::any::Any;
use std::fmt;
use std::mem::{offset_of, size_of, take};
use std::num::{NonZeroU32, NonZeroUsize};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, OnceLock, Weak};

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, FrameSink, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::impls::{FrameManager, Recycler};
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_data_structures::queues::{
    Consumer, Multi, PointerMpscQueue, PointerSlot, Producer, Single,
};
use euhedral_data_structures::sync::ClaimCell;

use crate::conn_info::{ConnInfoHandle, ConnInfoLink};
use crate::error::{
    ProtocolError, RefuseReason, Refused, ServerErrorOrigin, StreamAbortReason, StreamClientError,
};
use crate::message::{HeaderList, RequestHead, ResponseHead};
use crate::piece::PieceChain;
use crate::stream_state::{StateAccessError, StateSlot, StreamState, with_slot};

/// Four-shape HTTP request/response streaming taxonomy governing auto-completion and stream-credit
/// behavior across HTTP/1.1, HTTP/2, and HTTP/3.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CommunicationMethod {
    /// Complete or bounded single request -> single complete response.
    SingleResponse = 0,
    /// Incremental request pieces -> single complete response.
    ClientStream = 1,
    /// Single request -> incremental response pieces (and optional trailers).
    ServerStream = 2,
    /// Full-duplex incremental request pieces <-> incremental response pieces.
    Bidi = 3,
}

impl CommunicationMethod {
    /// Decodes a [`CommunicationMethod`] from its `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::SingleResponse),
            1 => Some(Self::ClientStream),
            2 => Some(Self::ServerStream),
            3 => Some(Self::Bidi),
            _ => None,
        }
    }

    /// Returns `true` for `SingleResponse` and `ClientStream`, the non-server-streaming methods
    /// that complete the response in a single `respond` call.
    #[inline]
    pub const fn auto_completes_on_respond(self) -> bool {
        matches!(self, Self::SingleResponse | Self::ClientStream)
    }

    /// Returns `true` when the server streams response pieces incrementally (`ServerStream` and
    /// `Bidi`).
    #[inline]
    pub const fn is_server_streaming(self) -> bool {
        matches!(self, Self::ServerStream | Self::Bidi)
    }

    /// Returns `true` when the client streams request pieces incrementally (`ClientStream` and
    /// `Bidi`).
    #[inline]
    pub const fn is_client_streaming(self) -> bool {
        matches!(self, Self::ClientStream | Self::Bidi)
    }
}

/// Compact 64-bit identifier packing `(conn_slot: u32, stream_gen_id: u32)`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct StreamToken(u64);

impl StreamToken {
    /// Packs `conn_slot` (high 32 bits) and `stream_gen_id` (low 32 bits).
    #[inline]
    pub const fn new(conn_slot: u32, stream_gen_id: u32) -> Self {
        Self(((conn_slot as u64) << 32) | (stream_gen_id as u64))
    }

    /// Extracts the connection slot index from the high 32 bits.
    #[inline]
    pub const fn conn_slot(self) -> u32 {
        (self.0 >> 32) as u32
    }

    /// Extracts the per-connection stream/generation identifier from the low 32 bits.
    #[inline]
    pub const fn stream_gen_id(self) -> u32 {
        self.0 as u32
    }

    /// Returns the raw packed `u64`.
    #[inline]
    pub const fn as_u64(self) -> u64 {
        self.0
    }

    /// Reconstructs a [`StreamToken`] from its raw `u64` representation.
    #[inline]
    pub const fn from_u64(raw: u64) -> Self {
        Self(raw)
    }
}

/// Inbound server event carried inside an [`HttpFrame<C>`].
#[derive(Debug)]
pub enum ServerInbound {
    /// Empty placeholder when no inbound payload is attached.
    Empty,
    /// Complete unary request (`SingleResponse` or `ServerStream` whose request body fit at once).
    Request {
        head: RequestHead,
        body: PieceChain,
        trailers: Option<HeaderList>,
    },
    /// Opening head of a `ClientStream` or `Bidi` stream before body pieces finish arriving.
    StreamOpen { head: RequestHead },
    /// Next body piece(s) of an active `ClientStream` or `Bidi` stream.
    StreamData {
        pieces: PieceChain,
        end_stream: bool,
    },
    /// Trailing headers terminating the request stream.
    StreamTrailers { trailers: HeaderList },
    /// Peer reset or transport abort on an already-opened stream.
    StreamAborted { reason: StreamAbortReason },
}

impl ServerInbound {
    /// Compact 1-byte discriminant stored in [`HttpFrameHot::inbound_tag`].
    #[inline]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::Empty => 0,
            Self::Request { .. } => 1,
            Self::StreamOpen { .. } => 2,
            Self::StreamData { .. } => 3,
            Self::StreamTrailers { .. } => 4,
            Self::StreamAborted { .. } => 5,
        }
    }

    /// Drops transient `Piece` references while retaining `HeaderList` and `PieceChain` `Vec`
    /// capacities so recycled frames avoid steady-state allocations.
    #[inline]
    pub fn clear_payloads(&mut self) {
        match self {
            Self::Empty | Self::StreamAborted { .. } => {}
            Self::Request {
                head,
                body,
                trailers,
            } => {
                head.clear_for_reuse();
                body.clear();
                if let Some(t) = trailers {
                    t.clear();
                }
            }
            Self::StreamOpen { head } => {
                head.clear_for_reuse();
            }
            Self::StreamData { pieces, end_stream } => {
                pieces.clear();
                *end_stream = false;
            }
            Self::StreamTrailers { trailers } => {
                trailers.clear();
            }
        }
    }

    /// Extracts an already-cleared [`HeaderList`] (preserving its backing `Vec` capacity) from
    /// this slot for reuse on the next checkout.
    #[inline]
    pub fn take_reusable_headers(&mut self) -> HeaderList {
        match self {
            Self::Request { head, .. } | Self::StreamOpen { head } => {
                head.headers.clear();
                take(&mut head.headers)
            }
            Self::StreamTrailers { trailers } => {
                trailers.clear();
                take(trailers)
            }
            Self::Empty | Self::StreamData { .. } | Self::StreamAborted { .. } => HeaderList::new(),
        }
    }
}

/// Offers `cmd` to the outbound queue. The queues the crate builds have no count limit and never
/// refuse; a caller-supplied bounded queue can, and then `cmd` comes back so the caller can give
/// its input and reserved bytes back.
#[inline]
#[allow(
    clippy::result_large_err,
    reason = "a refused command is handed back by value, without heap allocation"
)]
fn enqueue(outbound: &Producer<OutboundCmd, Multi>, cmd: OutboundCmd) -> Result<(), OutboundCmd> {
    outbound.offer(cmd)
}

/// Offers a connection-level `cmd` to the shard; refused only when a caller-supplied bounded queue
/// is full.
fn enqueue_conn_cmd(
    outbound: &Producer<OutboundCmd, Multi>,
    cmd: OutboundCmd,
    wake: Option<&Arc<dyn ShardWake>>,
) -> Result<(), RefuseReason> {
    enqueue(outbound, cmd).map_err(|_| RefuseReason::QueueFull)?;
    if let Some(wake) = wake {
        wake.wake();
    }
    Ok(())
}

/// Caller-originated outbound command sent through a shard's unbounded `MpscQueue`.
///
/// The queue has no count limit; bytes are bounded by the per-stream byte budget.
#[derive(Debug)]
pub enum OutboundCmd {
    /// Send a complete response head and body and finish the response stream.
    Respond {
        token: StreamToken,
        head: ResponseHead,
        body: PieceChain,
        end_stream: bool,
    },
    /// Open a server-streaming response head (`ServerStream` or `Bidi`).
    OpenStream {
        token: StreamToken,
        head: ResponseHead,
    },
    /// Send incremental body pieces on an open response or request stream.
    SendPieces {
        token: StreamToken,
        pieces: PieceChain,
    },
    /// Send trailing headers and half-close the stream.
    SendTrailers {
        token: StreamToken,
        trailers: HeaderList,
    },
    /// Half-close the stream cleanly without trailers.
    Complete { token: StreamToken },
    /// Reset or abort the stream with a protocol error.
    Reset {
        token: StreamToken,
        error: ProtocolError,
    },
    /// Flush what is queued, then close the connection the stream belongs to; every stream on it
    /// ends.
    CloseConnection { token: StreamToken },
    /// Drop unsent data and close the connection the stream belongs to at once.
    AbortConnection { token: StreamToken },
    /// Send a caller-supplied error response.
    SendError {
        token: StreamToken,
        status: u16,
        origin: ServerErrorOrigin,
        headers: HeaderList,
        body: PieceChain,
    },
}

/// Non-refusable internal control event queued in a shard's `ControlInbox` (`MpscQueue::with_pool`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlEvent {
    /// Frame recycling replenished enough payload bytes to emit a flow-control window update.
    StreamCreditReplenished { token: StreamToken },
    /// A stream's cancellation or lifecycle state changed.
    StreamStateChanged { token: StreamToken },
    /// Frame execution failed or a terminal responder finished unanswered; shard emits a formatted
    /// `500` if response headers were not yet sent, or resets the stream otherwise.
    FailFromFrame {
        token: StreamToken,
        origin: ServerErrorOrigin,
    },
}

/// Lock-free wake hook notifying a connection shard (e.g., poking its `KeySlot` event counter).
pub trait ShardWake: Send + Sync + fmt::Debug {
    fn wake(&self);
}

/// Shared cross-worker stream receive-window credit accumulator.
///
/// Workers executing [`HttpFrame::do_finally`] add consumed payload bytes via [`StreamCredit::credit`].
/// Once accumulated bytes cross `threshold`, a single coalesced
/// [`ControlEvent::StreamCreditReplenished`] is pushed to the shard's non-refusable `ControlInbox`
/// and the shard's [`ShardWake`] hook is triggered.
pub struct StreamCredit {
    token: StreamToken,
    recycled_bytes: AtomicU32,
    credit_queued: AtomicBool,
    threshold: NonZeroU32,
    control_inbox: Producer<ControlEvent, Multi>,
    wake: Option<Arc<dyn ShardWake>>,
}

impl StreamCredit {
    /// Creates a new stream credit tracker for `token` with caller-configured wakeup `threshold`.
    pub fn new(
        token: StreamToken,
        threshold: NonZeroU32,
        control_inbox: Producer<ControlEvent, Multi>,
        wake: Option<Arc<dyn ShardWake>>,
    ) -> Self {
        Self {
            token,
            recycled_bytes: AtomicU32::new(0),
            credit_queued: AtomicBool::new(false),
            threshold,
            control_inbox,
            wake,
        }
    }

    /// Returns the stream token associated with this credit tracker.
    #[inline]
    pub const fn token(&self) -> StreamToken {
        self.token
    }

    /// Returns the configured replenishment wakeup threshold in bytes.
    #[inline]
    pub const fn threshold(&self) -> NonZeroU32 {
        self.threshold
    }

    /// Returns the currently accumulated unconsumed recycled bytes (relaxed observation).
    #[inline]
    pub fn pending_bytes(&self) -> u32 {
        self.recycled_bytes.load(Ordering::Relaxed)
    }

    /// Credits `bytes` back to the stream receive window, coalescing at most one
    /// [`ControlEvent::StreamCreditReplenished`] notification while `credit_queued` is set.
    #[inline]
    pub fn credit(&self, bytes: u32) {
        if bytes == 0 {
            return;
        }
        // `SeqCst` pairs with `take_recycled_bytes` (Dekker pattern across `recycled_bytes` and
        // `credit_queued`) so a concurrent drain cannot clear `credit_queued` without seeing this
        // addition or leaving this worker to enqueue the wakeup.
        let prev = self.recycled_bytes.fetch_add(bytes, Ordering::SeqCst);
        let total = prev.saturating_add(bytes);
        if total >= self.threshold.get()
            && self
                .credit_queued
                .compare_exchange(false, true, Ordering::SeqCst, Ordering::Acquire)
                .is_ok()
        {
            // `ControlInbox` is an unbounded pooled MPSC queue; enqueue never refuses.
            let _ = self
                .control_inbox
                .offer(ControlEvent::StreamCreditReplenished { token: self.token });
            if let Some(wake) = &self.wake {
                wake.wake();
            }
        }
    }

    /// Drains all accumulated recycled bytes on the owning shard and re-arms future wakeups.
    #[inline]
    pub fn take_recycled_bytes(&self) -> u32 {
        // Dekker drain: take current bytes, clear `credit_queued`, then re-check `recycled_bytes`
        // under `SeqCst` so any worker that observed `credit_queued == true` before our clear has
        // its bytes included in this drain.
        let mut taken = self.recycled_bytes.swap(0, Ordering::SeqCst);
        self.credit_queued.store(false, Ordering::SeqCst);
        if self.recycled_bytes.load(Ordering::SeqCst) > 0 {
            taken = taken.saturating_add(self.recycled_bytes.swap(0, Ordering::AcqRel));
        }
        taken
    }
}

impl fmt::Debug for StreamCredit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StreamCredit")
            .field("token", &self.token)
            .field(
                "recycled_bytes",
                &self.recycled_bytes.load(Ordering::Relaxed),
            )
            .field("credit_queued", &self.credit_queued.load(Ordering::Relaxed))
            .field("threshold", &self.threshold)
            .finish()
    }
}

/// Lock-free one-shot notification slot delivering a registered [`FrameBox`] to a [`FrameSink`]
/// when `flag` becomes `true`.
///
/// Holds at most one pending frame inline in a [`ClaimCell`] (no heap allocation on construction),
/// paired with `SeqCst` Dekker handoff between `register` and `trigger`.
struct FrameNotifySlot {
    flag: Arc<AtomicBool>,
    slot: ClaimCell<Option<FrameBox>>,
    sink: Option<Arc<dyn FrameSink>>,
}

impl FrameNotifySlot {
    fn new(flag: Arc<AtomicBool>, sink: Option<Arc<dyn FrameSink>>) -> Self {
        Self {
            flag,
            slot: ClaimCell::new(None),
            sink,
        }
    }

    #[inline]
    fn is_set(&self) -> bool {
        self.flag.load(Ordering::Acquire)
    }

    fn dispatch(&self, frame: FrameBox) -> Result<(), FrameBox> {
        let Some(sink) = &self.sink else {
            return Err(frame);
        };
        sink.offer(frame)
    }

    #[inline]
    fn sink(&self) -> Option<&Arc<dyn FrameSink>> {
        self.sink.as_ref()
    }

    fn register(&self, frame: FrameBox) -> Result<(), FrameBox> {
        if self.sink.is_none() {
            return Err(frame);
        }
        if self.flag.load(Ordering::Acquire) {
            return self.dispatch(frame);
        }
        let Some(mut guard) = self.slot.try_claim() else {
            if self.flag.load(Ordering::SeqCst) {
                return self.dispatch(frame);
            }
            return Err(frame);
        };
        if self.flag.load(Ordering::Acquire) {
            let prev = guard.take();
            drop(guard);
            if let Some(prev) = prev {
                let _ = self.dispatch(prev);
            }
            return self.dispatch(frame);
        }
        let prev = guard.replace(frame);
        // Dekker handoff: pairs with `trigger()`'s `flag.swap(true, SeqCst)` + `try_claim()` so
        // neither side can miss a concurrent registration/trigger.
        guard.release_seq_cst();
        drop(prev);
        if self.flag.load(Ordering::SeqCst) {
            let taken = self.slot.try_claim().and_then(|mut guard| guard.take());
            if let Some(queued) = taken {
                return self.dispatch(queued);
            }
        }
        Ok(())
    }

    fn trigger(&self) -> bool {
        let already = self.flag.swap(true, Ordering::SeqCst);
        let taken = self.slot.try_claim().and_then(|mut guard| guard.take());
        if let Some(queued) = taken {
            let _ = self.dispatch(queued);
        }
        !already
    }
}

struct CancelState {
    token: StreamToken,
    notify: FrameNotifySlot,
    control_inbox: Option<Producer<ControlEvent, Multi>>,
    wake: Option<Arc<dyn ShardWake>>,
    tx_budget: OnceLock<Weak<StreamTxBudget>>,
}

/// Clonable handle for canceling an active request or stream and observing its `kill_switch`.
///
/// Remains valid even after a consuming handle (such as [`ClientStreamHandle::complete`]) has
/// half-closed the outbound side.
#[derive(Clone)]
pub struct CancelHandle {
    inner: Arc<CancelState>,
}

impl CancelHandle {
    /// Creates a standalone cancel handle backed by `kill_switch`.
    pub fn new(kill_switch: Arc<AtomicBool>) -> Self {
        Self {
            inner: Arc::new(CancelState {
                token: StreamToken::default(),
                notify: FrameNotifySlot::new(kill_switch, None),
                control_inbox: None,
                wake: None,
                tx_budget: OnceLock::new(),
            }),
        }
    }

    /// Creates a cancel handle wired to a shard's `ControlInbox`, wake hook, and notification sink.
    pub fn with_control(
        token: StreamToken,
        kill_switch: Arc<AtomicBool>,
        control_inbox: Option<Producer<ControlEvent, Multi>>,
        wake: Option<Arc<dyn ShardWake>>,
        sink: Option<Arc<dyn FrameSink>>,
    ) -> Self {
        Self {
            inner: Arc::new(CancelState {
                token,
                notify: FrameNotifySlot::new(kill_switch, sink),
                control_inbox,
                wake,
                tx_budget: OnceLock::new(),
            }),
        }
    }

    /// Associates a per-stream [`StreamTxBudget`] with this cancel handle so [`cancel`](Self::cancel)
    /// closes the budget and wakes any parked `on_writable` waiter directly. If cancellation has
    /// already fired, closes `budget` immediately.
    ///
    /// A `CancelHandle` binds at most one `StreamTxBudget`; re-attaching the same budget is a
    /// no-op, while binding a different budget violates the one-budget-per-handle contract.
    pub(crate) fn attach_tx_budget(&self, budget: &Arc<StreamTxBudget>) {
        if let Some(existing) = self.inner.tx_budget.get() {
            debug_assert!(
                existing.ptr_eq(&Arc::downgrade(budget)),
                "CancelHandle already bound to a different StreamTxBudget"
            );
        } else {
            if self.inner.tx_budget.set(Arc::downgrade(budget)).is_err()
                && let Some(existing) = self.inner.tx_budget.get()
            {
                debug_assert!(
                    existing.ptr_eq(&Arc::downgrade(budget)),
                    "CancelHandle already bound to a different StreamTxBudget"
                );
            }
            fence(Ordering::SeqCst);
        }
        if self.inner.notify.flag.load(Ordering::SeqCst) {
            budget.close();
        }
    }

    /// Sets the shared `kill_switch`, dispatches any registered `on_cancel` frame, closes any
    /// attached [`StreamTxBudget`], and notifies the shard. Idempotent: calling more than once is
    /// a safe no-op.
    pub fn cancel(&self) {
        self.cancel_first();
    }

    /// Like [`cancel`](Self::cancel); returns `true` for the call that set the kill switch.
    pub(crate) fn cancel_first(&self) -> bool {
        let transitioned = self.inner.notify.trigger();
        fence(Ordering::SeqCst);
        if let Some(budget) = self.inner.tx_budget.get().and_then(Weak::upgrade) {
            budget.close();
        }
        if transitioned {
            if let Some(inbox) = &self.inner.control_inbox {
                let _ = inbox.offer(ControlEvent::StreamStateChanged {
                    token: self.inner.token,
                });
            }
            if let Some(wake) = &self.inner.wake {
                wake.wake();
            }
        }
        transitioned
    }

    /// Returns `true` once cancellation has been triggered.
    #[inline]
    pub fn is_canceled(&self) -> bool {
        self.inner.notify.is_set()
    }

    /// Borrows the underlying `Arc<AtomicBool>` kill switch for installation on [`FrameHeader`].
    #[inline]
    pub fn kill_switch(&self) -> &Arc<AtomicBool> {
        &self.inner.notify.flag
    }

    /// Registers a one-shot [`FrameBox`] offered to the sink upon cancellation (or immediately if
    /// already canceled). Returns `Err(frame)` untouched if no sink is configured, if the
    /// notification slot is contended while untriggered, or if immediate dispatch is refused.
    pub fn on_cancel(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.inner.notify.register(frame)
    }
}

impl fmt::Debug for CancelHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CancelHandle")
            .field("token", &self.inner.token)
            .field("canceled", &self.is_canceled())
            .finish()
    }
}

/// Clonable handle for graceful server-drain notification (`is_draining` / `on_drain`), distinct
/// from peer cancellation (`kill_switch`).
#[derive(Clone)]
pub struct DrainHandle {
    notify: Arc<FrameNotifySlot>,
}

impl DrainHandle {
    /// Creates a drain handle sharing `draining` and an optional [`FrameSink`] for `on_drain`.
    pub fn new(draining: Arc<AtomicBool>, sink: Option<Arc<dyn FrameSink>>) -> Self {
        Self {
            notify: Arc::new(FrameNotifySlot::new(draining, sink)),
        }
    }

    /// Marks the server/stream as draining and fires any registered `on_drain` frame. Idempotent.
    pub fn trigger_drain(&self) {
        let _ = self.notify.trigger();
    }

    /// Returns `true` when graceful server drain has started.
    #[inline]
    pub fn is_draining(&self) -> bool {
        self.notify.is_set()
    }

    /// Borrows the underlying `draining` flag.
    #[inline]
    pub fn draining_flag(&self) -> &Arc<AtomicBool> {
        &self.notify.flag
    }

    /// Registers a one-shot [`FrameBox`] offered to the sink when graceful drain begins (or
    /// immediately if already draining). Returns `Err(frame)` untouched if no sink is configured,
    /// if the notification slot is contended while untriggered, or if immediate dispatch is
    /// refused.
    pub fn on_drain(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.notify.register(frame)
    }
}

impl fmt::Debug for DrainHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DrainHandle")
            .field("draining", &self.is_draining())
            .finish()
    }
}

/// Clonable handle for peer-EOF notification (`is_peer_eof` / `on_peer_eof`), distinct from
/// cancellation ([`CancelHandle`]) and graceful server drain ([`DrainHandle`]).
///
/// Signals that the peer half-closed its write side (for example TCP `FIN` or TLS `close_notify`
/// after sending an HTTP/1.1 request) without necessarily canceling an active response stream.
/// Thread-safe (`Send + Sync`, `Clone`).
#[derive(Clone)]
pub struct PeerEofHandle {
    notify: Arc<FrameNotifySlot>,
}

impl PeerEofHandle {
    /// Creates a peer-EOF handle with an optional [`FrameSink`] for `on_peer_eof` wakeups.
    pub fn new(sink: Option<Arc<dyn FrameSink>>) -> Self {
        Self {
            notify: Arc::new(FrameNotifySlot::new(Arc::new(AtomicBool::new(false)), sink)),
        }
    }

    /// Returns `true` once peer EOF has been observed.
    #[inline]
    pub fn is_peer_eof(&self) -> bool {
        self.notify.is_set()
    }

    /// Registers a one-shot [`FrameBox`] offered to the sink upon peer EOF (or immediately if
    /// peer EOF was already observed). Returns `Err(frame)` untouched if no sink is configured,
    /// if the notification slot is contended while untriggered, or if immediate dispatch is
    /// refused.
    pub fn on_peer_eof(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.notify.register(frame)
    }

    /// Marks peer EOF and dispatches any registered `on_peer_eof` frame. Returns `true` on the
    /// first transition; subsequent calls are safe no-ops returning `false`.
    pub fn mark_peer_eof(&self) -> bool {
        self.notify.trigger()
    }
}

impl fmt::Debug for PeerEofHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PeerEofHandle")
            .field("peer_eof", &self.is_peer_eof())
            .finish()
    }
}

/// Outcome of reserving bytes in a [`StreamTxBudget`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReserveOutcome {
    Reserved,
    Full,
    Closed,
}

/// Lock-free per-stream unsent TX byte budget with re-armable writability wakeups
/// (`on_writable`).
///
/// Shared between [`ServerStreamSender`] and the owning server connection shard. Thread-safe
/// (`Send + Sync`).
pub struct StreamTxBudget {
    cap: usize,
    unsent_bytes: AtomicUsize,
    closed: AtomicBool,
    terminal_wake: AtomicBool,
    has_waiter: AtomicBool,
    waiter: ClaimCell<Option<(usize, FrameBox)>>,
    sink: Option<Arc<dyn FrameSink>>,
}

impl StreamTxBudget {
    /// Creates a per-stream TX budget capping unsent body bytes at `cap` with an optional wakeup
    /// `sink`.
    pub fn new(cap: usize, sink: Option<Arc<dyn FrameSink>>) -> Self {
        Self {
            cap,
            unsent_bytes: AtomicUsize::new(0),
            closed: AtomicBool::new(false),
            terminal_wake: AtomicBool::new(false),
            has_waiter: AtomicBool::new(false),
            waiter: ClaimCell::new(None),
            sink,
        }
    }

    /// Returns the configured byte cap.
    #[inline]
    pub const fn cap(&self) -> usize {
        self.cap
    }

    /// Returns the number of currently reserved unsent bytes.
    #[inline]
    pub fn unsent_bytes(&self) -> usize {
        self.unsent_bytes.load(Ordering::Acquire)
    }

    /// Returns `true` once [`close`](Self::close) has been called.
    #[inline]
    pub fn is_closed(&self) -> bool {
        self.closed.load(Ordering::Acquire)
    }

    /// Atomically reserves `bytes` if `unsent + bytes <= cap` and the budget is open.
    pub fn try_reserve(&self, bytes: usize) -> ReserveOutcome {
        if self.closed.load(Ordering::Acquire) {
            return ReserveOutcome::Closed;
        }
        if bytes == 0 {
            return ReserveOutcome::Reserved;
        }
        let mut cur = self.unsent_bytes.load(Ordering::Acquire);
        loop {
            let Some(next) = cur.checked_add(bytes) else {
                return ReserveOutcome::Full;
            };
            if next > self.cap {
                return ReserveOutcome::Full;
            }
            match self.unsent_bytes.compare_exchange_weak(
                cur,
                next,
                Ordering::SeqCst,
                Ordering::Acquire,
            ) {
                Ok(_) => break,
                Err(actual) => cur = actual,
            }
        }
        // Pairs with `close()` storing `closed = true` then `unsent_bytes = 0` (`SeqCst`).
        if self.closed.load(Ordering::SeqCst) {
            self.unsent_bytes.store(0, Ordering::Release);
            return ReserveOutcome::Closed;
        }
        ReserveOutcome::Reserved
    }

    /// Releases `bytes` of unsent budget (saturating at 0) and wakes a parked `on_writable`
    /// waiter if free capacity now meets its threshold.
    pub fn release(&self, bytes: usize) -> usize {
        if bytes == 0 {
            return self.unsent_bytes.load(Ordering::Acquire);
        }
        let mut cur = self.unsent_bytes.load(Ordering::Acquire);
        let new_val = loop {
            let next = cur.saturating_sub(bytes);
            if next == cur {
                fence(Ordering::SeqCst);
                break cur;
            }
            match self.unsent_bytes.compare_exchange_weak(
                cur,
                next,
                Ordering::SeqCst,
                Ordering::Acquire,
            ) {
                Ok(_) => break next,
                Err(actual) => cur = actual,
            }
        };
        if self.has_waiter.load(Ordering::SeqCst) {
            self.wake_waiter();
        }
        new_val
    }

    /// Marks the budget closed, clears remaining unsent bytes, and wakes any parked `on_writable`
    /// waiter so callers never hang on stream teardown. Idempotent.
    pub fn close(&self) {
        self.closed.store(true, Ordering::SeqCst);
        self.unsent_bytes.store(0, Ordering::SeqCst);
        self.terminal_wake.store(true, Ordering::SeqCst);
        if self.has_waiter.load(Ordering::SeqCst) {
            self.wake_waiter();
        }
    }

    /// Registers a re-armable writability wakeup frame fired when at least `min_free_bytes` are
    /// free (`cap - unsent >= min_free_bytes`), or when closed/canceled.
    ///
    /// Only the stream's own sender arms its waiter slot, so a caller that never arms twice never
    /// sees the waiter-slot contention refusal.
    ///
    /// Returns `Err(frame)` untouched if `min_free_bytes > cap`, if no wakeup sink is configured,
    /// if the waiter slot is contended while not yet writable, or if immediate dispatch to the
    /// sink is refused.
    pub fn on_writable(
        &self,
        min_free_bytes: usize,
        is_terminal: impl Fn() -> bool,
        frame: FrameBox,
    ) -> Result<(), FrameBox> {
        if min_free_bytes > self.cap || self.sink.is_none() {
            return Err(frame);
        }
        let target = self.cap - min_free_bytes;
        if is_terminal()
            || self.closed.load(Ordering::Acquire)
            || self.terminal_wake.load(Ordering::Acquire)
            || self.unsent_bytes.load(Ordering::Acquire) <= target
        {
            return self.dispatch(frame);
        }

        let Some(mut guard) = self.waiter.try_claim() else {
            if is_terminal() || self.is_eligible(target) {
                return self.dispatch(frame);
            }
            return Err(frame);
        };
        let prev = guard.replace((target, frame));
        self.has_waiter.store(true, Ordering::Release);
        // Dekker handoff: pairs with `release()`, `close()`, and `wake_waiter_unconditional()` so
        // no waiter is stranded.
        guard.release_seq_cst();
        drop(prev);

        if is_terminal() || self.is_eligible(target) {
            return self.try_wake_after_park(&is_terminal);
        }
        Ok(())
    }

    #[inline]
    fn is_eligible(&self, target: usize) -> bool {
        self.closed.load(Ordering::SeqCst)
            || self.terminal_wake.load(Ordering::SeqCst)
            || self.unsent_bytes.load(Ordering::SeqCst) <= target
    }

    fn dispatch(&self, frame: FrameBox) -> Result<(), FrameBox> {
        let Some(sink) = &self.sink else {
            return Err(frame);
        };
        sink.offer(frame)
    }

    fn try_wake_after_park(&self, is_terminal: &impl Fn() -> bool) -> Result<(), FrameBox> {
        loop {
            let Some(mut guard) = self.waiter.try_claim() else {
                return Ok(());
            };
            let Some((stored_target, _)) = guard.as_ref() else {
                return Ok(());
            };
            let stored_target = *stored_target;
            if is_terminal() || self.is_eligible(stored_target) {
                let taken = guard.take();
                self.has_waiter.store(false, Ordering::Release);
                guard.release_seq_cst();
                if let Some((_, queued)) = taken {
                    return self.dispatch(queued);
                }
                return Ok(());
            }
            guard.release_seq_cst();
            if !(is_terminal() || self.is_eligible(stored_target)) {
                return Ok(());
            }
        }
    }

    fn wake_waiter(&self) {
        let to_dispatch = loop {
            let Some(mut guard) = self.waiter.try_claim() else {
                return;
            };
            let Some((target, _)) = guard.as_ref() else {
                return;
            };
            let target = *target;
            if self.is_eligible(target) {
                let taken = guard.take();
                self.has_waiter.store(false, Ordering::Release);
                guard.release_seq_cst();
                break taken.map(|(_, frame)| frame);
            }
            guard.release_seq_cst();
            if !self.is_eligible(target) {
                return;
            }
        };
        if let Some(frame) = to_dispatch {
            let _ = self.dispatch(frame);
        }
    }

    fn wake_waiter_unconditional(&self) {
        self.terminal_wake.store(true, Ordering::SeqCst);
        if self.has_waiter.load(Ordering::SeqCst) {
            self.wake_waiter();
        }
    }
}

impl fmt::Debug for StreamTxBudget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StreamTxBudget")
            .field("cap", &self.cap)
            .field("unsent_bytes", &self.unsent_bytes())
            .field("closed", &self.is_closed())
            .finish()
    }
}

const RESPONDER_PENDING: u8 = 0;
const RESPONDER_STREAM_OPENED: u8 = 1;
const RESPONDER_RESPONDED: u8 = 2;
const RESPONDER_FAILED: u8 = 3;
const RESPONDER_DETACHED: u8 = 4;
const RESPONDER_SENDING: u8 = 5;

#[derive(Clone)]
struct ResponderCore {
    token: StreamToken,
    method: CommunicationMethod,
    outbound: Producer<OutboundCmd, Multi>,
    control_inbox: Producer<ControlEvent, Multi>,
    wake: Option<Arc<dyn ShardWake>>,
    cancel: CancelHandle,
    drain: DrainHandle,
    peer_eof: PeerEofHandle,
    tx_budget: Option<Arc<StreamTxBudget>>,
    state: Arc<AtomicU8>,
}

impl ResponderCore {
    #[inline]
    fn has_responded(&self) -> bool {
        matches!(
            self.state.load(Ordering::Acquire),
            RESPONDER_STREAM_OPENED | RESPONDER_RESPONDED | RESPONDER_FAILED
        )
    }

    #[allow(
        clippy::result_large_err,
        reason = "returns caller head and body by value without heap allocation on refusal"
    )]
    fn respond_from(
        &self,
        expected_state: u8,
        head: ResponseHead,
        body: PieceChain,
    ) -> Result<(), Refused<(ResponseHead, PieceChain)>> {
        if self.cancel.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, (head, body)));
        }
        if self
            .state
            .compare_exchange(
                expected_state,
                RESPONDER_SENDING,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_err()
        {
            return Err(Refused::new(RefuseReason::InvalidState, (head, body)));
        }

        let cmd = OutboundCmd::Respond {
            token: self.token,
            head,
            body,
            end_stream: true,
        };
        if let Err(OutboundCmd::Respond { head, body, .. }) = enqueue(&self.outbound, cmd) {
            let _ = self.state.compare_exchange(
                RESPONDER_SENDING,
                expected_state,
                Ordering::AcqRel,
                Ordering::Acquire,
            );
            return Err(Refused::new(RefuseReason::QueueFull, (head, body)));
        }
        let _ = self.state.compare_exchange(
            RESPONDER_SENDING,
            RESPONDER_RESPONDED,
            Ordering::AcqRel,
            Ordering::Acquire,
        );
        self.notify_wake();
        Ok(())
    }

    fn open_stream_from(
        &self,
        expected_state: u8,
        head: ResponseHead,
    ) -> Result<ServerStreamSender, Refused<ResponseHead>> {
        if !self.method.is_server_streaming() {
            return Err(Refused::new(RefuseReason::InvalidState, head));
        }
        if self.cancel.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, head));
        }
        if self
            .state
            .compare_exchange(
                expected_state,
                RESPONDER_STREAM_OPENED,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_err()
        {
            return Err(Refused::new(RefuseReason::InvalidState, head));
        }

        let cmd = OutboundCmd::OpenStream {
            token: self.token,
            head,
        };
        if let Err(OutboundCmd::OpenStream { head, .. }) = enqueue(&self.outbound, cmd) {
            let _ = self.state.compare_exchange(
                RESPONDER_STREAM_OPENED,
                expected_state,
                Ordering::AcqRel,
                Ordering::Acquire,
            );
            return Err(Refused::new(RefuseReason::QueueFull, head));
        }
        self.notify_wake();
        Ok(ServerStreamSender {
            token: self.token,
            outbound: self.outbound.clone(),
            wake: self.wake.clone(),
            cancel: self.cancel.clone(),
            drain: self.drain.clone(),
            peer_eof: self.peer_eof.clone(),
            tx_budget: self.tx_budget.clone(),
            closed: Arc::new(AtomicBool::new(false)),
        })
    }

    #[allow(
        clippy::result_large_err,
        reason = "returns caller headers and body by value without heap allocation on refusal"
    )]
    fn send_error_from(
        &self,
        expected_state: u8,
        status: u16,
        origin: ServerErrorOrigin,
        headers: HeaderList,
        body: PieceChain,
    ) -> Result<(), Refused<(HeaderList, PieceChain)>> {
        if self.cancel.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, (headers, body)));
        }
        if self
            .state
            .compare_exchange(
                expected_state,
                RESPONDER_SENDING,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_err()
        {
            return Err(Refused::new(RefuseReason::InvalidState, (headers, body)));
        }

        let cmd = OutboundCmd::SendError {
            token: self.token,
            status,
            origin,
            headers,
            body,
        };
        if let Err(OutboundCmd::SendError { headers, body, .. }) = enqueue(&self.outbound, cmd) {
            let _ = self.state.compare_exchange(
                RESPONDER_SENDING,
                expected_state,
                Ordering::AcqRel,
                Ordering::Acquire,
            );
            return Err(Refused::new(RefuseReason::QueueFull, (headers, body)));
        }
        let _ = self.state.compare_exchange(
            RESPONDER_SENDING,
            RESPONDER_RESPONDED,
            Ordering::AcqRel,
            Ordering::Acquire,
        );
        self.notify_wake();
        Ok(())
    }

    #[inline]
    fn notify_wake(&self) {
        if let Some(wake) = &self.wake {
            wake.wake();
        }
    }
}

/// Per-stream server response handle passed into [`HttpService::execute_frame`].
///
/// Enqueues responses onto the shard's [`OutboundCmd`] queue without locking, or yields a
/// single-owner [`DetachedResponder`] via [`ServerResponder::take`] for asynchronous lattice
/// completion. Any refusal returns the caller's [`ResponseHead`], [`HeaderList`], and
/// [`PieceChain`] untouched and leaves responder state unchanged so the caller can decide whether
/// to retry or abort.
pub struct ServerResponder {
    core: ResponderCore,
    stream_state: Option<Arc<StateSlot>>,
    conn_info: Option<Arc<ConnInfoLink>>,
}

impl ServerResponder {
    /// Constructs a new [`ServerResponder`] sharing `state` across all frames of one stream.
    ///
    /// Caller responses go through `outbound`, while frame failure signals route through
    /// non-refusable `control_inbox` so failures are never silently dropped when `outbound` is full.
    #[allow(
        clippy::too_many_arguments,
        reason = "responder binds per-stream handles at frame dispatch without heap allocation"
    )]
    pub fn new(
        token: StreamToken,
        method: CommunicationMethod,
        outbound: Producer<OutboundCmd, Multi>,
        control_inbox: Producer<ControlEvent, Multi>,
        wake: Option<Arc<dyn ShardWake>>,
        cancel: CancelHandle,
        drain: DrainHandle,
        state: Arc<AtomicU8>,
    ) -> Self {
        Self {
            core: ResponderCore {
                token,
                method,
                outbound,
                control_inbox,
                wake,
                cancel,
                drain,
                peer_eof: PeerEofHandle::new(None),
                tx_budget: None,
                state,
            },
            stream_state: None,
            conn_info: None,
        }
    }

    /// Attaches a [`PeerEofHandle`] to this responder and any [`DetachedResponder`] or
    /// [`ServerStreamSender`] derived from it.
    #[inline]
    pub fn with_peer_eof(mut self, peer_eof: PeerEofHandle) -> Self {
        self.core.peer_eof = peer_eof;
        self
    }

    /// Attaches a per-stream [`StreamTxBudget`] to this responder and any [`DetachedResponder`] or
    /// [`ServerStreamSender`] derived from it.
    ///
    /// Binds `tx_budget` once to the responder's [`CancelHandle`], so distinct [`StreamTxBudget`]
    /// instances require distinct [`CancelHandle`]s. Re-attaching the same budget to the same
    /// handle is allowed.
    #[inline]
    pub fn with_tx_budget(mut self, tx_budget: Option<Arc<StreamTxBudget>>) -> Self {
        if let Some(budget) = &tx_budget {
            self.core.cancel.attach_tx_budget(budget);
        }
        self.core.tx_budget = tx_budget;
        self
    }

    /// Attaches the stream's [`StreamState`] slot; this responder, not its detached handles, holds
    /// it, so the value is released with the frame.
    #[inline]
    pub(crate) fn with_stream_slot(mut self, slot: Option<Arc<StateSlot>>) -> Self {
        self.stream_state = slot;
        self
    }

    /// Attaches the link to the connection's info readout.
    #[inline]
    pub(crate) fn with_conn_info_link(mut self, link: Arc<ConnInfoLink>) -> Self {
        self.conn_info = Some(link);
        self
    }

    /// A clonable readout of the kernel state of the TCP connection this stream runs on, or
    /// `None` on a connection that has none (HTTP/3).
    pub fn conn_info(&self) -> Option<ConnInfoHandle> {
        let link = self.conn_info.as_ref()?;
        let wake = self.core.wake.as_ref()?;
        Some(ConnInfoHandle::new(Arc::clone(link), Arc::clone(wake)))
    }

    /// Runs `f` on this stream's [`StreamState`] as a `T`, without waiting.
    ///
    /// The state is the value [`HttpService::open_stream_state`] returned when the stream opened.
    /// It is never seen by another stream's frames. Frames of an ordered stream run one after
    /// another, so the access never reports [`StateAccessError::Busy`] there; a frame of an
    /// unordered stream that finds the state in use by another frame gets `Busy` and `f` does not
    /// run. Not callable after the frame returns: keep what you need from `f`.
    pub fn with_state<T: Any, R>(
        &self,
        f: impl FnOnce(&mut T) -> R,
    ) -> Result<R, StateAccessError> {
        with_slot(self.stream_state.as_ref(), f)
    }

    /// Creates an initial shared responder state (`Pending`) for a new stream.
    #[inline]
    pub fn new_shared_state() -> Arc<AtomicU8> {
        Arc::new(AtomicU8::new(RESPONDER_PENDING))
    }

    /// Returns this stream's [`StreamToken`].
    #[inline]
    pub const fn token(&self) -> StreamToken {
        self.core.token
    }

    /// Returns this stream's [`CommunicationMethod`].
    #[inline]
    pub const fn method(&self) -> CommunicationMethod {
        self.core.method
    }

    /// Returns `true` when the peer canceled/reset the stream or forced stop escalated.
    #[inline]
    pub fn is_canceled(&self) -> bool {
        self.core.cancel.is_canceled()
    }

    /// Returns `true` when graceful server drain is in progress.
    #[inline]
    pub fn is_draining(&self) -> bool {
        self.core.drain.is_draining()
    }

    /// Returns `true` when the peer has half-closed its write side (EOF).
    #[inline]
    pub fn is_peer_eof(&self) -> bool {
        self.core.peer_eof.is_peer_eof()
    }

    /// Clones this stream's [`CancelHandle`].
    #[inline]
    pub fn cancel_handle(&self) -> CancelHandle {
        self.core.cancel.clone()
    }

    /// Clones this stream's [`DrainHandle`].
    #[inline]
    pub fn drain_handle(&self) -> DrainHandle {
        self.core.drain.clone()
    }

    /// Clones this stream's [`PeerEofHandle`].
    #[inline]
    pub fn peer_eof_handle(&self) -> PeerEofHandle {
        self.core.peer_eof.clone()
    }

    /// Registers a one-shot wakeup frame fired on cancellation.
    pub fn on_cancel(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.core.cancel.on_cancel(frame)
    }

    /// Registers a one-shot wakeup frame fired when graceful server drain begins.
    pub fn on_drain(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.core.drain.on_drain(frame)
    }

    /// Registers a one-shot wakeup frame fired when peer EOF is observed.
    pub fn on_peer_eof(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.core.peer_eof.on_peer_eof(frame)
    }

    /// Returns `true` if a response, stream head, or failure has already been committed.
    #[inline]
    pub fn has_responded(&self) -> bool {
        self.core.has_responded()
    }

    /// Returns `true` if a [`DetachedResponder`] currently owns the unanswered reply obligation.
    #[inline]
    pub fn is_detached(&self) -> bool {
        self.core.state.load(Ordering::Acquire) == RESPONDER_DETACHED
    }

    #[inline]
    fn is_pending(&self) -> bool {
        self.core.state.load(Ordering::Acquire) == RESPONDER_PENDING
    }

    /// Detaches a single-owner [`DetachedResponder`] that may outlive
    /// [`HttpService::execute_frame`].
    ///
    /// Succeeds at most once per stream while unanswered and uncanceled; returns `None` if already
    /// detached, already responded/opened/failed, or canceled.
    pub fn take(&mut self) -> Option<DetachedResponder> {
        if self.is_canceled() {
            return None;
        }
        self.core
            .state
            .compare_exchange(
                RESPONDER_PENDING,
                RESPONDER_DETACHED,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .ok()?;
        Some(DetachedResponder {
            core: self.core.clone(),
        })
    }

    /// Sends a complete response head and body and finishes the response stream (`end_stream = true`)
    /// across any [`CommunicationMethod`].
    ///
    /// On refusal (canceled, detached, or already responded), returns
    /// `(head, body)` untouched.
    #[allow(
        clippy::result_large_err,
        reason = "returns caller head and body by value without heap allocation on refusal"
    )]
    pub fn respond(
        &mut self,
        head: ResponseHead,
        body: PieceChain,
    ) -> Result<(), Refused<(ResponseHead, PieceChain)>> {
        self.core.respond_from(RESPONDER_PENDING, head, body)
    }

    /// Opens a server-streaming response head (`ServerStream` or `Bidi`) and returns a
    /// [`ServerStreamSender`] for sending incremental pieces and trailers.
    ///
    /// On refusal (wrong communication method, canceled, detached, already responded, or queue
    /// full), returns `head` untouched.
    pub fn open_stream(
        &mut self,
        head: ResponseHead,
    ) -> Result<ServerStreamSender, Refused<ResponseHead>> {
        self.core.open_stream_from(RESPONDER_PENDING, head)
    }

    /// Closes the connection this stream belongs to, as [`ServerStreamSender::close_connection`]
    /// does; the stream need not have responded.
    #[inline]
    pub fn close_connection(&self) -> Result<(), RefuseReason> {
        let cmd = OutboundCmd::CloseConnection {
            token: self.core.token,
        };
        enqueue_conn_cmd(&self.core.outbound, cmd, self.core.wake.as_ref())
    }

    /// Aborts the connection this stream belongs to, as [`ServerStreamSender::abort_connection`]
    /// does.
    #[inline]
    pub fn abort_connection(&self) -> Result<(), RefuseReason> {
        let cmd = OutboundCmd::AbortConnection {
            token: self.core.token,
        };
        enqueue_conn_cmd(&self.core.outbound, cmd, self.core.wake.as_ref())
    }

    /// Sends an explicit error response. On refusal, returns `(headers, body)` untouched.
    #[allow(
        clippy::result_large_err,
        reason = "returns caller headers and body by value without heap allocation on refusal"
    )]
    pub fn send_error(
        &mut self,
        status: u16,
        origin: ServerErrorOrigin,
        headers: HeaderList,
        body: PieceChain,
    ) -> Result<(), Refused<(HeaderList, PieceChain)>> {
        self.core
            .send_error_from(RESPONDER_PENDING, status, origin, headers, body)
    }

    /// Invoked from [`HttpFrame::do_finally_with_error`] when frame execution fails or panics.
    ///
    /// Transitions pending, detached, or open-stream state to failed and pushes
    /// [`ControlEvent::FailFromFrame`] into the shard's non-refusable `ControlInbox`, returning
    /// `true` when this call won the transition.
    #[cold]
    #[inline(never)]
    pub fn fail_from_frame(&mut self, _error: &FrameError) -> bool {
        let mut prev = self.core.state.load(Ordering::Acquire);
        loop {
            if prev == RESPONDER_RESPONDED || prev == RESPONDER_FAILED {
                return false;
            }
            match self.core.state.compare_exchange_weak(
                prev,
                RESPONDER_FAILED,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => break,
                Err(actual) => prev = actual,
            }
        }
        // `ControlInbox` is an unbounded pooled MPSC queue; failure notification never refuses.
        let _ = self.core.control_inbox.offer(ControlEvent::FailFromFrame {
            token: self.core.token,
            origin: ServerErrorOrigin::HandlerFailed,
        });
        self.core.notify_wake();
        true
    }

    /// Automatically enqueues a non-refusable [`ControlEvent::FailFromFrame`] with
    /// [`ServerErrorOrigin::ResponderDropped`] if a terminal `SingleResponse`, `ClientStream`,
    /// `ServerStream`, or ordered `Bidi` frame finished alive without opening a stream, sending,
    /// or detaching a response.
    #[cold]
    #[inline(never)]
    fn auto_error_if_unanswered(&mut self) -> bool {
        if self
            .core
            .state
            .compare_exchange(
                RESPONDER_PENDING,
                RESPONDER_FAILED,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_err()
        {
            return false;
        }
        let _ = self.core.control_inbox.offer(ControlEvent::FailFromFrame {
            token: self.core.token,
            origin: ServerErrorOrigin::ResponderDropped,
        });
        self.core.notify_wake();
        true
    }
}

impl fmt::Debug for ServerResponder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ServerResponder")
            .field("token", &self.core.token)
            .field("method", &self.core.method)
            .field("state", &self.core.state.load(Ordering::Relaxed))
            .field("canceled", &self.is_canceled())
            .field("draining", &self.is_draining())
            .field("peer_eof", &self.is_peer_eof())
            .finish()
    }
}

/// Single-owner responder handle detached via [`ServerResponder::take`] (`Send + Sync`, `!Clone`).
///
/// Moves response ownership to downstream lattice frames after [`HttpService::execute_frame`]
/// returns. Dropping an unanswered, uncanceled `DetachedResponder` emits
/// [`ServerErrorOrigin::ResponderDropped`] across every [`CommunicationMethod`].
pub struct DetachedResponder {
    core: ResponderCore,
}

impl DetachedResponder {
    /// Returns this stream's [`StreamToken`].
    #[inline]
    pub const fn token(&self) -> StreamToken {
        self.core.token
    }

    /// Returns this stream's [`CommunicationMethod`].
    #[inline]
    pub const fn method(&self) -> CommunicationMethod {
        self.core.method
    }

    /// Returns `true` when the peer canceled/reset the stream or forced stop escalated.
    #[inline]
    pub fn is_canceled(&self) -> bool {
        self.core.cancel.is_canceled()
    }

    /// Returns `true` when graceful server drain is in progress.
    #[inline]
    pub fn is_draining(&self) -> bool {
        self.core.drain.is_draining()
    }

    /// Returns `true` when the peer has half-closed its write side (EOF).
    #[inline]
    pub fn is_peer_eof(&self) -> bool {
        self.core.peer_eof.is_peer_eof()
    }

    /// Clones this stream's [`CancelHandle`].
    #[inline]
    pub fn cancel_handle(&self) -> CancelHandle {
        self.core.cancel.clone()
    }

    /// Clones this stream's [`DrainHandle`].
    #[inline]
    pub fn drain_handle(&self) -> DrainHandle {
        self.core.drain.clone()
    }

    /// Clones this stream's [`PeerEofHandle`].
    #[inline]
    pub fn peer_eof_handle(&self) -> PeerEofHandle {
        self.core.peer_eof.clone()
    }

    /// Registers a one-shot wakeup frame fired on cancellation.
    pub fn on_cancel(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.core.cancel.on_cancel(frame)
    }

    /// Registers a one-shot wakeup frame fired when graceful server drain begins.
    pub fn on_drain(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.core.drain.on_drain(frame)
    }

    /// Registers a one-shot wakeup frame fired when peer EOF is observed.
    pub fn on_peer_eof(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.core.peer_eof.on_peer_eof(frame)
    }

    /// Returns `true` if a response, stream head, or failure has already been committed.
    #[inline]
    pub fn has_responded(&self) -> bool {
        self.core.has_responded()
    }

    /// Sends a complete response head and body and finishes the response stream (`end_stream = true`)
    /// across any [`CommunicationMethod`].
    ///
    /// On refusal (canceled, or already responded/failed), returns
    /// `(head, body)` untouched.
    #[allow(
        clippy::result_large_err,
        reason = "returns caller head and body by value without heap allocation on refusal"
    )]
    pub fn respond(
        &mut self,
        head: ResponseHead,
        body: PieceChain,
    ) -> Result<(), Refused<(ResponseHead, PieceChain)>> {
        self.core.respond_from(RESPONDER_DETACHED, head, body)
    }

    /// Opens a server-streaming response head (`ServerStream` or `Bidi`) and returns a
    /// [`ServerStreamSender`] for sending incremental pieces and trailers.
    ///
    /// On refusal (wrong communication method, canceled, or already responded/failed),
    /// returns `head` untouched and preserves `DetachedResponder` state when the queue is full.
    pub fn open_stream(
        &mut self,
        head: ResponseHead,
    ) -> Result<ServerStreamSender, Refused<ResponseHead>> {
        self.core.open_stream_from(RESPONDER_DETACHED, head)
    }

    /// Closes the connection this stream belongs to, as [`ServerStreamSender::close_connection`]
    /// does; the stream need not have responded.
    #[inline]
    pub fn close_connection(&self) -> Result<(), RefuseReason> {
        let cmd = OutboundCmd::CloseConnection {
            token: self.core.token,
        };
        enqueue_conn_cmd(&self.core.outbound, cmd, self.core.wake.as_ref())
    }

    /// Aborts the connection this stream belongs to, as [`ServerStreamSender::abort_connection`]
    /// does.
    #[inline]
    pub fn abort_connection(&self) -> Result<(), RefuseReason> {
        let cmd = OutboundCmd::AbortConnection {
            token: self.core.token,
        };
        enqueue_conn_cmd(&self.core.outbound, cmd, self.core.wake.as_ref())
    }

    /// Sends an explicit error response. On refusal, returns `(headers, body)` untouched.
    #[allow(
        clippy::result_large_err,
        reason = "returns caller headers and body by value without heap allocation on refusal"
    )]
    pub fn send_error(
        &mut self,
        status: u16,
        origin: ServerErrorOrigin,
        headers: HeaderList,
        body: PieceChain,
    ) -> Result<(), Refused<(HeaderList, PieceChain)>> {
        self.core
            .send_error_from(RESPONDER_DETACHED, status, origin, headers, body)
    }

    #[cold]
    #[inline(never)]
    fn fail_on_unanswered_drop(&mut self) {
        if self
            .core
            .state
            .compare_exchange(
                RESPONDER_DETACHED,
                RESPONDER_FAILED,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_err()
        {
            return;
        }
        let _ = self.core.control_inbox.offer(ControlEvent::FailFromFrame {
            token: self.core.token,
            origin: ServerErrorOrigin::ResponderDropped,
        });
        self.core.notify_wake();
    }
}

impl Drop for DetachedResponder {
    fn drop(&mut self) {
        if self.core.state.load(Ordering::Acquire) != RESPONDER_DETACHED {
            return;
        }
        if self.is_canceled() {
            return;
        }
        self.fail_on_unanswered_drop();
    }
}

impl fmt::Debug for DetachedResponder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DetachedResponder")
            .field("token", &self.core.token)
            .field("method", &self.core.method)
            .field("state", &self.core.state.load(Ordering::Relaxed))
            .field("canceled", &self.is_canceled())
            .field("draining", &self.is_draining())
            .field("peer_eof", &self.is_peer_eof())
            .finish()
    }
}

const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<PeerEofHandle>();
    assert_send_sync::<StreamTxBudget>();
    assert_send_sync::<ServerResponder>();
    assert_send_sync::<DetachedResponder>();
    assert_send_sync::<ServerStreamSender>();
};

/// Outbound sender for an opened `ServerStream` or `Bidi` response stream.
pub struct ServerStreamSender {
    token: StreamToken,
    outbound: Producer<OutboundCmd, Multi>,
    wake: Option<Arc<dyn ShardWake>>,
    cancel: CancelHandle,
    drain: DrainHandle,
    peer_eof: PeerEofHandle,
    tx_budget: Option<Arc<StreamTxBudget>>,
    closed: Arc<AtomicBool>,
}

impl ServerStreamSender {
    /// Returns this stream's [`StreamToken`].
    #[inline]
    pub const fn token(&self) -> StreamToken {
        self.token
    }

    /// Returns `true` when the stream has been canceled.
    #[inline]
    pub fn is_canceled(&self) -> bool {
        self.cancel.is_canceled()
    }

    /// Returns `true` when graceful server drain is in progress.
    #[inline]
    pub fn is_draining(&self) -> bool {
        self.drain.is_draining()
    }

    /// Returns `true` when the peer has half-closed its write side (EOF).
    #[inline]
    pub fn is_peer_eof(&self) -> bool {
        self.peer_eof.is_peer_eof()
    }

    /// Clones this stream's [`CancelHandle`].
    #[inline]
    pub fn cancel_handle(&self) -> CancelHandle {
        self.cancel.clone()
    }

    /// Clones this stream's [`PeerEofHandle`].
    #[inline]
    pub fn peer_eof_handle(&self) -> PeerEofHandle {
        self.peer_eof.clone()
    }

    /// Registers a one-shot wakeup frame fired when peer EOF is observed.
    pub fn on_peer_eof(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.peer_eof.on_peer_eof(frame)
    }

    /// Returns the number of unsent body bytes currently buffered for this stream (`0` when no
    /// per-stream TX byte cap is configured).
    #[inline]
    pub fn unsent_bytes(&self) -> usize {
        self.tx_budget
            .as_ref()
            .map_or(0, |budget| budget.unsent_bytes())
    }

    /// Returns the configured per-stream unsent TX byte cap, or `None` when uncapped.
    #[inline]
    pub fn max_tx_bytes(&self) -> Option<usize> {
        self.tx_budget.as_ref().map(|budget| budget.cap())
    }

    /// Registers a re-armable wakeup frame fired once at least `min_free_bytes` of per-stream TX
    /// budget are free, or immediately if already writable, uncapped, closed, or canceled.
    ///
    /// Only the stream's own sender arms its waiter slot, so a caller that never arms twice never
    /// sees the waiter-slot contention refusal.
    ///
    /// Returns `Err(frame)` untouched if `max_tx_bytes()` is `Some(cap)` and
    /// `min_free_bytes > cap`, if no wakeup sink is attached, if the waiter slot is contended
    /// while not yet writable, or if immediate sink dispatch is refused.
    pub fn on_writable(&self, min_free_bytes: usize, frame: FrameBox) -> Result<(), FrameBox> {
        if let Some(budget) = &self.tx_budget {
            budget.on_writable(
                min_free_bytes,
                || self.is_canceled() || self.closed.load(Ordering::SeqCst),
                frame,
            )
        } else {
            let Some(sink) = self
                .cancel
                .inner
                .notify
                .sink()
                .or_else(|| self.drain.notify.sink())
                .or_else(|| self.peer_eof.notify.sink())
            else {
                return Err(frame);
            };
            sink.offer(frame)
        }
    }

    /// Enqueues response body `pieces` without blocking.
    ///
    /// Empty piece chains are a no-op returning `Ok(())`. On refusal (canceled, closed, a chain
    /// larger than `max_tx_bytes()` as [`RefuseReason::TooLarge`], or a budget that is full for
    /// now as [`RefuseReason::QueueFull`]), returns `pieces` untouched without mutating reserved
    /// byte counts. `TooLarge` never clears: retry with smaller pieces. `QueueFull` clears as the
    /// peer takes bytes: retry, or park with `on_writable`.
    pub fn send_pieces(&self, pieces: PieceChain) -> Result<(), Refused<PieceChain>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, pieces));
        }
        if self.closed.load(Ordering::Acquire) {
            return Err(Refused::new(RefuseReason::Closed, pieces));
        }
        if pieces.is_empty() {
            return Ok(());
        }
        let byte_len = pieces.len_bytes();
        if let Some(budget) = &self.tx_budget {
            if byte_len > budget.cap() && !budget.is_closed() {
                return Err(Refused::new(RefuseReason::TooLarge, pieces));
            }
            match budget.try_reserve(byte_len) {
                ReserveOutcome::Reserved => {}
                ReserveOutcome::Full => {
                    return Err(Refused::new(RefuseReason::QueueFull, pieces));
                }
                ReserveOutcome::Closed => {
                    return Err(Refused::new(RefuseReason::Closed, pieces));
                }
            }
        }
        if let Err(OutboundCmd::SendPieces { pieces, .. }) = enqueue(
            &self.outbound,
            OutboundCmd::SendPieces {
                token: self.token,
                pieces,
            },
        ) {
            if let Some(budget) = &self.tx_budget {
                budget.release(byte_len);
            }
            return Err(Refused::new(RefuseReason::QueueFull, pieces));
        }
        self.notify_wake();
        Ok(())
    }

    /// Closes the connection this stream belongs to, ending every stream on it.
    ///
    /// HTTP/1 waits for earlier pipeline responses and writes through this stream's queued
    /// response. A close command cannot change an already encoded head. Use
    /// [`ResponseHead::with_connection_close`] to guarantee `Connection: close`.
    ///
    /// HTTP/2 and HTTP/3 send `GOAWAY` and drain completed responses and this stream's queued
    /// data. HTTP/3 closes with `H3_NO_ERROR` after QUIC acknowledges the response.
    /// The transport then closes and frees the server's connection slot.
    /// Use [`abort_connection`](Self::abort_connection) for a peer that stopped reading.
    /// Each remaining stream's cancel handle fires and a client-streaming
    /// request still open receives [`ServerInbound::StreamAborted`] with
    /// [`StreamAbortReason::LocalCancel`]. Works whether or not this stream has responded or
    /// ended. `Ok` means the close was accepted; it does nothing when the connection is already
    /// closing or the peer is already gone, so asking twice is harmless. Refuses only with
    /// [`RefuseReason::QueueFull`] on a full caller-supplied queue. Thread safe.
    #[inline]
    pub fn close_connection(&self) -> Result<(), RefuseReason> {
        let cmd = OutboundCmd::CloseConnection { token: self.token };
        enqueue_conn_cmd(&self.outbound, cmd, self.wake.as_ref())
    }

    /// Closes the connection this stream belongs to at once, dropping unsent data and canceling
    /// every stream on it, so the connection slot is free whether or not the peer reads.
    ///
    /// Same acceptance rules as [`close_connection`](Self::close_connection). Thread safe.
    #[inline]
    pub fn abort_connection(&self) -> Result<(), RefuseReason> {
        let cmd = OutboundCmd::AbortConnection { token: self.token };
        enqueue_conn_cmd(&self.outbound, cmd, self.wake.as_ref())
    }

    /// Enqueues trailing headers and closes the outbound response stream.
    ///
    /// On refusal (canceled or already closed), returns `trailers` untouched.
    pub fn send_trailers(&self, trailers: HeaderList) -> Result<(), Refused<HeaderList>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, trailers));
        }
        if self.closed.swap(true, Ordering::SeqCst) {
            return Err(Refused::new(RefuseReason::Closed, trailers));
        }
        if let Err(OutboundCmd::SendTrailers { trailers, .. }) = enqueue(
            &self.outbound,
            OutboundCmd::SendTrailers {
                token: self.token,
                trailers,
            },
        ) {
            self.closed.store(false, Ordering::SeqCst);
            return Err(Refused::new(RefuseReason::QueueFull, trailers));
        }
        if let Some(budget) = &self.tx_budget {
            budget.wake_waiter_unconditional();
        }
        self.notify_wake();
        Ok(())
    }

    /// Completes the outbound response stream cleanly without trailers.
    ///
    /// On refusal (canceled or already closed), returns `self` untouched without mutating
    /// stream state.
    pub fn complete(self) -> Result<(), Refused<Self>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, self));
        }
        if self.closed.swap(true, Ordering::SeqCst) {
            return Err(Refused::new(RefuseReason::Closed, self));
        }
        if enqueue(&self.outbound, OutboundCmd::Complete { token: self.token }).is_err() {
            self.closed.store(false, Ordering::SeqCst);
            return Err(Refused::new(RefuseReason::QueueFull, self));
        }
        if let Some(budget) = &self.tx_budget {
            budget.wake_waiter_unconditional();
        }
        self.notify_wake();
        Ok(())
    }

    /// Aborts the outbound response stream with `error`.
    ///
    /// On refusal (already closed), returns `self` untouched.
    pub fn reset(self, error: ProtocolError) -> Result<(), Refused<Self>> {
        if self.closed.swap(true, Ordering::SeqCst) {
            return Err(Refused::new(RefuseReason::Closed, self));
        }
        if enqueue(
            &self.outbound,
            OutboundCmd::Reset {
                token: self.token,
                error,
            },
        )
        .is_err()
        {
            self.closed.store(false, Ordering::SeqCst);
            return Err(Refused::new(RefuseReason::QueueFull, self));
        }
        if let Some(budget) = &self.tx_budget {
            budget.wake_waiter_unconditional();
        }
        self.notify_wake();
        Ok(())
    }

    #[inline]
    fn notify_wake(&self) {
        if let Some(wake) = &self.wake {
            wake.wake();
        }
    }
}

impl fmt::Debug for ServerStreamSender {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ServerStreamSender")
            .field("token", &self.token)
            .field("closed", &self.closed.load(Ordering::Relaxed))
            .field("canceled", &self.is_canceled())
            .field("draining", &self.is_draining())
            .field("peer_eof", &self.is_peer_eof())
            .field("unsent_bytes", &self.unsent_bytes())
            .field("max_tx_bytes", &self.max_tx_bytes())
            .finish()
    }
}

/// Lock-free pending outbound byte budget shared between [`ClientStreamHandle`] and the client
/// actor draining `OutboundCmd::SendPieces`, with the same re-armable writability wakeup as the
/// server's per-stream budget.
pub struct PendingByteBudget {
    inner: StreamTxBudget,
}

impl PendingByteBudget {
    /// Creates a byte budget capping queued outbound pieces at `limit` bytes; `sink` receives
    /// the frames registered with [`ClientStreamHandle::on_writable`].
    pub fn new(limit: usize, sink: Option<Arc<dyn FrameSink>>) -> Self {
        Self {
            inner: StreamTxBudget::new(limit, sink),
        }
    }

    /// Returns the configured byte cap.
    #[inline]
    pub const fn limit(&self) -> usize {
        self.inner.cap()
    }

    /// Returns currently reserved pending bytes.
    #[inline]
    pub fn pending(&self) -> usize {
        self.inner.unsent_bytes()
    }

    /// Atomically reserves `bytes` if `pending + bytes <= limit` and the budget is open.
    #[inline]
    pub(crate) fn try_reserve(&self, bytes: usize) -> ReserveOutcome {
        self.inner.try_reserve(bytes)
    }

    /// Releases `bytes` after the owning actor drains them from the outbound queue, and wakes a
    /// parked `on_writable` frame if enough is free now.
    #[inline]
    pub fn release(&self, bytes: usize) {
        self.inner.release(bytes);
    }

    /// Closes the budget at the end of the call, waking any parked `on_writable` frame.
    #[inline]
    pub(crate) fn close(&self) {
        self.inner.close();
    }
}

impl fmt::Debug for PendingByteBudget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PendingByteBudget")
            .field("pending", &self.pending())
            .field("limit", &self.limit())
            .finish()
    }
}

/// Client-side handle for sending streaming request bodies (`ClientStream` and `Bidi`) and
/// canceling or aborting an in-flight call.
pub struct ClientStreamHandle {
    token: StreamToken,
    outbound: Producer<OutboundCmd, Multi>,
    wake: Option<Arc<dyn ShardWake>>,
    cancel: CancelHandle,
    half_closed: Arc<AtomicBool>,
    byte_budget: Option<Arc<PendingByteBudget>>,
    conn_info: Option<Arc<ConnInfoLink>>,
}

impl ClientStreamHandle {
    /// Constructs a new [`ClientStreamHandle`].
    pub fn new(
        token: StreamToken,
        outbound: Producer<OutboundCmd, Multi>,
        cancel: CancelHandle,
        wake: Option<Arc<dyn ShardWake>>,
    ) -> Self {
        Self {
            token,
            outbound,
            wake,
            cancel,
            half_closed: Arc::new(AtomicBool::new(false)),
            byte_budget: None,
            conn_info: None,
        }
    }

    /// Constructs a new [`ClientStreamHandle`] with an explicit pending outbound byte budget.
    pub fn with_byte_budget(
        token: StreamToken,
        outbound: Producer<OutboundCmd, Multi>,
        cancel: CancelHandle,
        wake: Option<Arc<dyn ShardWake>>,
        byte_budget: Arc<PendingByteBudget>,
    ) -> Self {
        Self {
            token,
            outbound,
            wake,
            cancel,
            half_closed: Arc::new(AtomicBool::new(false)),
            byte_budget: Some(byte_budget),
            conn_info: None,
        }
    }

    /// Attaches the link that the connection marks when it takes the call; `None` for a call
    /// that cannot run on a TCP connection.
    pub(crate) fn with_conn_info_link(mut self, link: Option<Arc<ConnInfoLink>>) -> Self {
        self.conn_info = link;
        self
    }

    /// A clonable readout of the kernel state of the TCP connection this stream's call runs on.
    ///
    /// `None` for a call that can only run on HTTP/3, which has no TCP connection. Until a
    /// connection takes the call, [`ConnInfoHandle::request`] reports
    /// [`ConnInfoError::NotConnected`](crate::conn_info::ConnInfoError::NotConnected); a call that
    /// falls back from HTTP/3 reports it for as long as it runs on HTTP/3.
    pub fn conn_info(&self) -> Option<ConnInfoHandle> {
        let link = self.conn_info.as_ref()?;
        let wake = self.wake.as_ref()?;
        Some(ConnInfoHandle::new(Arc::clone(link), Arc::clone(wake)))
    }

    /// Returns this stream's [`StreamToken`].
    #[inline]
    pub const fn token(&self) -> StreamToken {
        self.token
    }

    /// Returns a clonable [`CancelHandle`] sharing the call's `kill_switch` so callers can still
    /// cancel response reception after [`complete`](Self::complete) consumes this handle.
    #[inline]
    pub fn cancel_handle(&self) -> CancelHandle {
        self.cancel.clone()
    }

    /// Returns `true` when this stream has been canceled.
    #[inline]
    pub fn is_canceled(&self) -> bool {
        self.cancel.is_canceled()
    }

    /// Registers a re-armable wakeup frame fired once at least `min_free_bytes` of the call's
    /// pending byte budget are free, or immediately if already so, or when the call is canceled
    /// or aborted. A call that simply ends does not fire it; the response's last event is the
    /// signal there.
    ///
    /// Only the stream's own sender arms its waiter slot, so a caller that never arms twice never
    /// sees the waiter-slot contention refusal.
    ///
    /// Returns `Err(frame)` untouched if the handle has no byte budget, if `min_free_bytes`
    /// exceeds the budget's limit, if the budget has no wakeup sink, if the waiter slot is
    /// contended while not yet writable, or if immediate dispatch to the sink is refused.
    pub fn on_writable(&self, min_free_bytes: usize, frame: FrameBox) -> Result<(), FrameBox> {
        let Some(budget) = &self.byte_budget else {
            return Err(frame);
        };
        budget.inner.on_writable(
            min_free_bytes,
            || self.is_canceled() || self.half_closed.load(Ordering::SeqCst),
            frame,
        )
    }

    /// Enqueues request body `pieces` onto the outbound queue.
    ///
    /// Empty chains are a no-op returning `Ok(())`. On refusal (canceled, half-closed, a chain
    /// larger than the byte limit as [`RefuseReason::TooLarge`], or a pending byte budget that is
    /// full for now as [`RefuseReason::QueueFull`]), returns `pieces` untouched.
    pub fn send_pieces(&self, pieces: PieceChain) -> Result<(), Refused<PieceChain>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, pieces));
        }
        if self.half_closed.load(Ordering::Acquire) {
            return Err(Refused::new(RefuseReason::Closed, pieces));
        }
        if pieces.is_empty() {
            return Ok(());
        }
        let piece_bytes = pieces.len_bytes();
        if let Some(budget) = &self.byte_budget {
            if piece_bytes > budget.limit() && !budget.inner.is_closed() {
                return Err(Refused::new(RefuseReason::TooLarge, pieces));
            }
            match budget.try_reserve(piece_bytes) {
                ReserveOutcome::Reserved => {}
                ReserveOutcome::Full => {
                    return Err(Refused::new(RefuseReason::QueueFull, pieces));
                }
                ReserveOutcome::Closed => {
                    return Err(Refused::new(RefuseReason::Closed, pieces));
                }
            }
        }
        if let Err(OutboundCmd::SendPieces { pieces, .. }) = enqueue(
            &self.outbound,
            OutboundCmd::SendPieces {
                token: self.token,
                pieces,
            },
        ) {
            if let Some(budget) = &self.byte_budget {
                budget.release(piece_bytes);
            }
            return Err(Refused::new(RefuseReason::QueueFull, pieces));
        }
        self.notify_wake();
        Ok(())
    }

    /// Enqueues request trailing headers and half-closes the request stream.
    ///
    /// On refusal (canceled or already half-closed), returns `trailers` untouched.
    pub fn send_trailers(&self, trailers: HeaderList) -> Result<(), Refused<HeaderList>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, trailers));
        }
        if self.half_closed.swap(true, Ordering::AcqRel) {
            return Err(Refused::new(RefuseReason::Closed, trailers));
        }
        if let Err(OutboundCmd::SendTrailers { trailers, .. }) = enqueue(
            &self.outbound,
            OutboundCmd::SendTrailers {
                token: self.token,
                trailers,
            },
        ) {
            self.half_closed.store(false, Ordering::Release);
            return Err(Refused::new(RefuseReason::QueueFull, trailers));
        }
        self.notify_wake();
        Ok(())
    }

    /// Half-closes the outbound request stream cleanly without trailers.
    ///
    /// On refusal (canceled or already half-closed), returns `self`
    /// untouched without mutating stream state.
    pub fn complete(self) -> Result<(), Refused<Self>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, self));
        }
        if self.half_closed.swap(true, Ordering::AcqRel) {
            return Err(Refused::new(RefuseReason::Closed, self));
        }
        if enqueue(&self.outbound, OutboundCmd::Complete { token: self.token }).is_err() {
            self.half_closed.store(false, Ordering::Release);
            return Err(Refused::new(RefuseReason::QueueFull, self));
        }
        self.notify_wake();
        Ok(())
    }

    /// Cancels the stream immediately, setting the shared `kill_switch` and enqueuing a
    /// `Reset(Canceled)` command. Only the call that cancels the stream queues the reset; later
    /// calls do nothing.
    pub fn cancel(&self) {
        self.half_closed.store(true, Ordering::Release);
        if !self.cancel.cancel_first() {
            return;
        }
        if let Some(budget) = &self.byte_budget {
            budget.close();
        }
        // Best effort: a bounded caller-supplied queue that is full leaves the kill switch set,
        // which the connection acts on at its next turn.
        let _ = enqueue(
            &self.outbound,
            OutboundCmd::Reset {
                token: self.token,
                error: ProtocolError::Canceled,
            },
        );
        self.notify_wake();
    }

    /// Aborts the stream with an explicit [`StreamClientError`] and sets the shared `kill_switch`.
    ///
    /// On refusal (a caller-supplied bounded queue is full), returns `self` completely untouched
    /// without setting `half_closed` or tripping `kill_switch`.
    pub fn error(self, cause: StreamClientError) -> Result<(), Refused<Self>> {
        if enqueue(
            &self.outbound,
            OutboundCmd::Reset {
                token: self.token,
                error: cause.to_protocol_error(),
            },
        )
        .is_err()
        {
            return Err(Refused::new(RefuseReason::QueueFull, self));
        }
        self.half_closed.store(true, Ordering::Release);
        if let Some(budget) = &self.byte_budget {
            budget.close();
        }
        self.cancel.cancel();
        self.notify_wake();
        Ok(())
    }

    #[inline]
    fn notify_wake(&self) {
        if let Some(wake) = &self.wake {
            wake.wake();
        }
    }
}

impl fmt::Debug for ClientStreamHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientStreamHandle")
            .field("token", &self.token)
            .field("half_closed", &self.half_closed.load(Ordering::Relaxed))
            .field("canceled", &self.is_canceled())
            .finish()
    }
}

struct StreamSourceLocal {
    consumer: Consumer<FrameBox, Single, PointerSlot<FrameBox>>,
    peeked: Option<FrameBox>,
}

/// Dedicated per-stream [`LatticeSource`] for attaching a `ClientStream`, `ServerStream`, or
/// `Bidi` stream directly into a custom downstream lattice subgraph.
///
/// External producers enqueue ready frames via [`StreamSourceHandle::enqueue`]; lattice workers
/// drain frames through [`LatticeSource::request`] (banking unmet demand and waking the shard) or
/// [`LatticeSource::pull`] (synchronous fast path that never pushes and never banks demand).
pub struct StreamSourceHandle {
    token: StreamToken,
    downstream: DownstreamSlot,
    demand: AtomicU64,
    closed: AtomicBool,
    /// Offers entered and frames queued; the sign bit is set once the source has ended or been completed, for good.
    queued: ClosableCount,
    capacity: usize,
    producer: Producer<FrameBox, Multi, PointerSlot<FrameBox>>,
    local: SourceCell<StreamSourceLocal>,
    credit: Option<Arc<StreamCredit>>,
    wake: Option<Arc<dyn ShardWake>>,
}

impl StreamSourceHandle {
    /// Creates a bounded per-stream [`LatticeSource`] holding up to `queue_capacity` ready frames.
    pub fn new(
        token: StreamToken,
        queue_capacity: NonZeroUsize,
        credit: Option<Arc<StreamCredit>>,
        wake: Option<Arc<dyn ShardWake>>,
    ) -> Arc<Self> {
        let cap = queue_capacity.get();
        let (_, queue_producer, queue_consumer) =
            PointerMpscQueue::<FrameBox>::bounded_with_handles(cap);
        Arc::new(Self {
            token,
            downstream: DownstreamSlot::new(),
            demand: AtomicU64::new(0),
            closed: AtomicBool::new(false),
            queued: ClosableCount::new(),
            capacity: cap,
            producer: queue_producer,
            local: SourceCell::new(StreamSourceLocal {
                consumer: queue_consumer,
                peeked: None,
            }),
            credit,
            wake,
        })
    }

    /// Returns this stream's [`StreamToken`].
    #[inline]
    pub const fn token(&self) -> StreamToken {
        self.token
    }

    /// Returns `true` when the bounded ready queue currently has no free slots. During a drain it may read `true`
    /// until the drain's visit ends.
    #[inline]
    pub fn is_full(&self) -> bool {
        self.queued.count() as usize >= self.capacity
    }

    /// Returns `true` once the producer has called [`finish`](Self::finish) or
    /// [`complete`](LatticeSource::complete).
    #[inline]
    pub fn is_finished(&self) -> bool {
        self.closed.load(Ordering::Acquire) || self.downstream.is_complete()
    }

    /// Marks the producer side finished so no further frames may be enqueued, while continuing to
    /// drain all already-queued frames under downstream `request`/`pull` demand and signaling
    /// downstream completion only after the queue empties.
    pub fn finish(&self) {
        self.closed.store(true, Ordering::Release);
        fence(Ordering::SeqCst);
        self.deliver_ready();
    }

    /// Offers a ready [`FrameBox`] into the source's bounded queue without blocking, and delivers
    /// immediately if downstream already has banked demand (`SE-1`).
    ///
    /// Returns `Err(frame)` untouched when the bounded queue is full or the source is finished or
    /// complete. A frame accepted while the source finishes is delivered before it ends; an enqueue racing a forced
    /// [`complete`](LatticeSource::complete) may be accepted and stranded: it stays queued and never runs.
    #[inline]
    pub fn enqueue(&self, frame: FrameBox) -> Result<(), FrameBox> {
        if self.closed.load(Ordering::Acquire) || self.downstream.is_complete() {
            return Err(frame);
        }
        self.offer_counted(frame)?;
        // Dekker `SeqCst` fence pairing with `deliver_ready()`'s `release_seq_cst()` so a
        // concurrent `request(n)` and `enqueue()` can never strand a ready frame.
        fence(Ordering::SeqCst);
        if self.demand.load(Ordering::SeqCst) > 0 {
            self.deliver_ready();
        }
        Ok(())
    }

    /// Offers the final [`FrameBox`] into the bounded queue and marks the producer side finished
    /// before delivering (`SE-1`).
    ///
    /// Returns `Err(frame)` untouched without marking the source finished when the bounded queue
    /// is full or the source is already finished or complete.
    #[inline]
    pub fn enqueue_final(&self, frame: FrameBox) -> Result<(), FrameBox> {
        if self.closed.load(Ordering::Acquire) || self.downstream.is_complete() {
            return Err(frame);
        }
        self.offer_counted(frame)?;
        self.closed.store(true, Ordering::Release);
        fence(Ordering::SeqCst);
        let _ = self.deliver_ready();
        Ok(())
    }

    /// Counts the offer in and queues `frame`, or hands it back untouched when the source has ended or the queue is
    /// full. An offer counted in before the source ends is delivered first; one after is refused.
    fn offer_counted(&self, frame: FrameBox) -> Result<(), FrameBox> {
        if !self.queued.enter() {
            return Err(frame);
        }
        let entered = Leaving::new(&self.queued);
        entered.add(1);
        match self.producer.offer(frame) {
            Ok(()) => {
                entered.keep();
                Ok(())
            }
            Err(frame) => {
                drop(entered);
                self.end_after_refusal();
                Err(frame)
            }
        }
    }

    /// Ends the source if a `finish` that ran while a refused offer was entering left the end to it: that `finish`
    /// saw the offer's entry and could not end the source.
    fn end_after_refusal(&self) {
        fence(Ordering::SeqCst);
        if self.closed.load(Ordering::SeqCst) {
            self.deliver_ready();
        }
    }

    /// Returns the currently banked frame demand requested by downstream.
    #[inline]
    pub fn banked_demand(&self) -> u64 {
        self.demand.load(Ordering::Acquire)
    }

    /// Returns the optional [`StreamCredit`] attached to this stream source.
    #[inline]
    pub fn credit(&self) -> Option<&Arc<StreamCredit>> {
        self.credit.as_ref()
    }

    /// Drains ready frames up to banked demand into the attached downstream receiver, and
    /// completes downstream once the producer finished and every queued frame has been drained.
    ///
    /// Returns the number of frames delivered to downstream.
    fn deliver_ready(&self) -> usize {
        let mut total_delivered = 0usize;
        loop {
            let Some(mut local) = self.local.try_enter() else {
                break;
            };
            let removed = Leaving::new(&self.queued);
            if let Some(downstream) = self.downstream.fast_receiver() {
                loop {
                    let current = self.demand.load(Ordering::Acquire);
                    if current == 0 || self.downstream.is_complete() {
                        break;
                    }
                    let next = local.peeked.take().or_else(|| local.consumer.poll());
                    let Some(frame) = next else {
                        break;
                    };
                    removed.add(1);
                    if current != u64::MAX {
                        let _ = self
                            .demand
                            .try_update(Ordering::AcqRel, Ordering::Acquire, |d| {
                                Some(if d == u64::MAX {
                                    u64::MAX
                                } else {
                                    d.saturating_sub(1)
                                })
                            });
                    }
                    downstream.push(frame);
                    total_delivered += 1;
                }
            }
            removed.leave_now();
            let drained_empty = local.peeked.is_none() && local.consumer.is_empty();
            if self.closed.load(Ordering::Acquire) && drained_empty && self.queued.close_if_empty()
            {
                self.downstream.complete_and_fire();
            }
            let has_peeked = local.peeked.is_some();
            // Release guard with SeqCst fence (Dekker pattern): if another thread offered a frame,
            // banked demand, or marked `closed` right before release, re-enter so nothing stalls.
            local.release_seq_cst();
            if self.downstream.is_complete() {
                break;
            }
            let has_queued = has_peeked || !self.producer.is_empty();
            let should_finish = self.closed.load(Ordering::SeqCst)
                && !has_queued
                // `count` masks the closed bit, so a closed source with no entries left reads zero too: `is_closed`
                // keeps an ended source from taking another pass.
                && !self.queued.is_closed()
                && self.queued.count() == 0;
            let should_deliver = has_queued
                && self.demand.load(Ordering::SeqCst) > 0
                && self.downstream.fast_receiver().is_some();
            if !should_finish && !should_deliver {
                break;
            }
        }
        total_delivered
    }
}

impl LatticeSource for StreamSourceHandle {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        let me = Arc::clone(&self);
        self.downstream.attach(me, downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 {
            return 0;
        }
        let Some(mut local) = self.local.try_enter() else {
            return 0;
        };
        let removed = Leaving::new(&self.queued);
        let mut pulled = 0u64;
        while pulled < demand {
            let next = local.peeked.take().or_else(|| local.consumer.poll());
            let Some(frame) = next else {
                break;
            };
            if stop(&frame) {
                local.peeked = Some(frame);
                break;
            }
            removed.add(1);
            consumer(frame);
            pulled += 1;
        }
        removed.leave_now();
        if self.closed.load(Ordering::Acquire)
            && local.peeked.is_none()
            && local.consumer.is_empty()
            && self.queued.close_if_empty()
        {
            self.downstream.complete_and_fire();
        }
        local.release_seq_cst();
        // Dekker re-check pairing with `finish()` / `enqueue_final()` and `request()`: if a
        // producer marked `closed` or downstream banked demand while `pull()` held `local`, drive
        // `deliver_ready()` now so completion or buffered frames never strand.
        if !self.downstream.is_complete()
            && (self.closed.load(Ordering::SeqCst) || self.demand.load(Ordering::SeqCst) > 0)
        {
            let _ = self.deliver_ready();
        }
        if pulled > 0
            && !self.downstream.is_complete()
            && let Some(wake) = &self.wake
        {
            wake.wake();
        }
        pulled
    }

    fn request(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() {
            return;
        }
        let _ = self
            .demand
            .try_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                Some(cur.saturating_add(demand))
            });
        let delivered = self.deliver_ready();
        if (delivered > 0 || self.demand.load(Ordering::Acquire) > 0)
            && !self.downstream.is_complete()
            && let Some(wake) = &self.wake
        {
            wake.wake();
        }
    }

    fn complete(&self) {
        self.closed.store(true, Ordering::Release);
        self.queued.close();
        self.downstream.complete_and_fire();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

impl fmt::Debug for StreamSourceHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StreamSourceHandle")
            .field("token", &self.token)
            .field("demand", &self.demand.load(Ordering::Relaxed))
            .field("complete", &self.downstream.is_complete())
            .finish()
    }
}

/// 16-byte hot dispatch prefix placed at offset 0 of [`HttpFrame<C>`] (bytes 40..56 of the first
/// 64-byte L1 cache line inside `TypedFrame<HttpFrame<C>>`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HttpFrameHot {
    pub method: CommunicationMethod,
    pub inbound_tag: u8,
    pub flags: u16,
    pub consumed_bytes: u32,
    pub stream_token: StreamToken,
}

impl HttpFrameHot {
    /// Bit 0: stream frames remain ordered on one routing hash.
    pub const FLAG_ORDERED: u16 = 1 << 0;
    /// Bit 1: this frame carries the terminal inbound event of the request stream.
    pub const FLAG_END_OF_STREAM: u16 = 1 << 1;
    /// Bit 2: a response head has already been committed for this stream.
    pub const FLAG_RESPONSE_COMMITTED: u16 = 1 << 2;

    /// Constructs a hot prefix from dispatch metadata.
    #[inline]
    pub const fn new(
        method: CommunicationMethod,
        inbound_tag: u8,
        ordered: bool,
        end_of_stream: bool,
        consumed_bytes: u32,
        stream_token: StreamToken,
    ) -> Self {
        let mut flags = 0u16;
        if ordered {
            flags |= Self::FLAG_ORDERED;
        }
        if end_of_stream {
            flags |= Self::FLAG_END_OF_STREAM;
        }
        Self {
            method,
            inbound_tag,
            flags,
            consumed_bytes,
            stream_token,
        }
    }

    /// Returns `true` when `FLAG_ORDERED` is set.
    #[inline]
    pub const fn is_ordered(self) -> bool {
        (self.flags & Self::FLAG_ORDERED) != 0
    }

    /// Returns `true` when `FLAG_END_OF_STREAM` is set.
    #[inline]
    pub const fn is_end_of_stream(self) -> bool {
        (self.flags & Self::FLAG_END_OF_STREAM) != 0
    }
}

/// Routing choice returned by [`HttpService::classify`] once request headers are parsed.
pub enum RouteDecision {
    /// Dispatch request/stream frames to [`HttpService::execute_frame`] on lattice workers.
    Handle {
        method: CommunicationMethod,
        /// `true` keeps frames of one stream ordered on one routing hash; `false` spreads them.
        ordered: bool,
        /// Optional per-route body byte limit override. `None` adds no route limit, so only the
        /// protocol limit applies (`u64::MAX` there means no cap at all, for a long-lived stream).
        max_body_bytes: Option<usize>,
    },
    /// Attach a dedicated per-stream [`StreamSourceHandle`] to `receiver`.
    AttachSubgraph {
        method: CommunicationMethod,
        ordered: bool,
        receiver: Arc<dyn LatticeReceiver>,
    },
    /// Answer immediately before reading any request body (e.g., `401`/`404`/`413`).
    EarlyResponse {
        head: ResponseHead,
        body: PieceChain,
    },
}

impl fmt::Debug for RouteDecision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Handle {
                method,
                ordered,
                max_body_bytes,
            } => f
                .debug_struct("Handle")
                .field("method", method)
                .field("ordered", ordered)
                .field("max_body_bytes", max_body_bytes)
                .finish(),
            Self::AttachSubgraph {
                method, ordered, ..
            } => f
                .debug_struct("AttachSubgraph")
                .field("method", method)
                .field("ordered", ordered)
                .finish_non_exhaustive(),
            Self::EarlyResponse { head, body } => f
                .debug_struct("EarlyResponse")
                .field("status", &head.status)
                .field("body_bytes", &body.len_bytes())
                .finish(),
        }
    }
}

/// Server application service trait executed on lattice workers inside [`HttpFrame<C>`].
pub trait HttpService: Clone + Send + Sync + 'static {
    /// Inspects the parsed request head before body frames are emitted.
    fn classify(&self, head: &RequestHead) -> RouteDecision;

    /// Returns the state to attach to a stream that is opening, or `None` for none.
    ///
    /// Called once per stream, on the connection's thread, after [`classify`](Self::classify) chose
    /// to handle it and before the stream's first frame. Every frame of the stream reaches the value
    /// through [`ServerResponder::with_state`]; it is dropped after the stream's last frame.
    fn open_stream_state(&self, head: &RequestHead) -> Option<StreamState> {
        let _ = head;
        None
    }

    /// Executes one inbound request or stream frame on a lattice worker.
    fn execute_frame(
        &self,
        header: &mut FrameHeader,
        method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError>;
}

/// Pooled HTTP worker frame with explicit `#[repr(C)]` layout keeping [`HttpFrameHot`] and thin
/// service handle `C` inside the first 64-byte L1 cache line alongside `FrameHead`.
#[repr(C)]
pub struct HttpFrame<C: FrameContextBounds> {
    hot: HttpFrameHot,
    context: C,
    inbound: ServerInbound,
    responder: Option<ServerResponder>,
    credit: Option<Arc<StreamCredit>>,
    recycler: Option<Recycler<Self>>,
}

/// Marker bounds required for `HttpFrame<C>` storage; automatically implemented for every
/// [`HttpService`], plus `Arc<()>` for compile-time layout assertions.
pub trait FrameContextBounds: Send + 'static {}

impl<T: Send + 'static> FrameContextBounds for T {}

const _: () = {
    assert!(size_of::<HttpFrameHot>() == 16);
    assert!(offset_of!(HttpFrame<Arc<()>>, inbound) <= 24);
};

impl<C: FrameContextBounds> HttpFrame<C> {
    /// Borrows the 16-byte hot dispatch prefix.
    #[inline]
    pub const fn hot(&self) -> &HttpFrameHot {
        &self.hot
    }

    /// Borrows the inbound payload.
    #[inline]
    pub const fn inbound(&self) -> &ServerInbound {
        &self.inbound
    }

    /// Borrows the responder, if currently attached.
    #[inline]
    pub const fn responder(&self) -> Option<&ServerResponder> {
        self.responder.as_ref()
    }
}

impl<C: HttpService> HttpFrame<C> {
    /// Back to the frame's recycler, if it has one (otherwise the frame is dropped).
    fn return_to_pool(frame: TypedFrame<Self>) {
        Recycler::recycle_owned(frame, |f| f.recycler.as_ref());
    }
}

impl<C: HttpService> Frame for HttpFrame<C> {
    #[inline]
    fn execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(responder) = self.responder.as_mut() else {
            return Ok(());
        };
        self.context
            .execute_frame(header, self.hot.method, &mut self.inbound, responder)
    }

    fn do_finally(mut frame: TypedFrame<Self>) {
        let alive = frame.header().is_alive();
        let is_terminal = frame.hot.is_end_of_stream();
        let requires_reply = frame.hot.method.auto_completes_on_respond()
            || frame.hot.method == CommunicationMethod::ServerStream
            || (frame.hot.method == CommunicationMethod::Bidi && frame.hot.is_ordered());

        if alive
            && is_terminal
            && requires_reply
            && let Some(responder) = frame.responder.as_mut()
            && !responder.is_canceled()
            && responder.is_pending()
        {
            responder.auto_error_if_unanswered();
        }

        let consumed = frame.hot.consumed_bytes;
        frame.hot.consumed_bytes = 0;
        if let Some(credit) = frame.credit.take() {
            credit.credit(consumed);
        }

        frame.inbound.clear_payloads();
        frame.responder = None;
        frame.hot.flags = 0;
        frame.hot.inbound_tag = frame.inbound.tag();

        Self::return_to_pool(frame);
    }

    fn do_finally_with_error(mut frame: TypedFrame<Self>, error: FrameError) {
        if let Some(responder) = frame.responder.as_mut() {
            responder.fail_from_frame(&error);
        }

        let consumed = frame.hot.consumed_bytes;
        frame.hot.consumed_bytes = 0;
        if let Some(credit) = frame.credit.take() {
            credit.credit(consumed);
        }

        frame.inbound.clear_payloads();
        frame.responder = None;
        frame.hot.flags = 0;
        frame.hot.inbound_tag = frame.inbound.tag();

        Self::return_to_pool(frame);
    }

    fn recycle(mut frame: TypedFrame<Self>) {
        // A frame dropped without running holds its stream's state through the responder; let go
        // now, not when the pooled frame is next reused.
        frame.responder = None;
        Self::return_to_pool(frame);
    }
}

impl<C: FrameContextBounds + fmt::Debug> fmt::Debug for HttpFrame<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpFrame")
            .field("hot", &self.hot)
            .field("context", &self.context)
            .field("inbound", &self.inbound)
            .field("responder", &self.responder)
            .finish()
    }
}

/// Parameters for checking out and arming a pooled [`HttpFrame<C>`] via [`checkout_http_frame`].
pub struct HttpFrameDispatch<C> {
    pub context: C,
    pub method: CommunicationMethod,
    pub stream_token: StreamToken,
    pub stream_id_hash: u64,
    pub ordered: bool,
    pub end_of_stream: bool,
    pub consumed_bytes: u32,
    pub kill_switch: Option<Arc<AtomicBool>>,
    pub rng_seed: u64,
    pub inbound: ServerInbound,
    pub responder: ServerResponder,
    pub credit: Option<Arc<StreamCredit>>,
}

impl<C: fmt::Debug> fmt::Debug for HttpFrameDispatch<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HttpFrameDispatch")
            .field("context", &self.context)
            .field("method", &self.method)
            .field("stream_token", &self.stream_token)
            .field("stream_id_hash", &self.stream_id_hash)
            .field("ordered", &self.ordered)
            .field("end_of_stream", &self.end_of_stream)
            .field("consumed_bytes", &self.consumed_bytes)
            .finish()
    }
}

/// Checks out a pooled [`HttpFrame<C>`] directly via [`FrameManager::get`] (bypassing
/// `FrameFactory::replace`) and explicitly overwrites its [`FrameHeader`] so unordered
/// randomization never sticks to subsequent ordered streams.
#[inline]
pub fn checkout_http_frame<D, C: HttpService>(
    manager: &mut FrameManager<D, HttpFrame<C>>,
    dispatch: HttpFrameDispatch<C>,
) -> TypedFrame<HttpFrame<C>> {
    let HttpFrameDispatch {
        context,
        method,
        stream_token,
        stream_id_hash,
        ordered,
        end_of_stream,
        consumed_bytes,
        kill_switch,
        rng_seed,
        inbound,
        responder,
        credit,
    } = dispatch;

    checkout_http_frame_reuse_headers(
        manager,
        context,
        method,
        stream_token,
        stream_id_hash,
        ordered,
        end_of_stream,
        consumed_bytes,
        kill_switch,
        rng_seed,
        responder,
        credit,
        |_reused| inbound,
    )
}

/// Checks out a pooled [`HttpFrame<C>`] via [`FrameManager::get`], hands any warm [`HeaderList`]
/// capacity from the recycled frame to `build_inbound`, and explicitly resets [`FrameHeader`] for
/// ordered vs unordered routing.
#[allow(
    clippy::too_many_arguments,
    reason = "internal zero-allocation frame checkout helper forwarding dispatch fields"
)]
pub fn checkout_http_frame_reuse_headers<D, C: HttpService>(
    manager: &mut FrameManager<D, HttpFrame<C>>,
    context: C,
    method: CommunicationMethod,
    stream_token: StreamToken,
    stream_id_hash: u64,
    ordered: bool,
    end_of_stream: bool,
    consumed_bytes: u32,
    kill_switch: Option<Arc<AtomicBool>>,
    rng_seed: u64,
    responder: ServerResponder,
    credit: Option<Arc<StreamCredit>>,
    build_inbound: impl FnOnce(HeaderList) -> ServerInbound,
) -> TypedFrame<HttpFrame<C>> {
    let mut header = FrameHeader::with_kill_switch(stream_id_hash, kill_switch);
    if !ordered {
        header.randomize_hash(rng_seed);
    }

    if let Some(mut frame) = manager.get() {
        let reused_headers = frame.inbound.take_reusable_headers();
        let inbound = build_inbound(reused_headers);
        let hot = HttpFrameHot::new(
            method,
            inbound.tag(),
            ordered,
            end_of_stream,
            consumed_bytes,
            stream_token,
        );
        *frame.header_mut() = header;
        frame.hot = hot;
        frame.context = context;
        frame.inbound = inbound;
        frame.responder = Some(responder);
        frame.credit = credit;
        frame
    } else {
        let inbound = build_inbound(HeaderList::new());
        let hot = HttpFrameHot::new(
            method,
            inbound.tag(),
            ordered,
            end_of_stream,
            consumed_bytes,
            stream_token,
        );
        let recycler = Some(manager.recycler());
        TypedFrame::new(
            header,
            HttpFrame {
                hot,
                context,
                inbound,
                responder: Some(responder),
                credit,
                recycler,
            },
        )
    }
}

#[cfg(test)]
#[path = "../tests/unit/frame/stream_source.rs"]
mod stream_source;

#[cfg(test)]
#[path = "../tests/unit/frame.rs"]
mod tests;
