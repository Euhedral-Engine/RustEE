//! HTTP frame dispatch, four-shape communication methods, responders, stream handles, and
//! per-stream `LatticeSource` integration.
//!
//! [`HttpFrame<C>`] carries an explicit `#[repr(C)]` layout so the 16-byte [`HttpFrameHot`]
//! dispatch prefix and a thin context handle (`size_of::<C>() <= 8`) share the first 64-byte L1
//! cache line with `euhedral_core::frames::FrameHead` (40 bytes). Pooled frames are checked out
//! directly through [`FrameManager::get`] via [`checkout_http_frame`] (overwriting `FrameHeader`
//! on every reuse so unordered randomization never sticks to subsequent ordered streams).

use std::fmt;
use std::mem::{offset_of, size_of, take};
use std::num::{NonZeroU32, NonZeroUsize};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering, fence};

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, FrameSink, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::impls::{FrameManager, Recycler};
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_data_structures::queues::{
    Consumer, Multi, PointerMpmcQueue, PointerMpscQueue, PointerSlot, Producer, Single,
};

use crate::error::{
    ProtocolError, RefuseReason, Refused, ServerErrorOrigin, StreamAbortReason, StreamClientError,
};
use crate::message::{HeaderList, RequestHead, ResponseHead};
use crate::piece::PieceChain;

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

    /// Returns `true` when sending a single response automatically completes the response stream
    /// (`SingleResponse` and `ClientStream`).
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

/// Caller-originated outbound command sent through a shard's bounded `MpscQueue::bounded`.
#[derive(Debug)]
pub enum OutboundCmd {
    /// Send a complete response head and body (`SingleResponse` or `ClientStream`).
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
/// Backed by a 1-slot bounded MPMC queue so at most one pending frame can be held at a time,
/// paired with a `SeqCst` Dekker fence between `register` and `trigger`.
struct FrameNotifySlot {
    flag: Arc<AtomicBool>,
    producer: Producer<FrameBox, Multi, PointerSlot<FrameBox>>,
    consumer: Consumer<FrameBox, Multi, PointerSlot<FrameBox>>,
    sink: Option<Arc<dyn FrameSink>>,
}

impl FrameNotifySlot {
    fn new(flag: Arc<AtomicBool>, sink: Option<Arc<dyn FrameSink>>) -> Self {
        let queue = PointerMpmcQueue::<FrameBox>::bounded(1);
        Self {
            flag,
            producer: queue.producer(),
            consumer: queue.consumer(),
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

    fn register(&self, frame: FrameBox) -> Result<(), FrameBox> {
        if self.flag.load(Ordering::Acquire) {
            return self.dispatch(frame);
        }
        // Replace any previously queued frame in the 1-slot queue; retry once if another thread
        // concurrently raced a replacement, returning `Err(frame)` untouched if still contended.
        drop(self.consumer.poll());
        if let Err(frame) = self.producer.offer(frame) {
            drop(self.consumer.poll());
            self.producer.offer(frame)?;
        }
        // Dekker `SeqCst` fence: pairs with `trigger()`'s `flag.swap(true, SeqCst)` so neither
        // side can miss a concurrent registration/trigger.
        fence(Ordering::SeqCst);
        if self.flag.load(Ordering::SeqCst)
            && let Some(queued) = self.consumer.poll()
        {
            return self.dispatch(queued);
        }
        Ok(())
    }

    fn trigger(&self) -> bool {
        let already = self.flag.swap(true, Ordering::SeqCst);
        while let Some(queued) = self.consumer.poll() {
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
            }),
        }
    }

    /// Sets the shared `kill_switch`, dispatches any registered `on_cancel` frame, and notifies
    /// the shard. Idempotent: calling more than once is a safe no-op.
    pub fn cancel(&self) {
        if self.inner.notify.trigger() {
            if let Some(inbox) = &self.inner.control_inbox {
                let _ = inbox.offer(ControlEvent::StreamStateChanged {
                    token: self.inner.token,
                });
            }
            if let Some(wake) = &self.inner.wake {
                wake.wake();
            }
        }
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
    /// already canceled). Returns `Err(frame)` untouched if immediate dispatch has no sink or is
    /// refused.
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
    /// immediately if already draining).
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

const RESPONDER_PENDING: u8 = 0;
const RESPONDER_STREAM_OPENED: u8 = 1;
const RESPONDER_RESPONDED: u8 = 2;
const RESPONDER_FAILED: u8 = 3;

/// Per-stream server response handle passed into [`HttpService::execute_frame`].
///
/// Enqueues responses onto the shard's bounded [`OutboundCmd`] queue without locking. Any refusal
/// returns the caller's [`ResponseHead`], [`HeaderList`], and [`PieceChain`] untouched and leaves
/// responder state unchanged so the caller can decide whether to retry or abort.
pub struct ServerResponder {
    token: StreamToken,
    method: CommunicationMethod,
    outbound: Producer<OutboundCmd, Multi>,
    control_inbox: Producer<ControlEvent, Multi>,
    wake: Option<Arc<dyn ShardWake>>,
    cancel: CancelHandle,
    drain: DrainHandle,
    state: Arc<AtomicU8>,
}

impl ServerResponder {
    /// Constructs a new [`ServerResponder`] sharing `state` across all frames of one stream.
    ///
    /// Caller responses go through bounded `outbound`, while frame failure signals route through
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
            token,
            method,
            outbound,
            control_inbox,
            wake,
            cancel,
            drain,
            state,
        }
    }

    /// Creates an initial shared responder state (`Pending`) for a new stream.
    #[inline]
    pub fn new_shared_state() -> Arc<AtomicU8> {
        Arc::new(AtomicU8::new(RESPONDER_PENDING))
    }

    /// Returns this stream's [`StreamToken`].
    #[inline]
    pub const fn token(&self) -> StreamToken {
        self.token
    }

    /// Returns this stream's [`CommunicationMethod`].
    #[inline]
    pub const fn method(&self) -> CommunicationMethod {
        self.method
    }

    /// Returns `true` when the peer canceled/reset the stream or forced stop escalated.
    #[inline]
    pub fn is_canceled(&self) -> bool {
        self.cancel.is_canceled()
    }

    /// Returns `true` when graceful server drain is in progress.
    #[inline]
    pub fn is_draining(&self) -> bool {
        self.drain.is_draining()
    }

    /// Clones this stream's [`CancelHandle`].
    #[inline]
    pub fn cancel_handle(&self) -> CancelHandle {
        self.cancel.clone()
    }

    /// Clones this stream's [`DrainHandle`].
    #[inline]
    pub fn drain_handle(&self) -> DrainHandle {
        self.drain.clone()
    }

    /// Registers a one-shot wakeup frame fired on cancellation.
    pub fn on_cancel(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.cancel.on_cancel(frame)
    }

    /// Registers a one-shot wakeup frame fired when graceful server drain begins.
    pub fn on_drain(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.drain.on_drain(frame)
    }

    /// Returns `true` if a response, stream head, or failure has already been committed.
    #[inline]
    pub fn has_responded(&self) -> bool {
        self.state.load(Ordering::Acquire) != RESPONDER_PENDING
    }

    /// Sends a complete response head and body.
    ///
    /// For [`CommunicationMethod::SingleResponse`] and [`CommunicationMethod::ClientStream`],
    /// automatically marks the response stream complete (`end_stream = true`). On refusal (canceled,
    /// already responded, or bounded outbound queue full), returns `(head, body)` untouched.
    #[allow(
        clippy::result_large_err,
        reason = "returns caller head and body by value without heap allocation on refusal"
    )]
    pub fn respond(
        &mut self,
        head: ResponseHead,
        body: PieceChain,
    ) -> Result<(), Refused<(ResponseHead, PieceChain)>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, (head, body)));
        }
        if self
            .state
            .compare_exchange(
                RESPONDER_PENDING,
                RESPONDER_RESPONDED,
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
            end_stream: self.method.auto_completes_on_respond(),
        };
        match self.outbound.offer(cmd) {
            Ok(()) => {
                self.notify_wake();
                Ok(())
            }
            Err(OutboundCmd::Respond { head, body, .. }) => {
                self.state.store(RESPONDER_PENDING, Ordering::Release);
                Err(Refused::new(RefuseReason::QueueFull, (head, body)))
            }
            Err(_) => unreachable!("offered Respond command"),
        }
    }

    /// Opens a server-streaming response head (`ServerStream` or `Bidi`) and returns a
    /// [`ServerStreamSender`] for sending incremental pieces and trailers.
    ///
    /// On refusal (wrong communication method, canceled, already responded, or queue full),
    /// returns `head` untouched.
    pub fn open_stream(
        &mut self,
        head: ResponseHead,
    ) -> Result<ServerStreamSender, Refused<ResponseHead>> {
        if !self.method.is_server_streaming() {
            return Err(Refused::new(RefuseReason::InvalidState, head));
        }
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, head));
        }
        if self
            .state
            .compare_exchange(
                RESPONDER_PENDING,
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
        match self.outbound.offer(cmd) {
            Ok(()) => {
                self.notify_wake();
                Ok(ServerStreamSender {
                    token: self.token,
                    outbound: self.outbound.clone(),
                    wake: self.wake.clone(),
                    cancel: self.cancel.clone(),
                    drain: self.drain.clone(),
                    closed: Arc::new(AtomicBool::new(false)),
                })
            }
            Err(OutboundCmd::OpenStream { head, .. }) => {
                self.state.store(RESPONDER_PENDING, Ordering::Release);
                Err(Refused::new(RefuseReason::QueueFull, head))
            }
            Err(_) => unreachable!("offered OpenStream command"),
        }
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
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, (headers, body)));
        }
        if self
            .state
            .compare_exchange(
                RESPONDER_PENDING,
                RESPONDER_RESPONDED,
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
        match self.outbound.offer(cmd) {
            Ok(()) => {
                self.notify_wake();
                Ok(())
            }
            Err(OutboundCmd::SendError { headers, body, .. }) => {
                self.state.store(RESPONDER_PENDING, Ordering::Release);
                Err(Refused::new(RefuseReason::QueueFull, (headers, body)))
            }
            Err(_) => unreachable!("offered SendError command"),
        }
    }

    /// Invoked from [`HttpFrame::do_finally_with_error`] when frame execution fails or panics.
    ///
    /// Transitions pending or open-stream state to failed and pushes
    /// [`ControlEvent::FailFromFrame`] into the shard's non-refusable `ControlInbox`, returning
    /// `true` when this call won the transition.
    #[cold]
    #[inline(never)]
    pub fn fail_from_frame(&mut self, _error: &FrameError) -> bool {
        let prev = self.state.load(Ordering::Acquire);
        if prev == RESPONDER_RESPONDED || prev == RESPONDER_FAILED {
            return false;
        }
        if self
            .state
            .compare_exchange(prev, RESPONDER_FAILED, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return false;
        }
        // `ControlInbox` is an unbounded pooled MPSC queue; failure notification never refuses.
        let _ = self.control_inbox.offer(ControlEvent::FailFromFrame {
            token: self.token,
            origin: ServerErrorOrigin::HandlerFailed,
        });
        self.notify_wake();
        true
    }

    /// Automatically enqueues a non-refusable [`ControlEvent::FailFromFrame`] with
    /// [`ServerErrorOrigin::ResponderDropped`] if a terminal `SingleResponse` or `ClientStream`
    /// frame finished alive without sending a response.
    #[cold]
    #[inline(never)]
    fn auto_error_if_unanswered(&mut self) -> bool {
        if self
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
        let _ = self.control_inbox.offer(ControlEvent::FailFromFrame {
            token: self.token,
            origin: ServerErrorOrigin::ResponderDropped,
        });
        self.notify_wake();
        true
    }

    #[inline]
    fn notify_wake(&self) {
        if let Some(wake) = &self.wake {
            wake.wake();
        }
    }
}

impl fmt::Debug for ServerResponder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ServerResponder")
            .field("token", &self.token)
            .field("method", &self.method)
            .field("state", &self.state.load(Ordering::Relaxed))
            .field("canceled", &self.is_canceled())
            .field("draining", &self.is_draining())
            .finish()
    }
}

/// Outbound sender for an opened `ServerStream` or `Bidi` response stream.
pub struct ServerStreamSender {
    token: StreamToken,
    outbound: Producer<OutboundCmd, Multi>,
    wake: Option<Arc<dyn ShardWake>>,
    cancel: CancelHandle,
    drain: DrainHandle,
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

    /// Clones this stream's [`CancelHandle`].
    #[inline]
    pub fn cancel_handle(&self) -> CancelHandle {
        self.cancel.clone()
    }

    /// Enqueues response body `pieces` without blocking.
    ///
    /// Empty piece chains are a no-op returning `Ok(())`. On refusal (canceled, closed, or bounded
    /// outbound queue full), returns `pieces` untouched.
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
        match self.outbound.offer(OutboundCmd::SendPieces {
            token: self.token,
            pieces,
        }) {
            Ok(()) => {
                self.notify_wake();
                Ok(())
            }
            Err(OutboundCmd::SendPieces { pieces, .. }) => {
                Err(Refused::new(RefuseReason::QueueFull, pieces))
            }
            Err(_) => unreachable!("offered SendPieces command"),
        }
    }

    /// Enqueues trailing headers and closes the outbound response stream.
    ///
    /// On refusal (canceled, already closed, or bounded outbound queue full), returns `trailers`
    /// untouched and leaves the stream open if the queue was full.
    pub fn send_trailers(&self, trailers: HeaderList) -> Result<(), Refused<HeaderList>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, trailers));
        }
        if self.closed.swap(true, Ordering::AcqRel) {
            return Err(Refused::new(RefuseReason::Closed, trailers));
        }
        match self.outbound.offer(OutboundCmd::SendTrailers {
            token: self.token,
            trailers,
        }) {
            Ok(()) => {
                self.notify_wake();
                Ok(())
            }
            Err(OutboundCmd::SendTrailers { trailers, .. }) => {
                self.closed.store(false, Ordering::Release);
                Err(Refused::new(RefuseReason::QueueFull, trailers))
            }
            Err(_) => unreachable!("offered SendTrailers command"),
        }
    }

    /// Completes the outbound response stream cleanly without trailers.
    ///
    /// On refusal (canceled, already closed, or bounded outbound queue full), returns `self`
    /// untouched without mutating stream state.
    pub fn complete(self) -> Result<(), Refused<Self>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, self));
        }
        if self.closed.swap(true, Ordering::AcqRel) {
            return Err(Refused::new(RefuseReason::Closed, self));
        }
        if self
            .outbound
            .offer(OutboundCmd::Complete { token: self.token })
            .is_err()
        {
            self.closed.store(false, Ordering::Release);
            return Err(Refused::new(RefuseReason::QueueFull, self));
        }
        self.notify_wake();
        Ok(())
    }

    /// Aborts the outbound response stream with `error`.
    ///
    /// On refusal (already closed or bounded outbound queue full), returns `self` untouched.
    pub fn reset(self, error: ProtocolError) -> Result<(), Refused<Self>> {
        if self.closed.swap(true, Ordering::AcqRel) {
            return Err(Refused::new(RefuseReason::Closed, self));
        }
        if self
            .outbound
            .offer(OutboundCmd::Reset {
                token: self.token,
                error,
            })
            .is_err()
        {
            self.closed.store(false, Ordering::Release);
            return Err(Refused::new(RefuseReason::QueueFull, self));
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
            .finish()
    }
}

/// Lock-free pending outbound byte budget shared between [`ClientStreamHandle`] and the client
/// actor draining `OutboundCmd::SendPieces`.
#[derive(Debug)]
pub struct PendingByteBudget {
    pending: AtomicUsize,
    limit: usize,
}

impl PendingByteBudget {
    /// Creates a byte budget capping queued outbound pieces at `limit` bytes.
    #[inline]
    pub const fn new(limit: usize) -> Self {
        Self {
            pending: AtomicUsize::new(0),
            limit,
        }
    }

    /// Returns the configured byte cap.
    #[inline]
    pub const fn limit(&self) -> usize {
        self.limit
    }

    /// Returns currently reserved pending bytes.
    #[inline]
    pub fn pending(&self) -> usize {
        self.pending.load(Ordering::Relaxed)
    }

    /// Atomically reserves `bytes` if `pending + bytes <= limit`.
    #[inline]
    pub fn try_reserve(&self, bytes: usize) -> bool {
        self.pending
            .try_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                let next = cur.checked_add(bytes)?;
                if next <= self.limit { Some(next) } else { None }
            })
            .is_ok()
    }

    /// Releases `bytes` after the owning actor drains them from the outbound queue.
    #[inline]
    pub fn release(&self, bytes: usize) {
        let _ = self
            .pending
            .try_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                Some(cur.saturating_sub(bytes))
            });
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
        }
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

    /// Enqueues request body `pieces` onto the bounded outbound queue.
    ///
    /// Empty chains are a no-op returning `Ok(())`. On refusal (canceled, half-closed, pending
    /// byte budget exceeded, or bounded outbound queue full), returns `pieces` untouched.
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
        if let Some(budget) = &self.byte_budget
            && !budget.try_reserve(piece_bytes)
        {
            return Err(Refused::new(RefuseReason::QueueFull, pieces));
        }
        match self.outbound.offer(OutboundCmd::SendPieces {
            token: self.token,
            pieces,
        }) {
            Ok(()) => {
                self.notify_wake();
                Ok(())
            }
            Err(OutboundCmd::SendPieces { pieces, .. }) => {
                if let Some(budget) = &self.byte_budget {
                    budget.release(piece_bytes);
                }
                Err(Refused::new(RefuseReason::QueueFull, pieces))
            }
            Err(_) => unreachable!("offered SendPieces command"),
        }
    }

    /// Enqueues request trailing headers and half-closes the request stream.
    ///
    /// On refusal (canceled, already half-closed, or queue full), returns `trailers` untouched.
    pub fn send_trailers(&self, trailers: HeaderList) -> Result<(), Refused<HeaderList>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, trailers));
        }
        if self.half_closed.swap(true, Ordering::AcqRel) {
            return Err(Refused::new(RefuseReason::Closed, trailers));
        }
        match self.outbound.offer(OutboundCmd::SendTrailers {
            token: self.token,
            trailers,
        }) {
            Ok(()) => {
                self.notify_wake();
                Ok(())
            }
            Err(OutboundCmd::SendTrailers { trailers, .. }) => {
                self.half_closed.store(false, Ordering::Release);
                Err(Refused::new(RefuseReason::QueueFull, trailers))
            }
            Err(_) => unreachable!("offered SendTrailers command"),
        }
    }

    /// Half-closes the outbound request stream cleanly without trailers.
    ///
    /// On refusal (canceled, already half-closed, or bounded outbound queue full), returns `self`
    /// untouched without mutating stream state.
    pub fn complete(self) -> Result<(), Refused<Self>> {
        if self.is_canceled() {
            return Err(Refused::new(RefuseReason::Canceled, self));
        }
        if self.half_closed.swap(true, Ordering::AcqRel) {
            return Err(Refused::new(RefuseReason::Closed, self));
        }
        if self
            .outbound
            .offer(OutboundCmd::Complete { token: self.token })
            .is_err()
        {
            self.half_closed.store(false, Ordering::Release);
            return Err(Refused::new(RefuseReason::QueueFull, self));
        }
        self.notify_wake();
        Ok(())
    }

    /// Cancels the stream immediately, setting the shared `kill_switch` and best-effort enqueuing
    /// a `Reset(Canceled)` command.
    pub fn cancel(&self) {
        self.half_closed.store(true, Ordering::Release);
        self.cancel.cancel();
        if self
            .outbound
            .offer(OutboundCmd::Reset {
                token: self.token,
                error: ProtocolError::Canceled,
            })
            .is_ok()
        {
            self.notify_wake();
        }
    }

    /// Aborts the stream with an explicit [`StreamClientError`] and sets the shared `kill_switch`.
    ///
    /// On refusal (`QueueFull`), returns `self` completely untouched without setting `half_closed`
    /// or tripping `kill_switch`.
    pub fn error(self, cause: StreamClientError) -> Result<(), Refused<Self>> {
        if self
            .outbound
            .offer(OutboundCmd::Reset {
                token: self.token,
                error: cause.to_protocol_error(),
            })
            .is_err()
        {
            return Err(Refused::new(RefuseReason::QueueFull, self));
        }
        self.half_closed.store(true, Ordering::Release);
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
        let queue = PointerMpscQueue::<FrameBox>::bounded(cap);
        Arc::new(Self {
            token,
            downstream: DownstreamSlot::new(),
            demand: AtomicU64::new(0),
            closed: AtomicBool::new(false),
            queued: ClosableCount::new(),
            capacity: cap,
            producer: queue.producer(),
            local: SourceCell::new(StreamSourceLocal {
                consumer: queue.consumer(),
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
            if let Some(downstream) = self.downstream.receiver() {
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
                self.downstream.complete();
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
                && self.downstream.receiver().is_some();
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
            self.downstream.complete();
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
        self.downstream.complete();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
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
        /// Optional per-route body byte limit override.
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
        let auto_reply = frame.hot.method.auto_completes_on_respond();

        if alive
            && is_terminal
            && auto_reply
            && let Some(responder) = frame.responder.as_mut()
            && !responder.is_canceled()
            && !responder.has_responded()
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

    fn recycle(frame: TypedFrame<Self>) {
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
mod tests {
    use std::num::{NonZeroU32, NonZeroUsize};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    use euhedral_core::frames::{BenchmarkFrame, Failure, FrameBox, FrameError, FrameHeader};
    use euhedral_core::generics::{
        AbstractExecutor, FrameSink, LatticeReceiver, LatticeSource, LatticeTerminal,
    };
    use euhedral_core::impls::{DefaultExecutor, FrameManager};
    use euhedral_data_structures::queues::{MpscQueue, PointerMpscQueue};

    use crate::error::{ProtocolError, RefuseReason, ServerErrorOrigin, StreamClientError};
    use crate::message::{HeaderList, HeaderValue, KnownHeader, Method, RequestHead, ResponseHead};
    use crate::piece::{Piece, PieceChain};

    use super::{
        CancelHandle, ClientStreamHandle, CommunicationMethod, ControlEvent, DrainHandle,
        HttpFrame, HttpFrameDispatch, HttpService, OutboundCmd, RouteDecision, ServerInbound,
        ServerResponder, ShardWake, StreamCredit, StreamSourceHandle, StreamToken,
        checkout_http_frame, checkout_http_frame_reuse_headers,
    };

    #[derive(Debug, Default)]
    struct CountingWake {
        wakes: AtomicUsize,
    }

    impl ShardWake for CountingWake {
        fn wake(&self) {
            self.wakes.fetch_add(1, Ordering::AcqRel);
        }
    }

    struct RecordingSink {
        frames: PointerMpscQueue<FrameBox>,
        count: AtomicUsize,
    }

    impl RecordingSink {
        fn new(cap: usize) -> Arc<Self> {
            Arc::new(Self {
                frames: PointerMpscQueue::bounded(cap),
                count: AtomicUsize::new(0),
            })
        }
    }

    impl FrameSink for RecordingSink {
        fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
            self.frames.producer().offer(frame)?;
            self.count.fetch_add(1, Ordering::AcqRel);
            Ok(())
        }
    }

    #[derive(Clone, Debug)]
    enum TestBehavior {
        RespondOk,
        NoResponse,
        FailFrame,
    }

    impl HttpService for TestBehavior {
        fn classify(&self, _head: &RequestHead) -> RouteDecision {
            RouteDecision::Handle {
                method: CommunicationMethod::SingleResponse,
                ordered: true,
                max_body_bytes: None,
            }
        }

        fn execute_frame(
            &self,
            _header: &mut FrameHeader,
            _method: CommunicationMethod,
            _inbound: &mut ServerInbound,
            responder: &mut ServerResponder,
        ) -> Result<(), FrameError> {
            match self {
                Self::RespondOk => {
                    responder
                        .respond(
                            ResponseHead::new(200),
                            PieceChain::single(Piece::from_static(b"ok")),
                        )
                        .expect("outbound queue has space");
                    Ok(())
                }
                Self::NoResponse => Ok(()),
                Self::FailFrame => Err(FrameError::failed("handler boom")),
            }
        }
    }

    fn make_responder(
        token: StreamToken,
        method: CommunicationMethod,
        outbound: &MpscQueue<OutboundCmd>,
        control: &MpscQueue<ControlEvent>,
        wake: Option<Arc<dyn ShardWake>>,
        kill: Arc<AtomicBool>,
    ) -> ServerResponder {
        let cancel = CancelHandle::with_control(token, kill, None, wake.clone(), None);
        let drain_h = DrainHandle::new(Arc::new(AtomicBool::new(false)), None);
        ServerResponder::new(
            token,
            method,
            outbound.producer(),
            control.producer(),
            wake,
            cancel,
            drain_h,
            ServerResponder::new_shared_state(),
        )
    }

    #[test]
    fn communication_method_and_stream_token_round_trip() {
        for raw in 0..=3u8 {
            let m = CommunicationMethod::from_u8(raw).expect("valid discriminant");
            assert_eq!(m as u8, raw);
        }
        assert_eq!(CommunicationMethod::from_u8(4), None);
        assert!(CommunicationMethod::SingleResponse.auto_completes_on_respond());
        assert!(CommunicationMethod::ClientStream.auto_completes_on_respond());
        assert!(!CommunicationMethod::ServerStream.auto_completes_on_respond());
        assert!(!CommunicationMethod::Bidi.auto_completes_on_respond());
        assert!(CommunicationMethod::ServerStream.is_server_streaming());
        assert!(CommunicationMethod::Bidi.is_server_streaming());
        assert!(CommunicationMethod::ClientStream.is_client_streaming());
        assert!(CommunicationMethod::Bidi.is_client_streaming());

        let token = StreamToken::new(0x1234_5678, 0x9abc_def0);
        assert_eq!(token.conn_slot(), 0x1234_5678);
        assert_eq!(token.stream_gen_id(), 0x9abc_def0);
        assert_eq!(StreamToken::from_u64(token.as_u64()), token);
    }

    #[allow(
        clippy::disallowed_methods,
        reason = "test driver: runs the frame a worker would, to check its lifecycle"
    )]
    #[test]
    fn frame_manager_checkout_resets_header_so_unordered_never_sticks() {
        let mut manager = FrameManager::<(), HttpFrame<TestBehavior>>::with_capacity(4).unwrap();
        let outbound = MpscQueue::<OutboundCmd>::bounded(8);
        let mut out_rx = outbound.consumer();
        let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
        let token = StreamToken::new(1, 1);

        // 1. Ordered checkout.
        let kill1 = Arc::new(AtomicBool::new(false));
        let r1 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            None,
            kill1.clone(),
        );
        let f1 = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: TestBehavior::RespondOk,
                method: CommunicationMethod::SingleResponse,
                stream_token: token,
                stream_id_hash: 0xAA,
                ordered: true,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: Some(kill1),
                rng_seed: 1,
                inbound: ServerInbound::Empty,
                responder: r1,
                credit: None,
            },
        );
        assert!(f1.header().is_ordered());
        assert_eq!(f1.header().id_hash(), 0xAA);
        assert_eq!(f1.header().routing_hash(), 0xAA);
        DefaultExecutor::new().run(f1.into_box());
        assert!(out_rx.poll().is_some());

        // 2. Re-checkout same pooled frame as UNORDERED (different stream hash).
        let kill2 = Arc::new(AtomicBool::new(false));
        let r2 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            None,
            kill2.clone(),
        );
        let f2 = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: TestBehavior::RespondOk,
                method: CommunicationMethod::SingleResponse,
                stream_token: token,
                stream_id_hash: 0xBB,
                ordered: false,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: Some(kill2),
                rng_seed: 42,
                inbound: ServerInbound::Empty,
                responder: r2,
                credit: None,
            },
        );
        assert!(!f2.header().is_ordered());
        assert_eq!(f2.header().id_hash(), 0xBB);
        assert_ne!(f2.header().routing_hash(), 0xBB);
        DefaultExecutor::new().run(f2.into_box());
        assert!(out_rx.poll().is_some());

        // 3. Re-checkout same pooled frame as ORDERED again: unordered MUST NOT stick!
        let kill3 = Arc::new(AtomicBool::new(false));
        let r3 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            None,
            kill3.clone(),
        );
        let f3 = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: TestBehavior::RespondOk,
                method: CommunicationMethod::SingleResponse,
                stream_token: token,
                stream_id_hash: 0xCC,
                ordered: true,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: Some(kill3),
                rng_seed: 99,
                inbound: ServerInbound::Empty,
                responder: r3,
                credit: None,
            },
        );
        assert!(
            f3.header().is_ordered(),
            "ordered checkout after unordered reuse must be ordered"
        );
        assert_eq!(f3.header().id_hash(), 0xCC);
        assert_eq!(f3.header().routing_hash(), 0xCC);
        assert!(f3.header().is_alive());
        DefaultExecutor::new().run(f3.into_box());
    }

    #[allow(
        clippy::disallowed_methods,
        reason = "test driver: runs the frame a worker would, to check its lifecycle"
    )]
    #[test]
    fn http_frame_lifecycle_auto_500_error_path_credit_wakeup_and_header_reuse() {
        let mut manager = FrameManager::<(), HttpFrame<TestBehavior>>::with_capacity(4).unwrap();
        let outbound = MpscQueue::<OutboundCmd>::bounded(8);
        let mut out_rx = outbound.consumer();
        let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
        let mut ctrl_rx = control.consumer();
        let wake = Arc::new(CountingWake::default());
        let token = StreamToken::new(2, 7);
        let credit = Arc::new(StreamCredit::new(
            token,
            NonZeroU32::new(100).unwrap(),
            control.producer(),
            Some(wake.clone()),
        ));

        // 1. Terminal SingleResponse that does NOT respond -> auto-emits ResponderDropped 500
        //    onto non-refusable ControlInbox and credits 60 bytes (below threshold 100 -> no credit wakeup yet).
        let r1 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            Some(wake.clone()),
            Arc::new(AtomicBool::new(false)),
        );
        let mut req_head = RequestHead::new(Method::Get, Piece::from_static(b"/test"));
        req_head.headers = HeaderList::with_capacity(16);
        req_head
            .headers
            .push(KnownHeader::Host, HeaderValue::from_static("a").unwrap());
        let f1 = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: TestBehavior::NoResponse,
                method: CommunicationMethod::SingleResponse,
                stream_token: token,
                stream_id_hash: 1,
                ordered: true,
                end_of_stream: true,
                consumed_bytes: 60,
                kill_switch: None,
                rng_seed: 1,
                inbound: ServerInbound::Request {
                    head: req_head,
                    body: PieceChain::single(Piece::from_static(b"payload")),
                    trailers: None,
                },
                responder: r1,
                credit: Some(credit.clone()),
            },
        );
        DefaultExecutor::new().run(f1.into_box());

        assert!(out_rx.poll().is_none());
        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::FailFromFrame {
                token,
                origin: ServerErrorOrigin::ResponderDropped,
            })
        );
        assert_eq!(credit.pending_bytes(), 60);
        assert!(ctrl_rx.poll().is_none());

        // 2. Next checkout reuses warm HeaderList capacity (>= 16) and runs FailFrame ->
        //    do_finally_with_error emits HandlerFailed and credits 50 more bytes (110 >= 100 -> wakeup!).
        let r2 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            Some(wake.clone()),
            Arc::new(AtomicBool::new(false)),
        );
        let mut reused_cap = 0usize;
        let f2 = checkout_http_frame_reuse_headers(
            &mut manager,
            TestBehavior::FailFrame,
            CommunicationMethod::SingleResponse,
            token,
            2,
            true,
            true,
            50,
            None,
            2,
            r2,
            Some(credit.clone()),
            |headers| {
                reused_cap = headers.capacity();
                assert!(headers.is_empty());
                let mut h = RequestHead::new(Method::Post, Piece::from_static(b"/fail"));
                h.headers = headers;
                ServerInbound::StreamOpen { head: h }
            },
        );
        assert!(
            reused_cap >= 16,
            "recycled frame must preserve HeaderList Vec capacity, got {reused_cap}"
        );
        DefaultExecutor::new().run(f2.into_box());

        assert!(out_rx.poll().is_none());
        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::FailFromFrame {
                token,
                origin: ServerErrorOrigin::HandlerFailed,
            })
        );
        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::StreamCreditReplenished { token })
        );
        // Additional credit while credit_queued is true coalesces (no duplicate ControlEvent).
        credit.credit(200);
        assert!(ctrl_rx.poll().is_none());
        assert_eq!(credit.take_recycled_bytes(), 310);
        // After draining, crossing threshold enqueues again.
        credit.credit(100);
        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::StreamCreditReplenished { token })
        );

        // 3. Dead frame (kill_switch set) running do_finally must NOT emit auto-500.
        let dead_kill = Arc::new(AtomicBool::new(true));
        let r3 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            None,
            dead_kill.clone(),
        );
        let f3 = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: TestBehavior::NoResponse,
                method: CommunicationMethod::SingleResponse,
                stream_token: token,
                stream_id_hash: 3,
                ordered: true,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: Some(dead_kill),
                rng_seed: 3,
                inbound: ServerInbound::Empty,
                responder: r3,
                credit: None,
            },
        );
        DefaultExecutor::new().run(f3.into_box());
        assert!(
            out_rx.poll().is_none() && ctrl_rx.poll().is_none(),
            "dead frame do_finally must not emit auto-500"
        );
    }

    #[test]
    fn bounded_outbound_refusal_returns_payload_untouched_and_allows_retry() {
        let outbound = MpscQueue::<OutboundCmd>::bounded(1);
        let mut out_rx = outbound.consumer();
        let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
        let token = StreamToken::new(3, 9);

        // Fill the 1-slot bounded outbound queue.
        let mut r_fill = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            None,
            Arc::new(AtomicBool::new(false)),
        );
        r_fill
            .respond(ResponseHead::new(200), PieceChain::empty())
            .expect("first slot fits");

        // Second responder's respond() is refused with QueueFull, returning (head, body) untouched.
        let mut r2 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            None,
            Arc::new(AtomicBool::new(false)),
        );
        let body = PieceChain::single(Piece::from_static(b"precious"));
        let err = r2
            .respond(ResponseHead::new(201), body.clone())
            .expect_err("queue is full");
        assert_eq!(err.reason, RefuseReason::QueueFull);
        let (ret_head, ret_body) = err.into_payload();
        assert_eq!(ret_head.status, 201);
        assert_eq!(ret_body, body);
        assert!(
            !r2.has_responded(),
            "refused respond must revert state to Pending"
        );

        // Drain the slot -> retry succeeds!
        let _ = out_rx.poll();
        r2.respond(ret_head, ret_body)
            .expect("retry succeeds once queue drains");
        assert!(r2.has_responded());

        // ClientStreamHandle send_pieces and send_trailers refusal returns payload untouched.
        let client_cancel = CancelHandle::new(Arc::new(AtomicBool::new(false)));
        let handle = ClientStreamHandle::new(token, outbound.producer(), client_cancel, None);
        let p_err = handle
            .send_pieces(PieceChain::single(Piece::from_static(b"chunk")))
            .expect_err("queue is full");
        assert_eq!(p_err.reason, RefuseReason::QueueFull);
        assert_eq!(p_err.into_payload().len_bytes(), 5);

        let mut trailers = HeaderList::new();
        trailers.push(
            KnownHeader::Etag,
            HeaderValue::from_static("\"v1\"").unwrap(),
        );
        let t_err = handle
            .send_trailers(trailers.clone())
            .expect_err("queue is full");
        assert_eq!(t_err.reason, RefuseReason::QueueFull);
        assert_eq!(t_err.into_payload(), trailers);

        // ClientStreamHandle::complete returns self untouched on QueueFull and succeeds on retry.
        let c_err = handle.complete().expect_err("queue is full");
        assert_eq!(c_err.reason, RefuseReason::QueueFull);
        let handle = c_err.into_payload();

        // Drain and verify cancel_handle() remains usable AFTER complete(self).
        let _ = out_rx.poll();
        let cancel_copy = handle.cancel_handle();
        handle.complete().expect("complete succeeds on retry");
        assert!(!cancel_copy.is_canceled());
        cancel_copy.cancel();
        assert!(cancel_copy.is_canceled());
        assert!(matches!(out_rx.poll(), Some(OutboundCmd::Complete { .. })));

        // ServerStreamSender open_stream + complete/reset refusal returns self untouched.
        let mut r_stream = make_responder(
            token,
            CommunicationMethod::ServerStream,
            &outbound,
            &control,
            None,
            Arc::new(AtomicBool::new(false)),
        );
        let sender = r_stream
            .open_stream(ResponseHead::new(200))
            .expect("open_stream succeeds");
        // Outbound queue is still full with OpenStream (capacity 1): complete() and reset() must
        // both return Refused(QueueFull, self) without altering sender state.
        let s_comp_err = sender.complete().expect_err("queue is full");
        assert_eq!(s_comp_err.reason, RefuseReason::QueueFull);
        let sender = s_comp_err.into_payload();
        let s_rst_err = sender
            .reset(ProtocolError::InternalError)
            .expect_err("queue is full");
        assert_eq!(s_rst_err.reason, RefuseReason::QueueFull);
        let sender = s_rst_err.into_payload();

        assert!(matches!(
            out_rx.poll(),
            Some(OutboundCmd::OpenStream { .. })
        ));
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"part1")))
            .expect("send_pieces succeeds");
        assert!(matches!(
            out_rx.poll(),
            Some(OutboundCmd::SendPieces { .. })
        ));
        sender
            .reset(ProtocolError::InternalError)
            .expect("reset succeeds on retry");
        assert!(matches!(
            out_rx.poll(),
            Some(OutboundCmd::Reset {
                error: ProtocolError::InternalError,
                ..
            })
        ));

        // ClientStreamHandle::error returns self untouched without tripping cancel on QueueFull.
        let mut r_fill2 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            None,
            Arc::new(AtomicBool::new(false)),
        );
        r_fill2
            .respond(ResponseHead::new(200), PieceChain::empty())
            .expect("fill 1-slot queue");

        let client_cancel2 = CancelHandle::new(Arc::new(AtomicBool::new(false)));
        let handle2 = ClientStreamHandle::new(token, outbound.producer(), client_cancel2, None);
        let cancel_copy2 = handle2.cancel_handle();
        let e_err = handle2
            .error(StreamClientError::Internal)
            .expect_err("queue is full");
        assert_eq!(e_err.reason, RefuseReason::QueueFull);
        assert!(
            !cancel_copy2.is_canceled(),
            "refused ClientStreamHandle::error must not trip kill_switch"
        );
        let handle2 = e_err.into_payload();
        let _ = out_rx.poll();
        handle2
            .error(StreamClientError::Internal)
            .expect("error succeeds on retry");
        assert!(cancel_copy2.is_canceled());
        assert!(matches!(
            out_rx.poll(),
            Some(OutboundCmd::Reset {
                error: ProtocolError::InternalError,
                ..
            })
        ));
    }

    #[allow(
        clippy::disallowed_methods,
        reason = "test driver: runs the frame a worker would, to check its lifecycle"
    )]
    #[test]
    fn fail_from_frame_delivers_via_control_inbox_even_when_outbound_is_full() {
        let mut manager = FrameManager::<(), HttpFrame<TestBehavior>>::with_capacity(2).unwrap();
        let outbound = MpscQueue::<OutboundCmd>::bounded(1);
        let control = MpscQueue::<ControlEvent>::with_pool(8, 2);
        let mut ctrl_rx = control.consumer();
        let wake = Arc::new(CountingWake::default());
        let token = StreamToken::new(9, 4);

        // Fill the 1-slot bounded outbound queue completely so no OutboundCmd can fit.
        let mut filler = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            None,
            Arc::new(AtomicBool::new(false)),
        );
        filler
            .respond(ResponseHead::new(200), PieceChain::empty())
            .expect("fill outbound");

        // 1. Auto-500 on ResponderDropped must still enqueue into non-refusable ControlInbox.
        let r1 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            Some(wake.clone()),
            Arc::new(AtomicBool::new(false)),
        );
        let f1 = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: TestBehavior::NoResponse,
                method: CommunicationMethod::SingleResponse,
                stream_token: token,
                stream_id_hash: 1,
                ordered: true,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: None,
                rng_seed: 1,
                inbound: ServerInbound::Empty,
                responder: r1,
                credit: None,
            },
        );
        DefaultExecutor::new().run(f1.into_box());

        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::FailFromFrame {
                token,
                origin: ServerErrorOrigin::ResponderDropped,
            })
        );
        assert_eq!(wake.wakes.load(Ordering::Acquire), 1);

        // 2. HandlerFailed via do_finally_with_error must also bypass full outbound queue.
        let r2 = make_responder(
            token,
            CommunicationMethod::SingleResponse,
            &outbound,
            &control,
            Some(wake.clone()),
            Arc::new(AtomicBool::new(false)),
        );
        let f2 = checkout_http_frame(
            &mut manager,
            HttpFrameDispatch {
                context: TestBehavior::FailFrame,
                method: CommunicationMethod::SingleResponse,
                stream_token: token,
                stream_id_hash: 2,
                ordered: true,
                end_of_stream: true,
                consumed_bytes: 0,
                kill_switch: None,
                rng_seed: 2,
                inbound: ServerInbound::Empty,
                responder: r2,
                credit: None,
            },
        );
        DefaultExecutor::new().run(f2.into_box());

        assert_eq!(
            ctrl_rx.poll(),
            Some(ControlEvent::FailFromFrame {
                token,
                origin: ServerErrorOrigin::HandlerFailed,
            })
        );
        assert_eq!(wake.wakes.load(Ordering::Acquire), 2);
    }

    #[test]
    fn on_cancel_and_on_drain_fire_once_before_or_after_registration() {
        let sink = RecordingSink::new(8);
        let kill = Arc::new(AtomicBool::new(false));
        let drain = Arc::new(AtomicBool::new(false));
        let cancel = CancelHandle::with_control(
            StreamToken::new(1, 2),
            kill,
            None,
            None,
            Some(sink.clone()),
        );
        let drain_h = DrainHandle::new(drain, Some(sink.clone()));

        // Register before trigger.
        cancel
            .on_cancel(BenchmarkFrame::new(10, None).into_box())
            .expect("registered");
        drain_h
            .on_drain(BenchmarkFrame::new(20, None).into_box())
            .expect("registered");
        assert_eq!(sink.count.load(Ordering::Acquire), 0);

        // Replacing before trigger keeps only the latest frame (bounded(1) slot).
        cancel
            .on_cancel(BenchmarkFrame::new(11, None).into_box())
            .expect("replaced");

        // Drain does NOT trigger cancel.
        drain_h.trigger_drain();
        assert!(drain_h.is_draining());
        assert!(!cancel.is_canceled());
        assert_eq!(sink.count.load(Ordering::Acquire), 1);

        // Second drain is idempotent.
        drain_h.trigger_drain();
        assert_eq!(sink.count.load(Ordering::Acquire), 1);

        // Cancel fires only the replacement frame (id 11), never the replaced frame (id 10).
        cancel.cancel();
        assert!(cancel.is_canceled());
        assert_eq!(sink.count.load(Ordering::Acquire), 2);
        let mut sink_rx = sink.frames.consumer();
        assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 20);
        assert_eq!(sink_rx.poll().unwrap().header().id_hash(), 11);
        assert!(sink_rx.poll().is_none());

        // Registering after cancel fires immediately.
        cancel
            .on_cancel(BenchmarkFrame::new(30, None).into_box())
            .expect("immediate dispatch");
        assert_eq!(sink.count.load(Ordering::Acquire), 3);

        // Sink refusal on full FrameSink returns Err(frame) instead of silently dropping it.
        let full_sink = RecordingSink::new(1);
        full_sink
            .offer(BenchmarkFrame::new(99, None).into_box())
            .expect("fill 1-slot sink");
        let full_cancel = CancelHandle::with_control(
            StreamToken::new(1, 3),
            Arc::new(AtomicBool::new(true)),
            None,
            None,
            Some(full_sink),
        );
        let refused = full_cancel
            .on_cancel(BenchmarkFrame::new(40, None).into_box())
            .expect_err("full sink must return frame untouched");
        assert_eq!(refused.header().id_hash(), 40);
    }

    struct RecordingReceiver {
        pushed: PointerMpscQueue<FrameBox>,
        completed: AtomicUsize,
    }

    impl RecordingReceiver {
        fn new(cap: usize) -> Arc<Self> {
            Arc::new(Self {
                pushed: PointerMpscQueue::bounded(cap),
                completed: AtomicUsize::new(0),
            })
        }
    }

    impl LatticeTerminal for RecordingReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for RecordingReceiver {
        fn push(&self, frame: FrameBox) {
            let _ = self.pushed.producer().offer(frame);
        }

        fn on_complete(&self) {
            self.completed.fetch_add(1, Ordering::AcqRel);
        }

        fn on_error(&self, _error: Failure) {}
    }

    #[test]
    fn stream_source_handle_implements_lattice_source_demand_pull_and_complete() {
        let wake = Arc::new(CountingWake::default());
        let source = StreamSourceHandle::new(
            StreamToken::new(4, 1),
            NonZeroUsize::new(2).unwrap(),
            None,
            Some(wake.clone()),
        );
        let receiver = RecordingReceiver::new(8);
        let mut rx_consumer = receiver.pushed.consumer();

        source.clone().add_downstream(receiver.clone());

        // Enqueue 2 frames; 3rd is refused untouched because capacity is 2.
        source
            .enqueue(BenchmarkFrame::new(101, None).into_box())
            .expect("slot 1");
        source
            .enqueue(BenchmarkFrame::new(102, None).into_box())
            .expect("slot 2");
        let refused = source
            .enqueue(BenchmarkFrame::new(103, None).into_box())
            .expect_err("queue full");
        assert_eq!(refused.header().id_hash(), 103);

        // Synchronous pull stops before id 102, leaving 102 in the source.
        let mut pulled_ids = Vec::new();
        let n = source.pull(
            &mut |f| pulled_ids.push(f.header().id_hash()),
            &mut |f| f.header().id_hash() == 102,
            10,
        );
        assert_eq!(n, 1);
        assert_eq!(pulled_ids, vec![101]);
        assert_eq!(source.banked_demand(), 0, "pull must never bank demand");
        assert_eq!(
            wake.wakes.load(Ordering::Acquire),
            1,
            "pull freeing queue capacity wakes producer"
        );

        // request(3) delivers the remaining ready frame (102), banks 2 demand, and wakes shard once.
        source.request(3);
        let pushed = rx_consumer.poll().expect("frame 102 pushed");
        assert_eq!(pushed.header().id_hash(), 102);
        assert!(rx_consumer.poll().is_none());
        assert_eq!(source.banked_demand(), 2);
        assert_eq!(wake.wakes.load(Ordering::Acquire), 2);

        // Enqueue while demand (2) is already banked delivers immediately without stranding!
        source
            .enqueue(BenchmarkFrame::new(105, None).into_box())
            .expect("delivers against banked demand 1");
        source
            .enqueue(BenchmarkFrame::new(106, None).into_box())
            .expect("delivers against banked demand 2");
        assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 105);
        assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 106);
        assert!(rx_consumer.poll().is_none());
        assert_eq!(source.banked_demand(), 0);

        // Complete delivers on_complete exactly once and refuses further enqueues.
        source.complete();
        source.complete();
        assert!(source.is_complete());
        assert_eq!(receiver.completed.load(Ordering::Acquire), 1);
        assert!(
            source
                .enqueue(BenchmarkFrame::new(104, None).into_box())
                .is_err()
        );
    }

    #[test]
    fn stream_source_handle_finish_drains_queued_frames_before_completing() {
        let wake = Arc::new(CountingWake::default());
        let source = StreamSourceHandle::new(
            StreamToken::new(7, 2),
            NonZeroUsize::new(3).unwrap(),
            None,
            Some(wake.clone()),
        );
        // Enqueue 3 frames and mark producer finished BEFORE downstream attaches or demands!
        source
            .enqueue(BenchmarkFrame::new(201, None).into_box())
            .expect("slot 1");
        source
            .enqueue(BenchmarkFrame::new(202, None).into_box())
            .expect("slot 2");
        source
            .enqueue(BenchmarkFrame::new(203, None).into_box())
            .expect("slot 3");
        assert!(source.is_full());
        source.finish();
        assert!(source.is_finished());
        assert!(
            !source.is_complete(),
            "finish must not mark downstream complete while queued frames remain"
        );
        assert!(
            source
                .enqueue(BenchmarkFrame::new(204, None).into_box())
                .is_err(),
            "enqueue after finish must refuse untouched"
        );

        let receiver = RecordingReceiver::new(8);
        let mut rx_consumer = receiver.pushed.consumer();
        source.clone().add_downstream(receiver.clone());
        assert_eq!(receiver.completed.load(Ordering::Acquire), 0);

        // Demand 2 frames: delivers 201 and 202, still NOT complete because 203 remains.
        source.request(2);
        assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 201);
        assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 202);
        assert!(rx_consumer.poll().is_none());
        assert!(!source.is_complete());
        assert_eq!(receiver.completed.load(Ordering::Acquire), 0);

        // Demand final frame: delivers 203 and triggers on_complete exactly once!
        source.request(1);
        assert_eq!(rx_consumer.poll().unwrap().header().id_hash(), 203);
        assert!(rx_consumer.poll().is_none());
        assert!(source.is_complete());
        assert_eq!(receiver.completed.load(Ordering::Acquire), 1);
    }

    #[test]
    fn stream_source_handle_enqueue_final_handles_full_queue_and_drains_cleanly() {
        let source = StreamSourceHandle::new(
            StreamToken::new(8, 3),
            NonZeroUsize::new(1).unwrap(),
            None,
            None,
        );
        source
            .enqueue(BenchmarkFrame::new(301, None).into_box())
            .expect("slot 1");
        // Full queue: enqueue_final returns frame untouched and leaves source unfinished.
        let refused = source
            .enqueue_final(BenchmarkFrame::new(302, None).into_box())
            .expect_err("queue full");
        assert_eq!(refused.header().id_hash(), 302);
        assert!(!source.is_finished());
        assert!(!source.is_complete());

        // Pull frees the slot; enqueue_final now succeeds and marks finished.
        let mut pulled = Vec::new();
        assert_eq!(
            source.pull(
                &mut |f| pulled.push(f.header().id_hash()),
                &mut |_| false,
                1
            ),
            1
        );
        assert_eq!(pulled, vec![301]);
        source.enqueue_final(refused).expect("final slot");
        assert!(source.is_finished());
        assert!(!source.is_complete());

        // Final pull drains 302 and transitions is_complete() to true.
        assert_eq!(
            source.pull(
                &mut |f| pulled.push(f.header().id_hash()),
                &mut |_| false,
                1
            ),
            1
        );
        assert_eq!(pulled, vec![301, 302]);
        assert!(source.is_complete());
    }
}
