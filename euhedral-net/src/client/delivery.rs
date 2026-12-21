//! Unified response delivery and shared call-lifecycle state for [`EuhedralHttpClient`].
//!
//! Direct callback calls emit ordered [`SourceEventFrame`]s straight into the owning lattice
//! source's [`ReadyQueue`]; demand-driven [`ClientResponseSource`] calls share one generic
//! [`BufferedSourceDelivery`] parameterized over a [`ResponseFrameEncoder`].

use std::collections::VecDeque;
#[cfg(any(feature = "http2", feature = "http3"))]
use std::io;
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{LatticeSource, SourceCell};
use euhedral_data_structures::queues::{Consumer, Single};
use euhedral_io::{OwnedSock, RawSock};

use crate::conn_info::ConnInfoLink;
use crate::frame::{CancelHandle, CommunicationMethod, OutboundCmd, PendingByteBudget};
use crate::message::{Authority, HeaderValue, KnownHeader, RequestHead, ResponseHead, Scheme};
use crate::piece::{Piece, PieceChain};
use crate::station::ReadyQueue;
use crate::stream_state::StateSlot;
#[cfg(all(feature = "tls", any(feature = "http2", feature = "http3")))]
use crate::tls::TlsError;

use super::pool::{AlpnPreference, DirtyH1Reason};
use super::redirect::{RedirectConfig, RedirectOutcome, RedirectSanitizer};
use super::retry::{
    RetryAction, RetryCallStage, RetryContext, RetryPolicy, RetryTrigger, TransportFailure,
    evaluate_retry, is_idempotent_method, parse_retry_after_header,
};
use super::{
    CallOptions, CallStage, ClientConfig, ClientResponseEvent, ClientResponseFrame,
    ClientResponseHandler, ClientResponseSource, NetError,
};

#[cfg(unix)]
#[inline]
pub(crate) fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_fd()
}

#[cfg(windows)]
#[inline]
pub(crate) fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_socket()
}

// ============================================================================
// Unified Response Delivery
// ============================================================================

/// Type-erased response delivery adapter owned by [`CallState`].
pub(crate) trait ResponseDelivery: Send {
    /// Delivers `event`, emitting frames into `ready` when delivering directly on a lattice source.
    fn deliver(&mut self, event: ClientResponseEvent, ready: &ReadyQueue);

    /// Flushes any buffered frames into a bounded `ClientResponseSource`.
    /// Returns `true` when no buffered frames remain.
    #[inline]
    fn flush_pending(&mut self) -> bool {
        true
    }

    /// Returns `true` when downstream backpressure should pause further RX or flow-control credit.
    #[inline]
    fn is_backpressured(&self) -> bool {
        false
    }

    /// Returns `true` when buffered frames remain awaiting space in `ClientResponseSource`.
    #[inline]
    fn has_pending(&self) -> bool {
        false
    }

    /// Flushes any remaining buffered frames and completes any underlying response source when
    /// client shutdown abandons undrained deliveries.
    fn abort_on_stop(&mut self) {
        let _ = self.flush_pending();
    }
}

struct HandlerState<R: ClientResponseHandler> {
    handler: SourceCell<Option<R>>,
    finished: AtomicBool,
    head_seen: AtomicBool,
    call_hash: u64,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
}

struct SourceEventFrame<R: ClientResponseHandler> {
    shared: Arc<HandlerState<R>>,
    event: Option<ClientResponseEvent>,
}

impl<R: ClientResponseHandler> SourceEventFrame<R> {
    #[inline]
    fn into_box(shared: Arc<HandlerState<R>>, event: ClientResponseEvent) -> FrameBox {
        // Ordered by `call_hash`; outer frame carries no `kill_switch` so terminal
        // `on_error(NetError::Canceled)` always executes once. Callbacks receive a `FrameHeader`
        // carrying `kill_switch`.
        FrameBox::new(
            FrameHeader::new(shared.call_hash),
            Self {
                shared,
                event: Some(event),
            },
        )
    }
}

impl<R: ClientResponseHandler> Frame for SourceEventFrame<R> {
    #[inline]
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(ev) = self.event.take() else {
            return Ok(());
        };
        if self.shared.finished.load(Ordering::Acquire) {
            return Ok(());
        }
        // Drop any stale 1xx interim head emitted before a redirect after the final head ran.
        if matches!(ev, ClientResponseEvent::InterimHead(_))
            && self.shared.head_seen.load(Ordering::Acquire)
        {
            return Ok(());
        }
        let mut slot = self.shared.handler.enter();
        let Some(handler) = slot.as_mut() else {
            self.shared.finished.store(true, Ordering::Release);
            return Ok(());
        };
        let mut cb_header = FrameHeader::with_kill_switch(
            self.shared.call_hash,
            Some(Arc::clone(&self.shared.kill_switch)),
        );
        match ev {
            ClientResponseEvent::InterimHead(head) => handler.on_interim_head(head),
            ClientResponseEvent::Head { head, .. } => {
                self.shared.head_seen.store(true, Ordering::Release);
                if handler.on_head(head, &mut cb_header).is_err() {
                    self.shared.finished.store(true, Ordering::Release);
                    *slot = None;
                    drop(slot);
                    self.shared.cancel_handle.cancel();
                }
            }
            ClientResponseEvent::Pieces(pieces) => {
                if handler.on_pieces(pieces, &mut cb_header).is_err() {
                    self.shared.finished.store(true, Ordering::Release);
                    *slot = None;
                    drop(slot);
                    self.shared.cancel_handle.cancel();
                }
            }
            ClientResponseEvent::Complete { trailers } => {
                self.shared.finished.store(true, Ordering::Release);
                let _ = handler.on_complete(trailers, &mut cb_header);
                *slot = None;
            }
            ClientResponseEvent::Error(err) => {
                self.shared.finished.store(true, Ordering::Release);
                handler.on_error(err);
                *slot = None;
            }
        }
        Ok(())
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame.shared.finished.store(true, Ordering::Release);
        if let Some(mut slot) = frame.shared.handler.try_enter() {
            *slot = None;
        }
        frame.shared.cancel_handle.cancel();
    }
}

/// Emits ordered [`SourceEventFrame`]s directly into the currently active source's [`ReadyQueue`].
struct DirectReadyDelivery<R: ClientResponseHandler> {
    shared: Arc<HandlerState<R>>,
}

impl<R: ClientResponseHandler> ResponseDelivery for DirectReadyDelivery<R> {
    #[inline]
    fn deliver(&mut self, event: ClientResponseEvent, ready: &ReadyQueue) {
        let frame = SourceEventFrame::into_box(Arc::clone(&self.shared), event);
        let _ = ready.offer(frame);
    }
}

/// Encodes one [`ClientResponseEvent`] into a [`FrameBox`] for [`BufferedSourceDelivery`].
trait ResponseFrameEncoder: Send {
    fn encode(&self, event: ClientResponseEvent) -> FrameBox;
}

struct HandlerEventEncoder<R: ClientResponseHandler> {
    shared: Arc<HandlerState<R>>,
}

impl<R: ClientResponseHandler> ResponseFrameEncoder for HandlerEventEncoder<R> {
    #[inline]
    fn encode(&self, event: ClientResponseEvent) -> FrameBox {
        SourceEventFrame::into_box(Arc::clone(&self.shared), event)
    }
}

struct RawEventEncoder {
    call_hash: u64,
    state: Option<Arc<StateSlot>>,
}

impl ResponseFrameEncoder for RawEventEncoder {
    #[inline]
    fn encode(&self, event: ClientResponseEvent) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(self.call_hash),
            ClientResponseFrame::with_slot(event, self.state.clone()),
        )
    }
}

/// Backpressured delivery adapter for [`ClientResponseSource`] (`server_stream_source` and
/// `bidi_stream_source`), shared across both handler-encoded and raw-event frames.
struct BufferedSourceDelivery<E: ResponseFrameEncoder> {
    encoder: E,
    source: Arc<ClientResponseSource>,
    pending: VecDeque<(FrameBox, bool)>,
}

impl<E: ResponseFrameEncoder> BufferedSourceDelivery<E> {
    fn enqueue_or_buffer(&mut self, frame: FrameBox, is_terminal: bool) {
        if self.source.is_complete() {
            self.pending.clear();
            return;
        }
        let _ = self.flush_pending();
        if self.pending.is_empty() {
            let res = if is_terminal {
                self.source.enqueue_final(frame)
            } else {
                self.source.enqueue(frame)
            };
            if let Err(returned) = res
                && !self.source.is_complete()
            {
                self.pending.push_back((returned, is_terminal));
            }
        } else {
            self.pending.push_back((frame, is_terminal));
        }
    }
}

impl<E: ResponseFrameEncoder> ResponseDelivery for BufferedSourceDelivery<E> {
    fn deliver(&mut self, event: ClientResponseEvent, _ready: &ReadyQueue) {
        let is_terminal = matches!(
            event,
            ClientResponseEvent::Complete { .. } | ClientResponseEvent::Error(_)
        );
        let frame = self.encoder.encode(event);
        self.enqueue_or_buffer(frame, is_terminal);
    }

    fn flush_pending(&mut self) -> bool {
        if self.source.is_complete() {
            self.pending.clear();
            return true;
        }
        while let Some((frame, is_terminal)) = self.pending.pop_front() {
            let res = if is_terminal {
                self.source.enqueue_final(frame)
            } else {
                self.source.enqueue(frame)
            };
            if let Err(returned) = res {
                if !self.source.is_complete() {
                    self.pending.push_front((returned, is_terminal));
                } else {
                    self.pending.clear();
                }
                break;
            }
        }
        self.pending.is_empty()
    }

    #[inline]
    fn is_backpressured(&self) -> bool {
        !self.source.is_complete() && (!self.pending.is_empty() || self.source.is_full())
    }

    #[inline]
    fn has_pending(&self) -> bool {
        !self.pending.is_empty() && !self.source.is_complete()
    }

    fn abort_on_stop(&mut self) {
        let _ = self.flush_pending();
        if !self.pending.is_empty() {
            self.source.complete();
            self.pending.clear();
        }
    }
}

/// Builds a direct callback delivery adapter emitting into the active source's [`ReadyQueue`].
pub(crate) fn direct_delivery<R: ClientResponseHandler>(
    handler: R,
    call_hash: u64,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
) -> Box<dyn ResponseDelivery> {
    let shared = Arc::new(HandlerState {
        handler: SourceCell::new(Some(handler)),
        finished: AtomicBool::new(false),
        head_seen: AtomicBool::new(false),
        call_hash,
        kill_switch,
        cancel_handle,
    });
    Box::new(DirectReadyDelivery { shared })
}

/// Builds a backpressured handler delivery adapter targeting `source`.
pub(crate) fn source_handler_delivery<R: ClientResponseHandler>(
    handler: R,
    call_hash: u64,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
    source: Arc<ClientResponseSource>,
) -> Box<dyn ResponseDelivery> {
    let shared = Arc::new(HandlerState {
        handler: SourceCell::new(Some(handler)),
        finished: AtomicBool::new(false),
        head_seen: AtomicBool::new(false),
        call_hash,
        kill_switch,
        cancel_handle,
    });
    Box::new(BufferedSourceDelivery {
        encoder: HandlerEventEncoder { shared },
        source,
        pending: VecDeque::new(),
    })
}

/// Builds a backpressured raw-event delivery adapter targeting `source`.
pub(crate) fn raw_source_delivery(
    call_hash: u64,
    source: Arc<ClientResponseSource>,
    state: Option<Arc<StateSlot>>,
) -> Box<dyn ResponseDelivery> {
    Box::new(BufferedSourceDelivery {
        encoder: RawEventEncoder { call_hash, state },
        source,
        pending: VecDeque::new(),
    })
}

// ============================================================================
// Single-Owner Call Context & Shared Policy Helpers (`ES-8`)
// ============================================================================

/// Single-owner state for one in-flight client call, moved by value between
/// `ClientCoordinator`, `ClientConnSource`, and `ClientQuicSource`.
pub(crate) struct CallState {
    pub(crate) call_id: u64,
    pub(crate) method: CommunicationMethod,
    pub(crate) request: RequestHead,
    pub(crate) body: PieceChain,
    pub(crate) options: CallOptions,
    pub(crate) cancel_handle: CancelHandle,
    pub(crate) outbound_rx: Option<Consumer<OutboundCmd, Single>>,
    pub(crate) byte_budget: Option<Arc<PendingByteBudget>>,
    pub(crate) conn_info: Option<Arc<ConnInfoLink>>,
    pub(crate) delivery: Box<dyn ResponseDelivery>,
    pub(crate) started_at: Instant,
    pub(crate) deadline_at: Option<Instant>,
    pub(crate) attempt: u32,
    pub(crate) redirect_hops: usize,
    pub(crate) interim_seen: usize,
    pub(crate) body_replayable: bool,
    pub(crate) bytes_committed_to_wire: bool,
    pub(crate) head_delivered: bool,
    #[cfg(any(feature = "http2", feature = "http3"))]
    pub(crate) deferred_recv_credit_bytes: usize,
}

impl CallState {
    #[inline]
    pub(crate) fn remaining_deadline(&self, now: Instant) -> Option<Duration> {
        self.deadline_at.map(|d| d.saturating_duration_since(now))
    }
}

/// How an HTTP/1.1 connection should be returned to `ConnectionPool` when a call ends.
pub(crate) enum H1ReleaseKind {
    CleanIdle {
        request_body_done: bool,
        response_keep_alive: bool,
        unread_empty: bool,
    },
    Dirty(DirtyH1Reason),
}

/// Reason a connection source returns a [`CallState`] to `ClientCoordinator` for restart.
pub(crate) enum CallRestartAction {
    Redirect {
        next_request: RequestHead,
        keep_body: bool,
    },
    RetryAfterDelay(Duration),
    TransportFailure {
        stage: RetryCallStage,
        guaranteed_unprocessed: bool,
        failure: TransportFailure,
        net_err: NetError,
    },
}

pub(crate) enum RedirectStep {
    NotRedirect,
    Follow {
        next_request: RequestHead,
        keep_body: bool,
    },
    Failed(NetError),
}

pub(crate) enum ResponseRetryStep {
    Deliver,
    Retry { delay: Duration },
    Failed(NetError),
}

pub(crate) fn evaluate_redirect_for_call(
    default_cfg: &RedirectConfig,
    call: &CallState,
    head: &ResponseHead,
) -> RedirectStep {
    let cfg = call.options.redirect.as_ref().unwrap_or(default_cfg);
    let location = head
        .headers
        .get_known(KnownHeader::Location)
        .map(HeaderValue::as_bytes);
    match RedirectSanitizer::next_request(
        cfg,
        &call.request,
        call.body_replayable,
        head.status,
        location,
        call.redirect_hops,
    ) {
        Ok(RedirectOutcome::NotRedirect) => RedirectStep::NotRedirect,
        Ok(RedirectOutcome::Follow {
            request, keep_body, ..
        }) => RedirectStep::Follow {
            next_request: request,
            keep_body,
        },
        Err(err) => RedirectStep::Failed(NetError::Redirect(err)),
    }
}

pub(crate) fn evaluate_response_retry_for_call<P: RetryPolicy>(
    retry_policy: &P,
    call: &mut CallState,
    head: &ResponseHead,
    now: Instant,
) -> ResponseRetryStep {
    let retry_after = parse_retry_after_header(&head.headers);
    let method = call.request.method.clone();
    let ctx = RetryContext {
        attempt: call.attempt,
        elapsed: now.saturating_duration_since(call.started_at),
        remaining_deadline: call.remaining_deadline(now),
        method: &method,
        is_idempotent_method: is_idempotent_method(&method),
        body_replayable: call.body_replayable,
        bytes_committed_to_wire: call.bytes_committed_to_wire,
        trigger: RetryTrigger::Response {
            status: head.status,
            retry_after,
            headers: &head.headers,
        },
    };
    match evaluate_retry(retry_policy, &ctx, &mut call.request) {
        RetryAction::DoNotRetry => ResponseRetryStep::Deliver,
        RetryAction::Retry { delay } => ResponseRetryStep::Retry { delay },
        RetryAction::RefusedNotReplayable => {
            ResponseRetryStep::Failed(NetError::RetryNotReplayable)
        }
        RetryAction::DeadlineExceeded => {
            ResponseRetryStep::Failed(NetError::DeadlineExceeded(CallStage::ReceiveHead))
        }
    }
}

#[inline]
pub(crate) fn effective_op_limit(
    stage_timeout: Option<Duration>,
    call_deadline: Option<Instant>,
    now: Instant,
) -> Option<Duration> {
    let rem = call_deadline.map(|d| d.saturating_duration_since(now));
    match (stage_timeout, rem) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    }
}

/// Ensures `request` has a consistent `scheme`, `authority`, `Host` header, and optional `Range`
/// header before entering DNS, pool, or wire encoding.
pub(crate) fn normalize_call_request<P: RetryPolicy>(
    request: &mut RequestHead,
    options: &CallOptions,
    config: &ClientConfig<P>,
) -> Result<(), NetError> {
    if request.target.is_empty() {
        return Err(NetError::InvalidRequest(
            "request target must not be empty".into(),
        ));
    }
    let scheme = options.scheme.or(request.scheme).unwrap_or_else(|| {
        match options.alpn_preference.unwrap_or(config.default_alpn) {
            AlpnPreference::Http3Only => Scheme::Https,
            _ => Scheme::Http,
        }
    });
    request.scheme = Some(scheme);

    if request.authority.is_none() {
        if let Some(host_val) = request.headers.get_known(KnownHeader::Host) {
            let auth = Authority::parse_bytes(host_val.as_bytes()).map_err(|err| {
                NetError::InvalidRequest(format!("invalid Host header authority: {err}"))
            })?;
            request.authority = Some(auth);
        } else if let Some(addr) = options.explicit_addr {
            let s = addr.to_string();
            let auth = Authority::parse(Piece::from(s.into_bytes())).map_err(|err| {
                NetError::InvalidRequest(format!("invalid explicit_addr authority: {err}"))
            })?;
            request.authority = Some(auth);
        } else {
            return Err(NetError::InvalidRequest(
                "request requires authority, Host header, or CallOptions::explicit_addr".into(),
            ));
        }
    }

    // Ensure `Host` header is present for HTTP/1.1 serialization and matches `request.authority`.
    if request.headers.get_known(KnownHeader::Host).is_none()
        && let Some(auth) = request.authority.as_ref()
    {
        let hv = HeaderValue::from_bytes(auth.as_str().as_bytes())
            .map_err(|err| NetError::InvalidRequest(format!("invalid Host header value: {err}")))?;
        request.headers.push(KnownHeader::Host, hv);
    }

    if let Some(byte_range) = options.range
        && request.headers.get_known(KnownHeader::Range).is_none()
    {
        request
            .headers
            .push(KnownHeader::Range, byte_range.to_header_value());
    }

    Ok(())
}

#[cfg(any(feature = "http2", feature = "http3"))]
pub(crate) fn clone_net_error_lossy(err: &NetError, fallback_stage: CallStage) -> NetError {
    match err {
        NetError::InvalidRequest(msg) => NetError::InvalidRequest(msg.clone()),
        NetError::Connect(e) => NetError::Connect(io::Error::new(e.kind(), e.to_string())),
        NetError::Io { stage, error } => NetError::Io {
            stage: *stage,
            error: io::Error::new(error.kind(), error.to_string()),
        },
        NetError::PeerClosed(stage) => NetError::PeerClosed(*stage),
        NetError::Protocol { stage, error } => NetError::Protocol {
            stage: *stage,
            error: *error,
        },
        NetError::H1Parse(e) => NetError::H1Parse(*e),
        NetError::H1Encode(e) => NetError::H1Encode(*e),
        #[cfg(feature = "tls")]
        NetError::Tls(e) => NetError::Tls(TlsError::KtlsUnavailable(e.to_string())),
        NetError::TlsUnavailable(msg) => NetError::TlsUnavailable(msg),
        NetError::TlsTruncated => NetError::TlsTruncated,
        NetError::TooManyInterimResponses { max } => {
            NetError::TooManyInterimResponses { max: *max }
        }
        NetError::UnexpectedInterim(s) => NetError::UnexpectedInterim(*s),
        NetError::Redirect(e) => NetError::Redirect(e.clone()),
        NetError::Range(e) => NetError::Range(*e),
        NetError::BodyAccounting(e) => NetError::BodyAccounting(*e),
        NetError::RetryNotReplayable => NetError::RetryNotReplayable,
        NetError::DeadlineExceeded(stage) => NetError::DeadlineExceeded(*stage),
        NetError::TimedOut(stage) => NetError::TimedOut(*stage),
        NetError::Canceled => NetError::Canceled,
        NetError::PoolExhausted => NetError::PoolExhausted,
        NetError::TimerCapacity => NetError::TimerCapacity,
        NetError::ClientStopped => NetError::ClientStopped,
        NetError::Dns(_) => NetError::PeerClosed(fallback_stage),
    }
}
