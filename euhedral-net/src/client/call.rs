//! Runtime implementation of [`EuhedralHttpClient<P>`] over `ControlPlaneLattice`, `AsyncIo`,
//! `Completions`, and `DnsResolver`.
//!
//! All mutable client state (connection pool, TCP/TLS/kTLS sockets, optional HTTP/3 QUIC
//! endpoints, and active call state machines) lives inside a single-writer `Station` +
//! `SourceCell<ClientState<P>>`, requiring zero locks on hot paths (`ES-1`, `ES-20`, `ES-21`).

use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::io;
use std::mem::take;
use std::net::SocketAddr;
#[cfg(feature = "http3")]
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
#[cfg(feature = "http3")]
use std::num::NonZeroU16;
use std::num::NonZeroUsize;
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering, fence};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

#[cfg(feature = "http3")]
use bytes::{Bytes, BytesMut};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{FrameSink, LatticeReceiver, LatticeSource, SourceCell};
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use euhedral_data_structures::collections::Slab;
use euhedral_data_structures::queues::{
    Consumer, MpscQueue, Multi, PointerMpscQueue, PointerSlot, Producer, Single,
};
use euhedral_graph::{Completions, TimerHandle};
use euhedral_hashing::hasher_api::mix_with_zero_check;
use euhedral_io::{
    AsyncIo, Cancelled, IoBuf, IoDone, IoDoneVectored, IoFrame, LimitPassed, OpId, OpOptions,
    OwnedSock, RawSock, VectoredBuf,
};
#[cfg(feature = "http3")]
use euhedral_io::{
    EcnCodepoint as IoEcn, UdpCapabilities, UdpGsoRejected, UdpRecvDone, UdpSendDone, UdpSendMeta,
    UdpSocketOptions,
};
#[cfg(feature = "tls")]
use euhedral_io::{KtlsSock, TlsRecordType, TlsRecvDone};
#[cfg(feature = "http3")]
use quinn_proto::{
    ClientConfig as QuinnClientConfig, ConnectionHandle, EcnCodepoint as QuicEcn,
    EndpointConfig as QuinnEndpointConfig, TransportConfig,
};
#[cfg(feature = "tls")]
use rustls_pki_types::ServerName;

use crate::dns::{AsyncDnsResolver, DnsCancelHandle, DnsError, DnsResolver, codec};
use crate::error::{ProtocolError, RefuseReason, Refused};
use crate::frame::{
    CancelHandle, ClientStreamHandle, CommunicationMethod, OutboundCmd, PendingByteBudget,
    ShardWake, StreamToken,
};
#[cfg(any(feature = "http2", feature = "http3"))]
use crate::message::Version;
use crate::message::{
    Authority, ConnectionMode, HeaderList, HeaderValue, KnownHeader, RequestHead, ResponseHead,
    Scheme,
};
use crate::piece::{Piece, PieceChain};
use crate::proto::TlsCloseKind;
use crate::proto::h1::{H1ClientConn, H1ParseError, H1ResponseEvent, ResponseBodyFraming};
#[cfg(feature = "http2")]
use crate::proto::h2::frame::H2ErrorCode;
#[cfg(feature = "http2")]
use crate::proto::h2::{H2Conn, H2Event, H2Role};
#[cfg(feature = "http3")]
use crate::proto::h3::frame::H3ErrorCode;
#[cfg(feature = "http3")]
use crate::proto::h3::{H3EndpointCore, H3EndpointEvent, H3Event, H3Role, H3Transmit};
use crate::station::{Drive, Post, Station};
#[cfg(feature = "tls")]
use crate::tls::{
    AlpnProtocol, CLOSE_NOTIFY_ALERT, CutoverOutcome, KtlsRecordAction, TlsDriver, TlsError,
    TlsPhase, UNEXPECTED_MESSAGE_ALERT,
};

use super::pool::{
    AlpnPreference, ConnectionPool, DirtyH1Reason, H1AcquireOutcome, H1ActiveConn, PoolKey,
    WaiterId,
};
#[cfg(any(feature = "http2", feature = "http3"))]
use super::pool::{MuxAcquireOutcome, MuxConnId, MuxProtocol, MuxStreamLease};
use super::range::{BodyAccounting, RangeOutcome, TrailingDisposition, validate_range_response};
use super::redirect::{RedirectOutcome, RedirectSanitizer};
use super::retry::{
    NoRetryPolicy, RetryAction, RetryCallStage, RetryContext, RetryPolicy, RetryTrigger,
    TransportFailure, evaluate_retry, is_idempotent_method, parse_retry_after_header,
};
use super::{
    CallOptions, CallStage, ClientConfig, ClientConfigError, ClientCounters, ClientResponseEvent,
    ClientResponseFrame, ClientResponseHandler, ClientResponseSource, NetError,
};

#[cfg(feature = "http3")]
const UDP_RECV_BUF_BYTES: usize = 64 * 1024;

#[cfg(unix)]
#[inline]
fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_fd()
}

#[cfg(windows)]
#[inline]
fn raw_sock(sock: &OwnedSock) -> RawSock {
    sock.as_raw_socket()
}

#[cfg(feature = "http3")]
#[inline]
fn io_to_quic_ecn(ecn: IoEcn) -> QuicEcn {
    match ecn {
        IoEcn::Ect0 => QuicEcn::Ect0,
        IoEcn::Ect1 => QuicEcn::Ect1,
        IoEcn::Ce => QuicEcn::Ce,
    }
}

#[cfg(feature = "http3")]
#[inline]
fn quic_to_io_ecn(ecn: QuicEcn) -> IoEcn {
    match ecn {
        QuicEcn::Ect0 => IoEcn::Ect0,
        QuicEcn::Ect1 => IoEcn::Ect1,
        QuicEcn::Ce => IoEcn::Ce,
    }
}

#[cfg(feature = "http3")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum UdpFamily {
    V4,
    V6,
}

#[cfg(feature = "http3")]
impl UdpFamily {
    #[inline]
    const fn from_addr(addr: SocketAddr) -> Self {
        match addr {
            SocketAddr::V4(_) => Self::V4,
            SocketAddr::V6(_) => Self::V6,
        }
    }
}

/// Identifies a pooled transport connection managed by `ClientActor`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum PoolConnRef {
    Tcp(usize),
    #[cfg(feature = "http3")]
    Quic {
        family: UdpFamily,
        handle: ConnectionHandle,
    },
}

// ============================================================================
// Monomorphized Per-Call Response Delivery (`Handler` and `ClientResponseSource`)
// ============================================================================

/// Type-erased call delivery sink owned by `CallState`; each implementation monomorphizes over the
/// caller's concrete `R: ClientResponseHandler`.
trait ResponseDelivery: Send {
    fn deliver(&mut self, event: ClientResponseEvent);

    /// Attempts to flush any buffered frames into a bounded `ClientResponseSource`.
    /// Returns `true` when no buffered frames remain.
    #[inline]
    fn flush_pending(&mut self) -> bool {
        true
    }

    /// Returns `true` when downstream backpressure should pause further RX / flow-control credit.
    #[inline]
    fn is_backpressured(&self) -> bool {
        false
    }

    /// Returns `true` when buffered frames are still awaiting queue space in `ClientResponseSource`.
    #[inline]
    fn has_pending(&self) -> bool {
        false
    }
}

struct HandlerShared<R: ClientResponseHandler> {
    handler: SourceCell<Option<R>>,
    events_tx: Producer<ClientResponseEvent, Multi>,
    events_rx: SourceCell<Consumer<ClientResponseEvent, Single>>,
    scheduled: AtomicBool,
    finished: AtomicBool,
    call_hash: u64,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
    notify_sink: Arc<QueueIngestSink>,
}

struct HandlerDrainFrame<R: ClientResponseHandler> {
    shared: Arc<HandlerShared<R>>,
}

impl<R: ClientResponseHandler> HandlerDrainFrame<R> {
    fn into_box(shared: Arc<HandlerShared<R>>) -> FrameBox {
        // Ordered by `call_hash`; intentionally has no `kill_switch` on the outer frame so
        // terminal `on_error(NetError::Canceled)` always executes once. Individual handler
        // callbacks receive a `FrameHeader` carrying `kill_switch`.
        let header = FrameHeader::new(shared.call_hash);
        FrameBox::new(header, Self { shared })
    }
}

impl<R: ClientResponseHandler> Frame for HandlerDrainFrame<R> {
    #[inline]
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        loop {
            let mut rx = self.shared.events_rx.enter();
            let mut handler_slot = self.shared.handler.enter();
            let mut cb_header = FrameHeader::with_kill_switch(
                self.shared.call_hash,
                Some(Arc::clone(&self.shared.kill_switch)),
            );
            let mut failed = false;

            while let Some(ev) = rx.poll() {
                if self.shared.finished.load(Ordering::Acquire) {
                    continue;
                }
                let Some(handler) = handler_slot.as_mut() else {
                    self.shared.finished.store(true, Ordering::Release);
                    continue;
                };
                match ev {
                    ClientResponseEvent::InterimHead(head) => {
                        handler.on_interim_head(head);
                    }
                    ClientResponseEvent::Head { head, .. } => {
                        if handler.on_head(head, &mut cb_header).is_err() {
                            failed = true;
                            break;
                        }
                    }
                    ClientResponseEvent::Pieces(pieces) => {
                        if handler.on_pieces(pieces, &mut cb_header).is_err() {
                            failed = true;
                            break;
                        }
                    }
                    ClientResponseEvent::Complete { trailers } => {
                        self.shared.finished.store(true, Ordering::Release);
                        let _ = handler.on_complete(trailers, &mut cb_header);
                        *handler_slot = None;
                    }
                    ClientResponseEvent::Error(err) => {
                        self.shared.finished.store(true, Ordering::Release);
                        handler.on_error(err);
                        *handler_slot = None;
                    }
                }
            }

            if failed {
                self.shared.finished.store(true, Ordering::Release);
                *handler_slot = None;
                drop(handler_slot);
                drop(rx);
                self.shared.scheduled.store(false, Ordering::SeqCst);
                self.shared.cancel_handle.cancel();
                return Ok(());
            }

            drop(handler_slot);
            drop(rx);
            // Dekker release: clear `scheduled`, then re-check queue so no event is stranded.
            self.shared.scheduled.store(false, Ordering::SeqCst);
            fence(Ordering::SeqCst);
            if self.shared.events_tx.is_empty()
                || self
                    .shared
                    .scheduled
                    .compare_exchange(false, true, Ordering::SeqCst, Ordering::Acquire)
                    .is_err()
            {
                break;
            }
        }
        Ok(())
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame.shared.finished.store(true, Ordering::Release);
        if let Some(mut slot) = frame.shared.handler.try_enter() {
            *slot = None;
        }
        frame.shared.scheduled.store(false, Ordering::SeqCst);
        frame.shared.cancel_handle.cancel();
    }
}

struct DirectHandlerDelivery<R: ClientResponseHandler> {
    shared: Arc<HandlerShared<R>>,
}

impl<R: ClientResponseHandler> ResponseDelivery for DirectHandlerDelivery<R> {
    #[inline]
    fn deliver(&mut self, event: ClientResponseEvent) {
        let _ = self.shared.events_tx.offer(event);
        fence(Ordering::SeqCst);
        if self
            .shared
            .scheduled
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::Acquire)
            .is_ok()
        {
            let _ = self
                .shared
                .notify_sink
                .offer(HandlerDrainFrame::into_box(Arc::clone(&self.shared)));
        }
    }
}

/// Delivery adapter for `server_stream_source` / `bidi_stream_source`: pushes one frame per
/// response event into `ClientResponseSource` (`StreamSourceHandle`) so downstream
/// `LatticeSource::request(demand)` / `pull(...)` governs execution.
struct SourceHandlerShared<R: ClientResponseHandler> {
    handler: SourceCell<Option<R>>,
    finished: AtomicBool,
    call_hash: u64,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
}

struct SourceEventFrame<R: ClientResponseHandler> {
    shared: Arc<SourceHandlerShared<R>>,
    event: Option<ClientResponseEvent>,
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

struct SourceHandlerDelivery<R: ClientResponseHandler> {
    shared: Arc<SourceHandlerShared<R>>,
    source: Arc<ClientResponseSource>,
    pending: VecDeque<(FrameBox, bool)>,
}

impl<R: ClientResponseHandler> SourceHandlerDelivery<R> {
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

impl<R: ClientResponseHandler> ResponseDelivery for SourceHandlerDelivery<R> {
    fn deliver(&mut self, event: ClientResponseEvent) {
        let is_terminal = matches!(
            event,
            ClientResponseEvent::Complete { .. } | ClientResponseEvent::Error(_)
        );
        let frame = FrameBox::new(
            FrameHeader::new(self.shared.call_hash),
            SourceEventFrame {
                shared: Arc::clone(&self.shared),
                event: Some(event),
            },
        );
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
}

struct RawSourceDelivery {
    call_hash: u64,
    source: Arc<ClientResponseSource>,
    pending: VecDeque<(FrameBox, bool)>,
}

impl RawSourceDelivery {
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

impl ResponseDelivery for RawSourceDelivery {
    fn deliver(&mut self, event: ClientResponseEvent) {
        let is_terminal = matches!(
            event,
            ClientResponseEvent::Complete { .. } | ClientResponseEvent::Error(_)
        );
        let frame = FrameBox::new(
            FrameHeader::new(self.call_hash),
            ClientResponseFrame::new(event),
        );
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
}

// ============================================================================
// Wake, IoFrame, and Timer Adapters (Zero-Closure Hot Path)
// ============================================================================

struct QueueFrameSink(Arc<QueueIngestSink>);

impl FrameSink for QueueFrameSink {
    #[inline]
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.0.offer(frame)
    }
}

struct CallWake<P: RetryPolicy> {
    actor: Weak<ClientActor<P>>,
    call_id: u64,
}

impl<P: RetryPolicy> fmt::Debug for CallWake<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CallWake")
            .field("call_id", &self.call_id)
            .finish()
    }
}

impl<P: RetryPolicy> ShardWake for CallWake<P> {
    #[inline]
    fn wake(&self) {
        if let Some(actor) = self.actor.upgrade() {
            actor.station.post(ClientEvent::CallWake(self.call_id));
        }
    }
}

struct ClientConnectIoFrame<P: RetryPolicy> {
    owner: Arc<ClientActor<P>>,
    conn_slot: usize,
    conn_gen: u32,
    outcome: Option<io::Result<()>>,
    delivered: bool,
}

impl<P: RetryPolicy> ClientConnectIoFrame<P> {
    fn new(owner: &Arc<ClientActor<P>>, conn_slot: usize, conn_gen: u32) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4943_4F4E_4E01);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                conn_slot,
                conn_gen,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let result = self.outcome.take().unwrap_or_else(|| {
            Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "connect abandoned",
            ))
        });
        self.owner.station.post(ClientEvent::TcpConnected {
            conn_slot: self.conn_slot,
            conn_gen: self.conn_gen,
            result,
        });
    }
}

impl<P: RetryPolicy> IoFrame<io::Result<()>> for ClientConnectIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: io::Result<()>) {
        self.outcome = Some(outcome);
    }
}

impl<P: RetryPolicy> Frame for ClientConnectIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<P: RetryPolicy> Drop for ClientConnectIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

struct ClientRecvIoFrame<P: RetryPolicy> {
    owner: Arc<ClientActor<P>>,
    conn_slot: usize,
    conn_gen: u32,
    outcome: Option<IoDone>,
    delivered: bool,
}

impl<P: RetryPolicy> ClientRecvIoFrame<P> {
    fn new(owner: &Arc<ClientActor<P>>, conn_slot: usize, conn_gen: u32) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4952_4543_5602);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                conn_slot,
                conn_gen,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| IoDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(io::ErrorKind::BrokenPipe, "recv abandoned")),
        });
        self.owner.station.post(ClientEvent::TcpRecvDone {
            conn_slot: self.conn_slot,
            conn_gen: self.conn_gen,
            done,
        });
    }
}

impl<P: RetryPolicy> IoFrame<IoDone> for ClientRecvIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDone) {
        self.outcome = Some(outcome);
    }
}

impl<P: RetryPolicy> Frame for ClientRecvIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<P: RetryPolicy> Drop for ClientRecvIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

struct ClientSendVecIoFrame<P: RetryPolicy> {
    owner: Arc<ClientActor<P>>,
    conn_slot: usize,
    conn_gen: u32,
    outcome: Option<IoDoneVectored>,
    delivered: bool,
}

impl<P: RetryPolicy> ClientSendVecIoFrame<P> {
    fn new(owner: &Arc<ClientActor<P>>, conn_slot: usize, conn_gen: u32) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4953_454E_4403);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                conn_slot,
                conn_gen,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| IoDoneVectored {
            buf: VectoredBuf::new(),
            result: Err(io::Error::new(io::ErrorKind::BrokenPipe, "send abandoned")),
        });
        self.owner.station.post(ClientEvent::TcpSendDone {
            conn_slot: self.conn_slot,
            conn_gen: self.conn_gen,
            done: Box::new(done),
        });
    }
}

impl<P: RetryPolicy> IoFrame<IoDoneVectored> for ClientSendVecIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDoneVectored) {
        self.outcome = Some(outcome);
    }
}

impl<P: RetryPolicy> Frame for ClientSendVecIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<P: RetryPolicy> Drop for ClientSendVecIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "tls")]
struct ClientRecvTlsIoFrame<P: RetryPolicy> {
    owner: Arc<ClientActor<P>>,
    conn_slot: usize,
    conn_gen: u32,
    outcome: Option<TlsRecvDone>,
    delivered: bool,
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> ClientRecvTlsIoFrame<P> {
    fn new(owner: &Arc<ClientActor<P>>, conn_slot: usize, conn_gen: u32) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_494B_5258_0404);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                conn_slot,
                conn_gen,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| TlsRecvDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "kTLS recv abandoned",
            )),
        });
        self.owner.station.post(ClientEvent::TcpRecvTlsDone {
            conn_slot: self.conn_slot,
            conn_gen: self.conn_gen,
            done,
        });
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> IoFrame<TlsRecvDone> for ClientRecvTlsIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: TlsRecvDone) {
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> Frame for ClientRecvTlsIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> Drop for ClientRecvTlsIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "tls")]
struct ClientSendControlIoFrame<P: RetryPolicy> {
    owner: Arc<ClientActor<P>>,
    conn_slot: usize,
    conn_gen: u32,
    outcome: Option<IoDone>,
    delivered: bool,
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> ClientSendControlIoFrame<P> {
    fn new(owner: &Arc<ClientActor<P>>, conn_slot: usize, conn_gen: u32) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_494B_5458_0505);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                conn_slot,
                conn_gen,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| IoDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "kTLS control send abandoned",
            )),
        });
        self.owner.station.post(ClientEvent::TcpSendControlDone {
            conn_slot: self.conn_slot,
            conn_gen: self.conn_gen,
            done,
        });
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> IoFrame<IoDone> for ClientSendControlIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: IoDone) {
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> Frame for ClientSendControlIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "tls")]
impl<P: RetryPolicy> Drop for ClientSendControlIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "http3")]
struct ClientUdpRecvIoFrame<P: RetryPolicy> {
    owner: Arc<ClientActor<P>>,
    family: UdpFamily,
    outcome: Option<UdpRecvDone>,
    delivered: bool,
}

#[cfg(feature = "http3")]
impl<P: RetryPolicy> ClientUdpRecvIoFrame<P> {
    fn new(owner: &Arc<ClientActor<P>>, family: UdpFamily) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4955_4452_0606);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                family,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| UdpRecvDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "UDP recv abandoned",
            )),
        });
        self.owner.station.post(ClientEvent::UdpRecvDone {
            family: self.family,
            done,
        });
    }
}

#[cfg(feature = "http3")]
impl<P: RetryPolicy> IoFrame<UdpRecvDone> for ClientUdpRecvIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: UdpRecvDone) {
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "http3")]
impl<P: RetryPolicy> Frame for ClientUdpRecvIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "http3")]
impl<P: RetryPolicy> Drop for ClientUdpRecvIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[cfg(feature = "http3")]
struct ClientUdpSendIoFrame<P: RetryPolicy> {
    owner: Arc<ClientActor<P>>,
    family: UdpFamily,
    send_id: u64,
    outcome: Option<UdpSendDone>,
    delivered: bool,
}

#[cfg(feature = "http3")]
impl<P: RetryPolicy> ClientUdpSendIoFrame<P> {
    fn new(owner: &Arc<ClientActor<P>>, family: UdpFamily, send_id: u64) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4955_4453_0707);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
                family,
                send_id,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }

    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        let done = self.outcome.take().unwrap_or_else(|| UdpSendDone {
            buf: IoBuf::default(),
            result: Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "UDP send abandoned",
            )),
        });
        self.owner.station.post(ClientEvent::UdpSendDone {
            family: self.family,
            send_id: self.send_id,
            done,
        });
    }
}

#[cfg(feature = "http3")]
impl<P: RetryPolicy> IoFrame<UdpSendDone> for ClientUdpSendIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: UdpSendDone) {
        self.outcome = Some(outcome);
    }
}

#[cfg(feature = "http3")]
impl<P: RetryPolicy> Frame for ClientUdpSendIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

#[cfg(feature = "http3")]
impl<P: RetryPolicy> Drop for ClientUdpSendIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

#[derive(Clone, Copy)]
enum ClientTimerKind {
    CallDeadline {
        call_id: u64,
    },
    RetryBackoff {
        call_id: u64,
        attempt: u32,
    },
    #[cfg(feature = "http3")]
    QuicTimeout {
        family: UdpFamily,
    },
}

struct ClientTimerFrame<P: RetryPolicy> {
    owner: Weak<ClientActor<P>>,
    kind: Option<ClientTimerKind>,
}

impl<P: RetryPolicy> ClientTimerFrame<P> {
    fn into_box(owner: &Arc<ClientActor<P>>, kind: ClientTimerKind) -> FrameBox {
        let mut header = FrameHeader::new(0x434C_4954_494D_4552);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        FrameBox::new(
            header,
            Self {
                owner: Arc::downgrade(owner),
                kind: Some(kind),
            },
        )
    }
}

impl<P: RetryPolicy> Frame for ClientTimerFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let (Some(owner), Some(kind)) = (self.owner.upgrade(), self.kind.take()) {
            match kind {
                ClientTimerKind::CallDeadline { call_id } => {
                    owner.station.post(ClientEvent::CallDeadlineFired(call_id));
                }
                ClientTimerKind::RetryBackoff { call_id, attempt } => {
                    owner
                        .station
                        .post(ClientEvent::RetryBackoffFired { call_id, attempt });
                }
                #[cfg(feature = "http3")]
                ClientTimerKind::QuicTimeout { family } => {
                    owner.station.post(ClientEvent::QuicTimeoutFired(family));
                }
            }
        }
        Ok(())
    }
}

struct DnsStoppedFrame<P: RetryPolicy> {
    owner: Weak<ClientActor<P>>,
}

impl<P: RetryPolicy> DnsStoppedFrame<P> {
    fn into_box(owner: &Arc<ClientActor<P>>) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(0x434C_4944_4E53_5354),
            Self {
                owner: Arc::downgrade(owner),
            },
        )
    }
}

impl<P: RetryPolicy> Frame for DnsStoppedFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(owner) = self.owner.upgrade() {
            owner.station.post(ClientEvent::OwnedDnsStopped);
        }
        Ok(())
    }
}

// ============================================================================
// Client Actor Events and Internal Connection / Call State
// ============================================================================

struct NewCallRequest {
    call_id: u64,
    method: CommunicationMethod,
    request: RequestHead,
    body: PieceChain,
    options: CallOptions,
    cancel_handle: CancelHandle,
    outbound_rx: Option<Consumer<OutboundCmd, Single>>,
    byte_budget: Option<Arc<PendingByteBudget>>,
    delivery: Box<dyn ResponseDelivery>,
}

enum ClientEvent {
    StartCall(Box<NewCallRequest>),
    CallWake(u64),
    DnsDone {
        call_id: u64,
        attempt: u32,
        result: Result<Vec<SocketAddr>, DnsError>,
    },
    CallDeadlineFired(u64),
    RetryBackoffFired {
        call_id: u64,
        attempt: u32,
    },
    TcpConnected {
        conn_slot: usize,
        conn_gen: u32,
        result: io::Result<()>,
    },
    TcpRecvDone {
        conn_slot: usize,
        conn_gen: u32,
        done: IoDone,
    },
    TcpSendDone {
        conn_slot: usize,
        conn_gen: u32,
        done: Box<IoDoneVectored>,
    },
    #[cfg(feature = "tls")]
    TcpRecvTlsDone {
        conn_slot: usize,
        conn_gen: u32,
        done: TlsRecvDone,
    },
    #[cfg(feature = "tls")]
    TcpSendControlDone {
        conn_slot: usize,
        conn_gen: u32,
        done: IoDone,
    },
    #[cfg(feature = "http3")]
    UdpRecvDone {
        family: UdpFamily,
        done: UdpRecvDone,
    },
    #[cfg(feature = "http3")]
    UdpSendDone {
        family: UdpFamily,
        send_id: u64,
        done: UdpSendDone,
    },
    #[cfg(feature = "http3")]
    QuicTimeoutFired(UdpFamily),
    Stop,
    OwnedDnsStopped,
}

enum TcpTransport {
    Plain(Option<OwnedSock>),
    #[cfg(feature = "tls")]
    Tls {
        sock: Option<OwnedSock>,
        driver: TlsDriver<KtlsSock>,
        pending_control_alert: Option<[u8; 2]>,
        close_notify_sent: bool,
        peer_close_notify: bool,
        rx_stopped_on_key_update: bool,
    },
}

enum TcpProto {
    /// Connecting or handshaking TLS before protocol selection completes.
    Pending,
    Http1(Box<H1ClientConn>),
    #[cfg(feature = "http2")]
    Http2(Box<H2Conn>),
}

struct PendingConnectInfo {
    call_id: u64,
    permit: Option<super::pool::ConnectPermit>,
    #[cfg(feature = "tls")]
    sni_host: String,
    use_tls: bool,
    alpn_pref: AlpnPreference,
}

struct TcpConn {
    conn_gen: u32,
    pool_key: PoolKey,
    transport: TcpTransport,
    proto: TcpProto,
    connecting: Option<PendingConnectInfo>,
    in_flight_connect: Option<OpId>,
    in_flight_rx: Option<OpId>,
    in_flight_tx: Option<OpId>,
    tx_plain: PieceChain,
    tx_wire: PieceChain,
    rx_leftover: VecDeque<Piece>,
    /// Active H1 call ID currently owning this connection.
    h1_call_id: Option<u64>,
    /// Active H2 stream IDs -> call IDs multiplexed on this connection.
    #[cfg(feature = "http2")]
    h2_streams: BTreeMap<u32, u64>,
    /// Pool `MuxConnId` when registered as an HTTP/2 multiplexed connection.
    #[cfg(feature = "http2")]
    mux_id: Option<MuxConnId>,
    /// Set when an idle H1 watch `recv` observes EOF, error, or unexpected trailing bytes.
    idle_stale: bool,
    closing: bool,
    abort_now: bool,
}

impl TcpConn {
    #[inline]
    fn has_in_flight_ops(&self) -> bool {
        self.in_flight_connect.is_some()
            || self.in_flight_rx.is_some()
            || self.in_flight_tx.is_some()
    }
}

#[cfg(feature = "http3")]
struct PendingUdpSend {
    op_id: OpId,
    transmit: H3Transmit,
}

#[cfg(feature = "http3")]
struct H3PendingConnect {
    call_id: u64,
    permit: Option<super::pool::ConnectPermit>,
    pool_key: PoolKey,
}

#[cfg(feature = "http3")]
struct H3ClientEndpoint {
    udp_sock: Option<OwnedSock>,
    udp_caps: UdpCapabilities,
    gso_disabled: bool,
    core: H3EndpointCore,
    in_flight_rx: Option<OpId>,
    pending_sends: BTreeMap<u64, PendingUdpSend>,
    next_send_id: u64,
    quic_timer: Option<(Instant, TimerHandle)>,
    pending_connects: BTreeMap<usize, H3PendingConnect>,
    handle_to_mux: BTreeMap<usize, MuxConnId>,
    handle_to_key: BTreeMap<usize, PoolKey>,
    streams: BTreeMap<(usize, u64), u64>,
    closing: bool,
    events_scratch: Vec<H3EndpointEvent>,
    transmits_scratch: Vec<H3Transmit>,
}

enum CallPhase {
    Init,
    ResolvingDns {
        attempt: u32,
        dns_cancel: DnsCancelHandle,
    },
    WaitingForPool {
        pool_key: PoolKey,
        waiter_id: WaiterId,
        addrs: Vec<SocketAddr>,
    },
    ConnectingTcp {
        conn_slot: usize,
        conn_gen: u32,
    },
    #[cfg(feature = "http3")]
    ConnectingQuic {
        family: UdpFamily,
        handle: ConnectionHandle,
    },
    ActiveH1 {
        active: H1ActiveConn<PoolConnRef>,
        conn_slot: usize,
        request_body_done: bool,
        response_keep_alive: bool,
        is_read_to_close: bool,
        accounting: BodyAccounting,
    },
    #[cfg(feature = "http2")]
    ActiveH2 {
        lease: MuxStreamLease,
        conn_slot: usize,
        stream_id: u32,
        accounting: BodyAccounting,
    },
    #[cfg(feature = "http3")]
    ActiveH3 {
        lease: MuxStreamLease,
        family: UdpFamily,
        handle: ConnectionHandle,
        stream_id: u64,
        accounting: BodyAccounting,
        pending_trailers: Option<HeaderList>,
    },
    WaitingRetry {
        attempt: u32,
        timer: TimerHandle,
    },
    Finished,
}

struct CallState {
    method: CommunicationMethod,
    request: RequestHead,
    body: PieceChain,
    options: CallOptions,
    cancel_handle: CancelHandle,
    outbound_rx: Option<Consumer<OutboundCmd, Single>>,
    byte_budget: Option<Arc<PendingByteBudget>>,
    delivery: Box<dyn ResponseDelivery>,
    started_at: Instant,
    deadline_at: Option<Instant>,
    deadline_timer: Option<TimerHandle>,
    attempt: u32,
    redirect_hops: usize,
    interim_seen: usize,
    body_replayable: bool,
    bytes_committed_to_wire: bool,
    head_delivered: bool,
    #[cfg(any(feature = "http2", feature = "http3"))]
    deferred_recv_credit_bytes: usize,
    phase: CallPhase,
}

impl CallState {
    #[inline]
    fn remaining_deadline(&self, now: Instant) -> Option<Duration> {
        self.deadline_at.map(|d| d.saturating_duration_since(now))
    }

    fn cancel_deadline_timer(&mut self) {
        if let Some(t) = self.deadline_timer.take() {
            t.cancel();
        }
    }
}

struct ClientState<P: RetryPolicy> {
    config: ClientConfig<P>,
    counters: Arc<ClientCounters>,
    io: Weak<AsyncIo>,
    timers: Option<Arc<Completions>>,
    dns: Option<Arc<dyn DnsResolver>>,
    owned_dns: Option<AsyncDnsResolver>,
    owned_dns_stopping: bool,
    pool: ConnectionPool<PoolConnRef, u64>,
    tcp_conns: Slab<TcpConn>,
    next_conn_gen: u32,
    #[cfg(feature = "http3")]
    h3_v4: Option<H3ClientEndpoint>,
    #[cfg(feature = "http3")]
    h3_v6: Option<H3ClientEndpoint>,
    calls: BTreeMap<u64, CallState>,
    draining_deliveries: BTreeMap<u64, Box<dyn ResponseDelivery>>,
    in_flight_ops: usize,
    stopping: bool,
    completed: bool,
    #[cfg(feature = "http2")]
    h2_events_scratch: Vec<H2Event>,
}

struct ClientActor<P: RetryPolicy> {
    stopped: AtomicBool,
    stop_completed: AtomicBool,
    stop_drained: AtomicBool,
    handles_dropped: AtomicBool,
    notify_sink: Arc<QueueIngestSink>,
    stop_waiters_prod: Producer<FrameBox, Multi, PointerSlot<FrameBox>>,
    stop_waiters_cons: SourceCell<Consumer<FrameBox, Single, PointerSlot<FrameBox>>>,
    next_call_id: AtomicU64,
    frame_seed: AtomicU64,
    counters: Arc<ClientCounters>,
    max_outbound_cmds: usize,
    max_pending_send_bytes: usize,
    source_queue_capacity: NonZeroUsize,
    state: SourceCell<ClientState<P>>,
    station: Station<Self>,
}

impl<P: RetryPolicy> ClientActor<P> {
    fn drain_stop_waiters(&self) {
        loop {
            let Some(mut cons) = self.stop_waiters_cons.try_enter() else {
                return;
            };
            while let Some(waiter) = cons.poll() {
                let _ = self.notify_sink.offer(waiter);
            }
            cons.release_seq_cst();
            if self.stop_waiters_prod.is_empty() {
                break;
            }
        }
    }

    #[inline]
    fn maybe_close_notify_sink(&self) {
        if self.stop_drained.load(Ordering::SeqCst) && self.handles_dropped.load(Ordering::SeqCst) {
            self.notify_sink.complete_gracefully();
        }
    }

    #[inline]
    fn deliver_terminal(
        state: &mut ClientState<P>,
        call_id: u64,
        mut delivery: Box<dyn ResponseDelivery>,
        event: ClientResponseEvent,
    ) {
        delivery.deliver(event);
        if delivery.has_pending() {
            state.draining_deliveries.insert(call_id, delivery);
        }
    }
}

impl<P: RetryPolicy> Drive for ClientActor<P> {
    type Event = ClientEvent;

    #[inline]
    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, event: Self::Event) {
        let mut state = self.state.enter();
        match event {
            ClientEvent::StartCall(req) => self.on_start_call(&mut state, *req),
            ClientEvent::CallWake(call_id) => self.on_call_wake(&mut state, call_id),
            ClientEvent::DnsDone {
                call_id,
                attempt,
                result,
            } => self.on_dns_done(&mut state, call_id, attempt, result),
            ClientEvent::CallDeadlineFired(call_id) => self.on_call_deadline(&mut state, call_id),
            ClientEvent::RetryBackoffFired { call_id, attempt } => {
                self.on_retry_backoff_fired(&mut state, call_id, attempt);
            }
            ClientEvent::TcpConnected {
                conn_slot,
                conn_gen,
                result,
            } => self.on_tcp_connected(&mut state, conn_slot, conn_gen, result),
            ClientEvent::TcpRecvDone {
                conn_slot,
                conn_gen,
                done,
            } => self.on_tcp_recv_done(&mut state, conn_slot, conn_gen, done),
            ClientEvent::TcpSendDone {
                conn_slot,
                conn_gen,
                done,
            } => self.on_tcp_send_done(&mut state, conn_slot, conn_gen, *done),
            #[cfg(feature = "tls")]
            ClientEvent::TcpRecvTlsDone {
                conn_slot,
                conn_gen,
                done,
            } => self.on_tcp_recv_tls_done(&mut state, conn_slot, conn_gen, done),
            #[cfg(feature = "tls")]
            ClientEvent::TcpSendControlDone {
                conn_slot,
                conn_gen,
                done,
            } => self.on_tcp_send_control_done(&mut state, conn_slot, conn_gen, done),
            #[cfg(feature = "http3")]
            ClientEvent::UdpRecvDone { family, done } => {
                self.on_udp_recv_done(&mut state, family, done);
            }
            #[cfg(feature = "http3")]
            ClientEvent::UdpSendDone {
                family,
                send_id,
                done,
            } => {
                self.on_udp_send_done(&mut state, family, send_id, done);
            }
            #[cfg(feature = "http3")]
            ClientEvent::QuicTimeoutFired(family) => {
                self.on_quic_timeout(&mut state, family);
            }
            ClientEvent::Stop => self.on_stop(&mut state),
            ClientEvent::OwnedDnsStopped => {
                state.owned_dns_stopping = false;
                state.owned_dns = None;
            }
        }
        self.check_stop_complete(&mut state);
    }
}

impl<P: RetryPolicy> LatticeSource for ClientActor<P> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.station.add_downstream(self.clone(), downstream);
    }

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    fn request(&self, demand: u64) {
        self.station.request(demand);
    }

    fn complete(&self) {
        self.station.complete();
    }

    fn is_complete(&self) -> bool {
        self.station.is_complete()
    }
}

// ============================================================================
// Core ClientActor Event Handlers
// ============================================================================

impl<P: RetryPolicy> ClientActor<P> {
    #[inline]
    fn now(&self, state: &ClientState<P>) -> Instant {
        state.timers.as_ref().map_or_else(Instant::now, |t| t.now())
    }

    fn next_conn_gen(state: &mut ClientState<P>) -> u32 {
        let g = state.next_conn_gen;
        state.next_conn_gen = state.next_conn_gen.wrapping_add(1).max(1);
        g
    }

    fn effective_op_limit(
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

    fn on_start_call(self: &Arc<Self>, state: &mut ClientState<P>, mut req: NewCallRequest) {
        if state.stopping {
            state.counters.inc_calls_failed();
            req.delivery
                .deliver(ClientResponseEvent::Error(NetError::ClientStopped));
            return;
        }

        let now = self.now(state);
        let deadline_at = req.options.deadline.and_then(|d| now.checked_add(d));

        // Normalize scheme, authority, Host header, and optional Range header up front.
        if let Err(err) = normalize_call_request(&mut req.request, &req.options, &state.config) {
            state.counters.inc_calls_failed();
            req.delivery.deliver(ClientResponseEvent::Error(err));
            return;
        }

        let deadline_timer = deadline_at.and_then(|dl| {
            state.timers.as_ref().and_then(|t| {
                t.at(
                    dl,
                    ClientTimerFrame::into_box(
                        self,
                        ClientTimerKind::CallDeadline {
                            call_id: req.call_id,
                        },
                    ),
                )
                .ok()
            })
        });

        let call_id = req.call_id;
        let body_replayable = !req.method.is_client_streaming();
        state.counters.inc_calls_started();
        state.calls.insert(
            call_id,
            CallState {
                method: req.method,
                request: req.request,
                body: req.body,
                options: req.options,
                cancel_handle: req.cancel_handle,
                outbound_rx: req.outbound_rx,
                byte_budget: req.byte_budget,
                delivery: req.delivery,
                started_at: now,
                deadline_at,
                deadline_timer,
                attempt: 1,
                redirect_hops: 0,
                interim_seen: 0,
                body_replayable,
                bytes_committed_to_wire: false,
                head_delivered: false,
                #[cfg(any(feature = "http2", feature = "http3"))]
                deferred_recv_credit_bytes: 0,
                phase: CallPhase::Init,
            },
        );

        self.begin_call_attempt(state, call_id);
    }

    fn on_call_wake(self: &Arc<Self>, state: &mut ClientState<P>, call_id: u64) {
        if let Some(mut draining) = state.draining_deliveries.remove(&call_id) {
            let _ = draining.flush_pending();
            if draining.has_pending() {
                state.draining_deliveries.insert(call_id, draining);
            }
            return;
        }
        let Some(canceled) = state
            .calls
            .get(&call_id)
            .map(|c| c.cancel_handle.is_canceled())
        else {
            return;
        };
        if canceled {
            self.cancel_active_call(state, call_id, NetError::Canceled);
            return;
        }
        // Flush any buffered `ClientResponseSource` frames and resume RX / flow-control credit
        // once downstream frees space in the bounded source queue.
        let mut resume_h1_slot: Option<usize> = None;
        #[cfg(feature = "http2")]
        let mut resume_h2: Option<(usize, u32, usize)> = None;
        #[cfg(feature = "http3")]
        let mut resume_h3: Option<(UdpFamily, ConnectionHandle, u64, usize)> = None;
        if let Some(call) = state.calls.get_mut(&call_id) {
            let _ = call.delivery.flush_pending();
            if !call.delivery.is_backpressured() {
                match &call.phase {
                    CallPhase::ActiveH1 { conn_slot, .. } => {
                        resume_h1_slot = Some(*conn_slot);
                    }
                    #[cfg(feature = "http2")]
                    CallPhase::ActiveH2 {
                        conn_slot,
                        stream_id,
                        ..
                    } if call.deferred_recv_credit_bytes > 0 => {
                        let credit = take(&mut call.deferred_recv_credit_bytes);
                        resume_h2 = Some((*conn_slot, *stream_id, credit));
                    }
                    #[cfg(feature = "http3")]
                    CallPhase::ActiveH3 {
                        family,
                        handle,
                        stream_id,
                        ..
                    } if call.deferred_recv_credit_bytes > 0 => {
                        let credit = take(&mut call.deferred_recv_credit_bytes);
                        resume_h3 = Some((*family, *handle, *stream_id, credit));
                    }
                    _ => {}
                }
            }
        }
        if let Some(conn_slot) = resume_h1_slot {
            self.drive_tcp_io(state, conn_slot);
        }
        #[cfg(feature = "http2")]
        if let Some((conn_slot, stream_id, credit)) = resume_h2 {
            if let Some(conn) = state.tcp_conns.get_mut(conn_slot)
                && let TcpProto::Http2(h2) = &mut conn.proto
            {
                h2.credit_stream_recv(stream_id, credit.min(u32::MAX as usize) as u32);
            }
            self.flush_h2_to_tx_plain(state, conn_slot);
            self.drive_tcp_io(state, conn_slot);
        }
        #[cfg(feature = "http3")]
        if let Some((family, handle, stream_id, credit)) = resume_h3 {
            let now = self.now(state);
            let mut extra_ev = Vec::new();
            let mut extra_tx = Vec::new();
            if let Some(ep) = h3_endpoint_mut(state, family) {
                ep.core.credit_stream_recv(
                    handle,
                    now,
                    stream_id,
                    credit,
                    &mut extra_ev,
                    &mut extra_tx,
                );
            }
            self.flush_h3_transmits(state, family, &mut extra_tx);
            self.process_h3_events(state, family, &mut extra_ev);
        }
        self.drain_call_outbound(state, call_id);
    }

    fn on_call_deadline(self: &Arc<Self>, state: &mut ClientState<P>, call_id: u64) {
        let Some(stage) = state.calls.get(&call_id).map(call_stage_of) else {
            return;
        };
        self.cancel_active_call(state, call_id, NetError::DeadlineExceeded(stage));
    }

    fn on_retry_backoff_fired(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        attempt: u32,
    ) {
        let matches = state.calls.get(&call_id).is_some_and(
            |c| matches!(c.phase, CallPhase::WaitingRetry { attempt: a, .. } if a == attempt),
        );
        if !matches {
            return;
        }
        if let Some(call) = state.calls.get_mut(&call_id) {
            call.phase = CallPhase::Init;
            call.interim_seen = 0;
            call.bytes_committed_to_wire = false;
        }
        self.begin_call_attempt(state, call_id);
    }

    fn begin_call_attempt(self: &Arc<Self>, state: &mut ClientState<P>, call_id: u64) {
        let now = self.now(state);
        let (host, port, explicit_addr, attempt, cancel_flag, deadline_at, canceled) = {
            let Some(call) = state.calls.get(&call_id) else {
                return;
            };
            if call.cancel_handle.is_canceled() {
                (
                    String::new(),
                    0,
                    None,
                    call.attempt,
                    Arc::clone(call.cancel_handle.kill_switch()),
                    call.deadline_at,
                    true,
                )
            } else if call.deadline_at.is_some_and(|d| now >= d) {
                self.finish_call_error(
                    state,
                    call_id,
                    NetError::DeadlineExceeded(CallStage::ResolveDns),
                );
                return;
            } else {
                let scheme = call.request.scheme.unwrap_or(Scheme::Http);
                let Some(auth) = call.request.authority.as_ref() else {
                    self.finish_call_error(
                        state,
                        call_id,
                        NetError::InvalidRequest("missing request authority".into()),
                    );
                    return;
                };
                (
                    auth.host_unbracketed().to_owned(),
                    auth.effective_port(scheme),
                    call.options.explicit_addr,
                    call.attempt,
                    Arc::clone(call.cancel_handle.kill_switch()),
                    call.deadline_at,
                    false,
                )
            }
        };

        if canceled {
            self.finish_call_error(state, call_id, NetError::Canceled);
            return;
        }

        if let Some(addr) = explicit_addr {
            self.acquire_connection_for_call(state, call_id, vec![addr]);
            return;
        }

        if let Some(ip) = codec::parse_ip_literal(&host) {
            self.acquire_connection_for_call(state, call_id, vec![SocketAddr::new(ip, port)]);
            return;
        }

        let Some(dns) = state.dns.clone() else {
            self.finish_call_error(state, call_id, NetError::Dns(DnsError::NoServers));
            return;
        };

        let actor = Arc::clone(self);
        let then = Box::new(move |result: Result<Vec<SocketAddr>, DnsError>| {
            Post::new(
                actor,
                ClientEvent::DnsDone {
                    call_id,
                    attempt,
                    result,
                },
            )
        });

        match dns.resolve(&host, port, &cancel_flag, deadline_at, then) {
            Ok(dns_cancel) => {
                if let Some(call) = state.calls.get_mut(&call_id) {
                    call.phase = CallPhase::ResolvingDns {
                        attempt,
                        dns_cancel,
                    };
                }
            }
            Err(_) => {
                self.finish_call_error(state, call_id, NetError::Dns(DnsError::Refused));
            }
        }
    }

    fn on_dns_done(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        attempt: u32,
        result: Result<Vec<SocketAddr>, DnsError>,
    ) {
        let valid = state.calls.get(&call_id).is_some_and(
            |c| matches!(c.phase, CallPhase::ResolvingDns { attempt: a, .. } if a == attempt),
        );
        if !valid {
            return;
        }
        if state
            .calls
            .get(&call_id)
            .is_some_and(|c| c.cancel_handle.is_canceled())
        {
            self.finish_call_error(state, call_id, NetError::Canceled);
            return;
        }

        match result {
            Ok(addrs) if !addrs.is_empty() => {
                self.acquire_connection_for_call(state, call_id, addrs);
            }
            Ok(_) => {
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::ResolveDns,
                    true,
                    TransportFailure::Dns,
                    NetError::Dns(DnsError::NoRecords),
                );
            }
            Err(DnsError::Canceled) => {
                self.finish_call_error(state, call_id, NetError::Canceled);
            }
            Err(err) => {
                let failure = match &err {
                    DnsError::Timeout => TransportFailure::TimedOut,
                    _ => TransportFailure::Dns,
                };
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::ResolveDns,
                    true,
                    failure,
                    NetError::Dns(err),
                );
            }
        }
    }

    fn effective_alpn(&self, state: &ClientState<P>, call: &CallState) -> AlpnPreference {
        if let Some(pref) = call.options.alpn_preference {
            return pref;
        }
        let scheme = call.request.scheme.unwrap_or(Scheme::Http);
        match state.config.default_alpn {
            AlpnPreference::Http2OrHttp1 if scheme == Scheme::Http => AlpnPreference::Http1Only,
            other => other,
        }
    }

    fn acquire_connection_for_call(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        addrs: Vec<SocketAddr>,
    ) {
        let now = self.now(state);
        let (scheme, authority, tls_profile, alpn_pref) = {
            let Some(call) = state.calls.get(&call_id) else {
                return;
            };
            if call.cancel_handle.is_canceled() {
                self.finish_call_error(state, call_id, NetError::Canceled);
                return;
            }
            let scheme = call.request.scheme.unwrap_or(Scheme::Http);
            let Some(auth) = call.request.authority.clone() else {
                self.finish_call_error(
                    state,
                    call_id,
                    NetError::InvalidRequest("missing request authority".into()),
                );
                return;
            };
            let alpn_pref = self.effective_alpn(state, call);
            (scheme, auth, call.options.tls_profile, alpn_pref)
        };

        // Validate protocol feature & TLS requirements before touching pool state.
        let want_h3 = match alpn_pref {
            AlpnPreference::Http3Only => {
                #[cfg(not(feature = "http3"))]
                {
                    self.finish_call_error(
                        state,
                        call_id,
                        NetError::TlsUnavailable("HTTP/3 requires the `http3` crate feature"),
                    );
                    return;
                }
                #[cfg(feature = "http3")]
                {
                    if state.config.quic_tls.is_none() {
                        self.finish_call_error(
                            state,
                            call_id,
                            NetError::TlsUnavailable(
                                "HTTP/3 requires ClientConfig::quic_tls to be configured",
                            ),
                        );
                        return;
                    }
                    true
                }
            }
            AlpnPreference::Http3OrLower => {
                #[cfg(feature = "http3")]
                {
                    scheme == Scheme::Https && state.config.quic_tls.is_some()
                }
                #[cfg(not(feature = "http3"))]
                {
                    false
                }
            }
            _ => false,
        };

        if !want_h3 && scheme == Scheme::Https {
            #[cfg(not(feature = "tls"))]
            {
                self.finish_call_error(
                    state,
                    call_id,
                    NetError::TlsUnavailable("HTTPS requires the `tls` crate feature"),
                );
                return;
            }
            #[cfg(feature = "tls")]
            if state.config.tls.is_none() {
                self.finish_call_error(
                    state,
                    call_id,
                    NetError::TlsUnavailable("HTTPS requires ClientConfig::tls to be configured"),
                );
                return;
            }
        }

        if alpn_pref == AlpnPreference::Http2Only {
            #[cfg(not(feature = "http2"))]
            {
                self.finish_call_error(
                    state,
                    call_id,
                    NetError::InvalidRequest("HTTP/2 requires the `http2` crate feature".into()),
                );
                return;
            }
        }

        let pool_key = PoolKey::from_authority(scheme, &authority, tls_profile, alpn_pref);
        let remote = addrs[0];

        // ---- HTTP/3 over QUIC ----
        #[cfg(feature = "http3")]
        if want_h3 {
            let mut evicted = Vec::new();
            let outcome = state
                .pool
                .acquire_mux_stream(&pool_key, now, |c| evicted.push(c));
            self.close_evicted_conns(state, evicted);
            match outcome {
                MuxAcquireOutcome::Stream(lease) => {
                    state.counters.inc_connections_reused();
                    self.open_h3_stream_on_lease(state, call_id, lease);
                }
                MuxAcquireOutcome::ConnectNew(permit) => {
                    self.start_quic_connect(
                        state,
                        call_id,
                        permit,
                        pool_key,
                        remote,
                        authority.host_unbracketed().to_owned(),
                    );
                }
                MuxAcquireOutcome::AtCapacity => {
                    self.enqueue_pool_waiter(state, call_id, pool_key, addrs);
                }
                MuxAcquireOutcome::Refused => {
                    self.finish_call_error(state, call_id, NetError::PoolExhausted);
                }
            }
            return;
        }

        // ---- HTTP/2 (only, or existing mux connection under Http2OrHttp1) ----
        #[cfg(feature = "http2")]
        {
            let try_mux_first = alpn_pref == AlpnPreference::Http2Only
                || (alpn_pref == AlpnPreference::Http2OrHttp1
                    && scheme == Scheme::Https
                    && state.pool.origin_mux_connections(&pool_key) > 0);
            if try_mux_first {
                let mut evicted = Vec::new();
                let outcome = state
                    .pool
                    .acquire_mux_stream(&pool_key, now, |c| evicted.push(c));
                self.close_evicted_conns(state, evicted);
                match outcome {
                    MuxAcquireOutcome::Stream(lease) => {
                        state.counters.inc_connections_reused();
                        self.open_h2_stream_on_lease(state, call_id, lease);
                    }
                    MuxAcquireOutcome::ConnectNew(permit) => {
                        self.start_tcp_connect(
                            state,
                            call_id,
                            permit,
                            pool_key,
                            remote,
                            scheme == Scheme::Https,
                            alpn_pref,
                            authority.host_unbracketed().to_owned(),
                        );
                    }
                    MuxAcquireOutcome::AtCapacity => {
                        self.enqueue_pool_waiter(state, call_id, pool_key, addrs);
                    }
                    MuxAcquireOutcome::Refused => {
                        self.finish_call_error(state, call_id, NetError::PoolExhausted);
                    }
                }
                return;
            }
        }

        // ---- HTTP/1.1 (or fresh TLS Http2OrHttp1 negotiation) ----
        let mut evicted = Vec::new();
        let outcome = {
            let tcp_conns = &state.tcp_conns;
            state.pool.acquire_h1(
                &pool_key,
                now,
                |conn_ref| match *conn_ref {
                    PoolConnRef::Tcp(slot) => tcp_conns
                        .get(slot)
                        .is_none_or(|c| c.idle_stale || c.closing || c.abort_now),
                    #[cfg(feature = "http3")]
                    PoolConnRef::Quic { .. } => true,
                },
                |c| evicted.push(c),
            )
        };
        self.close_evicted_conns(state, evicted);

        match outcome {
            H1AcquireOutcome::Reused(active) => {
                state.counters.inc_connections_reused();
                #[allow(irrefutable_let_patterns)]
                let PoolConnRef::Tcp(slot) = *active.conn() else {
                    unreachable!("H1 pool only stores Tcp slots");
                };
                self.dispatch_h1_request(state, call_id, active, slot);
            }
            H1AcquireOutcome::ConnectNew(permit) => {
                self.start_tcp_connect(
                    state,
                    call_id,
                    permit,
                    pool_key,
                    remote,
                    scheme == Scheme::Https,
                    alpn_pref,
                    authority.host_unbracketed().to_owned(),
                );
            }
            H1AcquireOutcome::AtCapacity => {
                self.enqueue_pool_waiter(state, call_id, pool_key, addrs);
            }
            H1AcquireOutcome::Refused => {
                self.finish_call_error(state, call_id, NetError::PoolExhausted);
            }
        }
    }

    fn enqueue_pool_waiter(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        pool_key: PoolKey,
        addrs: Vec<SocketAddr>,
    ) {
        match state.pool.enqueue_waiter(&pool_key, call_id) {
            Ok(waiter_id) => {
                if let Some(call) = state.calls.get_mut(&call_id) {
                    call.phase = CallPhase::WaitingForPool {
                        pool_key,
                        waiter_id,
                        addrs,
                    };
                }
            }
            Err(_) => {
                self.finish_call_error(state, call_id, NetError::PoolExhausted);
            }
        }
    }

    fn wake_next_waiter(self: &Arc<Self>, state: &mut ClientState<P>, key: &PoolKey) {
        while let Some(waiter_call_id) = state.pool.pop_next_waiter(key) {
            let addrs = {
                let Some(call) = state.calls.get_mut(&waiter_call_id) else {
                    continue;
                };
                match std::mem::replace(&mut call.phase, CallPhase::Init) {
                    CallPhase::WaitingForPool { addrs, .. } => addrs,
                    other => {
                        call.phase = other;
                        continue;
                    }
                }
            };
            self.acquire_connection_for_call(state, waiter_call_id, addrs);
            break;
        }
    }

    // ========================================================================
    // TCP / TLS / kTLS Connection Management
    // ========================================================================

    #[allow(clippy::too_many_arguments)]
    fn start_tcp_connect(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        permit: super::pool::ConnectPermit,
        pool_key: PoolKey,
        remote: SocketAddr,
        use_tls: bool,
        alpn_pref: AlpnPreference,
        #[allow(unused_variables)] sni_host: String,
    ) {
        let Some(io) = state.io.upgrade() else {
            state.pool.abort_connect(permit);
            self.finish_call_error(state, call_id, NetError::ClientStopped);
            self.wake_next_waiter(state, &pool_key);
            return;
        };

        let sock = match io.socket_for(remote) {
            Ok(s) => s,
            Err(err) => {
                state.pool.abort_connect(permit);
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::Connect,
                    true,
                    TransportFailure::Connect,
                    NetError::Connect(err),
                );
                self.wake_next_waiter(state, &pool_key);
                return;
            }
        };
        if state.config.tcp_nodelay {
            let _ = io.set_tcp_nodelay(raw_sock(&sock), true);
        }

        let now = self.now(state);
        let call_deadline = state.calls.get(&call_id).and_then(|c| c.deadline_at);
        let limit = Self::effective_op_limit(state.config.connect_timeout, call_deadline, now);
        if limit == Some(Duration::ZERO) {
            state.pool.abort_connect(permit);
            self.finish_call_error(
                state,
                call_id,
                NetError::DeadlineExceeded(CallStage::Connect),
            );
            self.wake_next_waiter(state, &pool_key);
            return;
        }

        let conn_gen = Self::next_conn_gen(state);
        let raw = raw_sock(&sock);
        let conn_slot = state.tcp_conns.insert(TcpConn {
            conn_gen,
            pool_key: pool_key.clone(),
            transport: TcpTransport::Plain(Some(sock)),
            proto: TcpProto::Pending,
            connecting: Some(PendingConnectInfo {
                call_id,
                permit: Some(permit),
                #[cfg(feature = "tls")]
                sni_host,
                use_tls,
                alpn_pref,
            }),
            in_flight_connect: None,
            in_flight_rx: None,
            in_flight_tx: None,
            tx_plain: PieceChain::empty(),
            tx_wire: PieceChain::empty(),
            rx_leftover: VecDeque::new(),
            h1_call_id: None,
            #[cfg(feature = "http2")]
            h2_streams: BTreeMap::new(),
            #[cfg(feature = "http2")]
            mux_id: None,
            idle_stale: false,
            closing: false,
            abort_now: false,
        });

        let frame = ClientConnectIoFrame::new(self, conn_slot, conn_gen);
        match io.connect_frame_with(raw, remote, OpOptions { limit }, frame) {
            Ok(op_id) => {
                state.in_flight_ops += 1;
                state.tcp_conns[conn_slot].in_flight_connect = Some(op_id);
                if let Some(call) = state.calls.get_mut(&call_id) {
                    call.phase = CallPhase::ConnectingTcp {
                        conn_slot,
                        conn_gen,
                    };
                }
            }
            Err(mut refused) => {
                refused.then.disarm();
                if let Some(mut conn) = state.tcp_conns.remove(conn_slot)
                    && let Some(mut info) = conn.connecting.take()
                    && let Some(p) = info.permit.take()
                {
                    state.pool.abort_connect(p);
                }
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::Connect,
                    true,
                    TransportFailure::Connect,
                    NetError::Connect(refused.error),
                );
                self.wake_next_waiter(state, &pool_key);
            }
        }
    }

    fn on_tcp_connected(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        conn_gen: u32,
        result: io::Result<()>,
    ) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        if conn.conn_gen != conn_gen {
            return;
        }
        conn.in_flight_connect = None;

        if state.stopping || conn.abort_now || conn.closing {
            self.cleanup_failed_connecting_tcp(state, conn_slot, None);
            return;
        }

        if let Err(err) = result {
            let is_timeout = LimitPassed::is(&err);
            let is_canceled = Cancelled::is(&err);
            let call_id = state
                .tcp_conns
                .get(conn_slot)
                .and_then(|c| c.connecting.as_ref().map(|i| i.call_id));
            self.cleanup_failed_connecting_tcp(state, conn_slot, None);
            if let Some(cid) = call_id {
                if is_canceled
                    || state
                        .calls
                        .get(&cid)
                        .is_some_and(|c| c.cancel_handle.is_canceled())
                {
                    self.finish_call_error(state, cid, NetError::Canceled);
                } else if is_timeout {
                    let net_err = if state
                        .calls
                        .get(&cid)
                        .is_some_and(|c| c.deadline_at.is_some_and(|d| self.now(state) >= d))
                    {
                        NetError::DeadlineExceeded(CallStage::Connect)
                    } else {
                        NetError::TimedOut(CallStage::Connect)
                    };
                    self.handle_transport_failure(
                        state,
                        cid,
                        RetryCallStage::Connect,
                        true,
                        TransportFailure::TimedOut,
                        net_err,
                    );
                } else {
                    self.handle_transport_failure(
                        state,
                        cid,
                        RetryCallStage::Connect,
                        true,
                        TransportFailure::Connect,
                        NetError::Connect(err),
                    );
                }
            }
            return;
        }

        // TCP connected cleanly. Check if the waiting call was canceled meanwhile.
        let (call_id, use_tls, alpn_pref) = {
            let Some(info) = state.tcp_conns[conn_slot].connecting.as_ref() else {
                self.close_tcp_conn(state, conn_slot);
                return;
            };
            (info.call_id, info.use_tls, info.alpn_pref)
        };
        if state
            .calls
            .get(&call_id)
            .is_none_or(|c| c.cancel_handle.is_canceled())
        {
            self.cleanup_failed_connecting_tcp(state, conn_slot, Some(NetError::Canceled));
            return;
        }

        state.counters.inc_connections_opened();

        if use_tls {
            #[cfg(feature = "tls")]
            {
                let Some(tls_cfg) = state.config.tls.clone() else {
                    self.cleanup_failed_connecting_tcp(
                        state,
                        conn_slot,
                        Some(NetError::TlsUnavailable("missing ClientConfig::tls")),
                    );
                    return;
                };
                let sni_host = state.tcp_conns[conn_slot]
                    .connecting
                    .as_ref()
                    .expect("connecting info")
                    .sni_host
                    .clone();
                let server_name = match ServerName::try_from(sni_host) {
                    Ok(sn) => sn,
                    Err(_) => {
                        self.cleanup_failed_connecting_tcp(
                            state,
                            conn_slot,
                            Some(NetError::InvalidRequest("invalid TLS server name".into())),
                        );
                        return;
                    }
                };
                let driver = match tls_cfg.new_driver::<KtlsSock>(server_name) {
                    Ok(d) => d,
                    Err(err) => {
                        self.cleanup_failed_connecting_tcp(
                            state,
                            conn_slot,
                            Some(NetError::Tls(err)),
                        );
                        return;
                    }
                };
                let sock = match &mut state.tcp_conns[conn_slot].transport {
                    TcpTransport::Plain(s) => s.take(),
                    TcpTransport::Tls { sock, .. } => sock.take(),
                };
                state.tcp_conns[conn_slot].transport = TcpTransport::Tls {
                    sock,
                    driver,
                    pending_control_alert: None,
                    close_notify_sent: false,
                    peer_close_notify: false,
                    rx_stopped_on_key_update: false,
                };
                // Drain ClientHello and start TLS handshake I/O.
                self.drive_tcp_io(state, conn_slot);
                return;
            }
            #[cfg(not(feature = "tls"))]
            {
                self.cleanup_failed_connecting_tcp(
                    state,
                    conn_slot,
                    Some(NetError::TlsUnavailable("tls feature disabled")),
                );
                return;
            }
        }

        // Cleartext TCP ready: activate as h2c or HTTP/1.1 immediately.
        #[cfg(feature = "http2")]
        let is_h2 = alpn_pref == AlpnPreference::Http2Only;
        #[cfg(not(feature = "http2"))]
        let is_h2 = {
            let _ = alpn_pref;
            false
        };
        self.activate_connected_tcp(state, conn_slot, is_h2);
    }

    fn activate_connected_tcp(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        use_h2: bool,
    ) {
        let now = self.now(state);
        let Some(mut info) = state
            .tcp_conns
            .get_mut(conn_slot)
            .and_then(|c| c.connecting.take())
        else {
            return;
        };
        let Some(permit) = info.permit.take() else {
            return;
        };
        let call_id = info.call_id;
        #[cfg(feature = "http2")]
        let pool_key = state.tcp_conns[conn_slot].pool_key.clone();

        #[cfg(feature = "http2")]
        if use_h2 {
            let h2 = H2Conn::new(H2Role::Client, state.config.h2)
                .expect("H2Config validated at startup");
            state.tcp_conns[conn_slot].proto = TcpProto::Http2(Box::new(h2));
            let peer_max = state.config.pool.max_h2_streams_per_conn;
            let mux_id = state.pool.activate_mux(
                permit,
                MuxProtocol::Http2,
                PoolConnRef::Tcp(conn_slot),
                peer_max,
                now,
            );
            state.tcp_conns[conn_slot].mux_id = Some(mux_id);

            // Acquire the first stream lease on the newly activated H2 connection for this call.
            let mut evicted = Vec::new();
            let outcome = state
                .pool
                .acquire_mux_stream(&pool_key, now, |c| evicted.push(c));
            self.close_evicted_conns(state, evicted);
            match outcome {
                MuxAcquireOutcome::Stream(lease) => {
                    self.open_h2_stream_on_lease(state, call_id, lease);
                }
                MuxAcquireOutcome::ConnectNew(extra) => {
                    state.pool.abort_connect(extra);
                    self.finish_call_error(state, call_id, NetError::PoolExhausted);
                }
                _ => {
                    self.finish_call_error(state, call_id, NetError::PoolExhausted);
                }
            }
            // Also wake any other waiting calls for this origin that can multiplex onto this H2 conn!
            self.wake_next_waiter(state, &pool_key);
            return;
        }
        #[cfg(not(feature = "http2"))]
        let _ = use_h2;

        // HTTP/1.1 activation.
        let h1 = H1ClientConn::new(state.config.h1).expect("H1Limits validated at startup");
        state.tcp_conns[conn_slot].proto = TcpProto::Http1(Box::new(h1));
        let active = state
            .pool
            .activate_h1(permit, PoolConnRef::Tcp(conn_slot), now);
        self.dispatch_h1_request(state, call_id, active, conn_slot);
    }

    fn dispatch_h1_request(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        active: H1ActiveConn<PoolConnRef>,
        conn_slot: usize,
    ) {
        if state.tcp_conns.get(conn_slot).is_none() {
            let dirty = active.into_dirty_close(DirtyH1Reason::IoOrProtocolError);
            let _ = state.pool.close_dirty_h1(dirty);
            self.finish_call_error(state, call_id, NetError::PeerClosed(CallStage::SendHead));
            return;
        }
        let (method, request, body) = {
            let Some(call) = state.calls.get(&call_id) else {
                let dirty = active.into_dirty_close(DirtyH1Reason::Canceled);
                let _ = state.pool.close_dirty_h1(dirty);
                self.close_tcp_conn(state, conn_slot);
                return;
            };
            (call.method, call.request.clone(), call.body.clone())
        };

        let encode_res = {
            let conn = &mut state.tcp_conns[conn_slot];
            let TcpProto::Http1(h1) = &mut conn.proto else {
                let dirty = active.into_dirty_close(DirtyH1Reason::IoOrProtocolError);
                let _ = state.pool.close_dirty_h1(dirty);
                self.close_tcp_conn(state, conn_slot);
                self.finish_call_error(
                    state,
                    call_id,
                    NetError::InvalidRequest("connection is not HTTP/1.1".into()),
                );
                return;
            };
            if method.is_client_streaming() {
                h1.start_request_chunked(&request, ConnectionMode::KeepAlive, &mut conn.tx_plain)
            } else {
                h1.start_request_fixed(
                    &request,
                    body,
                    ConnectionMode::KeepAlive,
                    &mut conn.tx_plain,
                )
            }
        };

        if let Err(err) = encode_res {
            let dirty = active.into_dirty_close(DirtyH1Reason::IoOrProtocolError);
            let _ = state.pool.close_dirty_h1(dirty);
            self.close_tcp_conn(state, conn_slot);
            self.finish_call_error(state, call_id, NetError::H1Encode(err));
            return;
        }

        state.tcp_conns[conn_slot].h1_call_id = Some(call_id);
        let req_body_done = !method.is_client_streaming();
        if let Some(call) = state.calls.get_mut(&call_id) {
            call.phase = CallPhase::ActiveH1 {
                active,
                conn_slot,
                request_body_done: req_body_done,
                response_keep_alive: true,
                is_read_to_close: false,
                accounting: BodyAccounting::unbounded(),
            };
        }

        // Drain any already-queued streaming pieces/complete from ClientStreamHandle.
        if method.is_client_streaming() {
            self.drain_call_outbound(state, call_id);
        }
        self.drive_tcp_io(state, conn_slot);
    }

    #[cfg(feature = "http2")]
    fn open_h2_stream_on_lease(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        lease: MuxStreamLease,
    ) {
        let Some(PoolConnRef::Tcp(conn_slot)) = state.pool.mux_conn(lease.conn_id()).copied()
        else {
            let now = self.now(state);
            let _ = state.pool.release_mux_stream(lease, now);
            self.finish_call_error(state, call_id, NetError::PeerClosed(CallStage::SendHead));
            return;
        };
        if state.tcp_conns.get(conn_slot).is_none() {
            let now = self.now(state);
            let _ = state.pool.release_mux_stream(lease, now);
            self.finish_call_error(state, call_id, NetError::PeerClosed(CallStage::SendHead));
            return;
        }

        let (method, mut request, body) = {
            let Some(call) = state.calls.get(&call_id) else {
                let now = self.now(state);
                let _ = state.pool.release_mux_stream(lease, now);
                return;
            };
            (call.method, call.request.clone(), call.body.clone())
        };
        request.version = Version::Http2;
        if request.scheme.is_none() {
            request.scheme = Some(Scheme::Https);
        }

        let end_head_only = !method.is_client_streaming() && body.is_empty();
        let open_res = {
            let TcpProto::Http2(h2) = &mut state.tcp_conns[conn_slot].proto else {
                let now = self.now(state);
                let _ = state.pool.release_mux_stream(lease, now);
                self.finish_call_error(
                    state,
                    call_id,
                    NetError::InvalidRequest("connection is not HTTP/2".into()),
                );
                return;
            };
            let res = h2.open_request(&request, end_head_only);
            match res {
                Ok(stream_id) => {
                    if !method.is_client_streaming() && !body.is_empty() {
                        match h2.send_data(stream_id, body, true) {
                            Ok(()) => Ok(stream_id),
                            Err(e) => Err(e),
                        }
                    } else {
                        Ok(stream_id)
                    }
                }
                Err(e) => Err(e),
            }
        };

        let stream_id = match open_res {
            Ok(id) => id,
            Err(_) => {
                let now = self.now(state);
                if let Some(evicted) = state.pool.release_mux_stream(lease, now) {
                    self.close_evicted_conns(state, vec![evicted]);
                }
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::SendHead,
                    true,
                    TransportFailure::Protocol(ProtocolError::ProtocolViolation),
                    NetError::Protocol {
                        stage: CallStage::SendHead,
                        error: ProtocolError::ProtocolViolation,
                    },
                );
                return;
            }
        };

        state.tcp_conns[conn_slot]
            .h2_streams
            .insert(stream_id, call_id);
        if let Some(call) = state.calls.get_mut(&call_id) {
            call.phase = CallPhase::ActiveH2 {
                lease,
                conn_slot,
                stream_id,
                accounting: BodyAccounting::unbounded(),
            };
        }

        if method.is_client_streaming() {
            self.drain_call_outbound(state, call_id);
        }
        self.flush_h2_to_tx_plain(state, conn_slot);
        self.drive_tcp_io(state, conn_slot);
    }

    #[cfg(feature = "http2")]
    fn flush_h2_to_tx_plain(&self, state: &mut ClientState<P>, conn_slot: usize) {
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        let TcpProto::Http2(h2) = &mut conn.proto else {
            return;
        };
        loop {
            let written = h2.poll_write(&mut conn.tx_plain, 64 * 1024);
            if written == 0 {
                break;
            }
        }
    }

    fn drain_call_outbound(self: &Arc<Self>, state: &mut ClientState<P>, call_id: u64) {
        let batch_limit = state.config.outbound_drain_batch;
        let mut drained = 0usize;
        let mut cmds = Vec::new();
        {
            let Some(call) = state.calls.get_mut(&call_id) else {
                return;
            };
            // Only drain outbound streaming pieces once the call has an active stream.
            let is_active = matches!(call.phase, CallPhase::ActiveH1 { .. })
                || {
                    #[cfg(feature = "http2")]
                    {
                        matches!(call.phase, CallPhase::ActiveH2 { .. })
                    }
                    #[cfg(not(feature = "http2"))]
                    {
                        false
                    }
                }
                || {
                    #[cfg(feature = "http3")]
                    {
                        matches!(call.phase, CallPhase::ActiveH3 { .. })
                    }
                    #[cfg(not(feature = "http3"))]
                    {
                        false
                    }
                };
            if !is_active {
                return;
            }
            let Some(rx) = call.outbound_rx.as_mut() else {
                return;
            };
            while drained < batch_limit {
                let Some(cmd) = rx.poll() else {
                    break;
                };
                if let OutboundCmd::SendPieces { pieces, .. } = &cmd
                    && let Some(budget) = &call.byte_budget
                {
                    budget.release(pieces.len_bytes());
                }
                cmds.push(cmd);
                drained += 1;
            }
        }

        if cmds.is_empty() {
            return;
        }

        let mut tcp_to_drive: Option<usize> = None;
        #[cfg(feature = "http3")]
        let mut h3_to_drive: Option<(UdpFamily, ConnectionHandle)> = None;

        for cmd in cmds {
            let Some(call) = state.calls.get_mut(&call_id) else {
                break;
            };
            match cmd {
                OutboundCmd::SendPieces { pieces, .. } => {
                    call.body_replayable = false;
                    match &mut call.phase {
                        CallPhase::ActiveH1 { conn_slot, .. } => {
                            let slot = *conn_slot;
                            if let Some(conn) = state.tcp_conns.get_mut(slot)
                                && let TcpProto::Http1(h1) = &mut conn.proto
                            {
                                h1.encode_request_chunk(pieces, &mut conn.tx_plain);
                                tcp_to_drive = Some(slot);
                            }
                        }
                        #[cfg(feature = "http2")]
                        CallPhase::ActiveH2 {
                            conn_slot,
                            stream_id,
                            ..
                        } => {
                            let slot = *conn_slot;
                            let sid = *stream_id;
                            if let Some(conn) = state.tcp_conns.get_mut(slot)
                                && let TcpProto::Http2(h2) = &mut conn.proto
                            {
                                let _ = h2.send_data(sid, pieces, false);
                                tcp_to_drive = Some(slot);
                            }
                        }
                        #[cfg(feature = "http3")]
                        CallPhase::ActiveH3 {
                            family,
                            handle,
                            stream_id,
                            ..
                        } => {
                            let fam = *family;
                            let h = *handle;
                            let sid = *stream_id;
                            let now = self.now(state);
                            let mut ev = Vec::new();
                            let mut tx = Vec::new();
                            if let Some(ep) = h3_endpoint_mut(state, fam) {
                                let _ = ep
                                    .core
                                    .send_data(h, now, sid, pieces, false, &mut ev, &mut tx);
                            }
                            self.flush_h3_transmits(state, fam, &mut tx);
                            self.process_h3_events(state, fam, &mut ev);
                            h3_to_drive = Some((fam, h));
                        }
                        _ => {}
                    }
                }
                OutboundCmd::SendTrailers { trailers, .. } => {
                    call.body_replayable = false;
                    match &mut call.phase {
                        CallPhase::ActiveH1 {
                            conn_slot,
                            request_body_done,
                            ..
                        } => {
                            let slot = *conn_slot;
                            if let Some(conn) = state.tcp_conns.get_mut(slot)
                                && let TcpProto::Http1(h1) = &mut conn.proto
                            {
                                match h1.finish_request_chunked(Some(&trailers), &mut conn.tx_plain)
                                {
                                    Ok(()) => {
                                        *request_body_done = true;
                                        tcp_to_drive = Some(slot);
                                    }
                                    Err(err) => {
                                        self.cancel_active_call(
                                            state,
                                            call_id,
                                            NetError::H1Parse(err),
                                        );
                                        return;
                                    }
                                }
                            }
                        }
                        #[cfg(feature = "http2")]
                        CallPhase::ActiveH2 {
                            conn_slot,
                            stream_id,
                            ..
                        } => {
                            let slot = *conn_slot;
                            let sid = *stream_id;
                            if let Some(conn) = state.tcp_conns.get_mut(slot)
                                && let TcpProto::Http2(h2) = &mut conn.proto
                            {
                                let _ = h2.send_trailers(sid, &trailers);
                                tcp_to_drive = Some(slot);
                            }
                        }
                        #[cfg(feature = "http3")]
                        CallPhase::ActiveH3 {
                            family,
                            handle,
                            stream_id,
                            ..
                        } => {
                            let fam = *family;
                            let h = *handle;
                            let sid = *stream_id;
                            let now = self.now(state);
                            let mut ev = Vec::new();
                            let mut tx = Vec::new();
                            if let Some(ep) = h3_endpoint_mut(state, fam) {
                                let _ = ep
                                    .core
                                    .send_trailers(h, now, sid, &trailers, &mut ev, &mut tx);
                            }
                            self.flush_h3_transmits(state, fam, &mut tx);
                            self.process_h3_events(state, fam, &mut ev);
                            h3_to_drive = Some((fam, h));
                        }
                        _ => {}
                    }
                }
                OutboundCmd::Complete { .. } => match &mut call.phase {
                    CallPhase::ActiveH1 {
                        conn_slot,
                        request_body_done,
                        ..
                    } => {
                        let slot = *conn_slot;
                        if let Some(conn) = state.tcp_conns.get_mut(slot)
                            && let TcpProto::Http1(h1) = &mut conn.proto
                        {
                            let _ = h1.finish_request_chunked(None, &mut conn.tx_plain);
                            *request_body_done = true;
                            tcp_to_drive = Some(slot);
                        }
                    }
                    #[cfg(feature = "http2")]
                    CallPhase::ActiveH2 {
                        conn_slot,
                        stream_id,
                        ..
                    } => {
                        let slot = *conn_slot;
                        let sid = *stream_id;
                        if let Some(conn) = state.tcp_conns.get_mut(slot)
                            && let TcpProto::Http2(h2) = &mut conn.proto
                        {
                            let _ = h2.send_data(sid, PieceChain::empty(), true);
                            tcp_to_drive = Some(slot);
                        }
                    }
                    #[cfg(feature = "http3")]
                    CallPhase::ActiveH3 {
                        family,
                        handle,
                        stream_id,
                        ..
                    } => {
                        let fam = *family;
                        let h = *handle;
                        let sid = *stream_id;
                        let now = self.now(state);
                        let mut ev = Vec::new();
                        let mut tx = Vec::new();
                        if let Some(ep) = h3_endpoint_mut(state, fam) {
                            let _ = ep.core.send_data(
                                h,
                                now,
                                sid,
                                PieceChain::empty(),
                                true,
                                &mut ev,
                                &mut tx,
                            );
                        }
                        self.flush_h3_transmits(state, fam, &mut tx);
                        self.process_h3_events(state, fam, &mut ev);
                        h3_to_drive = Some((fam, h));
                    }
                    _ => {}
                },
                OutboundCmd::Reset { error, .. } => {
                    let net_err = if error == ProtocolError::Canceled {
                        NetError::Canceled
                    } else {
                        NetError::Protocol {
                            stage: CallStage::SendBody,
                            error,
                        }
                    };
                    self.cancel_active_call(state, call_id, net_err);
                    return;
                }
                OutboundCmd::Respond { .. }
                | OutboundCmd::OpenStream { .. }
                | OutboundCmd::SendError { .. } => {}
            }
        }

        if let Some(slot) = tcp_to_drive {
            #[cfg(feature = "http2")]
            if matches!(
                state.tcp_conns.get(slot).map(|c| &c.proto),
                Some(TcpProto::Http2(_))
            ) {
                self.flush_h2_to_tx_plain(state, slot);
            }
            self.drive_tcp_io(state, slot);
        }
        #[cfg(feature = "http3")]
        if let Some((fam, h)) = h3_to_drive {
            self.drive_h3_connection(state, fam, h);
        }

        // If the batch limit was hit and more commands remain, post another wake to avoid starving
        // sibling calls.
        if drained == batch_limit {
            self.station.post(ClientEvent::CallWake(call_id));
        }
    }

    // ========================================================================
    // TCP / TLS / kTLS I/O Pumping
    // ========================================================================

    fn drive_tcp_io(self: &Arc<Self>, state: &mut ClientState<P>, conn_slot: usize) {
        let Some(io) = state.io.upgrade() else {
            return;
        };

        // 1. Move plaintext into wire buffer (or TLS driver + kTLS cutover).
        self.prepare_tcp_tx(state, conn_slot, &io);

        // 2. Submit outbound TX if idle and bytes (or control alert) are ready.
        self.try_submit_tcp_tx(state, conn_slot, &io);

        // 3. Arm RX if idle and connection is not closing/aborted.
        self.try_arm_tcp_rx(state, conn_slot, &io);

        // 4. Reap closed connection if zero ops remain in flight.
        self.maybe_reclaim_tcp_conn(state, conn_slot);
    }

    fn prepare_tcp_tx(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        #[cfg_attr(not(feature = "tls"), allow(unused_variables))] io: &AsyncIo,
    ) {
        #[cfg(feature = "tls")]
        let mut ktls_cutover_err: Option<TlsError> = None;
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        match &mut conn.transport {
            TcpTransport::Plain(_) => {
                if !conn.tx_plain.is_empty() {
                    let plain = take(&mut conn.tx_plain);
                    conn.tx_wire.push_chain(plain);
                }
            }
            #[cfg(feature = "tls")]
            TcpTransport::Tls {
                sock,
                driver,
                pending_control_alert,
                close_notify_sent,
                ..
            } => match driver.phase() {
                TlsPhase::Handshaking => {
                    drain_tls_outbound(driver, &mut conn.tx_wire);
                }
                TlsPhase::DrainingForKtls => {
                    drain_tls_outbound(driver, &mut conn.tx_wire);
                    let tx_busy = conn.in_flight_tx.is_some() || !conn.tx_wire.is_empty();
                    let rx_busy = conn.in_flight_rx.is_some();
                    if driver.can_cutover_to_ktls(tx_busy, rx_busy)
                        && let Some(owned_sock) = sock.take()
                    {
                        match driver.try_cutover_to_ktls(io, owned_sock, false, false) {
                            Ok(CutoverOutcome::KernelOffload) => {
                                state.counters.inc_ktls_active();
                                let plain = take(&mut conn.tx_plain);
                                conn.tx_wire.push_chain(plain);
                            }
                            Ok(CutoverOutcome::FallbackUserspace(returned_sock)) => {
                                *sock = Some(returned_sock);
                                state.counters.inc_ktls_fallbacks();
                                encrypt_plain_to_wire(
                                    driver,
                                    &mut conn.tx_plain,
                                    &mut conn.tx_wire,
                                );
                            }
                            Ok(CutoverOutcome::NotReady(returned_sock)) => {
                                *sock = Some(returned_sock);
                            }
                            Err((err, returned_sock)) => {
                                *sock = Some(returned_sock);
                                ktls_cutover_err = Some(err);
                            }
                        }
                    }
                }
                TlsPhase::Userspace => {
                    encrypt_plain_to_wire(driver, &mut conn.tx_plain, &mut conn.tx_wire);
                    if conn.closing && conn.tx_plain.is_empty() && !*close_notify_sent {
                        *close_notify_sent = true;
                        driver.queue_close_notify();
                        drain_tls_outbound(driver, &mut conn.tx_wire);
                    }
                }
                TlsPhase::KernelOffload => {
                    if !conn.tx_plain.is_empty() {
                        let plain = take(&mut conn.tx_plain);
                        conn.tx_wire.push_chain(plain);
                    }
                    if conn.closing
                        && conn.tx_plain.is_empty()
                        && conn.tx_wire.is_empty()
                        && conn.in_flight_tx.is_none()
                        && !*close_notify_sent
                        && pending_control_alert.is_none()
                    {
                        *pending_control_alert = Some(CLOSE_NOTIFY_ALERT);
                    }
                }
                TlsPhase::CuttingOver => {}
            },
        }
        #[cfg(feature = "tls")]
        if let Some(err) = ktls_cutover_err {
            self.abort_tcp_conn_calls(
                state,
                conn_slot,
                CallStage::TlsHandshake,
                TransportFailure::Tls,
                NetError::Tls(err),
            );
        }
    }

    fn try_submit_tcp_tx(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        io: &AsyncIo,
    ) {
        let write_timeout = state.config.write_timeout;
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        if conn.in_flight_tx.is_some() || conn.abort_now {
            return;
        }
        let conn_gen = conn.conn_gen;

        if !conn.tx_wire.is_empty() {
            let mut vbuf = VectoredBuf::new();
            let drained = conn.tx_wire.drain_into_vectored(&mut vbuf, usize::MAX);
            if drained == 0 {
                return;
            }
            // Mark active H1 call (or connecting call) as having committed bytes if not handshaking.
            let is_app_data = !matches!(conn.proto, TcpProto::Pending);
            let h1_cid = conn.h1_call_id;

            let frame = ClientSendVecIoFrame::new(self, conn_slot, conn_gen);
            let res = match &conn.transport {
                TcpTransport::Plain(Some(sock)) => io.send_vectored_frame_with(
                    raw_sock(sock),
                    vbuf,
                    OpOptions {
                        limit: write_timeout,
                    },
                    frame,
                ),
                #[cfg(feature = "tls")]
                TcpTransport::Tls {
                    sock: Some(sock), ..
                } => io.send_vectored_frame_with(
                    raw_sock(sock),
                    vbuf,
                    OpOptions {
                        limit: write_timeout,
                    },
                    frame,
                ),
                #[cfg(feature = "tls")]
                TcpTransport::Tls { driver, .. } if driver.ktls_sock().is_some() => io
                    .send_vectored_frame_with(
                        driver.ktls_sock().expect("checked"),
                        vbuf,
                        OpOptions {
                            limit: write_timeout,
                        },
                        frame,
                    ),
                _ => {
                    let mut frame = frame;
                    frame.disarm();
                    let stage = if conn.connecting.is_some() {
                        CallStage::TlsHandshake
                    } else {
                        CallStage::SendHead
                    };
                    self.abort_tcp_conn_calls(
                        state,
                        conn_slot,
                        stage,
                        TransportFailure::Io,
                        NetError::Io {
                            stage,
                            error: io::Error::new(
                                io::ErrorKind::NotConnected,
                                "TCP socket unavailable for transmit",
                            ),
                        },
                    );
                    return;
                }
            };
            match res {
                Ok(op_id) => {
                    conn.in_flight_tx = Some(op_id);
                    state.in_flight_ops += 1;
                    if is_app_data {
                        if let Some(cid) = h1_cid
                            && let Some(call) = state.calls.get_mut(&cid)
                        {
                            call.bytes_committed_to_wire = true;
                        }
                        #[cfg(feature = "http2")]
                        {
                            let h2_cids: Vec<u64> = state.tcp_conns[conn_slot]
                                .h2_streams
                                .values()
                                .copied()
                                .collect();
                            for cid in h2_cids {
                                if let Some(call) = state.calls.get_mut(&cid) {
                                    call.bytes_committed_to_wire = true;
                                }
                            }
                        }
                    }
                }
                Err(mut refused) => {
                    refused.then.disarm();
                    let stage = if state
                        .tcp_conns
                        .get(conn_slot)
                        .is_some_and(|c| c.connecting.is_some())
                    {
                        CallStage::TlsHandshake
                    } else {
                        CallStage::SendHead
                    };
                    self.abort_tcp_conn_calls(
                        state,
                        conn_slot,
                        stage,
                        TransportFailure::Io,
                        NetError::Io {
                            stage,
                            error: refused.error,
                        },
                    );
                }
            }
        } else {
            // Priority 2: kTLS outbound control alert (`close_notify` / `unexpected_message`).
            #[cfg(feature = "tls")]
            if let TcpTransport::Tls {
                driver,
                pending_control_alert,
                close_notify_sent,
                ..
            } = &mut conn.transport
                && let Some(alert) = pending_control_alert.take()
                && let Some(ktls) = driver.ktls_sock()
            {
                let frame = ClientSendControlIoFrame::new(self, conn_slot, conn_gen);
                let buf = IoBuf {
                    bytes: alert.to_vec(),
                    filled: alert.len(),
                };
                match io.send_tls_control_frame_with(
                    ktls,
                    TlsRecordType::ALERT,
                    buf,
                    OpOptions {
                        limit: write_timeout,
                    },
                    frame,
                ) {
                    Ok(op_id) => {
                        if alert == CLOSE_NOTIFY_ALERT {
                            *close_notify_sent = true;
                        }
                        conn.in_flight_tx = Some(op_id);
                        state.in_flight_ops += 1;
                    }
                    Err(mut refused) => {
                        refused.then.disarm();
                        self.abort_tcp_conn_calls(
                            state,
                            conn_slot,
                            CallStage::SendHead,
                            TransportFailure::Tls,
                            NetError::Io {
                                stage: CallStage::SendHead,
                                error: refused.error,
                            },
                        );
                    }
                }
            }
        }
    }

    fn try_arm_tcp_rx(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        io: &AsyncIo,
    ) {
        let read_chunk = state.config.read_chunk;
        let read_timeout = state.config.read_timeout;
        let tls_timeout = state.config.tls_handshake_timeout;
        // Demand-driven RX backpressure: pause arming H1 `recv` while the active call's
        // `ClientResponseSource` is full, resuming automatically on `CallWake`.
        let h1_backpressured = state
            .tcp_conns
            .get(conn_slot)
            .and_then(|c| c.h1_call_id)
            .and_then(|cid| state.calls.get(&cid))
            .is_some_and(|call| call.delivery.is_backpressured());
        if h1_backpressured {
            return;
        }
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        if conn.in_flight_rx.is_some() || conn.abort_now || conn.closing {
            return;
        }
        let conn_gen = conn.conn_gen;
        let is_connecting = conn.connecting.is_some();
        let has_active_work = is_connecting || conn.h1_call_id.is_some() || {
            #[cfg(feature = "http2")]
            {
                !conn.h2_streams.is_empty()
            }
            #[cfg(not(feature = "http2"))]
            {
                false
            }
        };
        let rx_stage = if is_connecting {
            CallStage::TlsHandshake
        } else {
            CallStage::ReceiveHead
        };
        // Idle watch `recv` uses no read timeout so pool idle timeout governs idle eviction.
        let limit = if is_connecting {
            tls_timeout
        } else if has_active_work {
            read_timeout
        } else {
            None
        };

        let mut rx_io_err: Option<io::Error> = None;
        #[cfg(feature = "tls")]
        let mut rx_tls_err: Option<TlsError> = None;

        match &conn.transport {
            TcpTransport::Plain(Some(sock)) => {
                let buf = IoBuf {
                    bytes: vec![0u8; read_chunk],
                    filled: 0,
                };
                let frame = ClientRecvIoFrame::new(self, conn_slot, conn_gen);
                match io.recv_frame_with(raw_sock(sock), buf, OpOptions { limit }, frame) {
                    Ok(op_id) => {
                        conn.in_flight_rx = Some(op_id);
                        state.in_flight_ops += 1;
                    }
                    Err(mut refused) => {
                        refused.then.disarm();
                        rx_io_err = Some(refused.error);
                    }
                }
            }
            #[cfg(feature = "tls")]
            TcpTransport::Tls {
                sock: Some(sock),
                driver,
                ..
            } => {
                // During `DrainingForKtls`, arm plain recv ONLY for the exact missing bytes of one
                // straddling TLS record so plain recv never races `TLS_RX` cutover.
                let cap = if driver.phase() == TlsPhase::DrainingForKtls {
                    match driver.missing_record_bytes() {
                        Ok(Some(missing)) if missing > 0 => missing,
                        Ok(_) => return,
                        Err(err) => {
                            rx_tls_err = Some(err);
                            0
                        }
                    }
                } else {
                    read_chunk
                };
                if cap > 0 {
                    let buf = IoBuf {
                        bytes: vec![0u8; cap],
                        filled: 0,
                    };
                    let frame = ClientRecvIoFrame::new(self, conn_slot, conn_gen);
                    match io.recv_frame_with(raw_sock(sock), buf, OpOptions { limit }, frame) {
                        Ok(op_id) => {
                            conn.in_flight_rx = Some(op_id);
                            state.in_flight_ops += 1;
                        }
                        Err(mut refused) => {
                            refused.then.disarm();
                            rx_io_err = Some(refused.error);
                        }
                    }
                }
            }
            #[cfg(feature = "tls")]
            TcpTransport::Tls {
                driver,
                rx_stopped_on_key_update,
                ..
            } if driver.ktls_sock().is_some() => {
                if *rx_stopped_on_key_update {
                    return;
                }
                let ktls = driver.ktls_sock().expect("checked");
                let buf = IoBuf {
                    bytes: vec![0u8; read_chunk],
                    filled: 0,
                };
                let frame = ClientRecvTlsIoFrame::new(self, conn_slot, conn_gen);
                match io.recv_tls_frame_with(ktls, buf, OpOptions { limit }, frame) {
                    Ok(op_id) => {
                        conn.in_flight_rx = Some(op_id);
                        state.in_flight_ops += 1;
                    }
                    Err(mut refused) => {
                        refused.then.disarm();
                        rx_io_err = Some(refused.error);
                    }
                }
            }
            _ => {}
        }

        #[cfg(feature = "tls")]
        if let Some(err) = rx_tls_err {
            self.abort_tcp_conn_calls(
                state,
                conn_slot,
                rx_stage,
                TransportFailure::Tls,
                NetError::Tls(err),
            );
            return;
        }
        if let Some(error) = rx_io_err {
            self.abort_tcp_conn_calls(
                state,
                conn_slot,
                rx_stage,
                TransportFailure::Io,
                NetError::Io {
                    stage: rx_stage,
                    error,
                },
            );
        }
    }

    fn on_tcp_send_done(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        conn_gen: u32,
        done: IoDoneVectored,
    ) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        if conn.conn_gen != conn_gen {
            return;
        }
        conn.in_flight_tx = None;

        if let Err(err) = done.result {
            if !conn.closing && !state.stopping {
                let stage = if conn.connecting.is_some() {
                    CallStage::TlsHandshake
                } else {
                    CallStage::SendBody
                };
                let failure = if LimitPassed::is(&err) {
                    TransportFailure::TimedOut
                } else {
                    TransportFailure::Io
                };
                let net_err = if LimitPassed::is(&err) {
                    NetError::TimedOut(stage)
                } else {
                    NetError::Io { stage, error: err }
                };
                self.abort_tcp_conn_calls(state, conn_slot, stage, failure, net_err);
                return;
            }
            conn.abort_now = true;
            conn.closing = true;
        } else {
            #[cfg(feature = "tls")]
            if let TcpTransport::Tls { driver, .. } = &mut conn.transport
                && driver.phase() == TlsPhase::KernelOffload
                && driver.record_tx_sent(1)
            {
                // Proactive kTLS TX record retirement: retire mux connection from pool.
                #[cfg(feature = "http2")]
                if let Some(mux_id) = conn.mux_id {
                    let _ = state.pool.retire_mux(mux_id);
                }
            }
        }

        self.drive_tcp_io(state, conn_slot);
    }

    #[cfg(feature = "tls")]
    fn on_tcp_send_control_done(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        conn_gen: u32,
        done: IoDone,
    ) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        if conn.conn_gen != conn_gen {
            return;
        }
        conn.in_flight_tx = None;
        if done.result.is_err() {
            conn.abort_now = true;
            conn.closing = true;
        }
        self.drive_tcp_io(state, conn_slot);
    }

    fn on_tcp_recv_done(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        conn_gen: u32,
        done: IoDone,
    ) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        if conn.conn_gen != conn_gen {
            return;
        }
        conn.in_flight_rx = None;

        if state.stopping || conn.abort_now || conn.closing {
            self.maybe_reclaim_tcp_conn(state, conn_slot);
            return;
        }

        let is_idle_h1 = conn.connecting.is_none()
            && conn.h1_call_id.is_none()
            && matches!(conn.proto, TcpProto::Http1(_));

        match done.result {
            Err(err) => {
                if is_idle_h1 {
                    conn.idle_stale = true;
                    return;
                }
                let stage = if conn.connecting.is_some() {
                    CallStage::TlsHandshake
                } else {
                    CallStage::ReceiveHead
                };
                let failure = if LimitPassed::is(&err) {
                    TransportFailure::TimedOut
                } else {
                    TransportFailure::Io
                };
                let net_err = if LimitPassed::is(&err) {
                    NetError::TimedOut(stage)
                } else {
                    NetError::Io { stage, error: err }
                };
                self.abort_tcp_conn_calls(state, conn_slot, stage, failure, net_err);
            }
            Ok(0) => {
                if is_idle_h1 {
                    conn.idle_stale = true;
                    return;
                }
                let close_kind = self.tcp_close_kind(conn);
                self.handle_tcp_eof(state, conn_slot, close_kind);
            }
            Ok(n) => {
                if is_idle_h1 {
                    // Unexpected bytes on an idle keep-alive H1 socket taint it immediately.
                    conn.idle_stale = true;
                    return;
                }
                let mut bytes = done.buf.bytes;
                bytes.truncate(n);
                let is_tls = {
                    #[cfg(feature = "tls")]
                    {
                        matches!(conn.transport, TcpTransport::Tls { .. })
                    }
                    #[cfg(not(feature = "tls"))]
                    {
                        false
                    }
                };
                if !is_tls {
                    self.feed_tcp_plaintext(state, conn_slot, Piece::from(bytes));
                    self.drive_tcp_io(state, conn_slot);
                } else {
                    #[cfg(feature = "tls")]
                    self.handle_userspace_tls_rx(state, conn_slot, &bytes);
                }
            }
        }
    }

    #[cfg(feature = "tls")]
    fn handle_userspace_tls_rx(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        ciphertext: &[u8],
    ) {
        let Some(io) = state.io.upgrade() else {
            return;
        };
        let ktls_probe = io.ktls_probe();
        let step = {
            let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
                return;
            };
            let TcpTransport::Tls { driver, .. } = &mut conn.transport else {
                return;
            };
            let res = driver.feed_ciphertext(ciphertext, ktls_probe);
            match res {
                Ok(s) => {
                    drain_tls_outbound(driver, &mut conn.tx_wire);
                    Ok(s)
                }
                Err(err) => Err(err),
            }
        };

        let step = match step {
            Ok(s) => s,
            Err(err) => {
                let stage = if state
                    .tcp_conns
                    .get(conn_slot)
                    .is_some_and(|c| c.connecting.is_some())
                {
                    CallStage::TlsHandshake
                } else {
                    CallStage::ReceiveBody
                };
                self.abort_tcp_conn_calls(
                    state,
                    conn_slot,
                    stage,
                    TransportFailure::Tls,
                    NetError::Tls(err),
                );
                return;
            }
        };

        let handshake_completed = step.phase != TlsPhase::Handshaking
            && state
                .tcp_conns
                .get(conn_slot)
                .is_some_and(|c| c.connecting.is_some());
        if handshake_completed {
            let alpn = step.negotiated_alpn;
            let alpn_pref = state
                .tcp_conns
                .get(conn_slot)
                .and_then(|c| c.connecting.as_ref().map(|i| i.alpn_pref))
                .unwrap_or(AlpnPreference::Http2OrHttp1);
            let use_h2 = match (alpn_pref, alpn) {
                (AlpnPreference::Http2Only, Some(AlpnProtocol::Http2)) => true,
                (AlpnPreference::Http2Only, _) => {
                    self.cleanup_failed_connecting_tcp(
                        state,
                        conn_slot,
                        Some(NetError::Protocol {
                            stage: CallStage::TlsHandshake,
                            error: ProtocolError::ProtocolViolation,
                        }),
                    );
                    return;
                }
                (AlpnPreference::Http1Only, Some(AlpnProtocol::Http2)) => {
                    self.cleanup_failed_connecting_tcp(
                        state,
                        conn_slot,
                        Some(NetError::Protocol {
                            stage: CallStage::TlsHandshake,
                            error: ProtocolError::ProtocolViolation,
                        }),
                    );
                    return;
                }
                (AlpnPreference::Http1Only, _) => false,
                (_, Some(AlpnProtocol::Http2)) => cfg!(feature = "http2"),
                _ => false,
            };
            self.activate_connected_tcp(state, conn_slot, use_h2);
        }

        let plain = {
            let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
                return;
            };
            if let TcpTransport::Tls {
                driver,
                peer_close_notify,
                ..
            } = &mut conn.transport
            {
                if step.received_close_notify {
                    *peer_close_notify = true;
                }
                driver.drain_plaintext()
            } else {
                Piece::default()
            }
        };

        if !plain.is_empty() {
            self.feed_tcp_plaintext(state, conn_slot, plain);
        }
        if step.received_close_notify {
            self.handle_tcp_eof(state, conn_slot, TlsCloseKind::CloseNotify);
            return;
        }
        self.drive_tcp_io(state, conn_slot);
    }

    #[cfg(feature = "tls")]
    fn on_tcp_recv_tls_done(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        conn_gen: u32,
        done: TlsRecvDone,
    ) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        if conn.conn_gen != conn_gen {
            return;
        }
        conn.in_flight_rx = None;

        if state.stopping || conn.abort_now || conn.closing {
            self.maybe_reclaim_tcp_conn(state, conn_slot);
            return;
        }

        let is_idle_h1 = conn.connecting.is_none()
            && conn.h1_call_id.is_none()
            && matches!(conn.proto, TcpProto::Http1(_));

        match done.result {
            Err(err) => {
                if is_idle_h1 {
                    conn.idle_stale = true;
                    return;
                }
                let failure = if LimitPassed::is(&err) {
                    TransportFailure::TimedOut
                } else {
                    TransportFailure::Io
                };
                let net_err = if LimitPassed::is(&err) {
                    NetError::TimedOut(CallStage::ReceiveBody)
                } else {
                    NetError::Io {
                        stage: CallStage::ReceiveBody,
                        error: err,
                    }
                };
                self.abort_tcp_conn_calls(
                    state,
                    conn_slot,
                    CallStage::ReceiveBody,
                    failure,
                    net_err,
                );
            }
            Ok((0, _)) => {
                if is_idle_h1 {
                    conn.idle_stale = true;
                    return;
                }
                let close_kind = self.tcp_close_kind(conn);
                self.handle_tcp_eof(state, conn_slot, close_kind);
            }
            Ok((n, record_type)) => {
                let mut bytes = done.buf.bytes;
                bytes.truncate(n);
                let action = {
                    let TcpTransport::Tls { driver, .. } = &mut conn.transport else {
                        return;
                    };
                    driver.handle_ktls_record(record_type, &bytes)
                };
                match action {
                    Ok(KtlsRecordAction::ApplicationData) => {
                        if is_idle_h1 {
                            conn.idle_stale = true;
                            return;
                        }
                        self.feed_tcp_plaintext(state, conn_slot, Piece::from(bytes));
                    }
                    Ok(KtlsRecordAction::CloseNotify) => {
                        if let TcpTransport::Tls {
                            peer_close_notify, ..
                        } = &mut conn.transport
                        {
                            *peer_close_notify = true;
                        }
                        if is_idle_h1 {
                            conn.idle_stale = true;
                            return;
                        }
                        self.handle_tcp_eof(state, conn_slot, TlsCloseKind::CloseNotify);
                        return;
                    }
                    Ok(KtlsRecordAction::NewSessionTicket) => {
                        // Accepted within `max_post_handshake_tickets`; re-arm RX below.
                    }
                    Ok(KtlsRecordAction::RetireOnKeyUpdate) => {
                        if let TcpTransport::Tls {
                            rx_stopped_on_key_update,
                            ..
                        } = &mut conn.transport
                        {
                            *rx_stopped_on_key_update = true;
                        }
                        if is_idle_h1 {
                            conn.idle_stale = true;
                            return;
                        }
                        self.abort_tcp_conn_calls(
                            state,
                            conn_slot,
                            CallStage::ReceiveBody,
                            TransportFailure::Tls,
                            NetError::Tls(TlsError::InvalidState(
                                "kTLS peer initiated TLS 1.3 KeyUpdate",
                            )),
                        );
                        return;
                    }
                    Ok(KtlsRecordAction::SendUnexpectedMessageAndClose(_)) => {
                        if let TcpTransport::Tls {
                            pending_control_alert,
                            ..
                        } = &mut conn.transport
                        {
                            *pending_control_alert = Some(UNEXPECTED_MESSAGE_ALERT);
                        }
                        self.abort_tcp_conn_calls(
                            state,
                            conn_slot,
                            CallStage::ReceiveBody,
                            TransportFailure::Tls,
                            NetError::Protocol {
                                stage: CallStage::ReceiveBody,
                                error: ProtocolError::ProtocolViolation,
                            },
                        );
                        return;
                    }
                    Err(err) => {
                        if let TcpTransport::Tls {
                            pending_control_alert,
                            ..
                        } = &mut conn.transport
                        {
                            *pending_control_alert = Some(UNEXPECTED_MESSAGE_ALERT);
                        }
                        self.abort_tcp_conn_calls(
                            state,
                            conn_slot,
                            CallStage::ReceiveBody,
                            TransportFailure::Tls,
                            NetError::Tls(err),
                        );
                        return;
                    }
                }
                self.drive_tcp_io(state, conn_slot);
            }
        }
    }

    fn tcp_close_kind(&self, conn: &TcpConn) -> TlsCloseKind {
        match &conn.transport {
            TcpTransport::Plain(_) => TlsCloseKind::Plain,
            #[cfg(feature = "tls")]
            TcpTransport::Tls {
                peer_close_notify, ..
            } => {
                if *peer_close_notify {
                    TlsCloseKind::CloseNotify
                } else {
                    TlsCloseKind::RawEof
                }
            }
        }
    }

    fn feed_tcp_plaintext(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        piece: Piece,
    ) {
        if piece.is_empty() {
            return;
        }
        let is_h1 = state
            .tcp_conns
            .get(conn_slot)
            .is_some_and(|c| matches!(c.proto, TcpProto::Http1(_)));
        if is_h1 {
            self.feed_h1_plaintext(state, conn_slot, piece);
        } else {
            #[cfg(feature = "http2")]
            self.feed_h2_plaintext(state, conn_slot, piece);
        }
    }

    // ========================================================================
    // HTTP/1.1 Response Handling
    // ========================================================================

    fn feed_h1_plaintext(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        piece: Piece,
    ) {
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        conn.rx_leftover.push_back(piece);

        loop {
            let (call_id, mut cur) = {
                let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
                    return;
                };
                if conn.abort_now || conn.closing {
                    return;
                }
                let Some(cid) = conn.h1_call_id else {
                    // Response already completed; any remaining bytes taint idle keep-alive.
                    if !conn.rx_leftover.is_empty() {
                        conn.idle_stale = true;
                    }
                    return;
                };
                let Some(next) = conn.rx_leftover.pop_front() else {
                    return;
                };
                (cid, next)
            };

            while !cur.is_empty() {
                let feed_res = {
                    let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
                        return;
                    };
                    let TcpProto::Http1(h1) = &mut conn.proto else {
                        return;
                    };
                    h1.feed_response(&cur)
                };

                match feed_res {
                    Err(err) => {
                        let net_err = match err {
                            H1ParseError::TooManyInterimResponses => {
                                NetError::TooManyInterimResponses {
                                    max: state.config.max_interim_responses,
                                }
                            }
                            H1ParseError::UnexpectedSwitchingProtocols => {
                                NetError::UnexpectedInterim(101)
                            }
                            other => NetError::H1Parse(other),
                        };
                        self.fail_h1_call_dirty(
                            state,
                            call_id,
                            conn_slot,
                            DirtyH1Reason::IoOrProtocolError,
                            net_err,
                        );
                        return;
                    }
                    Ok((used, ev)) => {
                        if used > 0 {
                            cur = cur.slice(used..);
                        }
                        if !cur.is_empty() {
                            if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
                                conn.rx_leftover.push_front(cur);
                            }
                            cur = Piece::default();
                        }
                        match ev {
                            H1ResponseEvent::NeedMore => break,
                            H1ResponseEvent::InterimHead(head) => {
                                let over = {
                                    let Some(call) = state.calls.get_mut(&call_id) else {
                                        return;
                                    };
                                    if head.status == 101 {
                                        Some(NetError::UnexpectedInterim(101))
                                    } else {
                                        call.interim_seen += 1;
                                        if call.interim_seen > state.config.max_interim_responses {
                                            Some(NetError::TooManyInterimResponses {
                                                max: state.config.max_interim_responses,
                                            })
                                        } else {
                                            call.delivery
                                                .deliver(ClientResponseEvent::InterimHead(head));
                                            None
                                        }
                                    }
                                };
                                if let Some(net_err) = over {
                                    self.fail_h1_call_dirty(
                                        state,
                                        call_id,
                                        conn_slot,
                                        DirtyH1Reason::IoOrProtocolError,
                                        net_err,
                                    );
                                    return;
                                }
                            }
                            H1ResponseEvent::Head {
                                head,
                                framing,
                                keep_alive,
                                end_stream,
                            } => {
                                let cont = self.handle_h1_head(
                                    state, call_id, conn_slot, head, framing, keep_alive,
                                    end_stream,
                                );
                                if !cont {
                                    return;
                                }
                            }
                            H1ResponseEvent::BodyPiece { piece, end_stream } => {
                                let cont = self.handle_h1_body_piece(
                                    state, call_id, conn_slot, piece, end_stream,
                                );
                                if !cont {
                                    return;
                                }
                            }
                            H1ResponseEvent::Complete { trailers } => {
                                self.finish_h1_call_complete(state, call_id, conn_slot, trailers);
                                return;
                            }
                        }
                        // Re-pop leftover if any was pushed back to continue parsing this buffer.
                        if cur.is_empty()
                            && state
                                .tcp_conns
                                .get(conn_slot)
                                .is_some_and(|c| c.h1_call_id == Some(call_id))
                            && let Some(next) = state
                                .tcp_conns
                                .get_mut(conn_slot)
                                .and_then(|c| c.rx_leftover.pop_front())
                        {
                            cur = next;
                        }
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn handle_h1_head(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        conn_slot: usize,
        head: ResponseHead,
        framing: ResponseBodyFraming,
        keep_alive: bool,
        end_stream: bool,
    ) -> bool {
        let is_read_to_close = framing == ResponseBodyFraming::ReadToClose;
        if let Some(call) = state.calls.get_mut(&call_id)
            && let CallPhase::ActiveH1 {
                response_keep_alive,
                is_read_to_close: rtc,
                ..
            } = &mut call.phase
        {
            *response_keep_alive = keep_alive && !is_read_to_close;
            *rtc = is_read_to_close;
        }

        // 1. Redirect check before delivering head.
        match self.evaluate_redirect_for_call(state, call_id, &head) {
            RedirectStep::NotRedirect => {}
            RedirectStep::Follow {
                next_request,
                keep_body,
            } => {
                self.release_or_close_h1_for_restart(state, call_id, conn_slot, end_stream);
                self.apply_redirect_and_restart(state, call_id, next_request, keep_body);
                return false;
            }
            RedirectStep::Failed(err) => {
                self.fail_h1_call_dirty(
                    state,
                    call_id,
                    conn_slot,
                    DirtyH1Reason::IoOrProtocolError,
                    err,
                );
                return false;
            }
        }

        // 2. Caller RetryPolicy check on response status before delivering head.
        match self.evaluate_response_retry_for_call(state, call_id, &head) {
            ResponseRetryStep::Deliver => {}
            ResponseRetryStep::Retry { delay } => {
                self.release_or_close_h1_for_restart(state, call_id, conn_slot, end_stream);
                self.schedule_call_retry(state, call_id, delay);
                return false;
            }
            ResponseRetryStep::Failed(err) => {
                self.fail_h1_call_dirty(
                    state,
                    call_id,
                    conn_slot,
                    DirtyH1Reason::IoOrProtocolError,
                    err,
                );
                return false;
            }
        }

        // 3. Read-to-close policy check.
        if is_read_to_close
            && state
                .calls
                .get(&call_id)
                .is_some_and(|c| !c.options.allow_read_to_close)
        {
            self.fail_h1_call_dirty(
                state,
                call_id,
                conn_slot,
                DirtyH1Reason::ReadToClose,
                NetError::H1Parse(H1ParseError::BadTransferEncoding),
            );
            return false;
        }

        // 4. Range validation & BodyAccounting setup.
        let (range_req, range_fb, strict_overrun) = {
            let Some(call) = state.calls.get(&call_id) else {
                return false;
            };
            (
                call.options.range,
                call.options.range_fallback,
                call.options.strict_framing_overrun,
            )
        };
        let range_outcome =
            match validate_range_response(range_req, range_fb, head.status, &head.headers) {
                Ok(o) => o,
                Err(err) => {
                    self.fail_h1_call_dirty(
                        state,
                        call_id,
                        conn_slot,
                        DirtyH1Reason::IoOrProtocolError,
                        NetError::Range(err),
                    );
                    return false;
                }
            };

        let accounting = match (range_outcome, framing) {
            (
                RangeOutcome::Partial {
                    expected_body_len, ..
                },
                _,
            ) => BodyAccounting::with_expected(expected_body_len, strict_overrun),
            (_, ResponseBodyFraming::Fixed(n)) => BodyAccounting::with_expected(n, strict_overrun),
            _ => BodyAccounting::unbounded(),
        };

        if let Some(call) = state.calls.get_mut(&call_id) {
            if let CallPhase::ActiveH1 {
                accounting: acc, ..
            } = &mut call.phase
            {
                *acc = accounting;
            }
            call.head_delivered = true;
            call.delivery.deliver(ClientResponseEvent::Head {
                head,
                range_outcome,
            });
        }

        if end_stream {
            self.finish_h1_call_complete(state, call_id, conn_slot, None);
            return false;
        }
        true
    }

    fn handle_h1_body_piece(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        conn_slot: usize,
        piece: Piece,
        end_stream: bool,
    ) -> bool {
        let record_res = {
            let Some(call) = state.calls.get_mut(&call_id) else {
                return false;
            };
            let CallPhase::ActiveH1 { accounting, .. } = &mut call.phase else {
                return false;
            };
            accounting.record_bytes(piece.len() as u64)
        };
        if let Err(err) = record_res {
            self.fail_h1_call_dirty(
                state,
                call_id,
                conn_slot,
                DirtyH1Reason::IoOrProtocolError,
                NetError::BodyAccounting(err),
            );
            return false;
        }

        if !piece.is_empty()
            && let Some(call) = state.calls.get_mut(&call_id)
        {
            call.delivery
                .deliver(ClientResponseEvent::Pieces(PieceChain::single(piece)));
        }

        if end_stream {
            self.finish_h1_call_complete(state, call_id, conn_slot, None);
            return false;
        }
        true
    }

    fn finish_h1_call_complete(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        conn_slot: usize,
        trailers: Option<HeaderList>,
    ) {
        let unread_bytes: usize = state
            .tcp_conns
            .get(conn_slot)
            .map_or(0, |c| c.rx_leftover.iter().map(Piece::len).sum());

        let Some(mut call) = state.calls.remove(&call_id) else {
            return;
        };
        call.cancel_deadline_timer();
        if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
            conn.h1_call_id = None;
        }

        let CallPhase::ActiveH1 {
            active,
            request_body_done,
            response_keep_alive,
            is_read_to_close,
            accounting,
            ..
        } = std::mem::replace(&mut call.phase, CallPhase::Finished)
        else {
            return;
        };

        // Check expected body length and trailing unread bytes before deciding clean vs dirty.
        if let Err(err) = accounting.finish_eof() {
            let dirty = active.into_dirty_close(DirtyH1Reason::IncompleteResponse);
            let _ = state.pool.close_dirty_h1(dirty);
            self.close_tcp_conn(state, conn_slot);
            state.counters.inc_calls_failed();
            Self::deliver_terminal(
                state,
                call_id,
                call.delivery,
                ClientResponseEvent::Error(NetError::BodyAccounting(err)),
            );
            return;
        }

        let trailing = match accounting.classify_trailing_bytes(unread_bytes) {
            Ok(t) => t,
            Err(err) => {
                let dirty = active.into_dirty_close(DirtyH1Reason::UnreadTrailingBytes);
                let _ = state.pool.close_dirty_h1(dirty);
                self.close_tcp_conn(state, conn_slot);
                state.counters.inc_calls_failed();
                Self::deliver_terminal(
                    state,
                    call_id,
                    call.delivery,
                    ClientResponseEvent::Error(NetError::BodyAccounting(err)),
                );
                return;
            }
        };

        let h1_clean = !is_read_to_close
            && trailing == TrailingDisposition::Clean
            && state.tcp_conns.get(conn_slot).is_some_and(|c| {
                !c.closing
                    && !c.abort_now
                    && matches!(&c.proto, TcpProto::Http1(h1) if h1.is_clean_idle(unread_bytes == 0))
            });

        let now = self.now(state);
        let pool_key = state.tcp_conns.get(conn_slot).map(|c| c.pool_key.clone());

        if h1_clean {
            match active.into_clean_idle(
                request_body_done,
                true,
                response_keep_alive,
                unread_bytes == 0,
            ) {
                Ok(clean) => {
                    if let Some(evicted) = state.pool.release_h1(clean, now) {
                        self.close_evicted_conns(state, vec![evicted]);
                    } else {
                        // Keep watch recv armed on the clean idle connection.
                        self.drive_tcp_io(state, conn_slot);
                    }
                }
                Err(dirty) => {
                    let _ = state.pool.close_dirty_h1(dirty);
                    self.close_tcp_conn(state, conn_slot);
                }
            }
        } else {
            let reason = if is_read_to_close {
                DirtyH1Reason::ReadToClose
            } else if unread_bytes > 0 {
                DirtyH1Reason::UnreadTrailingBytes
            } else if !response_keep_alive {
                DirtyH1Reason::NotKeepAlive
            } else {
                DirtyH1Reason::IncompleteRequestBody
            };
            let dirty = active.into_dirty_close(reason);
            let _ = state.pool.close_dirty_h1(dirty);
            self.close_tcp_conn(state, conn_slot);
        }

        state.counters.inc_calls_completed();
        Self::deliver_terminal(
            state,
            call_id,
            call.delivery,
            ClientResponseEvent::Complete { trailers },
        );

        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    fn release_or_close_h1_for_restart(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        conn_slot: usize,
        end_stream: bool,
    ) {
        let unread_empty = state
            .tcp_conns
            .get(conn_slot)
            .is_none_or(|c| c.rx_leftover.is_empty());
        if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
            conn.h1_call_id = None;
        }
        let Some(call) = state.calls.get_mut(&call_id) else {
            return;
        };
        let CallPhase::ActiveH1 {
            active,
            request_body_done,
            response_keep_alive,
            is_read_to_close,
            ..
        } = std::mem::replace(&mut call.phase, CallPhase::Init)
        else {
            return;
        };

        let now = self.now(state);
        let can_pool = end_stream
            && !is_read_to_close
            && state.tcp_conns.get(conn_slot).is_some_and(|c| {
                !c.closing
                    && !c.abort_now
                    && matches!(&c.proto, TcpProto::Http1(h1) if h1.is_clean_idle(unread_empty))
            });
        let pool_key = state.tcp_conns.get(conn_slot).map(|c| c.pool_key.clone());

        if can_pool {
            match active.into_clean_idle(request_body_done, true, response_keep_alive, unread_empty)
            {
                Ok(clean) => {
                    if let Some(evicted) = state.pool.release_h1(clean, now) {
                        self.close_evicted_conns(state, vec![evicted]);
                    } else {
                        self.drive_tcp_io(state, conn_slot);
                    }
                }
                Err(dirty) => {
                    let _ = state.pool.close_dirty_h1(dirty);
                    self.close_tcp_conn(state, conn_slot);
                }
            }
        } else {
            let dirty = active.into_dirty_close(DirtyH1Reason::IncompleteResponse);
            let _ = state.pool.close_dirty_h1(dirty);
            self.close_tcp_conn(state, conn_slot);
        }
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    fn fail_h1_call_dirty(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        conn_slot: usize,
        reason: DirtyH1Reason,
        err: NetError,
    ) {
        let pool_key = state.tcp_conns.get(conn_slot).map(|c| c.pool_key.clone());
        if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
            conn.h1_call_id = None;
        }
        if let Some(call) = state.calls.get_mut(&call_id)
            && let CallPhase::ActiveH1 { active, .. } =
                std::mem::replace(&mut call.phase, CallPhase::Init)
        {
            let dirty = active.into_dirty_close(reason);
            let _ = state.pool.close_dirty_h1(dirty);
        }
        self.close_tcp_conn(state, conn_slot);
        self.finish_call_error(state, call_id, err);
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    fn handle_tcp_eof(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        close_kind: TlsCloseKind,
    ) {
        // Check if this is an active H1 connection (may be a valid ReadToClose completion!).
        let h1_cid = state.tcp_conns.get(conn_slot).and_then(|c| c.h1_call_id);
        if let Some(call_id) = h1_cid {
            let allow_unauth = state
                .calls
                .get(&call_id)
                .is_some_and(|c| c.options.allow_unauthenticated_eof);
            let effective_close_kind = if close_kind == TlsCloseKind::RawEof && allow_unauth {
                TlsCloseKind::CloseNotify
            } else {
                close_kind
            };
            let eof_res = {
                let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
                    return;
                };
                let TcpProto::Http1(h1) = &mut conn.proto else {
                    return;
                };
                h1.on_eof(effective_close_kind)
            };
            match eof_res {
                Ok(H1ResponseEvent::Complete { trailers }) => {
                    self.finish_h1_call_complete(state, call_id, conn_slot, trailers);
                    return;
                }
                Err(H1ParseError::TlsTruncated) => {
                    self.fail_h1_call_dirty(
                        state,
                        call_id,
                        conn_slot,
                        DirtyH1Reason::IoOrProtocolError,
                        NetError::TlsTruncated,
                    );
                    return;
                }
                _ => {
                    // Check if fixed-length body was truncated vs pre-head peer close (retryable!).
                    let (head_delivered, accounting_eof) = {
                        let Some(call) = state.calls.get(&call_id) else {
                            return;
                        };
                        let acc = match &call.phase {
                            CallPhase::ActiveH1 { accounting, .. } => accounting.finish_eof(),
                            _ => Ok(0),
                        };
                        (call.head_delivered, acc)
                    };
                    let pool_key = state.tcp_conns.get(conn_slot).map(|c| c.pool_key.clone());
                    if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
                        conn.h1_call_id = None;
                    }
                    if let Some(call) = state.calls.get_mut(&call_id)
                        && let CallPhase::ActiveH1 { active, .. } =
                            std::mem::replace(&mut call.phase, CallPhase::Init)
                    {
                        let dirty = active.into_dirty_close(DirtyH1Reason::IncompleteResponse);
                        let _ = state.pool.close_dirty_h1(dirty);
                    }
                    self.close_tcp_conn(state, conn_slot);
                    if let Some(key) = pool_key {
                        self.wake_next_waiter(state, &key);
                    }
                    if head_delivered {
                        let err = match accounting_eof {
                            Err(acc_err) => NetError::BodyAccounting(acc_err),
                            Ok(_) => NetError::PeerClosed(CallStage::ReceiveBody),
                        };
                        self.finish_call_error(state, call_id, err);
                    } else {
                        self.handle_transport_failure(
                            state,
                            call_id,
                            RetryCallStage::ReceiveHead,
                            false,
                            TransportFailure::PeerClosed,
                            NetError::PeerClosed(CallStage::ReceiveHead),
                        );
                    }
                    return;
                }
            }
        }

        // Non-H1 (connecting TLS or H2): abort all active calls on this connection.
        let stage = if state
            .tcp_conns
            .get(conn_slot)
            .is_some_and(|c| c.connecting.is_some())
        {
            CallStage::TlsHandshake
        } else {
            CallStage::ReceiveBody
        };
        self.abort_tcp_conn_calls(
            state,
            conn_slot,
            stage,
            TransportFailure::PeerClosed,
            NetError::PeerClosed(stage),
        );
    }

    // ========================================================================
    // HTTP/2 Response Handling
    // ========================================================================

    #[cfg(feature = "http2")]
    fn feed_h2_plaintext(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        piece: Piece,
    ) {
        let mut events = take(&mut state.h2_events_scratch);
        events.clear();

        let feed_res = {
            let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
                state.h2_events_scratch = events;
                return;
            };
            let TcpProto::Http2(h2) = &mut conn.proto else {
                state.h2_events_scratch = events;
                return;
            };
            h2.feed(piece, &mut events)
        };

        for ev in events.drain(..) {
            self.handle_h2_event(state, conn_slot, ev);
        }
        state.h2_events_scratch = events;

        if let Err(err) = feed_res {
            let proto_err = ProtocolError::from_h2_code(err.code as u32)
                .unwrap_or(ProtocolError::ProtocolViolation);
            self.abort_tcp_conn_calls(
                state,
                conn_slot,
                CallStage::ReceiveBody,
                TransportFailure::Protocol(proto_err),
                NetError::Protocol {
                    stage: CallStage::ReceiveBody,
                    error: proto_err,
                },
            );
            return;
        }

        self.flush_h2_to_tx_plain(state, conn_slot);
        self.drive_tcp_io(state, conn_slot);
    }

    #[cfg(feature = "http2")]
    fn handle_h2_event(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        ev: H2Event,
    ) {
        let now = self.now(state);
        match ev {
            H2Event::SettingsAcknowledged
            | H2Event::PingAck { .. }
            | H2Event::RequestHeaders { .. } => {}
            H2Event::RemoteSettingsUpdated => {
                // Keep pool peer max streams synchronized with the peer's advertised
                // `SETTINGS_MAX_CONCURRENT_STREAMS` (clamped by local config cap) and wake waiters
                // if capacity grew.
                let info = state.tcp_conns.get(conn_slot).and_then(|c| {
                    let mux_id = c.mux_id?;
                    let peer_max = match &c.proto {
                        TcpProto::Http2(h2) => h2.peer_max_concurrent_streams(),
                        _ => return None,
                    };
                    Some((mux_id, c.pool_key.clone(), peer_max))
                });
                if let Some((id, pool_key, peer_max)) = info {
                    let local_cap = state.config.pool.max_h2_streams_per_conn;
                    let effective = peer_max.min(local_cap);
                    state.pool.update_mux_peer_max_streams(id, effective);
                    if effective > 0 {
                        self.wake_next_waiter(state, &pool_key);
                    }
                }
            }
            H2Event::InterimResponse { stream_id, head } => {
                let Some(call_id) = state
                    .tcp_conns
                    .get(conn_slot)
                    .and_then(|c| c.h2_streams.get(&stream_id).copied())
                else {
                    return;
                };
                let over = {
                    let Some(call) = state.calls.get_mut(&call_id) else {
                        return;
                    };
                    call.interim_seen += 1;
                    if call.interim_seen > state.config.max_interim_responses {
                        Some(NetError::TooManyInterimResponses {
                            max: state.config.max_interim_responses,
                        })
                    } else {
                        call.delivery
                            .deliver(ClientResponseEvent::InterimHead(head));
                        None
                    }
                };
                if let Some(net_err) = over {
                    self.reset_and_fail_h2_stream(
                        state,
                        conn_slot,
                        stream_id,
                        call_id,
                        H2ErrorCode::Cancel,
                        net_err,
                    );
                }
            }
            H2Event::ResponseHeaders {
                stream_id,
                head,
                end_stream,
            } => {
                let Some(call_id) = state
                    .tcp_conns
                    .get(conn_slot)
                    .and_then(|c| c.h2_streams.get(&stream_id).copied())
                else {
                    return;
                };

                // 1. Redirect check.
                match self.evaluate_redirect_for_call(state, call_id, &head) {
                    RedirectStep::NotRedirect => {}
                    RedirectStep::Follow {
                        next_request,
                        keep_body,
                    } => {
                        self.release_h2_stream_for_restart(
                            state,
                            conn_slot,
                            stream_id,
                            call_id,
                            !end_stream,
                        );
                        self.apply_redirect_and_restart(state, call_id, next_request, keep_body);
                        return;
                    }
                    RedirectStep::Failed(err) => {
                        self.reset_and_fail_h2_stream(
                            state,
                            conn_slot,
                            stream_id,
                            call_id,
                            H2ErrorCode::Cancel,
                            err,
                        );
                        return;
                    }
                }

                // 2. Retry check.
                match self.evaluate_response_retry_for_call(state, call_id, &head) {
                    ResponseRetryStep::Deliver => {}
                    ResponseRetryStep::Retry { delay } => {
                        self.release_h2_stream_for_restart(
                            state,
                            conn_slot,
                            stream_id,
                            call_id,
                            !end_stream,
                        );
                        self.schedule_call_retry(state, call_id, delay);
                        return;
                    }
                    ResponseRetryStep::Failed(err) => {
                        self.reset_and_fail_h2_stream(
                            state,
                            conn_slot,
                            stream_id,
                            call_id,
                            H2ErrorCode::Cancel,
                            err,
                        );
                        return;
                    }
                }

                // 3. Range validation.
                let (range_req, range_fb, strict_overrun) = {
                    let Some(call) = state.calls.get(&call_id) else {
                        return;
                    };
                    (
                        call.options.range,
                        call.options.range_fallback,
                        call.options.strict_framing_overrun,
                    )
                };
                let range_outcome = match validate_range_response(
                    range_req,
                    range_fb,
                    head.status,
                    &head.headers,
                ) {
                    Ok(o) => o,
                    Err(err) => {
                        self.reset_and_fail_h2_stream(
                            state,
                            conn_slot,
                            stream_id,
                            call_id,
                            H2ErrorCode::Cancel,
                            NetError::Range(err),
                        );
                        return;
                    }
                };

                let accounting = match range_outcome {
                    RangeOutcome::Partial {
                        expected_body_len, ..
                    } => BodyAccounting::with_expected(expected_body_len, strict_overrun),
                    _ => match head
                        .headers
                        .get_known(KnownHeader::ContentLength)
                        .and_then(|v| v.as_str().trim().parse::<u64>().ok())
                    {
                        Some(n) => BodyAccounting::with_expected(n, strict_overrun),
                        None => BodyAccounting::unbounded(),
                    },
                };

                if let Some(call) = state.calls.get_mut(&call_id) {
                    if let CallPhase::ActiveH2 {
                        accounting: acc, ..
                    } = &mut call.phase
                    {
                        *acc = accounting;
                    }
                    call.head_delivered = true;
                    call.delivery.deliver(ClientResponseEvent::Head {
                        head,
                        range_outcome,
                    });
                }

                if end_stream {
                    self.finish_h2_stream_complete(state, conn_slot, stream_id, call_id, None);
                }
            }
            H2Event::Data {
                stream_id,
                data,
                end_stream,
            } => {
                let data_len = data.len();
                let Some(call_id) = state
                    .tcp_conns
                    .get(conn_slot)
                    .and_then(|c| c.h2_streams.get(&stream_id).copied())
                else {
                    if data_len > 0
                        && let Some(conn) = state.tcp_conns.get_mut(conn_slot)
                        && let TcpProto::Http2(h2) = &mut conn.proto
                    {
                        h2.credit_stream_recv(stream_id, data_len as u32);
                    }
                    return;
                };
                let rec = {
                    let Some(call) = state.calls.get_mut(&call_id) else {
                        return;
                    };
                    let CallPhase::ActiveH2 { accounting, .. } = &mut call.phase else {
                        return;
                    };
                    accounting.record_bytes(data_len as u64)
                };
                if let Err(err) = rec {
                    self.reset_and_fail_h2_stream(
                        state,
                        conn_slot,
                        stream_id,
                        call_id,
                        H2ErrorCode::ProtocolError,
                        NetError::BodyAccounting(err),
                    );
                    return;
                }
                let defer_credit = if data_len > 0
                    && let Some(call) = state.calls.get_mut(&call_id)
                {
                    call.delivery
                        .deliver(ClientResponseEvent::Pieces(PieceChain::single(data)));
                    if call.delivery.is_backpressured() {
                        call.deferred_recv_credit_bytes =
                            call.deferred_recv_credit_bytes.saturating_add(data_len);
                        true
                    } else {
                        false
                    }
                } else {
                    false
                };
                if data_len > 0
                    && !defer_credit
                    && let Some(conn) = state.tcp_conns.get_mut(conn_slot)
                    && let TcpProto::Http2(h2) = &mut conn.proto
                {
                    h2.credit_stream_recv(stream_id, data_len as u32);
                }
                if end_stream {
                    self.finish_h2_stream_complete(state, conn_slot, stream_id, call_id, None);
                }
            }
            H2Event::Trailers {
                stream_id,
                trailers,
            } => {
                let Some(call_id) = state
                    .tcp_conns
                    .get(conn_slot)
                    .and_then(|c| c.h2_streams.get(&stream_id).copied())
                else {
                    return;
                };
                self.finish_h2_stream_complete(
                    state,
                    conn_slot,
                    stream_id,
                    call_id,
                    Some(trailers),
                );
            }
            H2Event::StreamReset {
                stream_id, error, ..
            } => {
                let Some(call_id) = state
                    .tcp_conns
                    .get_mut(conn_slot)
                    .and_then(|c| c.h2_streams.remove(&stream_id))
                else {
                    return;
                };
                self.release_h2_lease_only(state, conn_slot, call_id);
                let guaranteed_unprocessed = error == ProtocolError::RefusedStream;
                let head_delivered = state.calls.get(&call_id).is_some_and(|c| c.head_delivered);
                if head_delivered {
                    self.finish_call_error(
                        state,
                        call_id,
                        NetError::Protocol {
                            stage: CallStage::ReceiveBody,
                            error,
                        },
                    );
                } else {
                    self.handle_transport_failure(
                        state,
                        call_id,
                        RetryCallStage::ReceiveHead,
                        guaranteed_unprocessed,
                        TransportFailure::Protocol(error),
                        NetError::Protocol {
                            stage: CallStage::ReceiveHead,
                            error,
                        },
                    );
                }
            }
            H2Event::GoAway { last_stream_id, .. } => {
                if let Some(mux_id) = state.tcp_conns.get(conn_slot).and_then(|c| c.mux_id)
                    && let Some(evicted) = state.pool.retire_mux(mux_id)
                {
                    self.close_evicted_conns(state, vec![evicted]);
                }
                let unprocessed: Vec<(u32, u64)> = state
                    .tcp_conns
                    .get(conn_slot)
                    .map(|c| {
                        c.h2_streams
                            .iter()
                            .filter(|&(&sid, _)| sid > last_stream_id)
                            .map(|(&sid, &cid)| (sid, cid))
                            .collect()
                    })
                    .unwrap_or_default();
                for (sid, cid) in unprocessed {
                    if let Some(c) = state.tcp_conns.get_mut(conn_slot) {
                        c.h2_streams.remove(&sid);
                    }
                    self.release_h2_lease_only(state, conn_slot, cid);
                    self.handle_transport_failure(
                        state,
                        cid,
                        RetryCallStage::SendHead,
                        true,
                        TransportFailure::GoAwayUnprocessed,
                        NetError::Protocol {
                            stage: CallStage::SendHead,
                            error: ProtocolError::RefusedStream,
                        },
                    );
                }
                let _ = now;
            }
        }
    }

    #[cfg(feature = "http2")]
    fn finish_h2_stream_complete(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        stream_id: u32,
        call_id: u64,
        trailers: Option<HeaderList>,
    ) {
        let pool_key = state.tcp_conns.get(conn_slot).map(|c| c.pool_key.clone());
        if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
            conn.h2_streams.remove(&stream_id);
        }
        let Some(mut call) = state.calls.remove(&call_id) else {
            return;
        };
        call.cancel_deadline_timer();

        let CallPhase::ActiveH2 {
            lease, accounting, ..
        } = std::mem::replace(&mut call.phase, CallPhase::Finished)
        else {
            return;
        };
        let now = self.now(state);
        if let Some(evicted) = state.pool.release_mux_stream(lease, now) {
            self.close_evicted_conns(state, vec![evicted]);
        }

        if let Err(err) = accounting.finish_eof() {
            state.counters.inc_calls_failed();
            Self::deliver_terminal(
                state,
                call_id,
                call.delivery,
                ClientResponseEvent::Error(NetError::BodyAccounting(err)),
            );
        } else {
            state.counters.inc_calls_completed();
            Self::deliver_terminal(
                state,
                call_id,
                call.delivery,
                ClientResponseEvent::Complete { trailers },
            );
        }
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http2")]
    fn release_h2_stream_for_restart(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        stream_id: u32,
        call_id: u64,
        send_reset: bool,
    ) {
        if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
            conn.h2_streams.remove(&stream_id);
            if send_reset && let TcpProto::Http2(h2) = &mut conn.proto {
                let _ = h2.reset_stream(stream_id, H2ErrorCode::Cancel);
            }
        }
        self.release_h2_lease_only(state, conn_slot, call_id);
    }

    #[cfg(feature = "http2")]
    fn release_h2_lease_only(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        call_id: u64,
    ) {
        let pool_key = state.tcp_conns.get(conn_slot).map(|c| c.pool_key.clone());
        let now = self.now(state);
        if let Some(call) = state.calls.get_mut(&call_id)
            && let CallPhase::ActiveH2 { lease, .. } =
                std::mem::replace(&mut call.phase, CallPhase::Init)
            && let Some(evicted) = state.pool.release_mux_stream(lease, now)
        {
            self.close_evicted_conns(state, vec![evicted]);
        }
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http2")]
    fn reset_and_fail_h2_stream(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        stream_id: u32,
        call_id: u64,
        code: H2ErrorCode,
        err: NetError,
    ) {
        if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
            conn.h2_streams.remove(&stream_id);
            if let TcpProto::Http2(h2) = &mut conn.proto {
                let _ = h2.reset_stream(stream_id, code);
            }
        }
        self.release_h2_lease_only(state, conn_slot, call_id);
        self.finish_call_error(state, call_id, err);
    }

    // ========================================================================
    // HTTP/3 / QUIC Client Endpoint Management
    // ========================================================================

    #[cfg(feature = "http3")]
    fn ensure_h3_endpoint(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
    ) -> Result<(), io::Error> {
        let exists = match family {
            UdpFamily::V4 => state.h3_v4.is_some(),
            UdpFamily::V6 => state.h3_v6.is_some(),
        };
        if exists {
            return Ok(());
        }
        let Some(io) = state.io.upgrade() else {
            return Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "AsyncIo unavailable",
            ));
        };
        let bind_addr = match family {
            UdpFamily::V4 => state
                .config
                .quic_bind_v4
                .unwrap_or_else(|| SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0)),
            UdpFamily::V6 => state
                .config
                .quic_bind_v6
                .unwrap_or_else(|| SocketAddr::new(IpAddr::V6(Ipv6Addr::UNSPECIFIED), 0)),
        };
        let opts = UdpSocketOptions {
            dual_stack: false,
            recv_buf_bytes: None,
            send_buf_bytes: None,
            dont_fragment: true,
            enable_pktinfo: true,
            enable_ecn: true,
            enable_gro: true,
        };
        let (sock, caps) = io.udp_socket_bind(bind_addr, opts)?;
        let ep_cfg = Arc::new(QuinnEndpointConfig::default());
        let core = H3EndpointCore::new(
            H3Role::Client,
            ep_cfg,
            None,
            state.config.h3.clone(),
            false,
            None,
        )
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e.to_string()))?;

        let ep = H3ClientEndpoint {
            udp_sock: Some(sock),
            udp_caps: caps,
            gso_disabled: caps.max_gso_segments <= 1,
            core,
            in_flight_rx: None,
            pending_sends: BTreeMap::new(),
            next_send_id: 1,
            quic_timer: None,
            pending_connects: BTreeMap::new(),
            handle_to_mux: BTreeMap::new(),
            handle_to_key: BTreeMap::new(),
            streams: BTreeMap::new(),
            closing: false,
            events_scratch: Vec::with_capacity(16),
            transmits_scratch: Vec::with_capacity(16),
        };
        match family {
            UdpFamily::V4 => state.h3_v4 = Some(ep),
            UdpFamily::V6 => state.h3_v6 = Some(ep),
        }
        self.arm_udp_rx(state, family);
        Ok(())
    }

    #[cfg(feature = "http3")]
    fn start_quic_connect(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        permit: super::pool::ConnectPermit,
        pool_key: PoolKey,
        remote: SocketAddr,
        sni_host: String,
    ) {
        let family = UdpFamily::from_addr(remote);
        if let Err(err) = self.ensure_h3_endpoint(state, family) {
            state.pool.abort_connect(permit);
            self.handle_transport_failure(
                state,
                call_id,
                RetryCallStage::Connect,
                true,
                TransportFailure::Connect,
                NetError::Connect(err),
            );
            self.wake_next_waiter(state, &pool_key);
            return;
        }
        let Some(quic_tls) = state.config.quic_tls.clone() else {
            state.pool.abort_connect(permit);
            self.finish_call_error(
                state,
                call_id,
                NetError::TlsUnavailable("HTTP/3 requires ClientConfig::quic_tls"),
            );
            self.wake_next_waiter(state, &pool_key);
            return;
        };

        let mut quinn_cfg = QuinnClientConfig::new(quic_tls);
        let mut transport = TransportConfig::default();
        if let Ok(idle) = Duration::from_secs(30).try_into() {
            transport.max_idle_timeout(Some(idle));
        }
        quinn_cfg.transport_config(Arc::new(transport));

        let now = self.now(state);
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let connect_res = {
            let Some(ep) = h3_endpoint_mut(state, family) else {
                state.pool.abort_connect(permit);
                self.finish_call_error(
                    state,
                    call_id,
                    NetError::Connect(io::Error::new(
                        io::ErrorKind::NotConnected,
                        "HTTP/3 UDP endpoint unavailable",
                    )),
                );
                self.wake_next_waiter(state, &pool_key);
                return;
            };
            ep.core.connect(
                now,
                quinn_cfg,
                remote,
                &sni_host,
                &mut events,
                &mut transmits,
            )
        };

        let handle = match connect_res {
            Ok(h) => h,
            Err(err) => {
                state.pool.abort_connect(permit);
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::Connect,
                    true,
                    TransportFailure::Connect,
                    NetError::Connect(io::Error::new(io::ErrorKind::InvalidInput, err.to_string())),
                );
                self.wake_next_waiter(state, &pool_key);
                return;
            }
        };

        state.counters.inc_connections_opened();
        if let Some(ep) = h3_endpoint_mut(state, family) {
            ep.pending_connects.insert(
                handle.0,
                H3PendingConnect {
                    call_id,
                    permit: Some(permit),
                    pool_key,
                },
            );
        }
        if let Some(call) = state.calls.get_mut(&call_id) {
            call.phase = CallPhase::ConnectingQuic { family, handle };
        }

        self.flush_h3_transmits(state, family, &mut transmits);
        self.process_h3_events(state, family, &mut events);
        self.sync_h3_timer(state, family);
    }

    #[cfg(feature = "http3")]
    fn open_h3_stream_on_lease(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        lease: MuxStreamLease,
    ) {
        let Some(PoolConnRef::Quic { family, handle }) =
            state.pool.mux_conn(lease.conn_id()).copied()
        else {
            let now = self.now(state);
            let _ = state.pool.release_mux_stream(lease, now);
            self.finish_call_error(state, call_id, NetError::PeerClosed(CallStage::SendHead));
            return;
        };

        let (method, mut request, body) = {
            let Some(call) = state.calls.get(&call_id) else {
                let now = self.now(state);
                let _ = state.pool.release_mux_stream(lease, now);
                return;
            };
            (call.method, call.request.clone(), call.body.clone())
        };
        request.version = Version::Http3;
        if request.scheme.is_none() {
            request.scheme = Some(Scheme::Https);
        }
        let end_head_only = !method.is_client_streaming() && body.is_empty();

        let now = self.now(state);
        let mut ev = Vec::new();
        let mut tx = Vec::new();
        let open_res = {
            let Some(ep) = h3_endpoint_mut(state, family) else {
                let _ = state.pool.release_mux_stream(lease, now);
                self.finish_call_error(state, call_id, NetError::ClientStopped);
                return;
            };
            match ep
                .core
                .open_request(handle, now, &request, end_head_only, &mut ev, &mut tx)
            {
                Ok(sid) => {
                    if !method.is_client_streaming() && !body.is_empty() {
                        match ep
                            .core
                            .send_data(handle, now, sid, body, true, &mut ev, &mut tx)
                        {
                            Ok(()) => Ok(sid),
                            Err(e) => Err(e),
                        }
                    } else {
                        Ok(sid)
                    }
                }
                Err(e) => Err(e),
            }
        };
        self.flush_h3_transmits(state, family, &mut tx);
        self.process_h3_events(state, family, &mut ev);

        let stream_id = match open_res {
            Ok(sid) => sid,
            Err(_) => {
                let now = self.now(state);
                if let Some(evicted) = state.pool.release_mux_stream(lease, now) {
                    self.close_evicted_conns(state, vec![evicted]);
                }
                self.handle_transport_failure(
                    state,
                    call_id,
                    RetryCallStage::SendHead,
                    true,
                    TransportFailure::Protocol(ProtocolError::ProtocolViolation),
                    NetError::Protocol {
                        stage: CallStage::SendHead,
                        error: ProtocolError::ProtocolViolation,
                    },
                );
                return;
            }
        };

        if let Some(ep) = h3_endpoint_mut(state, family) {
            ep.streams.insert((handle.0, stream_id), call_id);
        }
        if let Some(call) = state.calls.get_mut(&call_id) {
            call.bytes_committed_to_wire = true;
            call.phase = CallPhase::ActiveH3 {
                lease,
                family,
                handle,
                stream_id,
                accounting: BodyAccounting::unbounded(),
                pending_trailers: None,
            };
        }

        if method.is_client_streaming() {
            self.drain_call_outbound(state, call_id);
        }
        self.drive_h3_connection(state, family, handle);
    }

    #[cfg(feature = "http3")]
    fn drive_h3_connection(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        handle: ConnectionHandle,
    ) {
        let now = self.now(state);
        let (mut events, mut transmits) = {
            let Some(ep) = h3_endpoint_mut(state, family) else {
                return;
            };
            let mut ev = take(&mut ep.events_scratch);
            let mut tx = take(&mut ep.transmits_scratch);
            ev.clear();
            tx.clear();
            let max_gso = if ep.gso_disabled {
                1
            } else {
                usize::from(ep.udp_caps.max_gso_segments.max(1))
            };
            ep.core
                .drive_connection(handle, now, max_gso, &mut ev, &mut tx);
            (ev, tx)
        };
        self.flush_h3_transmits(state, family, &mut transmits);
        self.process_h3_events(state, family, &mut events);
        if let Some(ep) = h3_endpoint_mut(state, family) {
            ep.events_scratch = events;
            ep.transmits_scratch = transmits;
        }
        self.sync_h3_timer(state, family);
    }

    #[cfg(feature = "http3")]
    fn arm_udp_rx(self: &Arc<Self>, state: &mut ClientState<P>, family: UdpFamily) {
        let Some(io) = state.io.upgrade() else {
            return;
        };
        let Some(ep) = h3_endpoint_mut(state, family) else {
            return;
        };
        if ep.closing || ep.in_flight_rx.is_some() {
            return;
        }
        let Some(sock) = ep.udp_sock.as_ref() else {
            return;
        };
        let buf = IoBuf {
            bytes: vec![0u8; UDP_RECV_BUF_BYTES],
            filled: 0,
        };
        let frame = ClientUdpRecvIoFrame::new(self, family);
        match io.recv_udp_frame_with(raw_sock(sock), buf, OpOptions { limit: None }, frame) {
            Ok(op_id) => {
                ep.in_flight_rx = Some(op_id);
                state.in_flight_ops += 1;
            }
            Err(mut refused) => {
                refused.then.disarm();
                ep.closing = true;
            }
        }
    }

    #[cfg(feature = "http3")]
    fn on_udp_recv_done(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        done: UdpRecvDone,
    ) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        let closing = {
            let Some(ep) = h3_endpoint_mut(state, family) else {
                return;
            };
            ep.in_flight_rx = None;
            ep.closing || state.stopping
        };
        if closing {
            self.maybe_reclaim_h3_endpoint(state, family);
            return;
        }

        if let Ok(meta) = done.result {
            let n = meta.bytes_received;
            if n > 0 {
                let now = self.now(state);
                let stride = usize::from(meta.gro_stride);
                let ecn = meta.ecn.map(io_to_quic_ecn);
                let bytes = &done.buf.bytes[..n];
                let (mut events, mut transmits) = {
                    let Some(ep) = h3_endpoint_mut(state, family) else {
                        return;
                    };
                    let mut ev = take(&mut ep.events_scratch);
                    let mut tx = take(&mut ep.transmits_scratch);
                    ev.clear();
                    tx.clear();
                    let max_gso = if ep.gso_disabled {
                        1
                    } else {
                        usize::from(ep.udp_caps.max_gso_segments.max(1))
                    };
                    if stride > 0 && stride < n {
                        let mut offset = 0usize;
                        while offset < n {
                            let end = (offset + stride).min(n);
                            let mut bm = BytesMut::with_capacity(end - offset);
                            bm.extend_from_slice(&bytes[offset..end]);
                            ep.core.handle_datagram(
                                now,
                                meta.peer,
                                meta.local_ip,
                                ecn,
                                bm,
                                &mut ev,
                                &mut tx,
                            );
                            offset = end;
                        }
                    } else {
                        let mut bm = BytesMut::with_capacity(n);
                        bm.extend_from_slice(bytes);
                        ep.core.handle_datagram(
                            now,
                            meta.peer,
                            meta.local_ip,
                            ecn,
                            bm,
                            &mut ev,
                            &mut tx,
                        );
                    }
                    ep.core.poll_transmits(now, max_gso, &mut tx);
                    (ev, tx)
                };
                self.flush_h3_transmits(state, family, &mut transmits);
                self.process_h3_events(state, family, &mut events);
                if let Some(ep) = h3_endpoint_mut(state, family) {
                    ep.events_scratch = events;
                    ep.transmits_scratch = transmits;
                }
                self.sync_h3_timer(state, family);
            }
        }
        self.arm_udp_rx(state, family);
    }

    #[cfg(feature = "http3")]
    fn on_udp_send_done(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        send_id: u64,
        done: UdpSendDone,
    ) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        let pending =
            h3_endpoint_mut(state, family).and_then(|ep| ep.pending_sends.remove(&send_id));

        if let Some(pending) = pending
            && let Err(err) = done.result
            && UdpGsoRejected::is(&err)
            && !state.stopping
        {
            if let Some(ep) = h3_endpoint_mut(state, family) {
                ep.gso_disabled = true;
            }
            let stride = pending
                .transmit
                .segment_size
                .unwrap_or(pending.transmit.payload.len())
                .max(1);
            let mut offset = 0usize;
            let payload = &pending.transmit.payload;
            while offset < payload.len() {
                let end = (offset + stride).min(payload.len());
                let single = H3Transmit {
                    destination: pending.transmit.destination,
                    ecn: pending.transmit.ecn,
                    src_ip: pending.transmit.src_ip,
                    segment_size: None,
                    payload: payload.slice(offset..end),
                };
                self.submit_single_h3_transmit(state, family, single);
                offset = end;
            }
        }
        self.maybe_reclaim_h3_endpoint(state, family);
    }

    #[cfg(feature = "http3")]
    fn on_quic_timeout(self: &Arc<Self>, state: &mut ClientState<P>, family: UdpFamily) {
        let now = self.now(state);
        let stopping = state.stopping;
        let (mut events, mut transmits) = {
            let Some(ep) = h3_endpoint_mut(state, family) else {
                return;
            };
            ep.quic_timer = None;
            if ep.closing || stopping {
                return;
            }
            let mut ev = take(&mut ep.events_scratch);
            let mut tx = take(&mut ep.transmits_scratch);
            ev.clear();
            tx.clear();
            ep.core.handle_timeouts(now, &mut ev, &mut tx);
            (ev, tx)
        };
        self.flush_h3_transmits(state, family, &mut transmits);
        self.process_h3_events(state, family, &mut events);
        if let Some(ep) = h3_endpoint_mut(state, family) {
            ep.events_scratch = events;
            ep.transmits_scratch = transmits;
        }
        self.sync_h3_timer(state, family);
    }

    #[cfg(feature = "http3")]
    fn flush_h3_transmits(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        transmits: &mut Vec<H3Transmit>,
    ) {
        for tx in transmits.drain(..) {
            if tx.payload.is_empty() {
                continue;
            }
            let gso_disabled = h3_endpoint_mut(state, family).is_none_or(|ep| ep.gso_disabled);
            if gso_disabled
                && let Some(seg) = tx.segment_size
                && seg > 0
                && tx.payload.len() > seg
            {
                let mut offset = 0usize;
                while offset < tx.payload.len() {
                    let end = (offset + seg).min(tx.payload.len());
                    let single = H3Transmit {
                        destination: tx.destination,
                        ecn: tx.ecn,
                        src_ip: tx.src_ip,
                        segment_size: None,
                        payload: tx.payload.slice(offset..end),
                    };
                    self.submit_single_h3_transmit(state, family, single);
                    offset = end;
                }
            } else {
                self.submit_single_h3_transmit(state, family, tx);
            }
        }
    }

    #[cfg(feature = "http3")]
    fn submit_single_h3_transmit(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        tx: H3Transmit,
    ) {
        let Some(io) = state.io.upgrade() else {
            return;
        };
        let Some(ep) = h3_endpoint_mut(state, family) else {
            return;
        };
        if ep.closing {
            return;
        }
        let Some(sock) = ep.udp_sock.as_ref() else {
            return;
        };
        let gso_stride = if !ep.gso_disabled && ep.udp_caps.max_gso_segments > 1 {
            tx.segment_size
                .filter(|&s| s > 0 && tx.payload.len() > s)
                .and_then(|s| u16::try_from(s).ok())
                .and_then(NonZeroU16::new)
        } else {
            None
        };
        let send_id = ep.next_send_id;
        ep.next_send_id = ep.next_send_id.wrapping_add(1);
        let bytes = tx.payload.to_vec();
        let filled = bytes.len();
        let meta = UdpSendMeta {
            peer: tx.destination,
            local_ip: tx.src_ip,
            ecn: tx.ecn.map(quic_to_io_ecn),
            gso_stride,
        };
        let frame = ClientUdpSendIoFrame::new(self, family, send_id);
        match io.send_udp_frame_with(
            raw_sock(sock),
            IoBuf { bytes, filled },
            meta,
            OpOptions { limit: None },
            frame,
        ) {
            Ok(op_id) => {
                ep.pending_sends.insert(
                    send_id,
                    PendingUdpSend {
                        op_id,
                        transmit: tx,
                    },
                );
                state.in_flight_ops += 1;
            }
            Err(mut refused) => {
                refused.then.disarm();
            }
        }
    }

    #[cfg(feature = "http3")]
    fn sync_h3_timer(self: &Arc<Self>, state: &mut ClientState<P>, family: UdpFamily) {
        let timers = state.timers.clone();
        let Some(ep) = h3_endpoint_mut(state, family) else {
            return;
        };
        if ep.closing {
            if let Some((_, t)) = ep.quic_timer.take() {
                t.cancel();
            }
            return;
        }
        let next = ep.core.next_timeout();
        match (next, &ep.quic_timer) {
            (None, Some(_)) => {
                if let Some((_, t)) = ep.quic_timer.take() {
                    t.cancel();
                }
            }
            (Some(deadline), Some((armed, _))) if deadline < *armed => {
                if let Some((_, old)) = ep.quic_timer.take() {
                    old.cancel();
                }
                if let Some(t) = timers.as_ref()
                    && let Ok(h) = t.at(
                        deadline,
                        ClientTimerFrame::into_box(self, ClientTimerKind::QuicTimeout { family }),
                    )
                {
                    ep.quic_timer = Some((deadline, h));
                }
            }
            (Some(deadline), None) => {
                if let Some(t) = timers.as_ref()
                    && let Ok(h) = t.at(
                        deadline,
                        ClientTimerFrame::into_box(self, ClientTimerKind::QuicTimeout { family }),
                    )
                {
                    ep.quic_timer = Some((deadline, h));
                }
            }
            _ => {}
        }
    }

    #[cfg(feature = "http3")]
    fn process_h3_events(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        events: &mut Vec<H3EndpointEvent>,
    ) {
        let now = self.now(state);
        for ev in events.drain(..) {
            match ev {
                H3EndpointEvent::Connected { handle } => {
                    let pending = h3_endpoint_mut(state, family)
                        .and_then(|ep| ep.pending_connects.remove(&handle.0));
                    let Some(mut pending) = pending else {
                        continue;
                    };
                    let Some(permit) = pending.permit.take() else {
                        continue;
                    };
                    let peer_max = state.config.pool.max_h3_streams_per_conn;
                    let mux_id = state.pool.activate_mux(
                        permit,
                        MuxProtocol::Http3,
                        PoolConnRef::Quic { family, handle },
                        peer_max,
                        now,
                    );
                    if let Some(ep) = h3_endpoint_mut(state, family) {
                        ep.handle_to_mux.insert(handle.0, mux_id);
                        ep.handle_to_key.insert(handle.0, pending.pool_key.clone());
                    }
                    let mut evicted = Vec::new();
                    let outcome = state
                        .pool
                        .acquire_mux_stream(&pending.pool_key, now, |c| evicted.push(c));
                    self.close_evicted_conns(state, evicted);
                    match outcome {
                        MuxAcquireOutcome::Stream(lease) => {
                            self.open_h3_stream_on_lease(state, pending.call_id, lease);
                        }
                        MuxAcquireOutcome::ConnectNew(extra) => {
                            state.pool.abort_connect(extra);
                            self.finish_call_error(state, pending.call_id, NetError::PoolExhausted);
                        }
                        _ => {
                            self.finish_call_error(state, pending.call_id, NetError::PoolExhausted);
                        }
                    }
                    self.wake_next_waiter(state, &pending.pool_key);
                }
                H3EndpointEvent::ConnectionLost { handle, .. }
                | H3EndpointEvent::ConnectionDrained { handle } => {
                    self.abort_h3_connection(state, family, handle);
                }
                H3EndpointEvent::H3 { handle, event } => {
                    self.handle_h3_event(state, family, handle, event);
                }
            }
        }
    }

    #[cfg(feature = "http3")]
    fn handle_h3_event(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        handle: ConnectionHandle,
        event: H3Event,
    ) {
        match event {
            H3Event::RemoteSettings(_)
            | H3Event::RequestHeaders { .. }
            | H3Event::SendStopped { .. } => {}
            H3Event::InterimResponse { stream_id, head } => {
                let Some(call_id) = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.streams.get(&(handle.0, stream_id)).copied())
                else {
                    return;
                };
                let over = {
                    let Some(call) = state.calls.get_mut(&call_id) else {
                        return;
                    };
                    call.interim_seen += 1;
                    if call.interim_seen > state.config.max_interim_responses {
                        Some(NetError::TooManyInterimResponses {
                            max: state.config.max_interim_responses,
                        })
                    } else {
                        call.delivery
                            .deliver(ClientResponseEvent::InterimHead(head));
                        None
                    }
                };
                if let Some(net_err) = over {
                    self.reset_and_fail_h3_stream(
                        state,
                        family,
                        handle,
                        stream_id,
                        call_id,
                        H3ErrorCode::RequestCanceled,
                        net_err,
                    );
                }
            }
            H3Event::ResponseHeaders { stream_id, head } => {
                let Some(call_id) = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.streams.get(&(handle.0, stream_id)).copied())
                else {
                    return;
                };

                // 1. Redirect check.
                match self.evaluate_redirect_for_call(state, call_id, &head) {
                    RedirectStep::NotRedirect => {}
                    RedirectStep::Follow {
                        next_request,
                        keep_body,
                    } => {
                        self.release_h3_stream_for_restart(
                            state, family, handle, stream_id, call_id, true,
                        );
                        self.apply_redirect_and_restart(state, call_id, next_request, keep_body);
                        return;
                    }
                    RedirectStep::Failed(err) => {
                        self.reset_and_fail_h3_stream(
                            state,
                            family,
                            handle,
                            stream_id,
                            call_id,
                            H3ErrorCode::RequestCanceled,
                            err,
                        );
                        return;
                    }
                }

                // 2. Retry check.
                match self.evaluate_response_retry_for_call(state, call_id, &head) {
                    ResponseRetryStep::Deliver => {}
                    ResponseRetryStep::Retry { delay } => {
                        self.release_h3_stream_for_restart(
                            state, family, handle, stream_id, call_id, true,
                        );
                        self.schedule_call_retry(state, call_id, delay);
                        return;
                    }
                    ResponseRetryStep::Failed(err) => {
                        self.reset_and_fail_h3_stream(
                            state,
                            family,
                            handle,
                            stream_id,
                            call_id,
                            H3ErrorCode::RequestCanceled,
                            err,
                        );
                        return;
                    }
                }

                // 3. Range validation.
                let (range_req, range_fb, strict_overrun) = {
                    let Some(call) = state.calls.get(&call_id) else {
                        return;
                    };
                    (
                        call.options.range,
                        call.options.range_fallback,
                        call.options.strict_framing_overrun,
                    )
                };
                let range_outcome = match validate_range_response(
                    range_req,
                    range_fb,
                    head.status,
                    &head.headers,
                ) {
                    Ok(o) => o,
                    Err(err) => {
                        self.reset_and_fail_h3_stream(
                            state,
                            family,
                            handle,
                            stream_id,
                            call_id,
                            H3ErrorCode::RequestCanceled,
                            NetError::Range(err),
                        );
                        return;
                    }
                };
                let accounting = match range_outcome {
                    RangeOutcome::Partial {
                        expected_body_len, ..
                    } => BodyAccounting::with_expected(expected_body_len, strict_overrun),
                    _ => match head
                        .headers
                        .get_known(KnownHeader::ContentLength)
                        .and_then(|v| v.as_str().trim().parse::<u64>().ok())
                    {
                        Some(n) => BodyAccounting::with_expected(n, strict_overrun),
                        None => BodyAccounting::unbounded(),
                    },
                };

                if let Some(call) = state.calls.get_mut(&call_id) {
                    if let CallPhase::ActiveH3 {
                        accounting: acc, ..
                    } = &mut call.phase
                    {
                        *acc = accounting;
                    }
                    call.head_delivered = true;
                    call.delivery.deliver(ClientResponseEvent::Head {
                        head,
                        range_outcome,
                    });
                }
            }
            H3Event::Data { stream_id, data } => {
                let data_len = data.len();
                let Some(call_id) = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.streams.get(&(handle.0, stream_id)).copied())
                else {
                    if data_len > 0 {
                        let now = self.now(state);
                        let mut extra_ev = Vec::new();
                        let mut extra_tx = Vec::new();
                        if let Some(ep) = h3_endpoint_mut(state, family) {
                            ep.core.credit_stream_recv(
                                handle,
                                now,
                                stream_id,
                                data_len,
                                &mut extra_ev,
                                &mut extra_tx,
                            );
                        }
                        self.flush_h3_transmits(state, family, &mut extra_tx);
                        self.process_h3_events(state, family, &mut extra_ev);
                    }
                    return;
                };
                let rec = {
                    let Some(call) = state.calls.get_mut(&call_id) else {
                        return;
                    };
                    let CallPhase::ActiveH3 { accounting, .. } = &mut call.phase else {
                        return;
                    };
                    accounting.record_bytes(data_len as u64)
                };
                if let Err(err) = rec {
                    self.reset_and_fail_h3_stream(
                        state,
                        family,
                        handle,
                        stream_id,
                        call_id,
                        H3ErrorCode::MessageError,
                        NetError::BodyAccounting(err),
                    );
                    return;
                }
                let defer_credit = if data_len > 0
                    && let Some(call) = state.calls.get_mut(&call_id)
                {
                    call.delivery
                        .deliver(ClientResponseEvent::Pieces(PieceChain::single(data)));
                    if call.delivery.is_backpressured() {
                        call.deferred_recv_credit_bytes =
                            call.deferred_recv_credit_bytes.saturating_add(data_len);
                        true
                    } else {
                        false
                    }
                } else {
                    false
                };
                if data_len > 0 && !defer_credit {
                    let now = self.now(state);
                    let mut extra_ev = Vec::new();
                    let mut extra_tx = Vec::new();
                    if let Some(ep) = h3_endpoint_mut(state, family) {
                        ep.core.credit_stream_recv(
                            handle,
                            now,
                            stream_id,
                            data_len,
                            &mut extra_ev,
                            &mut extra_tx,
                        );
                    }
                    self.flush_h3_transmits(state, family, &mut extra_tx);
                    self.process_h3_events(state, family, &mut extra_ev);
                }
            }
            H3Event::Trailers {
                stream_id,
                trailers,
            } => {
                if let Some(call_id) = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.streams.get(&(handle.0, stream_id)).copied())
                    && let Some(call) = state.calls.get_mut(&call_id)
                    && let CallPhase::ActiveH3 {
                        pending_trailers, ..
                    } = &mut call.phase
                {
                    *pending_trailers = Some(trailers);
                }
            }
            H3Event::StreamFinished { stream_id } => {
                let Some(call_id) = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.streams.remove(&(handle.0, stream_id)))
                else {
                    return;
                };
                let pool_key = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.handle_to_key.get(&handle.0).cloned());
                let Some(mut call) = state.calls.remove(&call_id) else {
                    return;
                };
                call.cancel_deadline_timer();
                let CallPhase::ActiveH3 {
                    lease,
                    accounting,
                    pending_trailers,
                    ..
                } = std::mem::replace(&mut call.phase, CallPhase::Finished)
                else {
                    return;
                };
                let now = self.now(state);
                if let Some(evicted) = state.pool.release_mux_stream(lease, now) {
                    self.close_evicted_conns(state, vec![evicted]);
                }
                if let Err(err) = accounting.finish_eof() {
                    state.counters.inc_calls_failed();
                    Self::deliver_terminal(
                        state,
                        call_id,
                        call.delivery,
                        ClientResponseEvent::Error(NetError::BodyAccounting(err)),
                    );
                } else {
                    state.counters.inc_calls_completed();
                    Self::deliver_terminal(
                        state,
                        call_id,
                        call.delivery,
                        ClientResponseEvent::Complete {
                            trailers: pending_trailers,
                        },
                    );
                }
                if let Some(key) = pool_key {
                    self.wake_next_waiter(state, &key);
                }
            }
            H3Event::StreamReset {
                stream_id,
                error,
                guaranteed_unprocessed,
                ..
            } => {
                let Some(call_id) = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.streams.remove(&(handle.0, stream_id)))
                else {
                    return;
                };
                self.release_h3_lease_only(state, family, handle, call_id);
                let head_delivered = state.calls.get(&call_id).is_some_and(|c| c.head_delivered);
                if head_delivered {
                    self.finish_call_error(
                        state,
                        call_id,
                        NetError::Protocol {
                            stage: CallStage::ReceiveBody,
                            error,
                        },
                    );
                } else {
                    self.handle_transport_failure(
                        state,
                        call_id,
                        RetryCallStage::ReceiveHead,
                        guaranteed_unprocessed,
                        TransportFailure::Protocol(error),
                        NetError::Protocol {
                            stage: CallStage::ReceiveHead,
                            error,
                        },
                    );
                }
            }
            H3Event::GoAway { id } => {
                if let Some(mux_id) = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.handle_to_mux.get(&handle.0).copied())
                    && let Some(evicted) = state.pool.retire_mux(mux_id)
                {
                    self.close_evicted_conns(state, vec![evicted]);
                }
                let unprocessed: Vec<(u64, u64)> = h3_endpoint_mut(state, family)
                    .map(|ep| {
                        ep.streams
                            .iter()
                            .filter(|&(&(h, sid), _)| h == handle.0 && sid >= id)
                            .map(|(&(_, sid), &cid)| (sid, cid))
                            .collect()
                    })
                    .unwrap_or_default();
                for (sid, cid) in unprocessed {
                    if let Some(ep) = h3_endpoint_mut(state, family) {
                        ep.streams.remove(&(handle.0, sid));
                    }
                    self.release_h3_lease_only(state, family, handle, cid);
                    self.handle_transport_failure(
                        state,
                        cid,
                        RetryCallStage::SendHead,
                        true,
                        TransportFailure::GoAwayUnprocessed,
                        NetError::Protocol {
                            stage: CallStage::SendHead,
                            error: ProtocolError::RefusedStream,
                        },
                    );
                }
            }
            H3Event::ConnectionClosed { .. } => {
                self.abort_h3_connection(state, family, handle);
            }
        }
    }

    #[cfg(feature = "http3")]
    fn release_h3_stream_for_restart(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        handle: ConnectionHandle,
        stream_id: u64,
        call_id: u64,
        send_reset: bool,
    ) {
        let now = self.now(state);
        let mut ev = Vec::new();
        let mut tx = Vec::new();
        if let Some(ep) = h3_endpoint_mut(state, family) {
            ep.streams.remove(&(handle.0, stream_id));
            if send_reset {
                let _ = ep.core.reset_stream(
                    handle,
                    now,
                    stream_id,
                    H3ErrorCode::RequestCanceled,
                    &mut ev,
                    &mut tx,
                );
            }
        }
        self.flush_h3_transmits(state, family, &mut tx);
        self.process_h3_events(state, family, &mut ev);
        self.release_h3_lease_only(state, family, handle, call_id);
        if send_reset {
            self.drive_h3_connection(state, family, handle);
        }
    }

    #[cfg(feature = "http3")]
    fn release_h3_lease_only(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        handle: ConnectionHandle,
        call_id: u64,
    ) {
        let pool_key =
            h3_endpoint_mut(state, family).and_then(|ep| ep.handle_to_key.get(&handle.0).cloned());
        let now = self.now(state);
        if let Some(call) = state.calls.get_mut(&call_id)
            && let CallPhase::ActiveH3 { lease, .. } =
                std::mem::replace(&mut call.phase, CallPhase::Init)
            && let Some(evicted) = state.pool.release_mux_stream(lease, now)
        {
            self.close_evicted_conns(state, vec![evicted]);
        }
        if let Some(key) = pool_key {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http3")]
    #[allow(clippy::too_many_arguments)]
    fn reset_and_fail_h3_stream(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        handle: ConnectionHandle,
        stream_id: u64,
        call_id: u64,
        code: H3ErrorCode,
        err: NetError,
    ) {
        let now = self.now(state);
        let mut ev = Vec::new();
        let mut tx = Vec::new();
        if let Some(ep) = h3_endpoint_mut(state, family) {
            ep.streams.remove(&(handle.0, stream_id));
            let _ = ep
                .core
                .reset_stream(handle, now, stream_id, code, &mut ev, &mut tx);
        }
        self.flush_h3_transmits(state, family, &mut tx);
        self.process_h3_events(state, family, &mut ev);
        self.release_h3_lease_only(state, family, handle, call_id);
        self.drive_h3_connection(state, family, handle);
        self.finish_call_error(state, call_id, err);
    }

    #[cfg(feature = "http3")]
    fn abort_h3_connection(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        family: UdpFamily,
        handle: ConnectionHandle,
    ) {
        let (pending, mux_id, pool_key, stream_cids) = {
            let Some(ep) = h3_endpoint_mut(state, family) else {
                return;
            };
            let pending = ep.pending_connects.remove(&handle.0);
            let mux_id = ep.handle_to_mux.remove(&handle.0);
            let pool_key = ep.handle_to_key.remove(&handle.0);
            let keys: Vec<(usize, u64)> = ep
                .streams
                .keys()
                .copied()
                .filter(|(h, _)| *h == handle.0)
                .collect();
            let mut cids = Vec::with_capacity(keys.len());
            for k in keys {
                if let Some(cid) = ep.streams.remove(&k) {
                    cids.push(cid);
                }
            }
            (pending, mux_id, pool_key, cids)
        };

        let mut pending_wake_key: Option<PoolKey> = None;
        if let Some(mut p) = pending {
            pending_wake_key = Some(p.pool_key);
            if let Some(permit) = p.permit.take() {
                state.pool.abort_connect(permit);
            }
            self.handle_transport_failure(
                state,
                p.call_id,
                RetryCallStage::Connect,
                true,
                TransportFailure::Connect,
                NetError::PeerClosed(CallStage::Connect),
            );
        }
        if let Some(mid) = mux_id {
            let _ = state.pool.retire_mux(mid);
        }
        for cid in stream_cids {
            let now = self.now(state);
            if let Some(call) = state.calls.get_mut(&cid)
                && let CallPhase::ActiveH3 { lease, .. } =
                    std::mem::replace(&mut call.phase, CallPhase::Init)
            {
                let _ = state.pool.release_mux_stream(lease, now);
            }
            let head_delivered = state.calls.get(&cid).is_some_and(|c| c.head_delivered);
            if head_delivered {
                self.finish_call_error(state, cid, NetError::PeerClosed(CallStage::ReceiveBody));
            } else {
                self.handle_transport_failure(
                    state,
                    cid,
                    RetryCallStage::ReceiveHead,
                    false,
                    TransportFailure::PeerClosed,
                    NetError::PeerClosed(CallStage::ReceiveHead),
                );
            }
        }
        if let Some(key) = pool_key.or(pending_wake_key) {
            self.wake_next_waiter(state, &key);
        }
    }

    #[cfg(feature = "http3")]
    fn maybe_reclaim_h3_endpoint(&self, state: &mut ClientState<P>, family: UdpFamily) {
        let should_drop = h3_endpoint_mut(state, family).is_some_and(|ep| {
            ep.closing && ep.in_flight_rx.is_none() && ep.pending_sends.is_empty()
        });
        if should_drop {
            match family {
                UdpFamily::V4 => state.h3_v4 = None,
                UdpFamily::V6 => state.h3_v6 = None,
            }
        }
    }

    // ========================================================================
    // Redirect, Retry, Cancel, Error, and Shutdown Helpers
    // ========================================================================

    fn evaluate_redirect_for_call(
        &self,
        state: &ClientState<P>,
        call_id: u64,
        head: &ResponseHead,
    ) -> RedirectStep {
        let Some(call) = state.calls.get(&call_id) else {
            return RedirectStep::NotRedirect;
        };
        let cfg = call
            .options
            .redirect
            .as_ref()
            .unwrap_or(&state.config.redirect);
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

    fn apply_redirect_and_restart(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        next_request: RequestHead,
        keep_body: bool,
    ) {
        state.counters.inc_redirects_followed();
        if let Some(call) = state.calls.get_mut(&call_id) {
            let same_origin = call.request.scheme == next_request.scheme
                && call.request.authority == next_request.authority;
            if !same_origin {
                // Cross-origin redirect clears `explicit_addr` so the new hop resolves/connects
                // to the redirected authority instead of the old origin socket address.
                call.options.explicit_addr = None;
            }
            call.request = next_request;
            if !keep_body {
                call.body = PieceChain::empty();
                call.body_replayable = true;
                call.outbound_rx = None;
                call.byte_budget = None;
                call.method = match call.method {
                    CommunicationMethod::ClientStream => CommunicationMethod::SingleResponse,
                    CommunicationMethod::Bidi => CommunicationMethod::ServerStream,
                    other => other,
                };
            }
            call.redirect_hops += 1;
            call.attempt = 1;
            call.interim_seen = 0;
            call.bytes_committed_to_wire = false;
            #[cfg(any(feature = "http2", feature = "http3"))]
            {
                call.deferred_recv_credit_bytes = 0;
            }
            call.phase = CallPhase::Init;
        }
        self.begin_call_attempt(state, call_id);
    }

    fn evaluate_response_retry_for_call(
        &self,
        state: &mut ClientState<P>,
        call_id: u64,
        head: &ResponseHead,
    ) -> ResponseRetryStep {
        let now = self.now(state);
        let Some(call) = state.calls.get_mut(&call_id) else {
            return ResponseRetryStep::Deliver;
        };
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
        match evaluate_retry(&state.config.retry_policy, &ctx, &mut call.request) {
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

    fn handle_transport_failure(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        stage: RetryCallStage,
        guaranteed_unprocessed: bool,
        failure: TransportFailure,
        net_err: NetError,
    ) {
        if state.stopping {
            self.finish_call_error(state, call_id, NetError::ClientStopped);
            return;
        }
        let now = self.now(state);
        let action = {
            let Some(call) = state.calls.get_mut(&call_id) else {
                return;
            };
            if call.cancel_handle.is_canceled() {
                self.finish_call_error(state, call_id, NetError::Canceled);
                return;
            }
            if call.head_delivered {
                self.finish_call_error(state, call_id, net_err);
                return;
            }
            let method = call.request.method.clone();
            let ctx = RetryContext {
                attempt: call.attempt,
                elapsed: now.saturating_duration_since(call.started_at),
                remaining_deadline: call.remaining_deadline(now),
                method: &method,
                is_idempotent_method: is_idempotent_method(&method),
                body_replayable: call.body_replayable,
                bytes_committed_to_wire: call.bytes_committed_to_wire,
                trigger: RetryTrigger::Transport {
                    stage,
                    guaranteed_unprocessed,
                    error: &failure,
                },
            };
            evaluate_retry(&state.config.retry_policy, &ctx, &mut call.request)
        };

        match action {
            RetryAction::DoNotRetry => self.finish_call_error(state, call_id, net_err),
            RetryAction::RefusedNotReplayable => {
                self.finish_call_error(state, call_id, NetError::RetryNotReplayable);
            }
            RetryAction::DeadlineExceeded => {
                self.finish_call_error(state, call_id, NetError::DeadlineExceeded(stage));
            }
            RetryAction::Retry { delay } => self.schedule_call_retry(state, call_id, delay),
        }
    }

    fn schedule_call_retry(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        delay: Duration,
    ) {
        let now = self.now(state);
        state.counters.inc_retries_attempted();
        let next_attempt = {
            let Some(call) = state.calls.get_mut(&call_id) else {
                return;
            };
            call.attempt = call.attempt.saturating_add(1);
            call.interim_seen = 0;
            call.bytes_committed_to_wire = false;
            call.attempt
        };

        if delay.is_zero() {
            if let Some(call) = state.calls.get_mut(&call_id) {
                call.phase = CallPhase::Init;
            }
            self.begin_call_attempt(state, call_id);
            return;
        }

        let Some(timers) = state.timers.as_ref() else {
            self.finish_call_error(state, call_id, NetError::ClientStopped);
            return;
        };
        let Some(fire_at) = now.checked_add(delay) else {
            self.finish_call_error(
                state,
                call_id,
                NetError::DeadlineExceeded(CallStage::ReceiveHead),
            );
            return;
        };
        let Ok(timer) = timers.at(
            fire_at,
            ClientTimerFrame::into_box(
                self,
                ClientTimerKind::RetryBackoff {
                    call_id,
                    attempt: next_attempt,
                },
            ),
        ) else {
            self.finish_call_error(state, call_id, NetError::ClientStopped);
            return;
        };
        if let Some(call) = state.calls.get_mut(&call_id) {
            call.phase = CallPhase::WaitingRetry {
                attempt: next_attempt,
                timer,
            };
        }
    }

    fn cancel_active_call(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        call_id: u64,
        err: NetError,
    ) {
        let Some(mut call) = state.calls.remove(&call_id) else {
            return;
        };
        call.cancel_deadline_timer();
        call.cancel_handle.cancel();
        #[cfg(any(feature = "http2", feature = "http3"))]
        let now = self.now(state);
        let mut wake_key: Option<PoolKey> = None;

        match std::mem::replace(&mut call.phase, CallPhase::Finished) {
            CallPhase::Init | CallPhase::Finished => {}
            CallPhase::ResolvingDns { dns_cancel, .. } => {
                dns_cancel.cancel();
            }
            CallPhase::WaitingForPool {
                pool_key,
                waiter_id,
                ..
            } => {
                let _ = state.pool.cancel_waiter(waiter_id);
                wake_key = Some(pool_key);
            }
            CallPhase::ConnectingTcp {
                conn_slot,
                conn_gen,
            } => {
                if state
                    .tcp_conns
                    .get(conn_slot)
                    .is_some_and(|c| c.conn_gen == conn_gen)
                {
                    wake_key = Some(state.tcp_conns[conn_slot].pool_key.clone());
                    if let Some(mut info) = state.tcp_conns[conn_slot].connecting.take()
                        && let Some(permit) = info.permit.take()
                    {
                        state.pool.abort_connect(permit);
                    }
                    self.abort_tcp_conn_now(state, conn_slot);
                }
            }
            #[cfg(feature = "http3")]
            CallPhase::ConnectingQuic { family, handle } => {
                let mut ev = Vec::new();
                let mut tx = Vec::new();
                let pending = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.pending_connects.remove(&handle.0));
                if let Some(mut p) = pending {
                    wake_key = Some(p.pool_key);
                    if let Some(permit) = p.permit.take() {
                        state.pool.abort_connect(permit);
                    }
                }
                if let Some(ep) = h3_endpoint_mut(state, family) {
                    ep.core.close_connection(
                        handle,
                        now,
                        H3ErrorCode::NoError,
                        Bytes::from_static(b"canceled"),
                        &mut ev,
                        &mut tx,
                    );
                }
                self.flush_h3_transmits(state, family, &mut tx);
                self.process_h3_events(state, family, &mut ev);
                self.drive_h3_connection(state, family, handle);
            }
            CallPhase::ActiveH1 {
                active, conn_slot, ..
            } => {
                wake_key = state.tcp_conns.get(conn_slot).map(|c| c.pool_key.clone());
                if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
                    conn.h1_call_id = None;
                }
                let dirty = active.into_dirty_close(DirtyH1Reason::Canceled);
                let _ = state.pool.close_dirty_h1(dirty);
                self.abort_tcp_conn_now(state, conn_slot);
            }
            #[cfg(feature = "http2")]
            CallPhase::ActiveH2 {
                lease,
                conn_slot,
                stream_id,
                ..
            } => {
                wake_key = state.tcp_conns.get(conn_slot).map(|c| c.pool_key.clone());
                if let Some(conn) = state.tcp_conns.get_mut(conn_slot) {
                    conn.h2_streams.remove(&stream_id);
                    if let TcpProto::Http2(h2) = &mut conn.proto {
                        let _ = h2.reset_stream(stream_id, H2ErrorCode::Cancel);
                    }
                }
                if let Some(evicted) = state.pool.release_mux_stream(lease, now) {
                    self.close_evicted_conns(state, vec![evicted]);
                } else {
                    self.flush_h2_to_tx_plain(state, conn_slot);
                    self.drive_tcp_io(state, conn_slot);
                }
            }
            #[cfg(feature = "http3")]
            CallPhase::ActiveH3 {
                lease,
                family,
                handle,
                stream_id,
                ..
            } => {
                wake_key = h3_endpoint_mut(state, family)
                    .and_then(|ep| ep.handle_to_key.get(&handle.0).cloned());
                let mut ev = Vec::new();
                let mut tx = Vec::new();
                if let Some(ep) = h3_endpoint_mut(state, family) {
                    ep.streams.remove(&(handle.0, stream_id));
                    let _ = ep.core.reset_stream(
                        handle,
                        now,
                        stream_id,
                        H3ErrorCode::RequestCanceled,
                        &mut ev,
                        &mut tx,
                    );
                }
                self.flush_h3_transmits(state, family, &mut tx);
                self.process_h3_events(state, family, &mut ev);
                if let Some(evicted) = state.pool.release_mux_stream(lease, now) {
                    self.close_evicted_conns(state, vec![evicted]);
                } else {
                    self.drive_h3_connection(state, family, handle);
                }
            }
            CallPhase::WaitingRetry { timer, .. } => {
                timer.cancel();
            }
        }

        if matches!(err, NetError::Canceled) {
            state.counters.inc_calls_canceled();
        } else {
            state.counters.inc_calls_failed();
        }
        Self::deliver_terminal(
            state,
            call_id,
            call.delivery,
            ClientResponseEvent::Error(err),
        );

        if let Some(key) = wake_key {
            self.wake_next_waiter(state, &key);
        }
    }

    fn finish_call_error(&self, state: &mut ClientState<P>, call_id: u64, err: NetError) {
        let Some(mut call) = state.calls.remove(&call_id) else {
            return;
        };
        call.cancel_deadline_timer();
        if matches!(err, NetError::Canceled) {
            state.counters.inc_calls_canceled();
        } else {
            state.counters.inc_calls_failed();
        }
        Self::deliver_terminal(
            state,
            call_id,
            call.delivery,
            ClientResponseEvent::Error(err),
        );
    }

    fn cleanup_failed_connecting_tcp(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        immediate_error: Option<NetError>,
    ) {
        let (call_id, pool_key) = {
            let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
                return;
            };
            let key = conn.pool_key.clone();
            let cid = conn.connecting.take().map(|mut info| {
                if let Some(permit) = info.permit.take() {
                    state.pool.abort_connect(permit);
                }
                info.call_id
            });
            (cid, key)
        };
        self.abort_tcp_conn_now(state, conn_slot);
        if let (Some(cid), Some(err)) = (call_id, immediate_error) {
            self.finish_call_error(state, cid, err);
        }
        self.wake_next_waiter(state, &pool_key);
    }

    fn abort_tcp_conn_calls(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        conn_slot: usize,
        stage: CallStage,
        failure: TransportFailure,
        net_err: NetError,
    ) {
        let (connecting_cid, h1_cid, pool_key) = {
            let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
                return;
            };
            let key = conn.pool_key.clone();
            let ccid = conn.connecting.take().map(|mut info| {
                if let Some(permit) = info.permit.take() {
                    state.pool.abort_connect(permit);
                }
                info.call_id
            });
            let h1 = conn.h1_call_id.take();
            (ccid, h1, key)
        };

        #[cfg(feature = "http2")]
        let (mux_id, h2_cids) = {
            let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
                return;
            };
            let mid = conn.mux_id.take();
            let cids: Vec<u64> = conn.h2_streams.values().copied().collect();
            conn.h2_streams.clear();
            (mid, cids)
        };

        if let Some(cid) = h1_cid
            && let Some(call) = state.calls.get_mut(&cid)
            && let CallPhase::ActiveH1 { active, .. } =
                std::mem::replace(&mut call.phase, CallPhase::Init)
        {
            let dirty = active.into_dirty_close(DirtyH1Reason::IoOrProtocolError);
            let _ = state.pool.close_dirty_h1(dirty);
        }

        #[cfg(feature = "http2")]
        {
            if let Some(mid) = mux_id {
                let _ = state.pool.retire_mux(mid);
            }
            let now = self.now(state);
            for &cid in &h2_cids {
                if let Some(call) = state.calls.get_mut(&cid)
                    && let CallPhase::ActiveH2 { lease, .. } =
                        std::mem::replace(&mut call.phase, CallPhase::Init)
                {
                    let _ = state.pool.release_mux_stream(lease, now);
                }
            }
        }

        self.abort_tcp_conn_now(state, conn_slot);

        if let Some(cid) = connecting_cid {
            self.handle_transport_failure(state, cid, stage, true, failure, net_err);
        } else if let Some(cid) = h1_cid {
            self.handle_transport_failure(state, cid, stage, false, failure, net_err);
        } else {
            #[cfg(feature = "http2")]
            {
                let mut primary_err = Some(net_err);
                let mut sibling_iter = h2_cids.into_iter().peekable();
                while let Some(cid) = sibling_iter.next() {
                    let err_for_call = if sibling_iter.peek().is_none() {
                        primary_err
                            .take()
                            .unwrap_or_else(|| NetError::PeerClosed(stage))
                    } else if let Some(ref e) = primary_err {
                        clone_net_error_lossy(e, stage)
                    } else {
                        NetError::PeerClosed(stage)
                    };
                    self.handle_transport_failure(state, cid, stage, false, failure, err_for_call);
                }
            }
            #[cfg(not(feature = "http2"))]
            let _ = net_err;
        }
        self.wake_next_waiter(state, &pool_key);
    }

    fn close_evicted_conns(
        self: &Arc<Self>,
        state: &mut ClientState<P>,
        evicted: Vec<PoolConnRef>,
    ) {
        for conn_ref in evicted {
            match conn_ref {
                PoolConnRef::Tcp(slot) => self.close_tcp_conn(state, slot),
                #[cfg(feature = "http3")]
                PoolConnRef::Quic { family, handle } => {
                    let now = self.now(state);
                    let mut ev = Vec::new();
                    let mut tx = Vec::new();
                    if let Some(ep) = h3_endpoint_mut(state, family) {
                        ep.handle_to_mux.remove(&handle.0);
                        ep.handle_to_key.remove(&handle.0);
                        ep.core.close_connection(
                            handle,
                            now,
                            H3ErrorCode::NoError,
                            Bytes::from_static(b"evicted"),
                            &mut ev,
                            &mut tx,
                        );
                    }
                    self.flush_h3_transmits(state, family, &mut tx);
                    self.process_h3_events(state, family, &mut ev);
                    self.drive_h3_connection(state, family, handle);
                }
            }
        }
    }

    fn close_tcp_conn(self: &Arc<Self>, state: &mut ClientState<P>, conn_slot: usize) {
        let Some(io) = state.io.upgrade() else {
            let _ = state.tcp_conns.remove(conn_slot);
            return;
        };
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        conn.closing = true;
        if let Some(op) = conn.in_flight_connect {
            io.cancel(op);
        }
        if let Some(op) = conn.in_flight_rx {
            io.cancel(op);
        }
        self.drive_tcp_io(state, conn_slot);
    }

    fn abort_tcp_conn_now(&self, state: &mut ClientState<P>, conn_slot: usize) {
        let Some(conn) = state.tcp_conns.get_mut(conn_slot) else {
            return;
        };
        conn.closing = true;
        conn.abort_now = true;
        if let Some(io) = state.io.upgrade() {
            if let Some(op) = conn.in_flight_connect {
                io.cancel(op);
            }
            if let Some(op) = conn.in_flight_rx {
                io.cancel(op);
            }
            if let Some(op) = conn.in_flight_tx {
                io.cancel(op);
            }
        }
        self.maybe_reclaim_tcp_conn(state, conn_slot);
    }

    fn maybe_reclaim_tcp_conn(&self, state: &mut ClientState<P>, conn_slot: usize) {
        let reclaim = state.tcp_conns.get(conn_slot).is_some_and(|c| {
            c.closing
                && !c.has_in_flight_ops()
                && (c.abort_now || (c.tx_plain.is_empty() && c.tx_wire.is_empty()))
        });
        if reclaim {
            let _ = state.tcp_conns.remove(conn_slot);
        }
    }

    fn on_stop(self: &Arc<Self>, state: &mut ClientState<P>) {
        if state.stopping {
            return;
        }
        state.stopping = true;

        // 1. Cancel all active calls.
        let call_ids: Vec<u64> = state.calls.keys().copied().collect();
        for cid in call_ids {
            self.cancel_active_call(state, cid, NetError::ClientStopped);
        }

        // 2. Abort all remaining TCP connections (including idle pooled sockets).
        let tcp_slots: Vec<usize> = state.tcp_conns.iter().map(|(slot, _)| slot).collect();
        for slot in tcp_slots {
            self.abort_tcp_conn_now(state, slot);
        }

        // 3. Cancel QUIC UDP endpoints & timers.
        #[cfg(feature = "http3")]
        {
            let io_opt = state.io.upgrade();
            for family in [UdpFamily::V4, UdpFamily::V6] {
                if let Some(ep) = h3_endpoint_mut(state, family) {
                    ep.closing = true;
                    if let Some((_, t)) = ep.quic_timer.take() {
                        t.cancel();
                    }
                    if let Some(io) = io_opt.as_ref() {
                        if let Some(op) = ep.in_flight_rx {
                            io.cancel(op);
                        }
                        for pending in ep.pending_sends.values() {
                            io.cancel(pending.op_id);
                        }
                    }
                }
                self.maybe_reclaim_h3_endpoint(state, family);
            }
        }

        // 4. Stop owned AsyncDnsResolver, if we created one.
        if let Some(owned_dns) = state.owned_dns.as_ref() {
            state.owned_dns_stopping = true;
            owned_dns.stop(DnsStoppedFrame::into_box(self));
        }
    }

    fn check_stop_complete(&self, state: &mut ClientState<P>) {
        if !state.stopping || state.completed {
            return;
        }
        if state.in_flight_ops > 0 || !state.calls.is_empty() || state.owned_dns_stopping {
            return;
        }
        // Reclaim any lingering closed TCP slots and H3 endpoints.
        let remaining_tcp: Vec<usize> = state.tcp_conns.iter().map(|(slot, _)| slot).collect();
        for slot in remaining_tcp {
            let _ = state.tcp_conns.remove(slot);
        }
        #[cfg(feature = "http3")]
        {
            state.h3_v4 = None;
            state.h3_v6 = None;
        }
        for (_, mut d) in std::mem::take(&mut state.draining_deliveries) {
            let _ = d.flush_pending();
        }
        state.timers = None;
        state.dns = None;
        state.completed = true;
        self.stop_completed.store(true, Ordering::SeqCst);
        self.drain_stop_waiters();
        self.stop_drained.store(true, Ordering::SeqCst);
        self.station.complete();
        self.maybe_close_notify_sink();
    }
}

#[cfg(feature = "http2")]
fn clone_net_error_lossy(err: &NetError, fallback_stage: CallStage) -> NetError {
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
        NetError::ClientStopped => NetError::ClientStopped,
        NetError::Dns(_) => NetError::PeerClosed(fallback_stage),
    }
}

enum RedirectStep {
    NotRedirect,
    Follow {
        next_request: RequestHead,
        keep_body: bool,
    },
    Failed(NetError),
}

enum ResponseRetryStep {
    Deliver,
    Retry { delay: Duration },
    Failed(NetError),
}

#[cfg(feature = "http3")]
#[inline]
fn h3_endpoint_mut<P: RetryPolicy>(
    state: &mut ClientState<P>,
    family: UdpFamily,
) -> Option<&mut H3ClientEndpoint> {
    match family {
        UdpFamily::V4 => state.h3_v4.as_mut(),
        UdpFamily::V6 => state.h3_v6.as_mut(),
    }
}

#[cfg(feature = "tls")]
fn drain_tls_outbound(driver: &mut TlsDriver<KtlsSock>, tx_wire: &mut PieceChain) {
    let mut out = Vec::new();
    if let Ok(n) = driver.drain_outbound_ciphertext(&mut out)
        && n > 0
    {
        tx_wire.push(Piece::from(out));
    }
}

#[cfg(feature = "tls")]
fn encrypt_plain_to_wire(
    driver: &mut TlsDriver<KtlsSock>,
    tx_plain: &mut PieceChain,
    tx_wire: &mut PieceChain,
) {
    if tx_plain.is_empty() {
        return;
    }
    let plain = take(tx_plain);
    for piece in plain.iter() {
        let mut rest = piece.as_slice();
        while !rest.is_empty() {
            match driver.write_plaintext(rest) {
                Ok(0) | Err(_) => break,
                Ok(n) => rest = &rest[n..],
            }
        }
    }
    drain_tls_outbound(driver, tx_wire);
}

fn call_stage_of(call: &CallState) -> CallStage {
    match call.phase {
        CallPhase::Init | CallPhase::ResolvingDns { .. } => CallStage::ResolveDns,
        CallPhase::WaitingForPool { .. } | CallPhase::ConnectingTcp { .. } => CallStage::Connect,
        #[cfg(feature = "http3")]
        CallPhase::ConnectingQuic { .. } => CallStage::Connect,
        CallPhase::ActiveH1 { .. } => {
            if call.head_delivered {
                CallStage::ReceiveBody
            } else {
                CallStage::ReceiveHead
            }
        }
        #[cfg(feature = "http2")]
        CallPhase::ActiveH2 { .. } => {
            if call.head_delivered {
                CallStage::ReceiveBody
            } else {
                CallStage::ReceiveHead
            }
        }
        #[cfg(feature = "http3")]
        CallPhase::ActiveH3 { .. } => {
            if call.head_delivered {
                CallStage::ReceiveBody
            } else {
                CallStage::ReceiveHead
            }
        }
        CallPhase::WaitingRetry { .. } | CallPhase::Finished => CallStage::ReceiveHead,
    }
}

/// Ensures `request` has a consistent `scheme`, `authority`, `Host` header, and optional `Range`
/// header before entering DNS / pool / wire encoding.
fn normalize_call_request<P: RetryPolicy>(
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

// ============================================================================
// Public `EuhedralHttpClient<P>` Handle
// ============================================================================

struct ClientInner<P: RetryPolicy> {
    actor: Arc<ClientActor<P>>,
    notify_sink: Arc<QueueIngestSink>,
}

impl<P: RetryPolicy> Drop for ClientInner<P> {
    fn drop(&mut self) {
        if !self.actor.stopped.swap(true, Ordering::AcqRel) {
            self.actor.station.post(ClientEvent::Stop);
        }
        self.actor.handles_dropped.store(true, Ordering::SeqCst);
        self.actor.maybe_close_notify_sink();
    }
}

/// Multi-protocol HTTP/1.1, HTTP/2, and HTTP/3 lattice client parameterized over a caller-supplied
/// [`RetryPolicy`] (defaulting to [`NoRetryPolicy`]).
///
/// Supports all four [`CommunicationMethod`] shapes (`unary`, `client_stream`, `server_stream`,
/// `bidi_stream`) plus direct [`LatticeSource`] response integration (`server_stream_source`,
/// `bidi_stream_source`), with caller-configured connection pooling (`CleanH1Conn` typestate),
/// non-blocking DNS (`AsyncDnsResolver`), redirect sanitization, range validation, incremental
/// piece delivery, and instant cancellation.
#[derive(Clone)]
pub struct EuhedralHttpClient<P: RetryPolicy = NoRetryPolicy> {
    inner: Arc<ClientInner<P>>,
}

impl<P: RetryPolicy> EuhedralHttpClient<P> {
    /// Validates `config`, creates the client actor and optional owned [`AsyncDnsResolver`], and
    /// attaches them to `lattice`.
    ///
    /// `io` and `completions` must already be attached to `lattice` by the caller.
    pub fn start(
        config: ClientConfig<P>,
        lattice: &Arc<ControlPlaneLattice>,
        io: &Arc<AsyncIo>,
        completions: &Arc<Completions>,
    ) -> Result<Self, io::Error> {
        config
            .validate()
            .map_err(|err: ClientConfigError| io::Error::new(io::ErrorKind::InvalidInput, err))?;

        let pool = ConnectionPool::new(config.pool)
            .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;

        let notify_sink = Arc::new(QueueIngestSink::new());
        if lattice.add_upstream(notify_sink.delegate()).is_err() {
            return Err(io::Error::other(
                "failed to attach client notification sink to lattice",
            ));
        }

        let (dns, owned_dns): (Option<Arc<dyn DnsResolver>>, Option<AsyncDnsResolver>) =
            if let Some(ext) = config.dns_resolver.clone() {
                (Some(ext), None)
            } else if let Some(dns_cfg) = config.dns_config.clone() {
                let resolver = match AsyncDnsResolver::start(
                    lattice,
                    io,
                    &notify_sink,
                    completions,
                    dns_cfg,
                ) {
                    Ok(r) => r,
                    Err(err) => {
                        notify_sink.complete_gracefully();
                        return Err(io::Error::new(io::ErrorKind::InvalidInput, err));
                    }
                };
                let dyn_res: Arc<dyn DnsResolver> = Arc::new(resolver.clone());
                (Some(dyn_res), Some(resolver))
            } else {
                (None, None)
            };

        let counters = Arc::new(ClientCounters::new());
        let max_outbound_cmds = config.max_outbound_cmds;
        let max_pending_send_bytes = config.max_pending_send_bytes;
        let source_queue_capacity =
            NonZeroUsize::new(config.source_queue_capacity).expect("validated > 0");
        let stop_waiters_q = PointerMpscQueue::<FrameBox>::with_pool(16, 4);
        let stop_waiters_prod = stop_waiters_q.producer();
        let stop_waiters_cons = SourceCell::new(stop_waiters_q.consumer());

        let actor = Arc::new_cyclic(|me: &Weak<ClientActor<P>>| {
            let addr_seed = mix_with_zero_check(me.as_ptr().cast::<()>().addr() as u64);
            ClientActor {
                stopped: AtomicBool::new(false),
                stop_completed: AtomicBool::new(false),
                stop_drained: AtomicBool::new(false),
                handles_dropped: AtomicBool::new(false),
                notify_sink: Arc::clone(&notify_sink),
                stop_waiters_prod,
                stop_waiters_cons,
                next_call_id: AtomicU64::new(1),
                frame_seed: AtomicU64::new(addr_seed),
                counters: Arc::clone(&counters),
                max_outbound_cmds,
                max_pending_send_bytes,
                source_queue_capacity,
                state: SourceCell::new(ClientState {
                    config,
                    counters,
                    io: Arc::downgrade(io),
                    timers: Some(Arc::clone(completions)),
                    dns,
                    owned_dns,
                    owned_dns_stopping: false,
                    pool,
                    tcp_conns: Slab::new(),
                    next_conn_gen: 1,
                    #[cfg(feature = "http3")]
                    h3_v4: None,
                    #[cfg(feature = "http3")]
                    h3_v6: None,
                    calls: BTreeMap::new(),
                    draining_deliveries: BTreeMap::new(),
                    in_flight_ops: 0,
                    stopping: false,
                    completed: false,
                    #[cfg(feature = "http2")]
                    h2_events_scratch: Vec::with_capacity(16),
                }),
                station: Station::new(me.clone()),
            }
        });

        if lattice.add_upstream(actor.clone()).is_err() {
            notify_sink.complete_gracefully();
            return Err(io::Error::other(
                "failed to attach HTTP client actor to lattice",
            ));
        }

        Ok(Self {
            inner: Arc::new(ClientInner { actor, notify_sink }),
        })
    }

    /// Returns the client's shared lock-free telemetry counters.
    #[inline]
    pub fn counters(&self) -> &Arc<ClientCounters> {
        &self.inner.actor.counters
    }

    /// Returns `true` once [`stop`](Self::stop) has been called.
    #[inline]
    pub fn is_stopped(&self) -> bool {
        self.inner.actor.stopped.load(Ordering::Acquire)
    }

    /// Stops intake, cancels all active calls and connections, stops any client-owned
    /// `AsyncDnsResolver`, and offers `stopped` once every `AsyncIo` operation has reaped (`ES-6`).
    ///
    /// Idempotent: calling `stop` multiple times (including after stop has already completed)
    /// delivers each `stopped` frame cleanly without hanging.
    pub fn stop(&self, stopped: FrameBox) {
        let _ = self.inner.actor.stop_waiters_prod.offer(stopped);
        let first = !self.inner.actor.stopped.swap(true, Ordering::AcqRel);
        fence(Ordering::SeqCst);
        if self.inner.actor.stop_completed.load(Ordering::SeqCst) {
            self.inner.actor.drain_stop_waiters();
        } else if first {
            self.inner.actor.station.post(ClientEvent::Stop);
        }
    }

    /// Executes a unary request-response call (`CommunicationMethod::SingleResponse`), delivering
    /// response headers, incremental body [`PieceChain`] chunks, and optional trailers (or a
    /// terminal [`NetError`]) to `handler` on lattice worker frames.
    ///
    /// Returns a [`CancelHandle`] that aborts in-flight DNS lookup, connection acquisition,
    /// backoff timers, or stream execution immediately when canceled. If [`stop`](Self::stop) has
    /// already been called, returns `Err(Refused)` carrying `(request, body, options, handler)`
    /// untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller request, body, options, and handler by value"
    )]
    pub fn unary<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, CallOptions, R)>> {
        self.start_non_client_stream(
            CommunicationMethod::SingleResponse,
            request,
            body,
            options,
            handler,
        )
    }

    /// Executes a server-streaming call (`CommunicationMethod::ServerStream`), sending `request`
    /// and `body` once and streaming incremental response [`PieceChain`] chunks and optional
    /// trailers to `handler`.
    ///
    /// Returns a [`CancelHandle`] for mid-stream cancellation, or `Err(Refused)` carrying
    /// `(request, body, options, handler)` untouched if [`stop`](Self::stop) has been called.
    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller request, body, options, and handler by value"
    )]
    pub fn server_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, CallOptions, R)>> {
        self.start_non_client_stream(
            CommunicationMethod::ServerStream,
            request,
            body,
            options,
            handler,
        )
    }

    /// Executes a client-streaming call (`CommunicationMethod::ClientStream`), returning a
    /// non-blocking [`ClientStreamHandle`] for streaming request [`PieceChain`] chunks and
    /// optional trailers while delivering the server's response to `handler`.
    ///
    /// Streaming request bodies are non-replayable across transport retries. If
    /// [`stop`](Self::stop) has been called, returns `Err(Refused)` carrying
    /// `(request, options, handler)` untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller request, options, and handler by value"
    )]
    pub fn client_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, CallOptions, R)>> {
        self.start_client_stream(CommunicationMethod::ClientStream, request, options, handler)
    }

    /// Executes a full-duplex bidirectional streaming call (`CommunicationMethod::Bidi`),
    /// returning a [`ClientStreamHandle`] for outbound request [`PieceChain`] chunks and trailers
    /// while concurrently delivering inbound response chunks and trailers to `handler`.
    ///
    /// Streaming request bodies are non-replayable across transport retries. If
    /// [`stop`](Self::stop) has been called, returns `Err(Refused)` carrying
    /// `(request, options, handler)` untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller request, options, and handler by value"
    )]
    pub fn bidi_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, CallOptions, R)>> {
        self.start_client_stream(CommunicationMethod::Bidi, request, options, handler)
    }

    /// Executes a demand-driven server-streaming call, returning both a [`CancelHandle`] and an
    /// `Arc<ClientResponseSource>` (`LatticeSource`) whose downstream `request(demand)` governs
    /// delivery of response events through `handler` and replenishes HTTP/2 and HTTP/3 receive
    /// flow-control credit as emitted frames finish.
    ///
    /// If [`stop`](Self::stop) has been called, returns `Err(Refused)` carrying
    /// `(request, body, options, handler)` untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        clippy::type_complexity,
        reason = "refusal contract returns untouched caller request, body, options, and handler by value"
    )]
    pub fn server_stream_source<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<
        (CancelHandle, Arc<ClientResponseSource>),
        Refused<(RequestHead, PieceChain, CallOptions, R)>,
    > {
        if self.is_stopped() {
            return Err(Refused::new(
                RefuseReason::Closed,
                (request, body, options, handler),
            ));
        }
        let call_id = self
            .inner
            .actor
            .next_call_id
            .fetch_add(1, Ordering::Relaxed);
        let token = StreamToken::new(0, call_id as u32);
        let call_hash = mix_with_zero_check(call_id ^ 0xC11E_4753_5243_0001);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let wake: Arc<dyn ShardWake> = Arc::new(CallWake {
            actor: Arc::downgrade(&self.inner.actor),
            call_id,
        });
        let sink: Arc<dyn FrameSink> =
            Arc::new(QueueFrameSink(Arc::clone(&self.inner.notify_sink)));
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            None,
            Some(Arc::clone(&wake)),
            Some(sink),
        );
        let source = ClientResponseSource::with_wake(
            token,
            self.inner.actor.source_queue_capacity,
            Some(wake),
        );
        let shared = Arc::new(SourceHandlerShared {
            handler: SourceCell::new(Some(handler)),
            finished: AtomicBool::new(false),
            call_hash,
            kill_switch,
            cancel_handle: cancel_handle.clone(),
        });
        let delivery: Box<dyn ResponseDelivery> = Box::new(SourceHandlerDelivery {
            shared,
            source: Arc::clone(&source),
            pending: VecDeque::new(),
        });
        self.inner
            .actor
            .station
            .post(ClientEvent::StartCall(Box::new(NewCallRequest {
                call_id,
                method: CommunicationMethod::ServerStream,
                request,
                body,
                options,
                cancel_handle: cancel_handle.clone(),
                outbound_rx: None,
                byte_budget: None,
                delivery,
            })));
        Ok((cancel_handle, source))
    }

    /// Executes a demand-driven full-duplex bidirectional streaming call, returning both a
    /// [`ClientStreamHandle`] for outbound request chunks/trailers and an
    /// `Arc<ClientResponseSource>` (`LatticeSource`) emitting [`ClientResponseFrame`]s whose
    /// completion replenishes HTTP/2 and HTTP/3 receive flow-control credit.
    ///
    /// If [`stop`](Self::stop) has been called, returns `Err(Refused)` carrying
    /// `(request, options)` untouched with zero side effects.
    #[allow(
        clippy::result_large_err,
        clippy::type_complexity,
        reason = "refusal contract returns untouched caller request and options by value"
    )]
    pub fn bidi_stream_source(
        &self,
        request: RequestHead,
        options: CallOptions,
    ) -> Result<(ClientStreamHandle, Arc<ClientResponseSource>), Refused<(RequestHead, CallOptions)>>
    {
        if self.is_stopped() {
            return Err(Refused::new(RefuseReason::Closed, (request, options)));
        }
        let call_id = self
            .inner
            .actor
            .next_call_id
            .fetch_add(1, Ordering::Relaxed);
        let token = StreamToken::new(0, call_id as u32);
        let call_hash = mix_with_zero_check(call_id ^ 0xC11E_4742_4944_0002);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let wake: Arc<dyn ShardWake> = Arc::new(CallWake {
            actor: Arc::downgrade(&self.inner.actor),
            call_id,
        });
        let sink: Arc<dyn FrameSink> =
            Arc::new(QueueFrameSink(Arc::clone(&self.inner.notify_sink)));
        let cancel_handle = CancelHandle::with_control(
            token,
            kill_switch,
            None,
            Some(Arc::clone(&wake)),
            Some(sink),
        );
        let cmd_cap = options
            .stream_outbound_cmds
            .unwrap_or(self.inner.actor.max_outbound_cmds)
            .max(1);
        let byte_cap = options
            .stream_max_pending_send_bytes
            .unwrap_or(self.inner.actor.max_pending_send_bytes)
            .max(1);
        let outbound_q = MpscQueue::<OutboundCmd>::bounded(cmd_cap);
        let budget = Arc::new(PendingByteBudget::new(byte_cap));
        let stream_handle = ClientStreamHandle::with_byte_budget(
            token,
            outbound_q.producer(),
            cancel_handle.clone(),
            Some(Arc::clone(&wake)),
            Arc::clone(&budget),
        );
        let source = ClientResponseSource::with_wake(
            token,
            self.inner.actor.source_queue_capacity,
            Some(wake),
        );
        let delivery: Box<dyn ResponseDelivery> = Box::new(RawSourceDelivery {
            call_hash,
            source: Arc::clone(&source),
            pending: VecDeque::new(),
        });
        self.inner
            .actor
            .station
            .post(ClientEvent::StartCall(Box::new(NewCallRequest {
                call_id,
                method: CommunicationMethod::Bidi,
                request,
                body: PieceChain::empty(),
                options,
                cancel_handle,
                outbound_rx: Some(outbound_q.consumer()),
                byte_budget: Some(budget),
                delivery,
            })));
        Ok((stream_handle, source))
    }

    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller inputs by value"
    )]
    fn start_non_client_stream<R: ClientResponseHandler>(
        &self,
        method: CommunicationMethod,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, CallOptions, R)>> {
        if self.is_stopped() {
            return Err(Refused::new(
                RefuseReason::Closed,
                (request, body, options, handler),
            ));
        }
        let call_id = self
            .inner
            .actor
            .next_call_id
            .fetch_add(1, Ordering::Relaxed);
        let token = StreamToken::new(0, call_id as u32);
        let call_hash = mix_with_zero_check(call_id ^ 0xC11E_4755_4E41_5259);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let wake: Arc<dyn ShardWake> = Arc::new(CallWake {
            actor: Arc::downgrade(&self.inner.actor),
            call_id,
        });
        let sink: Arc<dyn FrameSink> =
            Arc::new(QueueFrameSink(Arc::clone(&self.inner.notify_sink)));
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            None,
            Some(wake),
            Some(sink),
        );
        let delivery = build_direct_delivery(
            handler,
            call_hash,
            kill_switch,
            cancel_handle.clone(),
            Arc::clone(&self.inner.notify_sink),
        );
        self.inner
            .actor
            .station
            .post(ClientEvent::StartCall(Box::new(NewCallRequest {
                call_id,
                method,
                request,
                body,
                options,
                cancel_handle: cancel_handle.clone(),
                outbound_rx: None,
                byte_budget: None,
                delivery,
            })));
        Ok(cancel_handle)
    }

    #[allow(
        clippy::result_large_err,
        reason = "refusal contract returns untouched caller inputs by value"
    )]
    fn start_client_stream<R: ClientResponseHandler>(
        &self,
        method: CommunicationMethod,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, CallOptions, R)>> {
        if self.is_stopped() {
            return Err(Refused::new(
                RefuseReason::Closed,
                (request, options, handler),
            ));
        }
        let call_id = self
            .inner
            .actor
            .next_call_id
            .fetch_add(1, Ordering::Relaxed);
        let token = StreamToken::new(0, call_id as u32);
        let call_hash = mix_with_zero_check(call_id ^ 0xC11E_4753_5452_4541);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let wake: Arc<dyn ShardWake> = Arc::new(CallWake {
            actor: Arc::downgrade(&self.inner.actor),
            call_id,
        });
        let sink: Arc<dyn FrameSink> =
            Arc::new(QueueFrameSink(Arc::clone(&self.inner.notify_sink)));
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            None,
            Some(Arc::clone(&wake)),
            Some(sink),
        );
        let cmd_cap = options
            .stream_outbound_cmds
            .unwrap_or(self.inner.actor.max_outbound_cmds)
            .max(1);
        let byte_cap = options
            .stream_max_pending_send_bytes
            .unwrap_or(self.inner.actor.max_pending_send_bytes)
            .max(1);
        let outbound_q = MpscQueue::<OutboundCmd>::bounded(cmd_cap);
        let budget = Arc::new(PendingByteBudget::new(byte_cap));
        let stream_handle = ClientStreamHandle::with_byte_budget(
            token,
            outbound_q.producer(),
            cancel_handle.clone(),
            Some(wake),
            Arc::clone(&budget),
        );
        let delivery = build_direct_delivery(
            handler,
            call_hash,
            kill_switch,
            cancel_handle.clone(),
            Arc::clone(&self.inner.notify_sink),
        );
        self.inner
            .actor
            .station
            .post(ClientEvent::StartCall(Box::new(NewCallRequest {
                call_id,
                method,
                request,
                body: PieceChain::empty(),
                options,
                cancel_handle,
                outbound_rx: Some(outbound_q.consumer()),
                byte_budget: Some(budget),
                delivery,
            })));
        Ok(stream_handle)
    }
}

impl<P: RetryPolicy> fmt::Debug for EuhedralHttpClient<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EuhedralHttpClient")
            .field("stopped", &self.is_stopped())
            .field("counters", &self.inner.actor.counters)
            .finish()
    }
}

fn build_direct_delivery<R: ClientResponseHandler>(
    handler: R,
    call_hash: u64,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
    notify_sink: Arc<QueueIngestSink>,
) -> Box<dyn ResponseDelivery> {
    let q = MpscQueue::<ClientResponseEvent>::with_pool(16, 2);
    let shared = Arc::new(HandlerShared {
        handler: SourceCell::new(Some(handler)),
        events_tx: q.producer(),
        events_rx: SourceCell::new(q.consumer()),
        scheduled: AtomicBool::new(false),
        finished: AtomicBool::new(false),
        call_hash,
        kill_switch,
        cancel_handle,
        notify_sink,
    });
    Box::new(DirectHandlerDelivery { shared })
}
