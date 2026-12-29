//! Per-connection TCP/TLS/kTLS `LatticeSource` (`ClientConnSource<P>`) driving HTTP/1.1 and
//! HTTP/2 independently across `ControlPlaneLattice` workers.

#[cfg(feature = "http2")]
use std::collections::BTreeMap;
use std::collections::VecDeque;
use std::io;
use std::mem::take;
use std::net::SocketAddr;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::Duration;

use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{LatticeReceiver, LatticeSource, SourceCell};
use euhedral_data_structures::sync::Callback;
use euhedral_graph::clock::Clock;
use euhedral_hashing::hasher_api::mix_with_zero_check;
use euhedral_io::{
    AsyncIo, Cancelled, IoBuf, IoDone, IoDoneVectored, LimitPassed, OpId, OpOptions, VectoredBuf,
};
#[cfg(feature = "tls")]
use euhedral_io::{KtlsSock, TlsRecordType, TlsRecvDone};
#[cfg(feature = "tls")]
use rustls_pki_types::ServerName;

use crate::error::ProtocolError;
use crate::frame::OutboundCmd;
use crate::message::{ConnectionMode, HeaderList, ResponseHead};
#[cfg(feature = "http2")]
use crate::message::{KnownHeader, Scheme, Version};
use crate::piece::{Piece, PieceChain};
use crate::proto::TlsCloseKind;
use crate::proto::h1::{H1ClientConn, H1ParseError, H1ResponseEvent, ResponseBodyFraming};
#[cfg(feature = "http2")]
use crate::proto::h2::frame::H2ErrorCode;
#[cfg(feature = "http2")]
use crate::proto::h2::{H2Conn, H2Event, H2Role, H2SendError};
use crate::station::{Drive, Station};
use crate::timeouts::{Timeouts, Timer};
#[cfg(feature = "tls")]
use crate::tls::{
    AlpnProtocol, CLOSE_NOTIFY_ALERT, CutoverOutcome, KtlsRecordAction, TlsError, TlsPhase,
};

use super::coordinator::{
    ClientCoordinator, ClientStopSource, CoordEvent, activation_refused_error,
};
#[cfg(feature = "http2")]
use super::delivery::clone_net_error_lossy;
use super::delivery::{
    CallRestartAction, CallState, H1ReleaseKind, RedirectStep, ResponseDelivery, ResponseRetryStep,
    effective_op_limit, evaluate_redirect_for_call, evaluate_response_retry_for_call, raw_sock,
};
use super::pool::{AlpnPreference, DirtyH1Reason};
use super::range::{BodyAccounting, RangeOutcome, TrailingDisposition, validate_range_response};
use super::retry::{RetryCallStage, RetryPolicy, TransportFailure};
use super::tls_io::{ConnConnectIoFrame, ConnRecvIoFrame, ConnSendVecIoFrame, TcpTransport};
#[cfg(feature = "tls")]
use super::tls_io::{
    ConnRecvTlsIoFrame, ConnSendControlIoFrame, drain_tls_outbound, encrypt_plain_to_wire,
};
use super::{CallStage, ClientConfig, ClientCounters, ClientResponseEvent, NetError};

/// Events handled by a per-connection [`ClientConnSource`].
pub(crate) enum ConnEvent {
    /// Open a TCP (and optional TLS) connection and start `call`.
    ConnectAndStart {
        remote: SocketAddr,
        use_tls: bool,
        alpn_pref: AlpnPreference,
        #[cfg(feature = "tls")]
        sni_host: String,
        call: Box<CallState>,
    },
    /// Dispatch a new HTTP/1.1 call onto an idle pooled connection.
    DispatchH1(Box<CallState>),
    /// Dispatch a new HTTP/2 call onto an active multiplexed connection.
    #[cfg(feature = "http2")]
    DispatchH2(Box<CallState>),
    /// Wake an active call (outbound chunks, response source credit, or cancellation).
    CallWake(u64),
    /// Cancel a specific call on this connection (e.g., deadline expiration).
    CancelCall {
        call_id: u64,
        deadline: bool,
    },
    /// Fail the original call if still owned here and close the unregistered connection.
    ActivationRefused {
        call_id: u64,
    },
    /// Gracefully close this connection (for example, pool eviction).
    Close,
    /// Immediately abort all calls and socket ops (client shutdown).
    Stop,
    /// Coordinator confirmed removal from `live_tcp_conns`; finish the station now.
    Finish,
    /// Connection-level `read_timeout` timer fired for the given generation.
    ReadTimeoutFired(u64),
    /// AsyncIo completions delivered by zero-closure `IoFrame`s.
    TcpConnected(io::Result<()>),
    TcpRecvDone(IoDone),
    TcpSendDone(Box<IoDoneVectored>),
    #[cfg(feature = "tls")]
    TcpRecvTlsDone(TlsRecvDone),
    #[cfg(feature = "tls")]
    TcpSendControlDone(IoDone),
}

enum TcpProto {
    Pending,
    Http1(Box<H1ClientConn>),
    #[cfg(feature = "http2")]
    Http2(Box<H2Conn>),
}

struct ConnectingCall {
    call: CallState,
    #[cfg(feature = "tls")]
    sni_host: String,
    use_tls: bool,
    alpn_pref: AlpnPreference,
}

struct ActiveH1Call {
    call: CallState,
    request_body_done: bool,
    response_keep_alive: bool,
    is_read_to_close: bool,
    accounting: BodyAccounting,
}

#[cfg(feature = "http2")]
struct ActiveH2Stream {
    call: CallState,
    accounting: BodyAccounting,
}

struct ConnState<P: RetryPolicy> {
    conn_id: u64,
    config: Arc<ClientConfig<P>>,
    counters: Arc<ClientCounters>,
    io: Weak<AsyncIo>,
    coordinator: Weak<ClientCoordinator<P>>,
    idle_stale_flag: Arc<AtomicBool>,
    transport: TcpTransport,
    proto: TcpProto,
    connecting: Option<ConnectingCall>,
    h1_call: Option<ActiveH1Call>,
    #[cfg(feature = "http2")]
    h2_streams: BTreeMap<u32, ActiveH2Stream>,
    #[cfg(feature = "http2")]
    h2_call_to_stream: BTreeMap<u64, u32>,
    #[cfg(feature = "http2")]
    h2_draining: bool,
    #[cfg(feature = "http2")]
    h2_events_scratch: Vec<H2Event>,
    in_flight_connect: Option<OpId>,
    in_flight_rx: Option<OpId>,
    in_flight_tx: Option<OpId>,
    in_flight_ops: usize,
    read_timer: Option<Timer>,
    read_timer_gen: u64,
    tx_plain: PieceChain,
    tx_wire: PieceChain,
    rx_leftover: VecDeque<Piece>,
    idle_stale: bool,
    closing: bool,
    abort_now: bool,
    exit_notified: bool,
    finished: bool,
}

impl<P: RetryPolicy> ConnState<P> {
    #[inline]
    fn has_in_flight_ops(&self) -> bool {
        self.in_flight_ops > 0
            || self.in_flight_connect.is_some()
            || self.in_flight_rx.is_some()
            || self.in_flight_tx.is_some()
    }

    #[inline]
    fn post_coord(&self, event: CoordEvent) {
        if let Some(coord) = self.coordinator.upgrade() {
            coord.post(event);
        }
    }

    #[inline]
    fn mark_idle_stale(&mut self) {
        self.idle_stale = true;
        self.idle_stale_flag.store(true, Ordering::Release);
    }
}

/// Per-connection TCP/TLS/kTLS `LatticeSource` attached directly to `ControlPlaneLattice`.
pub(crate) struct ClientConnSource<P: RetryPolicy> {
    stop_source: Arc<ClientStopSource>,
    stop_notified: AtomicBool,
    idle_stale_flag: Arc<AtomicBool>,
    frame_seed: AtomicU64,
    state: SourceCell<ConnState<P>>,
    station: Station<Self>,
}

impl<P: RetryPolicy> ClientConnSource<P> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        conn_id: u64,
        config: Arc<ClientConfig<P>>,
        counters: Arc<ClientCounters>,
        io: Weak<AsyncIo>,
        clock: Clock,
        coordinator: Weak<ClientCoordinator<P>>,
        stop_source: Arc<ClientStopSource>,
        idle_stale_flag: Arc<AtomicBool>,
        timeouts: Timeouts<ConnEvent>,
    ) -> Arc<Self> {
        Arc::new_cyclic(|me: &Weak<Self>| {
            let seed = mix_with_zero_check(
                (me.as_ptr().cast::<()>().addr() as u64) ^ conn_id.wrapping_add(1),
            );
            Self {
                stop_source,
                stop_notified: AtomicBool::new(false),
                idle_stale_flag: Arc::clone(&idle_stale_flag),
                frame_seed: AtomicU64::new(seed),
                state: SourceCell::new(ConnState {
                    conn_id,
                    config,
                    counters,
                    io,
                    coordinator,
                    idle_stale_flag,
                    transport: TcpTransport::Plain(None),
                    proto: TcpProto::Pending,
                    connecting: None,
                    h1_call: None,
                    #[cfg(feature = "http2")]
                    h2_streams: BTreeMap::new(),
                    #[cfg(feature = "http2")]
                    h2_call_to_stream: BTreeMap::new(),
                    #[cfg(feature = "http2")]
                    h2_draining: false,
                    #[cfg(feature = "http2")]
                    h2_events_scratch: Vec::with_capacity(16),
                    in_flight_connect: None,
                    in_flight_rx: None,
                    in_flight_tx: None,
                    in_flight_ops: 0,
                    read_timer: None,
                    read_timer_gen: 0,
                    tx_plain: PieceChain::empty(),
                    tx_wire: PieceChain::empty(),
                    rx_leftover: VecDeque::new(),
                    idle_stale: false,
                    closing: false,
                    abort_now: false,
                    exit_notified: false,
                    finished: false,
                }),
                station: Station::with_timeouts(me.clone(), clock, timeouts),
            }
        })
    }

    #[inline]
    pub(crate) fn post(&self, event: ConnEvent) {
        self.station.post(event);
    }

    #[inline]
    pub(crate) fn next_frame_seed(&self) -> u64 {
        self.frame_seed.fetch_add(1, Ordering::Relaxed)
    }

    /// Publishes socket EOF/error immediately when `AsyncIo` completes a receive with `0` bytes or
    /// an error, so concurrent pool checkout or pre-wire dispatch never reuses a dead socket.
    #[inline]
    pub(crate) fn mark_socket_eof(&self) {
        self.idle_stale_flag.store(true, Ordering::Release);
    }

    #[inline]
    fn notify_stop_done(&self) {
        if !self.stop_notified.swap(true, Ordering::AcqRel) {
            self.stop_source.component_done();
        }
    }

    /// Delivers a terminal response event into this connection source's `ReadyQueue` (or bounded
    /// `ClientResponseSource`), returning the delivery adapter if buffered frames remain.
    #[inline]
    fn deliver_terminal(
        &self,
        mut delivery: Box<dyn ResponseDelivery>,
        event: ClientResponseEvent,
    ) -> Option<Box<dyn ResponseDelivery>> {
        delivery.deliver(event, self.station.ready());
        if delivery.has_pending() {
            Some(delivery)
        } else {
            None
        }
    }
}

impl<P: RetryPolicy> Drive for ClientConnSource<P> {
    type Event = ConnEvent;

    #[inline]
    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, event: Self::Event) {
        let mut state = self.state.enter();
        match event {
            ConnEvent::ConnectAndStart {
                remote,
                use_tls,
                alpn_pref,
                #[cfg(feature = "tls")]
                sni_host,
                call,
            } => self.on_connect_and_start(
                &mut state,
                remote,
                use_tls,
                alpn_pref,
                #[cfg(feature = "tls")]
                sni_host,
                *call,
            ),
            ConnEvent::DispatchH1(call) => self.on_dispatch_h1(&mut state, *call),
            #[cfg(feature = "http2")]
            ConnEvent::DispatchH2(call) => self.on_dispatch_h2(&mut state, *call),
            ConnEvent::CallWake(call_id) => self.on_call_wake(&mut state, call_id),
            ConnEvent::CancelCall { call_id, deadline } => {
                self.on_cancel_call(&mut state, call_id, deadline);
            }
            ConnEvent::ActivationRefused { call_id } => {
                self.on_activation_refused(&mut state, call_id);
            }
            ConnEvent::Close => self.close_conn_graceful(&mut state),
            ConnEvent::Stop => self.on_stop(&mut state),
            ConnEvent::Finish => self.on_finish(&mut state),
            ConnEvent::ReadTimeoutFired(generation) => self.on_read_timeout(&mut state, generation),
            ConnEvent::TcpConnected(result) => self.on_tcp_connected(&mut state, result),
            ConnEvent::TcpRecvDone(done) => self.on_tcp_recv_done(&mut state, done),
            ConnEvent::TcpSendDone(done) => self.on_tcp_send_done(&mut state, *done),
            #[cfg(feature = "tls")]
            ConnEvent::TcpRecvTlsDone(done) => self.on_tcp_recv_tls_done(&mut state, done),
            #[cfg(feature = "tls")]
            ConnEvent::TcpSendControlDone(done) => self.on_tcp_send_control_done(&mut state, done),
        }
        self.maybe_finish(&mut state);
    }
}

impl<P: RetryPolicy> LatticeSource for ClientConnSource<P> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.station.add_downstream(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let pulled = self.station.pull(consumer, stop, demand);
        if self.station.is_complete() {
            self.notify_stop_done();
        }
        pulled
    }

    fn request(&self, demand: u64) {
        self.station.request(demand);
        if self.station.is_complete() {
            self.notify_stop_done();
        }
    }

    fn complete(&self) {
        self.station.complete();
        self.notify_stop_done();
    }

    fn is_complete(&self) -> bool {
        self.station.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.station.on_complete(callback)
    }
}

// ============================================================================
// Connection Lifecycle, Connect, and Dispatch
// ============================================================================

impl<P: RetryPolicy> ClientConnSource<P> {
    fn on_connect_and_start(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        remote: SocketAddr,
        use_tls: bool,
        alpn_pref: AlpnPreference,
        #[cfg(feature = "tls")] sni_host: String,
        call: CallState,
    ) {
        if state.closing || state.abort_now {
            state.post_coord(CoordEvent::TcpConnectFailed {
                conn_id: state.conn_id,
                call: Some(Box::new(call)),
                stage: CallStage::Connect,
                failure: None,
                net_err: NetError::ClientStopped,
            });
            return;
        }
        if call.cancel_handle.is_canceled() {
            state.counters.inc_calls_canceled();
            let draining = self.deliver_terminal(
                call.delivery,
                ClientResponseEvent::Error(NetError::Canceled),
            );
            state.post_coord(CoordEvent::TcpConnectFailed {
                conn_id: state.conn_id,
                call: None,
                stage: CallStage::Connect,
                failure: None,
                net_err: NetError::Canceled,
            });
            if let Some(d) = draining {
                state.post_coord(CoordEvent::AttachDrainingDelivery {
                    call_id: call.call_id,
                    delivery: d,
                });
            }
            self.abort_conn_now(state);
            return;
        }

        let Some(io) = state.io.upgrade() else {
            state.post_coord(CoordEvent::TcpConnectFailed {
                conn_id: state.conn_id,
                call: Some(Box::new(call)),
                stage: CallStage::Connect,
                failure: None,
                net_err: NetError::ClientStopped,
            });
            self.abort_conn_now(state);
            return;
        };

        let sock = match io.socket_for(remote) {
            Ok(s) => s,
            Err(err) => {
                state.post_coord(CoordEvent::TcpConnectFailed {
                    conn_id: state.conn_id,
                    call: Some(Box::new(call)),
                    stage: CallStage::Connect,
                    failure: Some(TransportFailure::Connect),
                    net_err: NetError::Connect(err),
                });
                self.abort_conn_now(state);
                return;
            }
        };
        if state.config.tcp_nodelay {
            let _ = io.set_tcp_nodelay(raw_sock(&sock), true);
        }

        let now = self.station.now();
        let limit = effective_op_limit(state.config.connect_timeout, call.deadline_at, now);
        if limit == Some(Duration::ZERO) {
            io.forget_socket(raw_sock(&sock));
            drop(sock);
            state.post_coord(CoordEvent::TcpConnectFailed {
                conn_id: state.conn_id,
                call: Some(Box::new(call)),
                stage: CallStage::Connect,
                failure: None,
                net_err: NetError::DeadlineExceeded(CallStage::Connect),
            });
            self.abort_conn_now(state);
            return;
        }

        let raw = raw_sock(&sock);
        state.transport = TcpTransport::Plain(Some(sock));
        state.connecting = Some(ConnectingCall {
            call,
            #[cfg(feature = "tls")]
            sni_host,
            use_tls,
            alpn_pref,
        });

        let frame = ConnConnectIoFrame::new(self);
        match io.connect_frame_with(raw, remote, OpOptions { limit }, frame) {
            Ok(op_id) => {
                state.in_flight_ops += 1;
                state.in_flight_connect = Some(op_id);
            }
            Err(mut refused) => {
                refused.then.disarm();
                let call = state.connecting.take().map(|c| Box::new(c.call));
                state.post_coord(CoordEvent::TcpConnectFailed {
                    conn_id: state.conn_id,
                    call,
                    stage: CallStage::Connect,
                    failure: Some(TransportFailure::Connect),
                    net_err: NetError::Connect(refused.error),
                });
                self.abort_conn_now(state);
            }
        }
    }

    fn on_tcp_connected(self: &Arc<Self>, state: &mut ConnState<P>, result: io::Result<()>) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        state.in_flight_connect = None;

        if state.abort_now || state.closing {
            self.cleanup_failed_connecting(state, None, NetError::ClientStopped);
            return;
        }

        if let Err(err) = result {
            let is_timeout = LimitPassed::is(&err);
            let is_canceled = Cancelled::is(&err);
            let Some(info) = state.connecting.take() else {
                self.abort_conn_now(state);
                return;
            };
            let call = info.call;
            if is_canceled || call.cancel_handle.is_canceled() {
                state.counters.inc_calls_canceled();
                let draining = self.deliver_terminal(
                    call.delivery,
                    ClientResponseEvent::Error(NetError::Canceled),
                );
                state.post_coord(CoordEvent::TcpConnectFailed {
                    conn_id: state.conn_id,
                    call: None,
                    stage: CallStage::Connect,
                    failure: None,
                    net_err: NetError::Canceled,
                });
                if let Some(d) = draining {
                    state.post_coord(CoordEvent::AttachDrainingDelivery {
                        call_id: call.call_id,
                        delivery: d,
                    });
                }
            } else if is_timeout {
                let net_err = if call.deadline_at.is_some_and(|d| self.station.now() >= d) {
                    NetError::DeadlineExceeded(CallStage::Connect)
                } else {
                    NetError::TimedOut(CallStage::Connect)
                };
                state.post_coord(CoordEvent::TcpConnectFailed {
                    conn_id: state.conn_id,
                    call: Some(Box::new(call)),
                    stage: CallStage::Connect,
                    failure: Some(TransportFailure::TimedOut),
                    net_err,
                });
            } else {
                state.post_coord(CoordEvent::TcpConnectFailed {
                    conn_id: state.conn_id,
                    call: Some(Box::new(call)),
                    stage: CallStage::Connect,
                    failure: Some(TransportFailure::Connect),
                    net_err: NetError::Connect(err),
                });
            }
            self.abort_conn_now(state);
            return;
        }

        let (use_tls, alpn_pref, canceled) = match state.connecting.as_ref() {
            Some(info) => (
                info.use_tls,
                info.alpn_pref,
                info.call.cancel_handle.is_canceled(),
            ),
            None => {
                self.close_conn_graceful(state);
                return;
            }
        };
        if canceled {
            self.cleanup_failed_connecting(state, None, NetError::Canceled);
            return;
        }

        state.counters.inc_connections_opened();

        if use_tls {
            #[cfg(feature = "tls")]
            {
                let Some(tls_cfg) = state.config.tls.clone() else {
                    self.cleanup_failed_connecting(
                        state,
                        None,
                        NetError::TlsUnavailable("missing ClientConfig::tls"),
                    );
                    return;
                };
                let sni_host = state
                    .connecting
                    .as_ref()
                    .expect("checked connecting")
                    .sni_host
                    .clone();
                let server_name = match ServerName::try_from(sni_host) {
                    Ok(sn) => sn,
                    Err(_) => {
                        self.cleanup_failed_connecting(
                            state,
                            None,
                            NetError::InvalidRequest("invalid TLS server name".into()),
                        );
                        return;
                    }
                };
                let driver = match tls_cfg.new_driver::<KtlsSock>(server_name) {
                    Ok(d) => d,
                    Err(err) => {
                        self.cleanup_failed_connecting(state, None, NetError::Tls(err));
                        return;
                    }
                };
                let sock = match &mut state.transport {
                    TcpTransport::Plain(s) => s.take(),
                    TcpTransport::Tls { sock, .. } => sock.take(),
                };
                state.transport = TcpTransport::Tls {
                    sock,
                    driver,
                    pending_control_alert: None,
                    close_notify_sent: false,
                    peer_close_notify: false,
                    rx_stopped_on_key_update: false,
                };
                self.drive_tcp_io(state);
                return;
            }
            #[cfg(not(feature = "tls"))]
            {
                self.cleanup_failed_connecting(
                    state,
                    None,
                    NetError::TlsUnavailable("tls feature disabled"),
                );
                return;
            }
        }

        #[cfg(feature = "http2")]
        let is_h2 = alpn_pref == AlpnPreference::Http2Only;
        #[cfg(not(feature = "http2"))]
        let is_h2 = {
            let _ = alpn_pref;
            false
        };
        self.activate_connected_tcp(state, is_h2);
    }

    fn activate_connected_tcp(self: &Arc<Self>, state: &mut ConnState<P>, use_h2: bool) {
        let Some(info) = state.connecting.take() else {
            return;
        };
        let call = info.call;
        let call_id = call.call_id;

        #[cfg(feature = "http2")]
        if use_h2 {
            let h2 = H2Conn::new(H2Role::Client, state.config.h2)
                .expect("H2Config validated at startup");
            state.proto = TcpProto::Http2(Box::new(h2));
            let method = call.method;
            match self.open_h2_stream_local(state, call) {
                Ok(()) => {
                    state.post_coord(CoordEvent::TcpConnActivated {
                        conn_id: state.conn_id,
                        is_h2: true,
                        call_id,
                        stream_opened: true,
                    });
                    // The first I/O can return the call to the coordinator.
                    self.drive_open_h2_stream(state, call_id, method);
                }
                Err((returned_call, err)) => {
                    state.post_coord(CoordEvent::TcpConnActivated {
                        conn_id: state.conn_id,
                        is_h2: true,
                        call_id,
                        stream_opened: false,
                    });
                    self.handle_h2_open_error(state, returned_call, err);
                }
            }
            return;
        }
        #[cfg(not(feature = "http2"))]
        let _ = use_h2;

        let h1 = H1ClientConn::new(state.config.h1).expect("H1Limits validated at startup");
        state.proto = TcpProto::Http1(Box::new(h1));
        state.post_coord(CoordEvent::TcpConnActivated {
            conn_id: state.conn_id,
            #[cfg(feature = "http2")]
            is_h2: false,
            call_id,
            #[cfg(feature = "http2")]
            stream_opened: true,
        });
        self.start_h1_call(state, call);
    }

    fn on_dispatch_h1(self: &Arc<Self>, state: &mut ConnState<P>, call: CallState) {
        // Stale-idle race: if the idle watch observed EOF/RST/spurious bytes or closing started
        // before this dispatch arrived, bounce the untouched pre-wire call back to the
        // coordinator for seamless retry on a fresh connection.
        if state.idle_stale
            || self.idle_stale_flag.load(Ordering::Acquire)
            || state.closing
            || state.abort_now
            || state.exit_notified
            || state.h1_call.is_some()
        {
            state.mark_idle_stale();
            state.post_coord(CoordEvent::H1StaleBounce {
                conn_id: state.conn_id,
                call: Box::new(call),
            });
            if !state.exit_notified {
                self.close_conn_graceful(state);
            }
            return;
        }
        if call.cancel_handle.is_canceled() {
            state.counters.inc_calls_canceled();
            let call_id = call.call_id;
            let draining = self.deliver_terminal(
                call.delivery,
                ClientResponseEvent::Error(NetError::Canceled),
            );
            state.post_coord(CoordEvent::H1CallDone {
                conn_id: state.conn_id,
                call_id,
                release: H1ReleaseKind::CleanIdle {
                    request_body_done: true,
                    response_keep_alive: true,
                    unread_empty: state.rx_leftover.is_empty(),
                },
                draining_delivery: draining,
            });
            return;
        }
        self.start_h1_call(state, call);
    }

    fn start_h1_call(self: &Arc<Self>, state: &mut ConnState<P>, call: CallState) {
        let call_id = call.call_id;
        let encode_res = {
            let TcpProto::Http1(h1) = &mut state.proto else {
                state.counters.inc_calls_failed();
                let draining = self.deliver_terminal(
                    call.delivery,
                    ClientResponseEvent::Error(NetError::InvalidRequest(
                        "connection is not HTTP/1.1".into(),
                    )),
                );
                state.post_coord(CoordEvent::H1CallDone {
                    conn_id: state.conn_id,
                    call_id,
                    release: H1ReleaseKind::Dirty(DirtyH1Reason::IoOrProtocolError),
                    draining_delivery: draining,
                });
                self.close_conn_graceful(state);
                return;
            };
            if call.method.is_client_streaming() {
                h1.start_request_chunked(
                    &call.request,
                    ConnectionMode::KeepAlive,
                    &mut state.tx_plain,
                )
            } else {
                h1.start_request_fixed(
                    &call.request,
                    call.body.clone(),
                    ConnectionMode::KeepAlive,
                    &mut state.tx_plain,
                )
            }
        };

        if let Err(err) = encode_res {
            state.counters.inc_calls_failed();
            let draining = self.deliver_terminal(
                call.delivery,
                ClientResponseEvent::Error(NetError::H1Encode(err)),
            );
            state.post_coord(CoordEvent::H1CallDone {
                conn_id: state.conn_id,
                call_id,
                release: H1ReleaseKind::Dirty(DirtyH1Reason::IoOrProtocolError),
                draining_delivery: draining,
            });
            self.close_conn_graceful(state);
            return;
        }

        let is_streaming = call.method.is_client_streaming();
        if let Some(link) = &call.conn_info {
            link.place();
        }
        state.h1_call = Some(ActiveH1Call {
            call,
            request_body_done: !is_streaming,
            response_keep_alive: true,
            is_read_to_close: false,
            accounting: BodyAccounting::unbounded(),
        });
        Self::sample_call_conn_info(state, call_id);

        if is_streaming {
            self.drain_call_outbound(state, call_id);
        }
        self.reset_read_timer(state);
        self.drive_tcp_io(state);
    }

    #[cfg(feature = "http2")]
    fn on_dispatch_h2(self: &Arc<Self>, state: &mut ConnState<P>, call: CallState) {
        if state.h2_draining
            || self.idle_stale_flag.load(Ordering::Acquire)
            || state.closing
            || state.abort_now
            || state.exit_notified
            || !matches!(state.proto, TcpProto::Http2(_))
        {
            state.post_coord(CoordEvent::H2PreWireBounce {
                conn_id: state.conn_id,
                call: Box::new(call),
                retire: true,
            });
            return;
        }
        if call.cancel_handle.is_canceled() {
            state.counters.inc_calls_canceled();
            let call_id = call.call_id;
            let draining = self.deliver_terminal(
                call.delivery,
                ClientResponseEvent::Error(NetError::Canceled),
            );
            state.post_coord(CoordEvent::H2CallDone {
                conn_id: state.conn_id,
                call_id,
                draining_delivery: draining,
            });
            return;
        }
        let call_id = call.call_id;
        let method = call.method;
        match self.open_h2_stream_local(state, call) {
            Ok(()) => self.drive_open_h2_stream(state, call_id, method),
            Err((returned_call, err)) => self.handle_h2_open_error(state, returned_call, err),
        }
    }

    #[cfg(feature = "http2")]
    fn handle_h2_open_error(
        &self,
        state: &mut ConnState<P>,
        returned_call: Box<CallState>,
        err: H2SendError,
    ) {
        match err {
            H2SendError::ConnectionClosed | H2SendError::StreamIdExhausted => {
                state.h2_draining = true;
                state.post_coord(CoordEvent::H2PreWireBounce {
                    conn_id: state.conn_id,
                    call: returned_call,
                    retire: true,
                });
            }
            H2SendError::MaxConcurrentStreamsReached => {
                let peer_max = match &state.proto {
                    TcpProto::Http2(h2) => h2
                        .peer_max_concurrent_streams()
                        .min(state.h2_streams.len() as u32),
                    _ => 0,
                };
                state.post_coord(CoordEvent::H2PeerMaxStreams {
                    conn_id: state.conn_id,
                    peer_max,
                });
                state.post_coord(CoordEvent::H2PreWireBounce {
                    conn_id: state.conn_id,
                    call: returned_call,
                    retire: false,
                });
            }
            _ => {
                state.post_coord(CoordEvent::H2CallRestart {
                    conn_id: state.conn_id,
                    call: returned_call,
                    action: CallRestartAction::TransportFailure {
                        stage: RetryCallStage::SendHead,
                        guaranteed_unprocessed: true,
                        failure: TransportFailure::Protocol(ProtocolError::ProtocolViolation),
                        net_err: NetError::Protocol {
                            stage: CallStage::SendHead,
                            error: ProtocolError::ProtocolViolation,
                        },
                    },
                });
            }
        }
    }

    #[cfg(feature = "http2")]
    fn open_h2_stream_local(
        &self,
        state: &mut ConnState<P>,
        call: CallState,
    ) -> Result<(), (Box<CallState>, H2SendError)> {
        let call_id = call.call_id;
        let is_streaming = call.method.is_client_streaming();
        let mut request = call.request.clone();
        request.version = Version::Http2;
        if request.scheme.is_none() {
            request.scheme = Some(Scheme::Https);
        }
        let end_head_only = !is_streaming && call.body.is_empty();

        let open_res = {
            let TcpProto::Http2(h2) = &mut state.proto else {
                return Err((Box::new(call), H2SendError::ConnectionClosed));
            };
            match h2.open_request(&request, end_head_only) {
                Ok(stream_id) => {
                    if !is_streaming && !call.body.is_empty() {
                        match h2.send_data(stream_id, call.body.clone(), true) {
                            Ok(()) => Ok(stream_id),
                            Err(e) => {
                                let _ = h2.reset_stream(stream_id, H2ErrorCode::Cancel);
                                Err(e)
                            }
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
            Err(err) => {
                self.flush_h2_to_tx_plain(state);
                return Err((Box::new(call), err));
            }
        };

        if let Some(link) = &call.conn_info {
            link.place();
        }
        state.h2_call_to_stream.insert(call_id, stream_id);
        state.h2_streams.insert(
            stream_id,
            ActiveH2Stream {
                call,
                accounting: BodyAccounting::unbounded(),
            },
        );
        Ok(())
    }

    #[cfg(feature = "http2")]
    fn drive_open_h2_stream(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        call_id: u64,
        method: crate::frame::CommunicationMethod,
    ) {
        Self::sample_call_conn_info(state, call_id);
        if method.is_client_streaming() {
            self.drain_call_outbound(state, call_id);
        }
        self.flush_h2_to_tx_plain(state);
        self.drive_tcp_io(state);
    }

    #[cfg(feature = "http2")]
    fn flush_h2_to_tx_plain(&self, state: &mut ConnState<P>) {
        let TcpProto::Http2(h2) = &mut state.proto else {
            return;
        };
        loop {
            let written = h2.poll_write(&mut state.tx_plain, 64 * 1024);
            if written == 0 {
                break;
            }
        }
    }

    /// Takes the call's connection-info sample if its handle asked for one.
    fn sample_call_conn_info(state: &ConnState<P>, call_id: u64) {
        let link = state
            .h1_call
            .as_ref()
            .filter(|active| active.call.call_id == call_id)
            .and_then(|active| active.call.conn_info.as_ref());
        #[cfg(feature = "http2")]
        let link = link.or_else(|| {
            let stream_id = state.h2_call_to_stream.get(&call_id)?;
            state.h2_streams.get(stream_id)?.call.conn_info.as_ref()
        });
        let Some(link) = link else {
            return;
        };
        if !link.cell().is_requested() {
            return;
        }
        if let Some(io) = state.io.upgrade() {
            state.transport.sample_conn_info(link.cell(), &io);
        }
    }

    fn on_call_wake(self: &Arc<Self>, state: &mut ConnState<P>, call_id: u64) {
        Self::sample_call_conn_info(state, call_id);
        // 1. Connecting call canceled?
        if state
            .connecting
            .as_ref()
            .is_some_and(|c| c.call.call_id == call_id)
        {
            if state
                .connecting
                .as_ref()
                .is_some_and(|c| c.call.cancel_handle.is_canceled())
            {
                self.cleanup_failed_connecting(state, None, NetError::Canceled);
            }
            return;
        }

        // 2. Active H1 call?
        if state
            .h1_call
            .as_ref()
            .is_some_and(|h| h.call.call_id == call_id)
        {
            if state
                .h1_call
                .as_ref()
                .is_some_and(|h| h.call.cancel_handle.is_canceled())
            {
                self.cancel_h1_call(state, NetError::Canceled);
                return;
            }
            let resume_rx = if let Some(h1_call) = state.h1_call.as_mut() {
                let _ = h1_call.call.delivery.flush_pending();
                !h1_call.call.delivery.is_backpressured()
            } else {
                false
            };
            if resume_rx {
                self.drive_tcp_io(state);
            }
            self.drain_call_outbound(state, call_id);
        } else {
            // 3. Active H2 stream?
            #[cfg(feature = "http2")]
            if let Some(&stream_id) = state.h2_call_to_stream.get(&call_id) {
                if state
                    .h2_streams
                    .get(&stream_id)
                    .is_some_and(|s| s.call.cancel_handle.is_canceled())
                {
                    self.cancel_h2_stream(state, stream_id, NetError::Canceled);
                    return;
                }
                let credit = if let Some(stream) = state.h2_streams.get_mut(&stream_id) {
                    let _ = stream.call.delivery.flush_pending();
                    if !stream.call.delivery.is_backpressured()
                        && stream.call.deferred_recv_credit_bytes > 0
                    {
                        take(&mut stream.call.deferred_recv_credit_bytes)
                    } else {
                        0
                    }
                } else {
                    0
                };
                if credit > 0 {
                    if let TcpProto::Http2(h2) = &mut state.proto {
                        h2.credit_stream_recv(stream_id, credit.min(u32::MAX as usize) as u32);
                    }
                    self.flush_h2_to_tx_plain(state);
                    self.drive_tcp_io(state);
                }
                self.drain_call_outbound(state, call_id);
            }
        }
    }

    fn on_cancel_call(self: &Arc<Self>, state: &mut ConnState<P>, call_id: u64, deadline: bool) {
        if state
            .connecting
            .as_ref()
            .is_some_and(|c| c.call.call_id == call_id)
        {
            let err = if deadline {
                NetError::DeadlineExceeded(CallStage::Connect)
            } else {
                NetError::Canceled
            };
            self.cleanup_failed_connecting(state, None, err);
            return;
        }
        if let Some(h1_call) = state.h1_call.as_ref()
            && h1_call.call.call_id == call_id
        {
            let err = if deadline {
                let stage = if h1_call.call.head_delivered {
                    CallStage::ReceiveBody
                } else {
                    CallStage::ReceiveHead
                };
                NetError::DeadlineExceeded(stage)
            } else {
                NetError::Canceled
            };
            self.cancel_h1_call(state, err);
        } else {
            #[cfg(feature = "http2")]
            if let Some(&stream_id) = state.h2_call_to_stream.get(&call_id)
                && let Some(stream) = state.h2_streams.get(&stream_id)
            {
                let err = if deadline {
                    let stage = if stream.call.head_delivered {
                        CallStage::ReceiveBody
                    } else {
                        CallStage::ReceiveHead
                    };
                    NetError::DeadlineExceeded(stage)
                } else {
                    NetError::Canceled
                };
                self.cancel_h2_stream(state, stream_id, err);
            }
        }
    }

    fn on_activation_refused(self: &Arc<Self>, state: &mut ConnState<P>, call_id: u64) {
        if state
            .h1_call
            .as_ref()
            .is_some_and(|active| active.call.call_id == call_id)
        {
            self.cancel_h1_call(state, activation_refused_error());
            return;
        }
        #[cfg(feature = "http2")]
        if let Some(&stream_id) = state.h2_call_to_stream.get(&call_id) {
            self.reset_and_fail_h2_stream(
                state,
                stream_id,
                H2ErrorCode::Cancel,
                activation_refused_error(),
            );
        }
        self.abort_conn_now(state);
    }

    fn drain_call_outbound(self: &Arc<Self>, state: &mut ConnState<P>, call_id: u64) {
        let batch_limit = state.config.outbound_drain_batch;
        let mut drained = 0usize;
        let mut cmds = Vec::new();

        let is_h1 = state
            .h1_call
            .as_ref()
            .is_some_and(|h| h.call.call_id == call_id);
        if is_h1 {
            if let Some(h1_call) = state.h1_call.as_mut()
                && let Some(rx) = h1_call.call.outbound_rx.as_mut()
            {
                while drained < batch_limit {
                    let Some(cmd) = rx.poll() else {
                        break;
                    };
                    if let OutboundCmd::SendPieces { pieces, .. } = &cmd
                        && let Some(budget) = &h1_call.call.byte_budget
                    {
                        budget.release(pieces.len_bytes());
                    }
                    cmds.push(cmd);
                    drained += 1;
                }
            }
        } else {
            #[cfg(feature = "http2")]
            if let Some(&stream_id) = state.h2_call_to_stream.get(&call_id)
                && let Some(stream) = state.h2_streams.get_mut(&stream_id)
                && let Some(rx) = stream.call.outbound_rx.as_mut()
            {
                while drained < batch_limit {
                    let Some(cmd) = rx.poll() else {
                        break;
                    };
                    if let OutboundCmd::SendPieces { pieces, .. } = &cmd
                        && let Some(budget) = &stream.call.byte_budget
                    {
                        budget.release(pieces.len_bytes());
                    }
                    cmds.push(cmd);
                    drained += 1;
                }
            }
        }

        if cmds.is_empty() {
            return;
        }

        let mut need_drive = false;
        for cmd in cmds {
            if is_h1 {
                match cmd {
                    OutboundCmd::SendPieces { pieces, .. } => {
                        if let Some(h1_call) = state.h1_call.as_mut() {
                            h1_call.call.body_replayable = false;
                        }
                        if let TcpProto::Http1(h1) = &mut state.proto {
                            h1.encode_request_chunk(pieces, &mut state.tx_plain);
                            need_drive = true;
                        }
                    }
                    OutboundCmd::SendTrailers { trailers, .. } => {
                        if let Some(h1_call) = state.h1_call.as_mut() {
                            h1_call.call.body_replayable = false;
                        }
                        if let TcpProto::Http1(h1) = &mut state.proto {
                            match h1.finish_request_chunked(Some(&trailers), &mut state.tx_plain) {
                                Ok(()) => {
                                    if let Some(h1_call) = state.h1_call.as_mut() {
                                        h1_call.request_body_done = true;
                                    }
                                    need_drive = true;
                                }
                                Err(err) => {
                                    self.cancel_h1_call(state, NetError::H1Parse(err));
                                    return;
                                }
                            }
                        }
                    }
                    OutboundCmd::Complete { .. } => {
                        if let TcpProto::Http1(h1) = &mut state.proto {
                            let _ = h1.finish_request_chunked(None, &mut state.tx_plain);
                            if let Some(h1_call) = state.h1_call.as_mut() {
                                h1_call.request_body_done = true;
                            }
                            need_drive = true;
                        }
                    }
                    OutboundCmd::Reset { error, .. } => {
                        let net_err = if error == ProtocolError::Canceled {
                            NetError::Canceled
                        } else {
                            NetError::Protocol {
                                stage: CallStage::SendBody,
                                error,
                            }
                        };
                        self.cancel_h1_call(state, net_err);
                        return;
                    }
                    OutboundCmd::Respond { .. }
                    | OutboundCmd::OpenStream { .. }
                    | OutboundCmd::CloseConnection { .. }
                    | OutboundCmd::AbortConnection { .. }
                    | OutboundCmd::SendError { .. } => {}
                }
            } else {
                #[cfg(feature = "http2")]
                if let Some(&stream_id) = state.h2_call_to_stream.get(&call_id) {
                    match cmd {
                        OutboundCmd::SendPieces { pieces, .. } => {
                            if let Some(s) = state.h2_streams.get_mut(&stream_id) {
                                s.call.body_replayable = false;
                            }
                            if let TcpProto::Http2(h2) = &mut state.proto {
                                let _ = h2.send_data(stream_id, pieces, false);
                                need_drive = true;
                            }
                        }
                        OutboundCmd::SendTrailers { trailers, .. } => {
                            if let Some(s) = state.h2_streams.get_mut(&stream_id) {
                                s.call.body_replayable = false;
                            }
                            if let TcpProto::Http2(h2) = &mut state.proto {
                                let _ = h2.send_trailers(stream_id, &trailers);
                                need_drive = true;
                            }
                        }
                        OutboundCmd::Complete { .. } => {
                            if let TcpProto::Http2(h2) = &mut state.proto {
                                let _ = h2.send_data(stream_id, PieceChain::empty(), true);
                                need_drive = true;
                            }
                        }
                        OutboundCmd::Reset { error, .. } => {
                            let net_err = if error == ProtocolError::Canceled {
                                NetError::Canceled
                            } else {
                                NetError::Protocol {
                                    stage: CallStage::SendBody,
                                    error,
                                }
                            };
                            self.cancel_h2_stream(state, stream_id, net_err);
                            return;
                        }
                        OutboundCmd::Respond { .. }
                        | OutboundCmd::OpenStream { .. }
                        | OutboundCmd::CloseConnection { .. }
                        | OutboundCmd::AbortConnection { .. }
                        | OutboundCmd::SendError { .. } => {}
                    }
                }
            }
        }

        if need_drive {
            #[cfg(feature = "http2")]
            if matches!(state.proto, TcpProto::Http2(_)) {
                self.flush_h2_to_tx_plain(state);
            }
            self.drive_tcp_io(state);
        }

        if drained == batch_limit {
            self.station.post(ConnEvent::CallWake(call_id));
        }
    }

    // ========================================================================
    // TCP / TLS / kTLS I/O Pumping
    // ========================================================================

    fn drive_tcp_io(self: &Arc<Self>, state: &mut ConnState<P>) {
        let Some(io) = state.io.upgrade() else {
            if state.closing {
                state.abort_now = true;
            }
            self.cancel_read_timer(state);
            return;
        };
        self.prepare_tcp_tx(state, &io);
        self.try_submit_tcp_tx(state, &io);
        self.try_arm_tcp_rx(state, &io);
        self.sync_read_timer(state);
    }

    fn has_active_read_work(state: &ConnState<P>) -> bool {
        if state.closing || state.abort_now || state.exit_notified || state.connecting.is_some() {
            return false;
        }
        if let Some(h1) = state.h1_call.as_ref() {
            return !h1.call.delivery.is_backpressured();
        }
        #[cfg(feature = "http2")]
        {
            !state.h2_streams.is_empty()
        }
        #[cfg(not(feature = "http2"))]
        {
            false
        }
    }

    fn cancel_read_timer(&self, state: &mut ConnState<P>) {
        if let Some(timer) = state.read_timer.take() {
            self.station.cancel(timer);
        }
    }

    fn reset_read_timer(self: &Arc<Self>, state: &mut ConnState<P>) {
        self.cancel_read_timer(state);
        let Some(timeout) = state.config.read_timeout else {
            return;
        };
        if !Self::has_active_read_work(state) {
            return;
        }
        state.read_timer_gen = state.read_timer_gen.wrapping_add(1);
        let expected_gen = state.read_timer_gen;
        state.read_timer = self.station.now().checked_add(timeout).and_then(|at| {
            self.station
                .arm_reserved(at, move |_| ConnEvent::ReadTimeoutFired(expected_gen))
                .ok()
        });
        if state.read_timer.is_none() {
            self.abort_conn_calls(
                state,
                CallStage::ReceiveHead,
                TransportFailure::Io,
                NetError::TimerCapacity,
            );
        }
    }

    fn sync_read_timer(self: &Arc<Self>, state: &mut ConnState<P>) {
        if !Self::has_active_read_work(state) || state.config.read_timeout.is_none() {
            self.cancel_read_timer(state);
            return;
        }
        if state.read_timer.is_none() {
            self.reset_read_timer(state);
        }
    }

    fn on_read_timeout(self: &Arc<Self>, state: &mut ConnState<P>, expected_gen: u64) {
        if state.read_timer_gen != expected_gen {
            return;
        }
        state.read_timer = None;
        if !Self::has_active_read_work(state) {
            return;
        }
        let stage = if let Some(h1) = state.h1_call.as_ref() {
            if h1.call.head_delivered {
                CallStage::ReceiveBody
            } else {
                CallStage::ReceiveHead
            }
        } else {
            CallStage::ReceiveHead
        };
        self.abort_conn_calls(
            state,
            stage,
            TransportFailure::TimedOut,
            NetError::TimedOut(stage),
        );
    }

    fn prepare_tcp_tx(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        #[cfg_attr(not(feature = "tls"), allow(unused_variables))] io: &AsyncIo,
    ) {
        #[cfg(feature = "tls")]
        let mut ktls_cutover_err: Option<TlsError> = None;

        match &mut state.transport {
            TcpTransport::Plain(_) => {
                if !state.tx_plain.is_empty() {
                    let plain = take(&mut state.tx_plain);
                    state.tx_wire.push_chain(plain);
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
                    drain_tls_outbound(driver, &mut state.tx_wire);
                }
                TlsPhase::DrainingForKtls => {
                    drain_tls_outbound(driver, &mut state.tx_wire);
                    let tx_busy = state.in_flight_tx.is_some() || !state.tx_wire.is_empty();
                    let rx_busy = state.in_flight_rx.is_some();
                    if driver.can_cutover_to_ktls(tx_busy, rx_busy)
                        && let Some(owned_sock) = sock.take()
                    {
                        match driver.try_cutover_to_ktls(io, owned_sock, false, false) {
                            Ok(CutoverOutcome::KernelOffload) => {
                                state.counters.inc_ktls_active();
                                let plain = take(&mut state.tx_plain);
                                state.tx_wire.push_chain(plain);
                            }
                            Ok(CutoverOutcome::FallbackUserspace(returned_sock)) => {
                                *sock = Some(returned_sock);
                                state.counters.inc_ktls_fallbacks();
                                encrypt_plain_to_wire(
                                    driver,
                                    &mut state.tx_plain,
                                    &mut state.tx_wire,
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
                    encrypt_plain_to_wire(driver, &mut state.tx_plain, &mut state.tx_wire);
                    if state.closing && state.tx_plain.is_empty() && !*close_notify_sent {
                        *close_notify_sent = true;
                        driver.queue_close_notify();
                        drain_tls_outbound(driver, &mut state.tx_wire);
                    }
                }
                TlsPhase::KernelOffload => {
                    if !state.tx_plain.is_empty() {
                        let plain = take(&mut state.tx_plain);
                        state.tx_wire.push_chain(plain);
                    }
                    if state.closing
                        && state.tx_plain.is_empty()
                        && state.tx_wire.is_empty()
                        && state.in_flight_tx.is_none()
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
            self.abort_conn_calls(
                state,
                CallStage::TlsHandshake,
                TransportFailure::Tls,
                NetError::Tls(err),
            );
        }
    }

    fn try_submit_tcp_tx(self: &Arc<Self>, state: &mut ConnState<P>, io: &AsyncIo) {
        if state.in_flight_tx.is_some() || state.abort_now {
            return;
        }
        let write_timeout = state.config.write_timeout;

        if !state.tx_wire.is_empty() {
            let mut vbuf = VectoredBuf::new();
            let drained = state.tx_wire.drain_into_vectored(&mut vbuf, usize::MAX);
            if drained == 0 {
                return;
            }
            let is_app_data = !matches!(state.proto, TcpProto::Pending);
            let frame = ConnSendVecIoFrame::new(self);
            let res = match &state.transport {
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
                    let stage = if state.connecting.is_some() {
                        CallStage::TlsHandshake
                    } else {
                        CallStage::SendHead
                    };
                    self.abort_conn_calls(
                        state,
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
                    state.in_flight_tx = Some(op_id);
                    state.in_flight_ops += 1;
                    if is_app_data {
                        if let Some(h1_call) = state.h1_call.as_mut() {
                            h1_call.call.bytes_committed_to_wire = true;
                        }
                        #[cfg(feature = "http2")]
                        for stream in state.h2_streams.values_mut() {
                            stream.call.bytes_committed_to_wire = true;
                        }
                    }
                }
                Err(mut refused) => {
                    refused.then.disarm();
                    let stage = if state.connecting.is_some() {
                        CallStage::TlsHandshake
                    } else {
                        CallStage::SendHead
                    };
                    self.abort_conn_calls(
                        state,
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
            #[cfg(feature = "tls")]
            if let TcpTransport::Tls {
                driver,
                pending_control_alert,
                close_notify_sent,
                ..
            } = &mut state.transport
                && let Some(alert) = pending_control_alert.take()
                && let Some(ktls) = driver.ktls_sock()
            {
                let frame = ConnSendControlIoFrame::new(self);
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
                        state.in_flight_tx = Some(op_id);
                        state.in_flight_ops += 1;
                    }
                    Err(mut refused) => {
                        refused.then.disarm();
                        self.abort_conn_calls(
                            state,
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

    fn try_arm_tcp_rx(self: &Arc<Self>, state: &mut ConnState<P>, io: &AsyncIo) {
        if state
            .h1_call
            .as_ref()
            .is_some_and(|h| h.call.delivery.is_backpressured())
        {
            return;
        }
        if state.in_flight_rx.is_some() || state.abort_now || state.closing || state.idle_stale {
            return;
        }
        let read_chunk = state.config.read_chunk;
        let is_connecting = state.connecting.is_some();
        let rx_stage = if is_connecting {
            CallStage::TlsHandshake
        } else {
            CallStage::ReceiveHead
        };
        // Per-request `read_timeout` is enforced by `Station::arm` (`reset_read_timer`) so reused
        // keep-alive H1/H2 connections enforce the timeout even when the idle-watch `recv` is
        // already armed.
        let limit = if is_connecting {
            state.config.tls_handshake_timeout
        } else {
            None
        };

        let mut rx_io_err: Option<io::Error> = None;
        #[cfg(feature = "tls")]
        let mut rx_tls_err: Option<TlsError> = None;

        match &state.transport {
            TcpTransport::Plain(Some(sock)) => {
                let buf = IoBuf {
                    bytes: vec![0u8; read_chunk],
                    filled: 0,
                };
                let frame = ConnRecvIoFrame::new(self);
                match io.recv_frame_with(raw_sock(sock), buf, OpOptions { limit }, frame) {
                    Ok(op_id) => {
                        state.in_flight_rx = Some(op_id);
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
                    let frame = ConnRecvIoFrame::new(self);
                    match io.recv_frame_with(raw_sock(sock), buf, OpOptions { limit }, frame) {
                        Ok(op_id) => {
                            state.in_flight_rx = Some(op_id);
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
                let frame = ConnRecvTlsIoFrame::new(self);
                match io.recv_tls_frame_with(ktls, buf, OpOptions { limit }, frame) {
                    Ok(op_id) => {
                        state.in_flight_rx = Some(op_id);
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
            self.abort_conn_calls(state, rx_stage, TransportFailure::Tls, NetError::Tls(err));
            return;
        }
        if let Some(error) = rx_io_err {
            self.abort_conn_calls(
                state,
                rx_stage,
                TransportFailure::Io,
                NetError::Io {
                    stage: rx_stage,
                    error,
                },
            );
        }
    }

    fn on_tcp_send_done(self: &Arc<Self>, state: &mut ConnState<P>, done: IoDoneVectored) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        state.in_flight_tx = None;

        if let Err(err) = done.result {
            if !state.closing {
                let stage = if state.connecting.is_some() {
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
                self.abort_conn_calls(state, stage, failure, net_err);
                return;
            }
            state.abort_now = true;
            state.closing = true;
        } else {
            #[cfg(feature = "tls")]
            if let TcpTransport::Tls { driver, .. } = &mut state.transport
                && driver.phase() == TlsPhase::KernelOffload
                && driver.record_tx_sent(1)
            {
                #[cfg(feature = "http2")]
                if matches!(state.proto, TcpProto::Http2(_)) {
                    state.h2_draining = true;
                    state.post_coord(CoordEvent::H2ConnRetire {
                        conn_id: state.conn_id,
                    });
                }
            }
        }

        self.drive_tcp_io(state);
    }

    #[cfg(feature = "tls")]
    fn on_tcp_send_control_done(self: &Arc<Self>, state: &mut ConnState<P>, done: IoDone) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        state.in_flight_tx = None;
        if done.result.is_err() {
            state.abort_now = true;
            state.closing = true;
        }
        self.drive_tcp_io(state);
    }

    fn on_tcp_recv_done(self: &Arc<Self>, state: &mut ConnState<P>, done: IoDone) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        state.in_flight_rx = None;

        if state.abort_now || state.closing {
            return;
        }

        let is_idle_h1 = state.connecting.is_none()
            && state.h1_call.is_none()
            && matches!(state.proto, TcpProto::Http1(_));

        match done.result {
            Err(err) => {
                if is_idle_h1 {
                    state.mark_idle_stale();
                    state.post_coord(CoordEvent::H1IdleStale {
                        conn_id: state.conn_id,
                    });
                    return;
                }
                let stage = if state.connecting.is_some() {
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
                self.abort_conn_calls(state, stage, failure, net_err);
            }
            Ok(0) => {
                if is_idle_h1 {
                    state.mark_idle_stale();
                    state.post_coord(CoordEvent::H1IdleStale {
                        conn_id: state.conn_id,
                    });
                    return;
                }
                let close_kind = state.transport.close_kind();
                self.handle_tcp_eof(state, close_kind);
            }
            Ok(n) => {
                if is_idle_h1 {
                    state.mark_idle_stale();
                    state.post_coord(CoordEvent::H1IdleStale {
                        conn_id: state.conn_id,
                    });
                    return;
                }
                let mut bytes = done.buf.bytes;
                bytes.truncate(n);
                let is_tls = {
                    #[cfg(feature = "tls")]
                    {
                        matches!(state.transport, TcpTransport::Tls { .. })
                    }
                    #[cfg(not(feature = "tls"))]
                    {
                        false
                    }
                };
                if !is_tls {
                    self.feed_tcp_plaintext(state, Piece::from(bytes));
                    self.reset_read_timer(state);
                    self.drive_tcp_io(state);
                } else {
                    #[cfg(feature = "tls")]
                    self.handle_userspace_tls_rx(state, &bytes);
                }
            }
        }
    }

    #[cfg(feature = "tls")]
    fn handle_userspace_tls_rx(self: &Arc<Self>, state: &mut ConnState<P>, ciphertext: &[u8]) {
        let Some(io) = state.io.upgrade() else {
            return;
        };
        let ktls_probe = io.ktls_probe();
        let step = {
            let TcpTransport::Tls { driver, .. } = &mut state.transport else {
                return;
            };
            match driver.feed_ciphertext(ciphertext, ktls_probe) {
                Ok(s) => {
                    drain_tls_outbound(driver, &mut state.tx_wire);
                    Ok(s)
                }
                Err(err) => Err(err),
            }
        };

        let step = match step {
            Ok(s) => s,
            Err(err) => {
                let stage = if state.connecting.is_some() {
                    CallStage::TlsHandshake
                } else {
                    CallStage::ReceiveBody
                };
                self.abort_conn_calls(state, stage, TransportFailure::Tls, NetError::Tls(err));
                return;
            }
        };

        if step.phase != TlsPhase::Handshaking && state.connecting.is_some() {
            let alpn = step.negotiated_alpn;
            let alpn_pref = state
                .connecting
                .as_ref()
                .map_or(AlpnPreference::Http2OrHttp1, |c| c.alpn_pref);
            let use_h2 = match (alpn_pref, alpn) {
                (AlpnPreference::Http2Only, Some(AlpnProtocol::Http2)) => true,
                (AlpnPreference::Http2Only, _) => {
                    self.cleanup_failed_connecting(
                        state,
                        None,
                        NetError::Protocol {
                            stage: CallStage::TlsHandshake,
                            error: ProtocolError::ProtocolViolation,
                        },
                    );
                    return;
                }
                (AlpnPreference::Http1Only, Some(AlpnProtocol::Http2)) => {
                    self.cleanup_failed_connecting(
                        state,
                        None,
                        NetError::Protocol {
                            stage: CallStage::TlsHandshake,
                            error: ProtocolError::ProtocolViolation,
                        },
                    );
                    return;
                }
                (AlpnPreference::Http1Only, _) => false,
                (_, Some(AlpnProtocol::Http2)) => cfg!(feature = "http2"),
                _ => false,
            };
            self.activate_connected_tcp(state, use_h2);
        }

        let plain = if let TcpTransport::Tls {
            driver,
            peer_close_notify,
            ..
        } = &mut state.transport
        {
            if step.received_close_notify {
                *peer_close_notify = true;
            }
            driver.drain_plaintext()
        } else {
            Piece::default()
        };

        if !plain.is_empty() {
            self.feed_tcp_plaintext(state, plain);
            self.reset_read_timer(state);
        }
        if step.received_close_notify {
            if state.closing {
                self.drive_tcp_io(state);
            } else {
                self.handle_tcp_eof(state, TlsCloseKind::CloseNotify);
            }
            return;
        }
        self.drive_tcp_io(state);
    }

    #[cfg(feature = "tls")]
    fn on_tcp_recv_tls_done(self: &Arc<Self>, state: &mut ConnState<P>, done: TlsRecvDone) {
        state.in_flight_ops = state.in_flight_ops.saturating_sub(1);
        state.in_flight_rx = None;

        if state.abort_now || state.closing {
            return;
        }

        let is_idle_h1 = state.connecting.is_none()
            && state.h1_call.is_none()
            && matches!(state.proto, TcpProto::Http1(_));

        match done.result {
            Err(err) => {
                if is_idle_h1 {
                    state.mark_idle_stale();
                    state.post_coord(CoordEvent::H1IdleStale {
                        conn_id: state.conn_id,
                    });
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
                self.abort_conn_calls(state, CallStage::ReceiveBody, failure, net_err);
            }
            Ok((0, _)) => {
                if is_idle_h1 {
                    state.mark_idle_stale();
                    state.post_coord(CoordEvent::H1IdleStale {
                        conn_id: state.conn_id,
                    });
                    return;
                }
                let close_kind = state.transport.close_kind();
                self.handle_tcp_eof(state, close_kind);
            }
            Ok((n, record_type)) => {
                let mut bytes = done.buf.bytes;
                bytes.truncate(n);
                let action = {
                    let TcpTransport::Tls { driver, .. } = &mut state.transport else {
                        return;
                    };
                    driver.handle_ktls_record(record_type, &bytes)
                };
                match action {
                    Ok(KtlsRecordAction::ApplicationData) => {
                        if is_idle_h1 {
                            state.mark_idle_stale();
                            state.post_coord(CoordEvent::H1IdleStale {
                                conn_id: state.conn_id,
                            });
                            return;
                        }
                        self.feed_tcp_plaintext(state, Piece::from(bytes));
                        self.reset_read_timer(state);
                    }
                    Ok(KtlsRecordAction::CloseNotify) => {
                        if let TcpTransport::Tls {
                            peer_close_notify, ..
                        } = &mut state.transport
                        {
                            *peer_close_notify = true;
                        }
                        if is_idle_h1 {
                            state.mark_idle_stale();
                            state.post_coord(CoordEvent::H1IdleStale {
                                conn_id: state.conn_id,
                            });
                            return;
                        }
                        self.handle_tcp_eof(state, TlsCloseKind::CloseNotify);
                        return;
                    }
                    Ok(KtlsRecordAction::NewSessionTicket) => {}
                    Ok(KtlsRecordAction::RetireOnKeyUpdate) => {
                        if let TcpTransport::Tls {
                            rx_stopped_on_key_update,
                            ..
                        } = &mut state.transport
                        {
                            *rx_stopped_on_key_update = true;
                        }
                        if is_idle_h1 {
                            state.mark_idle_stale();
                            state.post_coord(CoordEvent::H1IdleStale {
                                conn_id: state.conn_id,
                            });
                            return;
                        }
                        self.abort_conn_calls(
                            state,
                            CallStage::ReceiveBody,
                            TransportFailure::Tls,
                            NetError::Tls(TlsError::InvalidState(
                                "kTLS peer initiated TLS 1.3 KeyUpdate",
                            )),
                        );
                        return;
                    }
                    Ok(KtlsRecordAction::SendUnexpectedMessageAndClose(_)) => {
                        self.abort_conn_calls(
                            state,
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
                        self.abort_conn_calls(
                            state,
                            CallStage::ReceiveBody,
                            TransportFailure::Tls,
                            NetError::Tls(err),
                        );
                        return;
                    }
                }
                self.drive_tcp_io(state);
            }
        }
    }

    fn feed_tcp_plaintext(self: &Arc<Self>, state: &mut ConnState<P>, piece: Piece) {
        if piece.is_empty() {
            return;
        }
        if matches!(state.proto, TcpProto::Http1(_)) {
            self.feed_h1_plaintext(state, piece);
        } else {
            #[cfg(feature = "http2")]
            self.feed_h2_plaintext(state, piece);
        }
    }

    // ========================================================================
    // HTTP/1.1 Response Handling
    // ========================================================================

    fn feed_h1_plaintext(self: &Arc<Self>, state: &mut ConnState<P>, piece: Piece) {
        state.rx_leftover.push_back(piece);

        loop {
            if state.abort_now || state.closing {
                return;
            }
            if state.h1_call.is_none() {
                if !state.rx_leftover.is_empty() {
                    state.mark_idle_stale();
                    state.post_coord(CoordEvent::H1IdleStale {
                        conn_id: state.conn_id,
                    });
                }
                return;
            }
            let Some(mut cur) = state.rx_leftover.pop_front() else {
                return;
            };

            while !cur.is_empty() {
                let feed_res = {
                    let TcpProto::Http1(h1) = &mut state.proto else {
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
                        self.fail_h1_call_dirty(state, DirtyH1Reason::IoOrProtocolError, net_err);
                        return;
                    }
                    Ok((used, ev)) => {
                        if used > 0 {
                            cur = cur.slice(used..);
                        }
                        if !cur.is_empty() {
                            state.rx_leftover.push_front(cur);
                            cur = Piece::default();
                        }
                        match ev {
                            H1ResponseEvent::NeedMore => break,
                            H1ResponseEvent::InterimHead(head) => {
                                let over = {
                                    let Some(h1_call) = state.h1_call.as_mut() else {
                                        return;
                                    };
                                    if head.status == 101 {
                                        Some(NetError::UnexpectedInterim(101))
                                    } else {
                                        h1_call.call.interim_seen += 1;
                                        if h1_call.call.interim_seen
                                            > state.config.max_interim_responses
                                        {
                                            Some(NetError::TooManyInterimResponses {
                                                max: state.config.max_interim_responses,
                                            })
                                        } else {
                                            h1_call.call.delivery.deliver(
                                                ClientResponseEvent::InterimHead(head),
                                                self.station.ready(),
                                            );
                                            None
                                        }
                                    }
                                };
                                if let Some(net_err) = over {
                                    self.fail_h1_call_dirty(
                                        state,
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
                                if !self
                                    .handle_h1_head(state, head, framing, keep_alive, end_stream)
                                {
                                    return;
                                }
                            }
                            H1ResponseEvent::BodyPiece { piece, end_stream } => {
                                if !self.handle_h1_body_piece(state, piece, end_stream) {
                                    return;
                                }
                            }
                            H1ResponseEvent::Complete { trailers } => {
                                self.finish_h1_call_complete(state, trailers);
                                return;
                            }
                        }
                        if cur.is_empty()
                            && state.h1_call.is_some()
                            && let Some(next) = state.rx_leftover.pop_front()
                        {
                            cur = next;
                        }
                    }
                }
            }
        }
    }

    fn handle_h1_head(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        head: ResponseHead,
        framing: ResponseBodyFraming,
        keep_alive: bool,
        end_stream: bool,
    ) -> bool {
        let is_read_to_close = framing == ResponseBodyFraming::ReadToClose;
        if let Some(h1_call) = state.h1_call.as_mut() {
            h1_call.response_keep_alive = keep_alive && !is_read_to_close;
            h1_call.is_read_to_close = is_read_to_close;
        }

        // 1. Redirect check before delivering head.
        let redirect_step = match state.h1_call.as_ref() {
            Some(h) => evaluate_redirect_for_call(&state.config.redirect, &h.call, &head),
            None => return false,
        };
        match redirect_step {
            RedirectStep::NotRedirect => {}
            RedirectStep::Follow {
                next_request,
                keep_body,
            } => {
                self.restart_h1_call(
                    state,
                    end_stream,
                    CallRestartAction::Redirect {
                        next_request,
                        keep_body,
                    },
                );
                return false;
            }
            RedirectStep::Failed(err) => {
                self.fail_h1_call_dirty(state, DirtyH1Reason::IoOrProtocolError, err);
                return false;
            }
        }

        // 2. Caller RetryPolicy check on response status before delivering head.
        let now = self.station.now();
        let retry_step = match state.h1_call.as_mut() {
            Some(h) => evaluate_response_retry_for_call(
                &state.config.retry_policy,
                &mut h.call,
                &head,
                now,
            ),
            None => return false,
        };
        match retry_step {
            ResponseRetryStep::Deliver => {}
            ResponseRetryStep::Retry { delay } => {
                self.restart_h1_call(state, end_stream, CallRestartAction::RetryAfterDelay(delay));
                return false;
            }
            ResponseRetryStep::Failed(err) => {
                self.fail_h1_call_dirty(state, DirtyH1Reason::IoOrProtocolError, err);
                return false;
            }
        }

        // 3. Read-to-close policy check.
        if is_read_to_close
            && state
                .h1_call
                .as_ref()
                .is_some_and(|h| !h.call.options.allow_read_to_close)
        {
            self.fail_h1_call_dirty(
                state,
                DirtyH1Reason::ReadToClose,
                NetError::H1Parse(H1ParseError::BadTransferEncoding),
            );
            return false;
        }

        // 4. Range validation & BodyAccounting setup.
        let (range_req, range_fb, strict_overrun) = match state.h1_call.as_ref() {
            Some(h) => (
                h.call.options.range,
                h.call.options.range_fallback,
                h.call.options.strict_framing_overrun,
            ),
            None => return false,
        };
        let range_outcome =
            match validate_range_response(range_req, range_fb, head.status, &head.headers) {
                Ok(o) => o,
                Err(err) => {
                    self.fail_h1_call_dirty(
                        state,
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

        if let Some(h1_call) = state.h1_call.as_mut() {
            h1_call.accounting = accounting;
            h1_call.call.head_delivered = true;
            h1_call.call.delivery.deliver(
                ClientResponseEvent::Head {
                    head,
                    range_outcome,
                },
                self.station.ready(),
            );
        }

        if end_stream {
            self.finish_h1_call_complete(state, None);
            return false;
        }
        true
    }

    fn handle_h1_body_piece(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        piece: Piece,
        end_stream: bool,
    ) -> bool {
        let record_res = match state.h1_call.as_mut() {
            Some(h1_call) => h1_call.accounting.record_bytes(piece.len() as u64),
            None => return false,
        };
        if let Err(err) = record_res {
            self.fail_h1_call_dirty(
                state,
                DirtyH1Reason::IoOrProtocolError,
                NetError::BodyAccounting(err),
            );
            return false;
        }

        if !piece.is_empty()
            && let Some(h1_call) = state.h1_call.as_mut()
        {
            h1_call.call.delivery.deliver(
                ClientResponseEvent::Pieces(PieceChain::single(piece)),
                self.station.ready(),
            );
        }

        if end_stream {
            self.finish_h1_call_complete(state, None);
            return false;
        }
        true
    }

    fn finish_h1_call_complete(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        trailers: Option<HeaderList>,
    ) {
        let unread_bytes: usize = state.rx_leftover.iter().map(Piece::len).sum();
        let Some(h1_call) = state.h1_call.take() else {
            return;
        };
        let call_id = h1_call.call.call_id;

        if let Err(err) = h1_call.accounting.finish_eof() {
            state.counters.inc_calls_failed();
            let draining = self.deliver_terminal(
                h1_call.call.delivery,
                ClientResponseEvent::Error(NetError::BodyAccounting(err)),
            );
            state.post_coord(CoordEvent::H1CallDone {
                conn_id: state.conn_id,
                call_id,
                release: H1ReleaseKind::Dirty(DirtyH1Reason::IncompleteResponse),
                draining_delivery: draining,
            });
            self.close_conn_graceful(state);
            return;
        }

        let trailing = match h1_call.accounting.classify_trailing_bytes(unread_bytes) {
            Ok(t) => t,
            Err(err) => {
                state.counters.inc_calls_failed();
                let draining = self.deliver_terminal(
                    h1_call.call.delivery,
                    ClientResponseEvent::Error(NetError::BodyAccounting(err)),
                );
                state.post_coord(CoordEvent::H1CallDone {
                    conn_id: state.conn_id,
                    call_id,
                    release: H1ReleaseKind::Dirty(DirtyH1Reason::UnreadTrailingBytes),
                    draining_delivery: draining,
                });
                self.close_conn_graceful(state);
                return;
            }
        };

        let peer_closed_tls = state.transport.close_kind() == TlsCloseKind::CloseNotify;
        let h1_clean = !h1_call.is_read_to_close
            && trailing == TrailingDisposition::Clean
            && !state.closing
            && !state.abort_now
            && !peer_closed_tls
            && matches!(&state.proto, TcpProto::Http1(h1) if h1.is_clean_idle(unread_bytes == 0))
            && h1_call.request_body_done
            && h1_call.response_keep_alive;

        let release = if h1_clean {
            H1ReleaseKind::CleanIdle {
                request_body_done: h1_call.request_body_done,
                response_keep_alive: h1_call.response_keep_alive,
                unread_empty: unread_bytes == 0,
            }
        } else {
            let reason = if h1_call.is_read_to_close {
                DirtyH1Reason::ReadToClose
            } else if unread_bytes > 0 {
                DirtyH1Reason::UnreadTrailingBytes
            } else if !h1_call.response_keep_alive || peer_closed_tls {
                DirtyH1Reason::NotKeepAlive
            } else {
                DirtyH1Reason::IncompleteRequestBody
            };
            H1ReleaseKind::Dirty(reason)
        };

        if h1_clean {
            // Arm idle watch `recv` before publishing `Complete` so sequential callers see a ready
            // idle connection and peer EOF is detected immediately.
            self.drive_tcp_io(state);
        } else {
            self.close_conn_graceful(state);
        }

        // A follow-up submitted from the terminal handler reaches the same coordinator inbox.
        state.post_coord(CoordEvent::H1CallDone {
            conn_id: state.conn_id,
            call_id,
            release,
            draining_delivery: None,
        });
        state.counters.inc_calls_completed();
        if let Some(delivery) = self.deliver_terminal(
            h1_call.call.delivery,
            ClientResponseEvent::Complete { trailers },
        ) {
            state.post_coord(CoordEvent::AttachDrainingDelivery { call_id, delivery });
        }
    }

    fn restart_h1_call(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        end_stream: bool,
        action: CallRestartAction,
    ) {
        let unread_empty = state.rx_leftover.is_empty();
        let Some(h1_call) = state.h1_call.take() else {
            return;
        };
        let can_pool = end_stream
            && !h1_call.is_read_to_close
            && !state.closing
            && !state.abort_now
            && state.transport.close_kind() != TlsCloseKind::CloseNotify
            && matches!(&state.proto, TcpProto::Http1(h1) if h1.is_clean_idle(unread_empty))
            && h1_call.request_body_done
            && h1_call.response_keep_alive;

        let release = if can_pool {
            H1ReleaseKind::CleanIdle {
                request_body_done: h1_call.request_body_done,
                response_keep_alive: h1_call.response_keep_alive,
                unread_empty,
            }
        } else {
            H1ReleaseKind::Dirty(DirtyH1Reason::IncompleteResponse)
        };

        state.post_coord(CoordEvent::H1CallRestart {
            conn_id: state.conn_id,
            call: Box::new(h1_call.call),
            release,
            action,
        });

        if can_pool {
            self.drive_tcp_io(state);
        } else {
            self.close_conn_graceful(state);
        }
    }

    fn fail_h1_call_dirty(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        reason: DirtyH1Reason,
        err: NetError,
    ) {
        let Some(h1_call) = state.h1_call.take() else {
            self.close_conn_graceful(state);
            return;
        };
        let call_id = h1_call.call.call_id;
        if matches!(err, NetError::Canceled) {
            state.counters.inc_calls_canceled();
        } else {
            state.counters.inc_calls_failed();
        }
        let draining =
            self.deliver_terminal(h1_call.call.delivery, ClientResponseEvent::Error(err));
        state.post_coord(CoordEvent::H1CallDone {
            conn_id: state.conn_id,
            call_id,
            release: H1ReleaseKind::Dirty(reason),
            draining_delivery: draining,
        });
        self.close_conn_graceful(state);
    }

    fn cancel_h1_call(self: &Arc<Self>, state: &mut ConnState<P>, err: NetError) {
        let Some(h1_call) = state.h1_call.take() else {
            return;
        };
        h1_call.call.cancel_handle.cancel();
        let call_id = h1_call.call.call_id;
        if matches!(err, NetError::Canceled) {
            state.counters.inc_calls_canceled();
        } else {
            state.counters.inc_calls_failed();
        }
        let draining =
            self.deliver_terminal(h1_call.call.delivery, ClientResponseEvent::Error(err));
        state.post_coord(CoordEvent::H1CallDone {
            conn_id: state.conn_id,
            call_id,
            release: H1ReleaseKind::Dirty(DirtyH1Reason::Canceled),
            draining_delivery: draining,
        });
        self.abort_conn_now(state);
    }

    fn handle_tcp_eof(self: &Arc<Self>, state: &mut ConnState<P>, close_kind: TlsCloseKind) {
        if let Some(h1_call) = state.h1_call.as_ref() {
            let effective_close_kind = if close_kind == TlsCloseKind::RawEof
                && h1_call.call.options.allow_unauthenticated_eof
            {
                TlsCloseKind::CloseNotify
            } else {
                close_kind
            };
            let eof_res = {
                let TcpProto::Http1(h1) = &mut state.proto else {
                    return;
                };
                h1.on_eof(effective_close_kind)
            };
            match eof_res {
                Ok(H1ResponseEvent::Complete { trailers }) => {
                    self.finish_h1_call_complete(state, trailers);
                    return;
                }
                Err(H1ParseError::TlsTruncated) => {
                    self.fail_h1_call_dirty(
                        state,
                        DirtyH1Reason::IoOrProtocolError,
                        NetError::TlsTruncated,
                    );
                    return;
                }
                _ => {
                    let Some(h1_call) = state.h1_call.take() else {
                        return;
                    };
                    let head_delivered = h1_call.call.head_delivered;
                    let accounting_eof = h1_call.accounting.finish_eof();
                    if head_delivered {
                        let err = match accounting_eof {
                            Err(acc_err) => NetError::BodyAccounting(acc_err),
                            Ok(_) => NetError::PeerClosed(CallStage::ReceiveBody),
                        };
                        state.counters.inc_calls_failed();
                        let call_id = h1_call.call.call_id;
                        let draining = self.deliver_terminal(
                            h1_call.call.delivery,
                            ClientResponseEvent::Error(err),
                        );
                        state.post_coord(CoordEvent::H1CallDone {
                            conn_id: state.conn_id,
                            call_id,
                            release: H1ReleaseKind::Dirty(DirtyH1Reason::IncompleteResponse),
                            draining_delivery: draining,
                        });
                    } else {
                        state.post_coord(CoordEvent::H1CallRestart {
                            conn_id: state.conn_id,
                            call: Box::new(h1_call.call),
                            release: H1ReleaseKind::Dirty(DirtyH1Reason::IncompleteResponse),
                            action: CallRestartAction::TransportFailure {
                                stage: RetryCallStage::ReceiveHead,
                                guaranteed_unprocessed: false,
                                failure: TransportFailure::PeerClosed,
                                net_err: NetError::PeerClosed(CallStage::ReceiveHead),
                            },
                        });
                    }
                    self.close_conn_graceful(state);
                    return;
                }
            }
        }

        let stage = if state.connecting.is_some() {
            CallStage::TlsHandshake
        } else {
            CallStage::ReceiveBody
        };
        self.abort_conn_calls(
            state,
            stage,
            TransportFailure::PeerClosed,
            NetError::PeerClosed(stage),
        );
    }

    // ========================================================================
    // HTTP/2 Response Handling
    // ========================================================================

    #[cfg(feature = "http2")]
    fn feed_h2_plaintext(self: &Arc<Self>, state: &mut ConnState<P>, piece: Piece) {
        let mut events = take(&mut state.h2_events_scratch);
        events.clear();

        let feed_res = {
            let TcpProto::Http2(h2) = &mut state.proto else {
                state.h2_events_scratch = events;
                return;
            };
            h2.feed(piece, &mut events)
        };

        for ev in events.drain(..) {
            self.handle_h2_event(state, ev);
        }
        state.h2_events_scratch = events;

        if let Err(err) = feed_res {
            let proto_err = ProtocolError::from_h2_code(err.code as u32)
                .unwrap_or(ProtocolError::ProtocolViolation);
            self.abort_conn_calls(
                state,
                CallStage::ReceiveBody,
                TransportFailure::Protocol(proto_err),
                NetError::Protocol {
                    stage: CallStage::ReceiveBody,
                    error: proto_err,
                },
            );
            return;
        }

        self.flush_h2_to_tx_plain(state);
        self.drive_tcp_io(state);
    }

    #[cfg(feature = "http2")]
    fn handle_h2_event(self: &Arc<Self>, state: &mut ConnState<P>, ev: H2Event) {
        match ev {
            H2Event::SettingsAcknowledged
            | H2Event::PingAck { .. }
            | H2Event::RequestHeaders { .. } => {}
            H2Event::RemoteSettingsUpdated => {
                if let TcpProto::Http2(h2) = &state.proto {
                    let peer_max = h2.peer_max_concurrent_streams();
                    state.post_coord(CoordEvent::H2PeerMaxStreams {
                        conn_id: state.conn_id,
                        peer_max,
                    });
                }
            }
            H2Event::InterimResponse { stream_id, head } => {
                let over = {
                    let Some(stream) = state.h2_streams.get_mut(&stream_id) else {
                        return;
                    };
                    stream.call.interim_seen += 1;
                    if stream.call.interim_seen > state.config.max_interim_responses {
                        Some(NetError::TooManyInterimResponses {
                            max: state.config.max_interim_responses,
                        })
                    } else {
                        stream
                            .call
                            .delivery
                            .deliver(ClientResponseEvent::InterimHead(head), self.station.ready());
                        None
                    }
                };
                if let Some(net_err) = over {
                    self.reset_and_fail_h2_stream(state, stream_id, H2ErrorCode::Cancel, net_err);
                }
            }
            H2Event::ResponseHeaders {
                stream_id,
                head,
                end_stream,
            } => {
                if !state.h2_streams.contains_key(&stream_id) {
                    return;
                }

                // 1. Redirect check.
                let redirect_step = match state.h2_streams.get(&stream_id) {
                    Some(s) => evaluate_redirect_for_call(&state.config.redirect, &s.call, &head),
                    None => return,
                };
                match redirect_step {
                    RedirectStep::NotRedirect => {}
                    RedirectStep::Follow {
                        next_request,
                        keep_body,
                    } => {
                        self.restart_h2_stream(
                            state,
                            stream_id,
                            !end_stream,
                            CallRestartAction::Redirect {
                                next_request,
                                keep_body,
                            },
                        );
                        return;
                    }
                    RedirectStep::Failed(err) => {
                        self.reset_and_fail_h2_stream(state, stream_id, H2ErrorCode::Cancel, err);
                        return;
                    }
                }

                // 2. Retry check.
                let now = self.station.now();
                let retry_step = match state.h2_streams.get_mut(&stream_id) {
                    Some(s) => evaluate_response_retry_for_call(
                        &state.config.retry_policy,
                        &mut s.call,
                        &head,
                        now,
                    ),
                    None => return,
                };
                match retry_step {
                    ResponseRetryStep::Deliver => {}
                    ResponseRetryStep::Retry { delay } => {
                        self.restart_h2_stream(
                            state,
                            stream_id,
                            !end_stream,
                            CallRestartAction::RetryAfterDelay(delay),
                        );
                        return;
                    }
                    ResponseRetryStep::Failed(err) => {
                        self.reset_and_fail_h2_stream(state, stream_id, H2ErrorCode::Cancel, err);
                        return;
                    }
                }

                // 3. Range validation.
                let (range_req, range_fb, strict_overrun) = match state.h2_streams.get(&stream_id) {
                    Some(s) => (
                        s.call.options.range,
                        s.call.options.range_fallback,
                        s.call.options.strict_framing_overrun,
                    ),
                    None => return,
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
                            stream_id,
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

                if let Some(stream) = state.h2_streams.get_mut(&stream_id) {
                    stream.accounting = accounting;
                    stream.call.head_delivered = true;
                    stream.call.delivery.deliver(
                        ClientResponseEvent::Head {
                            head,
                            range_outcome,
                        },
                        self.station.ready(),
                    );
                }

                if end_stream {
                    self.finish_h2_stream_complete(state, stream_id, None);
                }
            }
            H2Event::Data {
                stream_id,
                data,
                end_stream,
            } => {
                let data_len = data.len();
                let Some(stream) = state.h2_streams.get_mut(&stream_id) else {
                    if data_len > 0
                        && let TcpProto::Http2(h2) = &mut state.proto
                    {
                        h2.credit_stream_recv(stream_id, data_len as u32);
                    }
                    return;
                };
                if let Err(err) = stream.accounting.record_bytes(data_len as u64) {
                    self.reset_and_fail_h2_stream(
                        state,
                        stream_id,
                        H2ErrorCode::ProtocolError,
                        NetError::BodyAccounting(err),
                    );
                    return;
                }
                let defer_credit = if data_len > 0 {
                    stream.call.delivery.deliver(
                        ClientResponseEvent::Pieces(PieceChain::single(data)),
                        self.station.ready(),
                    );
                    if stream.call.delivery.is_backpressured() {
                        stream.call.deferred_recv_credit_bytes = stream
                            .call
                            .deferred_recv_credit_bytes
                            .saturating_add(data_len);
                        true
                    } else {
                        false
                    }
                } else {
                    false
                };
                if data_len > 0
                    && !defer_credit
                    && let TcpProto::Http2(h2) = &mut state.proto
                {
                    h2.credit_stream_recv(stream_id, data_len as u32);
                }
                if end_stream {
                    self.finish_h2_stream_complete(state, stream_id, None);
                }
            }
            H2Event::Trailers {
                stream_id,
                trailers,
            } => {
                self.finish_h2_stream_complete(state, stream_id, Some(trailers));
            }
            H2Event::StreamReset {
                stream_id, error, ..
            } => {
                let Some(stream) = state.h2_streams.remove(&stream_id) else {
                    return;
                };
                state.h2_call_to_stream.remove(&stream.call.call_id);
                let guaranteed_unprocessed = error == ProtocolError::RefusedStream;
                if stream.call.head_delivered {
                    state.counters.inc_calls_failed();
                    let call_id = stream.call.call_id;
                    let draining = self.deliver_terminal(
                        stream.call.delivery,
                        ClientResponseEvent::Error(NetError::Protocol {
                            stage: CallStage::ReceiveBody,
                            error,
                        }),
                    );
                    state.post_coord(CoordEvent::H2CallDone {
                        conn_id: state.conn_id,
                        call_id,
                        draining_delivery: draining,
                    });
                } else {
                    state.post_coord(CoordEvent::H2CallRestart {
                        conn_id: state.conn_id,
                        call: Box::new(stream.call),
                        action: CallRestartAction::TransportFailure {
                            stage: RetryCallStage::ReceiveHead,
                            guaranteed_unprocessed,
                            failure: TransportFailure::Protocol(error),
                            net_err: NetError::Protocol {
                                stage: CallStage::ReceiveHead,
                                error,
                            },
                        },
                    });
                }
            }
            H2Event::GoAway { last_stream_id, .. } => {
                // Streams up to `last_stream_id` still expect their response: keep reading.
                // The pool retires the connection and closes it when its last stream ends.
                state.h2_draining = true;
                state.post_coord(CoordEvent::H2ConnRetire {
                    conn_id: state.conn_id,
                });
                let unprocessed_ids: Vec<u32> = state
                    .h2_streams
                    .keys()
                    .copied()
                    .filter(|&sid| sid > last_stream_id)
                    .collect();
                for sid in unprocessed_ids {
                    if let Some(stream) = state.h2_streams.remove(&sid) {
                        state.h2_call_to_stream.remove(&stream.call.call_id);
                        state.post_coord(CoordEvent::H2CallRestart {
                            conn_id: state.conn_id,
                            call: Box::new(stream.call),
                            action: CallRestartAction::TransportFailure {
                                stage: RetryCallStage::SendHead,
                                guaranteed_unprocessed: true,
                                failure: TransportFailure::GoAwayUnprocessed,
                                net_err: NetError::Protocol {
                                    stage: CallStage::SendHead,
                                    error: ProtocolError::RefusedStream,
                                },
                            },
                        });
                    }
                }
            }
        }
    }

    #[cfg(feature = "http2")]
    fn finish_h2_stream_complete(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        stream_id: u32,
        trailers: Option<HeaderList>,
    ) {
        let Some(stream) = state.h2_streams.remove(&stream_id) else {
            return;
        };
        let call_id = stream.call.call_id;
        state.h2_call_to_stream.remove(&call_id);

        let draining = if let Err(err) = stream.accounting.finish_eof() {
            state.counters.inc_calls_failed();
            self.deliver_terminal(
                stream.call.delivery,
                ClientResponseEvent::Error(NetError::BodyAccounting(err)),
            )
        } else {
            state.counters.inc_calls_completed();
            self.deliver_terminal(
                stream.call.delivery,
                ClientResponseEvent::Complete { trailers },
            )
        };
        state.post_coord(CoordEvent::H2CallDone {
            conn_id: state.conn_id,
            call_id,
            draining_delivery: draining,
        });
    }

    #[cfg(feature = "http2")]
    fn restart_h2_stream(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        stream_id: u32,
        send_reset: bool,
        action: CallRestartAction,
    ) {
        let Some(stream) = state.h2_streams.remove(&stream_id) else {
            return;
        };
        state.h2_call_to_stream.remove(&stream.call.call_id);
        if send_reset && let TcpProto::Http2(h2) = &mut state.proto {
            let _ = h2.reset_stream(stream_id, H2ErrorCode::Cancel);
        }
        state.post_coord(CoordEvent::H2CallRestart {
            conn_id: state.conn_id,
            call: Box::new(stream.call),
            action,
        });
    }

    #[cfg(feature = "http2")]
    fn reset_and_fail_h2_stream(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        stream_id: u32,
        code: H2ErrorCode,
        err: NetError,
    ) {
        let Some(stream) = state.h2_streams.remove(&stream_id) else {
            return;
        };
        let call_id = stream.call.call_id;
        state.h2_call_to_stream.remove(&call_id);
        if let TcpProto::Http2(h2) = &mut state.proto {
            let _ = h2.reset_stream(stream_id, code);
        }
        if matches!(err, NetError::Canceled) {
            state.counters.inc_calls_canceled();
        } else {
            state.counters.inc_calls_failed();
        }
        let draining = self.deliver_terminal(stream.call.delivery, ClientResponseEvent::Error(err));
        state.post_coord(CoordEvent::H2CallDone {
            conn_id: state.conn_id,
            call_id,
            draining_delivery: draining,
        });
    }

    #[cfg(feature = "http2")]
    fn cancel_h2_stream(self: &Arc<Self>, state: &mut ConnState<P>, stream_id: u32, err: NetError) {
        if let Some(stream) = state.h2_streams.get(&stream_id) {
            stream.call.cancel_handle.cancel();
        }
        self.reset_and_fail_h2_stream(state, stream_id, H2ErrorCode::Cancel, err);
        self.flush_h2_to_tx_plain(state);
        self.drive_tcp_io(state);
    }

    // ========================================================================
    // Error, Close, Abort, and ES-6 Shutdown Reaping
    // ========================================================================

    fn cleanup_failed_connecting(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        failure: Option<TransportFailure>,
        err: NetError,
    ) {
        if let Some(info) = state.connecting.take() {
            let call = info.call;
            if failure.is_none() {
                if matches!(err, NetError::Canceled) {
                    state.counters.inc_calls_canceled();
                } else {
                    state.counters.inc_calls_failed();
                }
                let call_id = call.call_id;
                let draining =
                    self.deliver_terminal(call.delivery, ClientResponseEvent::Error(err));
                state.post_coord(CoordEvent::TcpConnectFailed {
                    conn_id: state.conn_id,
                    call: None,
                    stage: CallStage::TlsHandshake,
                    failure: None,
                    net_err: NetError::Canceled,
                });
                if let Some(d) = draining {
                    state.post_coord(CoordEvent::AttachDrainingDelivery {
                        call_id,
                        delivery: d,
                    });
                }
            } else {
                state.post_coord(CoordEvent::TcpConnectFailed {
                    conn_id: state.conn_id,
                    call: Some(Box::new(call)),
                    stage: CallStage::TlsHandshake,
                    failure,
                    net_err: err,
                });
            }
        }
        self.abort_conn_now(state);
    }

    fn abort_conn_calls(
        self: &Arc<Self>,
        state: &mut ConnState<P>,
        stage: CallStage,
        failure: TransportFailure,
        net_err: NetError,
    ) {
        if let Some(info) = state.connecting.take() {
            state.post_coord(CoordEvent::TcpConnectFailed {
                conn_id: state.conn_id,
                call: Some(Box::new(info.call)),
                stage,
                failure: Some(failure),
                net_err,
            });
            self.abort_conn_now(state);
            return;
        }

        if let Some(h1_call) = state.h1_call.take() {
            let call_stage = receive_stage_for_call(stage, h1_call.call.head_delivered);
            let call_err = net_error_with_stage(net_err, call_stage);
            if h1_call.call.head_delivered {
                state.counters.inc_calls_failed();
                let call_id = h1_call.call.call_id;
                let draining = self
                    .deliver_terminal(h1_call.call.delivery, ClientResponseEvent::Error(call_err));
                state.post_coord(CoordEvent::H1CallDone {
                    conn_id: state.conn_id,
                    call_id,
                    release: H1ReleaseKind::Dirty(DirtyH1Reason::IoOrProtocolError),
                    draining_delivery: draining,
                });
            } else {
                state.post_coord(CoordEvent::H1CallRestart {
                    conn_id: state.conn_id,
                    call: Box::new(h1_call.call),
                    release: H1ReleaseKind::Dirty(DirtyH1Reason::IoOrProtocolError),
                    action: CallRestartAction::TransportFailure {
                        stage: call_stage,
                        guaranteed_unprocessed: false,
                        failure,
                        net_err: call_err,
                    },
                });
            }
            self.abort_conn_now(state);
            return;
        }

        #[cfg(feature = "http2")]
        {
            if matches!(state.proto, TcpProto::Http2(_)) {
                state.h2_draining = true;
                state.mark_idle_stale();
                state.post_coord(CoordEvent::H2ConnRetire {
                    conn_id: state.conn_id,
                });
            }
            let streams: Vec<ActiveH2Stream> = take(&mut state.h2_streams).into_values().collect();
            state.h2_call_to_stream.clear();
            let mut primary_err = Some(net_err);
            let mut iter = streams.into_iter().peekable();
            while let Some(stream) = iter.next() {
                let call_stage = receive_stage_for_call(stage, stream.call.head_delivered);
                let err_for_call = if iter.peek().is_none() {
                    primary_err
                        .take()
                        .map(|e| net_error_with_stage(e, call_stage))
                        .unwrap_or_else(|| NetError::PeerClosed(call_stage))
                } else if let Some(ref e) = primary_err {
                    net_error_with_stage(clone_net_error_lossy(e, call_stage), call_stage)
                } else {
                    NetError::PeerClosed(call_stage)
                };
                if stream.call.head_delivered {
                    state.counters.inc_calls_failed();
                    let call_id = stream.call.call_id;
                    let draining = self.deliver_terminal(
                        stream.call.delivery,
                        ClientResponseEvent::Error(err_for_call),
                    );
                    state.post_coord(CoordEvent::H2CallDone {
                        conn_id: state.conn_id,
                        call_id,
                        draining_delivery: draining,
                    });
                } else {
                    state.post_coord(CoordEvent::H2CallRestart {
                        conn_id: state.conn_id,
                        call: Box::new(stream.call),
                        action: CallRestartAction::TransportFailure {
                            stage: call_stage,
                            guaranteed_unprocessed: false,
                            failure,
                            net_err: err_for_call,
                        },
                    });
                }
            }
        }
        #[cfg(not(feature = "http2"))]
        let _ = net_err;

        self.abort_conn_now(state);
    }

    fn close_conn_graceful(self: &Arc<Self>, state: &mut ConnState<P>) {
        state.closing = true;
        state.mark_idle_stale();
        self.cancel_read_timer(state);
        if let Some(io) = state.io.upgrade() {
            if let Some(op) = state.in_flight_connect {
                io.cancel(op);
            }
            if let Some(op) = state.in_flight_rx {
                io.cancel(op);
            }
        }
        self.drive_tcp_io(state);
    }

    fn abort_conn_now(&self, state: &mut ConnState<P>) {
        state.closing = true;
        state.abort_now = true;
        state.mark_idle_stale();
        self.cancel_read_timer(state);
        if let Some(io) = state.io.upgrade() {
            if let Some(op) = state.in_flight_connect {
                io.cancel(op);
            }
            if let Some(op) = state.in_flight_rx {
                io.cancel(op);
            }
            if let Some(op) = state.in_flight_tx {
                io.cancel(op);
            }
        }
    }

    fn on_stop(self: &Arc<Self>, state: &mut ConnState<P>) {
        if let Some(info) = state.connecting.take() {
            info.call.cancel_handle.cancel();
            state.counters.inc_calls_failed();
            let call_id = info.call.call_id;
            let draining = self.deliver_terminal(
                info.call.delivery,
                ClientResponseEvent::Error(NetError::ClientStopped),
            );
            state.post_coord(CoordEvent::TcpConnectFailed {
                conn_id: state.conn_id,
                call: None,
                stage: CallStage::Connect,
                failure: None,
                net_err: NetError::ClientStopped,
            });
            if let Some(d) = draining {
                state.post_coord(CoordEvent::AttachDrainingDelivery {
                    call_id,
                    delivery: d,
                });
            }
        }
        if let Some(h1_call) = state.h1_call.take() {
            h1_call.call.cancel_handle.cancel();
            state.counters.inc_calls_failed();
            let call_id = h1_call.call.call_id;
            let draining = self.deliver_terminal(
                h1_call.call.delivery,
                ClientResponseEvent::Error(NetError::ClientStopped),
            );
            state.post_coord(CoordEvent::H1CallDone {
                conn_id: state.conn_id,
                call_id,
                release: H1ReleaseKind::Dirty(DirtyH1Reason::Canceled),
                draining_delivery: draining,
            });
        }
        #[cfg(feature = "http2")]
        {
            let streams: Vec<ActiveH2Stream> = take(&mut state.h2_streams).into_values().collect();
            state.h2_call_to_stream.clear();
            for stream in streams {
                stream.call.cancel_handle.cancel();
                state.counters.inc_calls_failed();
                let call_id = stream.call.call_id;
                let draining = self.deliver_terminal(
                    stream.call.delivery,
                    ClientResponseEvent::Error(NetError::ClientStopped),
                );
                state.post_coord(CoordEvent::H2CallDone {
                    conn_id: state.conn_id,
                    call_id,
                    draining_delivery: draining,
                });
            }
        }
        self.abort_conn_now(state);
    }

    fn maybe_finish(&self, state: &mut ConnState<P>) {
        if state.finished || state.exit_notified {
            return;
        }
        let ready_to_exit = state.closing
            && !state.has_in_flight_ops()
            && (state.abort_now || (state.tx_plain.is_empty() && state.tx_wire.is_empty()));
        if !ready_to_exit {
            return;
        }
        self.cancel_read_timer(state);
        state.exit_notified = true;
        state.mark_idle_stale();
        let io = state.io.upgrade();
        state.transport.close_socket(io.as_deref());
        if let Some(coord) = state.coordinator.upgrade() {
            // Keep the station attached until the coordinator removes `conn_id` from
            // `live_tcp_conns` and replies with `ConnEvent::Finish`, so any late dispatch queued
            // before removal bounces back cleanly instead of being silently dropped.
            coord.post(CoordEvent::TcpConnExited {
                conn_id: state.conn_id,
            });
        } else {
            state.finished = true;
            self.station.finish();
            if self.station.is_complete() {
                self.notify_stop_done();
            }
        }
    }

    fn on_finish(&self, state: &mut ConnState<P>) {
        if state.finished {
            return;
        }
        self.cancel_read_timer(state);
        state.finished = true;
        state.post_coord(CoordEvent::SourceFinishAck);
        self.station.finish();
        if self.station.is_complete() {
            self.notify_stop_done();
        }
    }
}

#[inline]
const fn receive_stage_for_call(stage: CallStage, head_delivered: bool) -> CallStage {
    match stage {
        CallStage::ReceiveHead | CallStage::ReceiveBody => {
            if head_delivered {
                CallStage::ReceiveBody
            } else {
                CallStage::ReceiveHead
            }
        }
        other => other,
    }
}

fn net_error_with_stage(err: NetError, stage: CallStage) -> NetError {
    match err {
        NetError::Io { error, .. } => NetError::Io { stage, error },
        NetError::PeerClosed(_) => NetError::PeerClosed(stage),
        NetError::Protocol { error, .. } => NetError::Protocol { stage, error },
        NetError::DeadlineExceeded(_) => NetError::DeadlineExceeded(stage),
        NetError::TimedOut(_) => NetError::TimedOut(stage),
        other => other,
    }
}

#[cfg(test)]
#[path = "../../tests/unit/client/conn.rs"]
pub(super) mod tests;
