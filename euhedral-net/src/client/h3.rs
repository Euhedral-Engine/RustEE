//! Per-UDP-family QUIC / HTTP/3 `LatticeSource` (`ClientQuicSource<P>`) driving client HTTP/3
//! connections, GRO/GSO datagram I/O, and QUIC timers independently on `ControlPlaneLattice`.

use euhedral_data_structures::sync::Callback;
use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::mem::take;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::num::NonZeroU16;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use bytes::{Bytes, BytesMut};
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, SourceCell};
use euhedral_graph::clock::Clock;
use euhedral_hashing::hasher_api::mix_with_zero_check;
use euhedral_io::{
    AsyncIo, EcnCodepoint as IoEcn, IoBuf, IoFrame, OpId, OpOptions, OwnedSock, UdpCapabilities,
    UdpGsoRejected, UdpRecvDone, UdpSendDone, UdpSendMeta, UdpSocketOptions,
};
use quinn_proto::{
    ClientConfig as QuinnClientConfig, ConnectionHandle, EcnCodepoint as QuicEcn,
    EndpointConfig as QuinnEndpointConfig, TransportConfig,
};

use crate::error::ProtocolError;
use crate::frame::OutboundCmd;
use crate::message::{HeaderList, KnownHeader, Scheme, Version};
use crate::piece::PieceChain;
use crate::proto::h3::frame::H3ErrorCode;
use crate::proto::h3::{
    H3ConfigError, H3Conn, H3ConnectError, H3EndpointCore, H3EndpointEvent, H3Event, H3Role,
    H3SendError, H3Transmit,
};
use crate::station::{Drive, Station};
use crate::timeouts::{Timeouts, Timer};

use super::coordinator::{
    ClientCoordinator, ClientStopSource, CoordEvent, activation_refused_error,
};
use super::delivery::{
    CallRestartAction, CallState, RedirectStep, ResponseDelivery, ResponseRetryStep,
    clone_net_error_lossy, evaluate_redirect_for_call, evaluate_response_retry_for_call, raw_sock,
};
use super::range::{BodyAccounting, RangeOutcome, validate_range_response};
use super::retry::{RetryCallStage, RetryPolicy, TransportFailure};
use super::{CallStage, ClientConfig, ClientCounters, ClientResponseEvent, NetError};

const UDP_RECV_BUF_BYTES: usize = 64 * 1024;

#[inline]
fn io_to_quic_ecn(ecn: IoEcn) -> QuicEcn {
    match ecn {
        IoEcn::Ect0 => QuicEcn::Ect0,
        IoEcn::Ect1 => QuicEcn::Ect1,
        IoEcn::Ce => QuicEcn::Ce,
    }
}

#[inline]
fn quic_to_io_ecn(ecn: QuicEcn) -> IoEcn {
    match ecn {
        QuicEcn::Ect0 => IoEcn::Ect0,
        QuicEcn::Ect1 => IoEcn::Ect1,
        QuicEcn::Ce => IoEcn::Ce,
    }
}

/// UDP socket address family isolating IPv4 and IPv6 client QUIC endpoints.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum UdpFamily {
    V4,
    V6,
}

impl UdpFamily {
    #[inline]
    pub(crate) const fn from_addr(addr: SocketAddr) -> Self {
        match addr {
            SocketAddr::V4(_) => Self::V4,
            SocketAddr::V6(_) => Self::V6,
        }
    }
}

/// Events processed by [`ClientQuicSource`].
pub(crate) enum QuicEvent {
    KickStart,
    PrepareConnect(u64),
    DiscardPreparation(u64),
    ConnectAndStart {
        remote: SocketAddr,
        sni_host: String,
        call: Box<CallState>,
        prepared: bool,
    },
    DispatchStream {
        quic_conn_id: u64,
        call: Box<CallState>,
    },
    CallWake(u64),
    CancelCall {
        call_id: u64,
        deadline: bool,
    },
    ActivationRefused {
        quic_conn_id: u64,
        call_id: u64,
    },
    CloseConnection(u64),
    Stop,
    Finish(Vec<u64>),
    UdpRecvDone(UdpRecvDone),
    UdpSendDone {
        send_id: u64,
        done: UdpSendDone,
    },
    TimeoutFired(u64),
}

// ============================================================================
// Zero-Closure UDP IoFrames
// ============================================================================

struct ClientUdpRecvIoFrame<P: RetryPolicy> {
    owner: Arc<ClientQuicSource<P>>,
    outcome: Option<UdpRecvDone>,
    delivered: bool,
}

impl<P: RetryPolicy> ClientUdpRecvIoFrame<P> {
    fn new(owner: &Arc<ClientQuicSource<P>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4955_4452_0606);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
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
        self.owner.post(QuicEvent::UdpRecvDone(done));
    }
}

impl<P: RetryPolicy> IoFrame<UdpRecvDone> for ClientUdpRecvIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: UdpRecvDone) {
        self.outcome = Some(outcome);
    }
}

impl<P: RetryPolicy> Frame for ClientUdpRecvIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<P: RetryPolicy> Drop for ClientUdpRecvIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

struct ClientUdpSendIoFrame<P: RetryPolicy> {
    owner: Arc<ClientQuicSource<P>>,
    send_id: u64,
    outcome: Option<UdpSendDone>,
    delivered: bool,
}

impl<P: RetryPolicy> ClientUdpSendIoFrame<P> {
    fn new(owner: &Arc<ClientQuicSource<P>>, send_id: u64) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x434C_4955_4453_0707);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: Arc::clone(owner),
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
        self.owner.post(QuicEvent::UdpSendDone {
            send_id: self.send_id,
            done,
        });
    }
}

impl<P: RetryPolicy> IoFrame<UdpSendDone> for ClientUdpSendIoFrame<P> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: UdpSendDone) {
        self.outcome = Some(outcome);
    }
}

impl<P: RetryPolicy> Frame for ClientUdpSendIoFrame<P> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<P: RetryPolicy> Drop for ClientUdpSendIoFrame<P> {
    fn drop(&mut self) {
        self.deliver();
    }
}

// ============================================================================
// Endpoint State & ClientQuicSource<P>
// ============================================================================

struct PendingUdpSend {
    op_id: OpId,
    transmit: H3Transmit,
}

enum QuicCallPhase {
    Connecting {
        handle: ConnectionHandle,
    },
    Active {
        handle: ConnectionHandle,
        quic_conn_id: u64,
        stream_id: u64,
        accounting: BodyAccounting,
        pending_trailers: Option<HeaderList>,
    },
}

struct ActiveQuicCall {
    call: CallState,
    phase: QuicCallPhase,
}

struct QuicState<P: RetryPolicy> {
    family: UdpFamily,
    config: Arc<ClientConfig<P>>,
    counters: Arc<ClientCounters>,
    io: Weak<AsyncIo>,
    coordinator: Weak<ClientCoordinator<P>>,
    udp_sock: Option<OwnedSock>,
    udp_caps: UdpCapabilities,
    gso_disabled: bool,
    core: H3EndpointCore,
    in_flight_rx: Option<OpId>,
    pending_sends: BTreeMap<u64, PendingUdpSend>,
    next_send_id: u64,
    quic_timer: Option<(Instant, Timer)>,
    next_quic_conn_id: u64,
    handle_to_id: BTreeMap<usize, u64>,
    id_to_handle: BTreeMap<u64, ConnectionHandle>,
    pending_connects: BTreeMap<usize, u64>,
    prepared_connects: Vec<(u64, H3Conn)>,
    live_handles: BTreeSet<usize>,
    draining_handles: BTreeSet<usize>,
    streams: BTreeMap<(usize, u64), u64>,
    calls: BTreeMap<u64, ActiveQuicCall>,
    closing: bool,
    stopped: bool,
    exit_notified: bool,
    late_dispatches: Vec<u64>,
    finished: bool,
    events_scratch: Vec<H3EndpointEvent>,
    transmits_scratch: Vec<H3Transmit>,
}

impl<P: RetryPolicy> QuicState<P> {
    fn take_prepared(&mut self, call_id: u64) -> Option<H3Conn> {
        let index = self
            .prepared_connects
            .iter()
            .position(|(id, _)| *id == call_id)?;
        Some(self.prepared_connects.swap_remove(index).1)
    }

    #[inline]
    fn post_coord(&self, event: CoordEvent) {
        if let Some(coord) = self.coordinator.upgrade() {
            coord.post(event);
        }
    }
}

/// Per-UDP-family QUIC / HTTP/3 client `LatticeSource`.
pub(crate) struct ClientQuicSource<P: RetryPolicy> {
    stop_source: Arc<ClientStopSource>,
    stop_notified: AtomicBool,
    closing: AtomicBool,
    frame_seed: AtomicU64,
    state: SourceCell<QuicState<P>>,
    station: Station<Self>,
}

impl<P: RetryPolicy> ClientQuicSource<P> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn bind_and_new(
        family: UdpFamily,
        config: Arc<ClientConfig<P>>,
        counters: Arc<ClientCounters>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        coordinator: Weak<ClientCoordinator<P>>,
        stop_source: Arc<ClientStopSource>,
    ) -> io::Result<Arc<Self>> {
        if config.h3.max_outbound_connections == Some(0) {
            return Err(io::Error::other(H3ConnectError::Capacity(
                H3ConfigError::ConnectionCapacity(0),
            )));
        }
        let timeouts = Timeouts::with_capacity(1).map_err(io::Error::other)?;
        let bind_addr = match family {
            UdpFamily::V4 => config
                .quic_bind_v4
                .unwrap_or_else(|| SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0)),
            UdpFamily::V6 => config
                .quic_bind_v6
                .unwrap_or_else(|| SocketAddr::new(IpAddr::V6(Ipv6Addr::UNSPECIFIED), 0)),
        };
        let opts = UdpSocketOptions {
            dual_stack: false,
            broadcast: false,
            reuse_addr: false,
            recv_buf_bytes: None,
            send_buf_bytes: None,
            dont_fragment: true,
            enable_pktinfo: true,
            enable_ecn: true,
            enable_gro: true,
        };
        let ep_cfg = Arc::new(QuinnEndpointConfig::default());
        let core =
            H3EndpointCore::new(H3Role::Client, ep_cfg, None, config.h3.clone(), false, None)
                .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;
        let (sock, caps) = io.udp_socket_bind(bind_addr, opts)?;

        let gso_disabled = caps.max_gso_segments <= 1;
        let io_weak = Arc::downgrade(io);
        Ok(Arc::new_cyclic(|me: &Weak<Self>| {
            let seed = mix_with_zero_check(me.as_ptr().cast::<()>().addr() as u64);
            Self {
                stop_source,
                stop_notified: AtomicBool::new(false),
                closing: AtomicBool::new(false),
                frame_seed: AtomicU64::new(seed),
                state: SourceCell::new(QuicState {
                    family,
                    config,
                    counters,
                    io: io_weak,
                    coordinator,
                    udp_sock: Some(sock),
                    udp_caps: caps,
                    gso_disabled,
                    core,
                    in_flight_rx: None,
                    pending_sends: BTreeMap::new(),
                    next_send_id: 1,
                    quic_timer: None,
                    next_quic_conn_id: 1,
                    handle_to_id: BTreeMap::new(),
                    id_to_handle: BTreeMap::new(),
                    pending_connects: BTreeMap::new(),
                    prepared_connects: Vec::new(),
                    live_handles: BTreeSet::new(),
                    draining_handles: BTreeSet::new(),
                    streams: BTreeMap::new(),
                    calls: BTreeMap::new(),
                    closing: false,
                    stopped: false,
                    exit_notified: false,
                    late_dispatches: Vec::new(),
                    finished: false,
                    events_scratch: Vec::with_capacity(16),
                    transmits_scratch: Vec::with_capacity(16),
                }),
                station: Station::with_timeouts(me.clone(), clock, timeouts),
            }
        }))
    }

    #[inline]
    pub(crate) fn post(&self, event: QuicEvent) {
        self.station.post(event);
    }

    #[inline]
    pub(crate) fn kick_start(&self) {
        self.station.post(QuicEvent::KickStart);
    }

    #[inline]
    fn notify_stop_done(&self) {
        if !self.stop_notified.swap(true, Ordering::AcqRel) {
            self.stop_source.component_done();
        }
    }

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

impl<P: RetryPolicy> Drive for ClientQuicSource<P> {
    type Event = QuicEvent;

    #[inline]
    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, event: Self::Event) {
        let mut state = self.state.enter();
        match event {
            QuicEvent::KickStart => self.arm_udp_rx(&mut state),
            QuicEvent::PrepareConnect(call_id) => self.on_prepare_connect(&mut state, call_id),
            QuicEvent::DiscardPreparation(call_id) => {
                state.take_prepared(call_id);
            }
            QuicEvent::ConnectAndStart {
                remote,
                sni_host,
                call,
                prepared,
            } => self.on_connect_and_start(&mut state, remote, sni_host, *call, prepared),
            QuicEvent::DispatchStream { quic_conn_id, call } => {
                self.on_dispatch_stream(&mut state, quic_conn_id, *call);
            }
            QuicEvent::CallWake(call_id) => self.on_call_wake(&mut state, call_id),
            QuicEvent::CancelCall { call_id, deadline } => {
                self.on_cancel_call(&mut state, call_id, deadline);
            }
            QuicEvent::ActivationRefused {
                quic_conn_id,
                call_id,
            } => {
                if state.calls.get(&call_id).is_some_and(|active| {
                    matches!(active.phase, QuicCallPhase::Active { quic_conn_id: id, .. } if id == quic_conn_id)
                }) {
                    self.cancel_quic_call(&mut state, call_id, activation_refused_error());
                }
                self.on_close_connection(&mut state, quic_conn_id);
            }
            QuicEvent::CloseConnection(quic_conn_id) => {
                self.on_close_connection(&mut state, quic_conn_id);
            }
            QuicEvent::Stop => self.on_stop(&mut state),
            QuicEvent::Finish(detached_calls) => self.on_finish(&mut state, detached_calls),
            QuicEvent::UdpRecvDone(done) => self.on_udp_recv_done(&mut state, done),
            QuicEvent::UdpSendDone { send_id, done } => {
                self.on_udp_send_done(&mut state, send_id, done);
            }
            QuicEvent::TimeoutFired(generation) => self.on_quic_timeout(&mut state, generation),
        }
        self.maybe_finish(&mut state);
    }
}

impl<P: RetryPolicy> LatticeSource for ClientQuicSource<P> {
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
// QUIC / HTTP/3 Driving Methods
// ============================================================================

impl<P: RetryPolicy> ClientQuicSource<P> {
    pub(crate) fn is_closing(&self) -> bool {
        self.closing.load(Ordering::Acquire)
    }

    fn on_prepare_connect(&self, state: &mut QuicState<P>, call_id: u64) {
        let Some(coord) = state.coordinator.upgrade() else {
            return;
        };
        let result = if state.closing {
            Err(NetError::Connect(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "QUIC endpoint closed",
            )))
        } else {
            state
                .core
                .prepare_outbound(state.prepared_connects.len())
                .map_err(|err| NetError::Connect(io::Error::new(io::ErrorKind::InvalidInput, err)))
                .and_then(|h3| {
                    state
                        .prepared_connects
                        .try_reserve(1)
                        .map_err(|err| NetError::Connect(io::Error::other(err)))?;
                    state.prepared_connects.push((call_id, h3));
                    Ok(())
                })
        };
        coord.post(CoordEvent::QuicConnectPrepared {
            family: state.family,
            call_id,
            result,
        });
    }

    fn on_connect_and_start(
        self: &Arc<Self>,
        state: &mut QuicState<P>,
        remote: SocketAddr,
        sni_host: String,
        call: CallState,
        prepared: bool,
    ) {
        let call_id = call.call_id;
        let preparation = if prepared {
            state.take_prepared(call_id)
        } else {
            None
        };
        if state.exit_notified {
            state.late_dispatches.push(call_id);
        }
        if state.closing {
            let (failure, net_err) = if state.stopped {
                (None, NetError::ClientStopped)
            } else {
                (
                    Some(TransportFailure::Connect),
                    NetError::Connect(io::Error::new(
                        io::ErrorKind::BrokenPipe,
                        "QUIC endpoint closed",
                    )),
                )
            };
            state.post_coord(CoordEvent::QuicConnectFailed {
                family: state.family,
                call_id,
                call: Some(Box::new(call)),
                failure,
                net_err,
            });
            return;
        }
        if call.cancel_handle.is_canceled() {
            state.counters.inc_calls_canceled();
            let draining = self.deliver_terminal(
                call.delivery,
                ClientResponseEvent::Error(NetError::Canceled),
            );
            state.post_coord(CoordEvent::QuicConnectFailed {
                family: state.family,
                call_id,
                call: None,
                failure: None,
                net_err: NetError::Canceled,
            });
            if let Some(d) = draining {
                state.post_coord(CoordEvent::AttachDrainingDelivery {
                    call_id,
                    delivery: d,
                });
            }
            return;
        }

        let Some(quic_tls) = state.config.quic_tls.clone() else {
            state.post_coord(CoordEvent::QuicConnectFailed {
                family: state.family,
                call_id,
                call: Some(Box::new(call)),
                failure: None,
                net_err: NetError::TlsUnavailable("HTTP/3 requires ClientConfig::quic_tls"),
            });
            return;
        };

        let mut quinn_cfg = QuinnClientConfig::new(quic_tls);
        let mut transport = TransportConfig::default();
        if let Ok(idle) = Duration::from_secs(30).try_into() {
            transport.max_idle_timeout(Some(idle));
        }
        quinn_cfg.transport_config(Arc::new(transport));

        let now = self.station.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let h3 = if prepared {
            preparation.ok_or_else(|| {
                NetError::Connect(io::Error::new(
                    io::ErrorKind::BrokenPipe,
                    "QUIC connection preparation unavailable",
                ))
            })
        } else {
            state
                .core
                .prepare_outbound(state.prepared_connects.len())
                .map_err(|err| NetError::Connect(io::Error::new(io::ErrorKind::InvalidInput, err)))
        };
        let handle = match h3.and_then(|h3| {
            state
                .core
                .connect_prepared(
                    now,
                    quinn_cfg,
                    remote,
                    &sni_host,
                    h3,
                    &mut events,
                    &mut transmits,
                )
                .map_err(|err| NetError::Connect(io::Error::new(io::ErrorKind::InvalidInput, err)))
        }) {
            Ok(h) => h,
            Err(err) => {
                state.post_coord(CoordEvent::QuicConnectFailed {
                    family: state.family,
                    call_id,
                    call: Some(Box::new(call)),
                    failure: Some(TransportFailure::Connect),
                    net_err: err,
                });
                return;
            }
        };

        let quic_conn_id = state.next_quic_conn_id;
        state.next_quic_conn_id = state.next_quic_conn_id.wrapping_add(1);
        state.handle_to_id.insert(handle.0, quic_conn_id);
        state.id_to_handle.insert(quic_conn_id, handle);
        state.counters.inc_connections_opened();
        state.pending_connects.insert(handle.0, call_id);
        state.calls.insert(
            call_id,
            ActiveQuicCall {
                call,
                phase: QuicCallPhase::Connecting { handle },
            },
        );
        self.flush_h3_transmits(state, &mut transmits);
        self.process_h3_events(state, &mut events);
        self.sync_h3_timer(state);
    }

    fn on_dispatch_stream(
        self: &Arc<Self>,
        state: &mut QuicState<P>,
        quic_conn_id: u64,
        call: CallState,
    ) {
        if state.exit_notified {
            state.late_dispatches.push(call.call_id);
        }
        let Some(&handle) = state.id_to_handle.get(&quic_conn_id) else {
            state.post_coord(CoordEvent::QuicPreWireBounce {
                family: state.family,
                quic_conn_id,
                call: Box::new(call),
                retire: true,
            });
            return;
        };
        if state.closing
            || state.exit_notified
            || !state.live_handles.contains(&handle.0)
            || state.draining_handles.contains(&handle.0)
        {
            state.post_coord(CoordEvent::QuicPreWireBounce {
                family: state.family,
                quic_conn_id,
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
            state.post_coord(CoordEvent::QuicCallDone {
                family: state.family,
                quic_conn_id,
                call_id,
                draining_delivery: draining,
            });
            return;
        }
        if let Err((returned_call, err)) =
            self.open_h3_stream_local(state, handle, quic_conn_id, call, |_, _| {})
        {
            self.handle_h3_open_error(state, handle, quic_conn_id, returned_call, err);
        }
    }

    fn handle_h3_open_error(
        &self,
        state: &mut QuicState<P>,
        handle: ConnectionHandle,
        quic_conn_id: u64,
        returned_call: Box<CallState>,
        err: H3SendError,
    ) {
        match err {
            H3SendError::ConnectionClosed => {
                state.draining_handles.insert(handle.0);
                state.post_coord(CoordEvent::QuicPreWireBounce {
                    family: state.family,
                    quic_conn_id,
                    call: returned_call,
                    retire: true,
                });
            }
            H3SendError::StreamsExhausted => {
                let active_streams =
                    state.streams.keys().filter(|(h, _)| *h == handle.0).count() as u32;
                let retire = active_streams == 0;
                if retire {
                    state.draining_handles.insert(handle.0);
                } else {
                    state.post_coord(CoordEvent::QuicPeerMaxStreams {
                        family: state.family,
                        quic_conn_id,
                        peer_max: active_streams,
                    });
                }
                state.post_coord(CoordEvent::QuicPreWireBounce {
                    family: state.family,
                    quic_conn_id,
                    call: returned_call,
                    retire,
                });
            }
            H3SendError::LocalStreamCapacity => {
                state.counters.inc_calls_failed();
                let call_id = returned_call.call_id;
                let error = NetError::Io {
                    stage: CallStage::SendHead,
                    error: io::Error::other(err),
                };
                let draining_delivery = self
                    .deliver_terminal(returned_call.delivery, ClientResponseEvent::Error(error));
                state.post_coord(CoordEvent::QuicCallDone {
                    family: state.family,
                    quic_conn_id,
                    call_id,
                    draining_delivery,
                });
            }
            _ => {
                state.post_coord(CoordEvent::QuicCallRestart {
                    family: state.family,
                    quic_conn_id,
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

    fn open_h3_stream_local(
        self: &Arc<Self>,
        state: &mut QuicState<P>,
        handle: ConnectionHandle,
        quic_conn_id: u64,
        mut call: CallState,
        publish_open: impl FnOnce(&QuicState<P>, bool),
    ) -> Result<(), (Box<CallState>, H3SendError)> {
        let call_id = call.call_id;
        let is_streaming = call.method.is_client_streaming();
        let mut request = call.request.clone();
        request.version = Version::Http3;
        if request.scheme.is_none() {
            request.scheme = Some(Scheme::Https);
        }
        let end_head_only = !is_streaming && call.body.is_empty();

        let now = self.station.now();
        let mut ev = Vec::new();
        let mut tx = Vec::new();
        let open_res =
            match state
                .core
                .open_request(handle, now, &request, end_head_only, &mut ev, &mut tx)
            {
                Ok(sid) => {
                    if !is_streaming && !call.body.is_empty() {
                        match state.core.send_data(
                            handle,
                            now,
                            sid,
                            call.body.clone(),
                            true,
                            &mut ev,
                            &mut tx,
                        ) {
                            Ok(()) => Ok(sid),
                            Err(e) => {
                                let _ = state.core.reset_stream(
                                    handle,
                                    now,
                                    sid,
                                    H3ErrorCode::RequestCanceled,
                                    &mut ev,
                                    &mut tx,
                                );
                                Err(e)
                            }
                        }
                    } else {
                        Ok(sid)
                    }
                }
                Err(e) => Err(e),
            };
        let opened = match open_res {
            Ok(stream_id) => {
                call.bytes_committed_to_wire = true;
                state.streams.insert((handle.0, stream_id), call_id);
                state.calls.insert(
                    call_id,
                    ActiveQuicCall {
                        call,
                        phase: QuicCallPhase::Active {
                            handle,
                            quic_conn_id,
                            stream_id,
                            accounting: BodyAccounting::unbounded(),
                            pending_trailers: None,
                        },
                    },
                );
                Ok(())
            }
            Err(err) => Err((Box::new(call), err)),
        };
        // Generated events or a queued reset can finish this call.
        publish_open(state, opened.is_ok());
        self.flush_h3_transmits(state, &mut tx);
        self.process_h3_events(state, &mut ev);
        opened?;

        if is_streaming {
            self.drain_call_outbound(state, call_id);
        }
        self.drive_h3_connection(state, handle);
        Ok(())
    }

    fn on_call_wake(self: &Arc<Self>, state: &mut QuicState<P>, call_id: u64) {
        let Some(canceled) = state
            .calls
            .get(&call_id)
            .map(|c| c.call.cancel_handle.is_canceled())
        else {
            return;
        };
        if canceled {
            self.cancel_quic_call(state, call_id, NetError::Canceled);
            return;
        }
        let credit_info = if let Some(active) = state.calls.get_mut(&call_id) {
            let _ = active.call.delivery.flush_pending();
            if !active.call.delivery.is_backpressured()
                && active.call.deferred_recv_credit_bytes > 0
                && let QuicCallPhase::Active {
                    handle, stream_id, ..
                } = active.phase
            {
                let credit = take(&mut active.call.deferred_recv_credit_bytes);
                Some((handle, stream_id, credit))
            } else {
                None
            }
        } else {
            None
        };
        if let Some((handle, stream_id, credit)) = credit_info {
            let now = self.station.now();
            let mut extra_ev = Vec::new();
            let mut extra_tx = Vec::new();
            state.core.credit_stream_recv(
                handle,
                now,
                stream_id,
                credit,
                &mut extra_ev,
                &mut extra_tx,
            );
            self.flush_h3_transmits(state, &mut extra_tx);
            self.process_h3_events(state, &mut extra_ev);
        }
        self.drain_call_outbound(state, call_id);
    }

    fn on_cancel_call(self: &Arc<Self>, state: &mut QuicState<P>, call_id: u64, deadline: bool) {
        let Some(active) = state.calls.get(&call_id) else {
            return;
        };
        let err = if deadline {
            let stage = match active.phase {
                QuicCallPhase::Connecting { .. } => CallStage::Connect,
                QuicCallPhase::Active { .. } => {
                    if active.call.head_delivered {
                        CallStage::ReceiveBody
                    } else {
                        CallStage::ReceiveHead
                    }
                }
            };
            NetError::DeadlineExceeded(stage)
        } else {
            NetError::Canceled
        };
        self.cancel_quic_call(state, call_id, err);
    }

    fn cancel_quic_call(self: &Arc<Self>, state: &mut QuicState<P>, call_id: u64, err: NetError) {
        let Some(active) = state.calls.remove(&call_id) else {
            return;
        };
        active.call.cancel_handle.cancel();
        let now = self.station.now();

        match active.phase {
            QuicCallPhase::Connecting { handle, .. } => {
                state.pending_connects.remove(&handle.0);
                let mut ev = Vec::new();
                let mut tx = Vec::new();
                state.core.close_connection(
                    handle,
                    now,
                    H3ErrorCode::NoError,
                    Bytes::from_static(b"canceled"),
                    &mut ev,
                    &mut tx,
                );
                self.flush_h3_transmits(state, &mut tx);
                self.process_h3_events(state, &mut ev);
                self.drive_h3_connection(state, handle);
                if matches!(err, NetError::Canceled) {
                    state.counters.inc_calls_canceled();
                } else {
                    state.counters.inc_calls_failed();
                }
                let draining =
                    self.deliver_terminal(active.call.delivery, ClientResponseEvent::Error(err));
                state.post_coord(CoordEvent::QuicConnectFailed {
                    family: state.family,
                    call_id,
                    call: None,
                    failure: None,
                    net_err: NetError::Canceled,
                });
                if let Some(d) = draining {
                    state.post_coord(CoordEvent::AttachDrainingDelivery {
                        call_id,
                        delivery: d,
                    });
                }
            }
            QuicCallPhase::Active {
                handle,
                quic_conn_id,
                stream_id,
                ..
            } => {
                state.streams.remove(&(handle.0, stream_id));
                let mut ev = Vec::new();
                let mut tx = Vec::new();
                let _ = state.core.reset_stream(
                    handle,
                    now,
                    stream_id,
                    H3ErrorCode::RequestCanceled,
                    &mut ev,
                    &mut tx,
                );
                self.flush_h3_transmits(state, &mut tx);
                self.process_h3_events(state, &mut ev);
                self.drive_h3_connection(state, handle);
                if matches!(err, NetError::Canceled) {
                    state.counters.inc_calls_canceled();
                } else {
                    state.counters.inc_calls_failed();
                }
                let draining =
                    self.deliver_terminal(active.call.delivery, ClientResponseEvent::Error(err));
                state.post_coord(CoordEvent::QuicCallDone {
                    family: state.family,
                    quic_conn_id,
                    call_id,
                    draining_delivery: draining,
                });
            }
        }
    }

    fn drain_call_outbound(self: &Arc<Self>, state: &mut QuicState<P>, call_id: u64) {
        let batch_limit = state.config.outbound_drain_batch;
        let mut drained = 0usize;
        let mut cmds = Vec::new();
        {
            let Some(active) = state.calls.get_mut(&call_id) else {
                return;
            };
            if !matches!(active.phase, QuicCallPhase::Active { .. }) {
                return;
            }
            let Some(rx) = active.call.outbound_rx.as_mut() else {
                return;
            };
            while drained < batch_limit {
                let Some(cmd) = rx.poll() else {
                    break;
                };
                if let OutboundCmd::SendPieces { pieces, .. } = &cmd
                    && let Some(budget) = &active.call.byte_budget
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

        let mut drive_handle: Option<ConnectionHandle> = None;
        for cmd in cmds {
            let (handle, stream_id) = match state.calls.get_mut(&call_id) {
                Some(active) => match active.phase {
                    QuicCallPhase::Active {
                        handle, stream_id, ..
                    } => {
                        if matches!(
                            cmd,
                            OutboundCmd::SendPieces { .. } | OutboundCmd::SendTrailers { .. }
                        ) {
                            active.call.body_replayable = false;
                        }
                        (handle, stream_id)
                    }
                    QuicCallPhase::Connecting { .. } => break,
                },
                None => break,
            };

            let now = self.station.now();
            match cmd {
                OutboundCmd::SendPieces { pieces, .. } => {
                    let mut ev = Vec::new();
                    let mut tx = Vec::new();
                    let _ = state
                        .core
                        .send_data(handle, now, stream_id, pieces, false, &mut ev, &mut tx);
                    self.flush_h3_transmits(state, &mut tx);
                    self.process_h3_events(state, &mut ev);
                    drive_handle = Some(handle);
                }
                OutboundCmd::SendTrailers { trailers, .. } => {
                    let mut ev = Vec::new();
                    let mut tx = Vec::new();
                    let _ = state
                        .core
                        .send_trailers(handle, now, stream_id, &trailers, &mut ev, &mut tx);
                    self.flush_h3_transmits(state, &mut tx);
                    self.process_h3_events(state, &mut ev);
                    drive_handle = Some(handle);
                }
                OutboundCmd::Complete { .. } => {
                    let mut ev = Vec::new();
                    let mut tx = Vec::new();
                    let _ = state.core.send_data(
                        handle,
                        now,
                        stream_id,
                        PieceChain::empty(),
                        true,
                        &mut ev,
                        &mut tx,
                    );
                    self.flush_h3_transmits(state, &mut tx);
                    self.process_h3_events(state, &mut ev);
                    drive_handle = Some(handle);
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
                    self.cancel_quic_call(state, call_id, net_err);
                    return;
                }
                OutboundCmd::Respond { .. }
                | OutboundCmd::OpenStream { .. }
                | OutboundCmd::CloseConnection { .. }
                | OutboundCmd::AbortConnection { .. }
                | OutboundCmd::SendError { .. } => {}
            }
        }

        if let Some(h) = drive_handle {
            self.drive_h3_connection(state, h);
        }
        if drained == batch_limit {
            self.station.post(QuicEvent::CallWake(call_id));
        }
    }

    fn on_close_connection(self: &Arc<Self>, state: &mut QuicState<P>, quic_conn_id: u64) {
        let Some(&handle) = state.id_to_handle.get(&quic_conn_id) else {
            return;
        };
        state.live_handles.remove(&handle.0);
        state.draining_handles.remove(&handle.0);
        let now = self.station.now();
        let mut ev = Vec::new();
        let mut tx = Vec::new();
        state.core.close_connection(
            handle,
            now,
            H3ErrorCode::NoError,
            Bytes::from_static(b"evicted"),
            &mut ev,
            &mut tx,
        );
        self.flush_h3_transmits(state, &mut tx);
        self.process_h3_events(state, &mut ev);
        self.drive_h3_connection(state, handle);
    }

    fn drive_h3_connection(self: &Arc<Self>, state: &mut QuicState<P>, handle: ConnectionHandle) {
        let now = self.station.now();
        let mut events = take(&mut state.events_scratch);
        let mut transmits = take(&mut state.transmits_scratch);
        events.clear();
        transmits.clear();
        let max_gso = if state.gso_disabled {
            1
        } else {
            usize::from(state.udp_caps.max_gso_segments.max(1))
        };
        state
            .core
            .drive_connection(handle, now, max_gso, &mut events, &mut transmits);
        self.flush_h3_transmits(state, &mut transmits);
        self.process_h3_events(state, &mut events);
        state.events_scratch = events;
        state.transmits_scratch = transmits;
        self.sync_h3_timer(state);
    }

    fn arm_udp_rx(self: &Arc<Self>, state: &mut QuicState<P>) {
        if state.closing || state.in_flight_rx.is_some() {
            return;
        }
        let Some(io) = state.io.upgrade() else {
            return;
        };
        let Some(sock) = state.udp_sock.as_ref() else {
            return;
        };
        let buf = IoBuf {
            bytes: vec![0u8; UDP_RECV_BUF_BYTES],
            filled: 0,
        };
        let frame = ClientUdpRecvIoFrame::new(self);
        match io.recv_udp_frame_with(raw_sock(sock), buf, OpOptions { limit: None }, frame) {
            Ok(op_id) => {
                state.in_flight_rx = Some(op_id);
            }
            Err(mut refused) => {
                refused.then.disarm();
                self.abort_endpoint(
                    state,
                    NetError::Io {
                        stage: CallStage::ReceiveHead,
                        error: refused.error,
                    },
                );
            }
        }
    }

    fn on_udp_recv_done(self: &Arc<Self>, state: &mut QuicState<P>, done: UdpRecvDone) {
        state.in_flight_rx = None;
        if state.closing {
            return;
        }

        if let Ok(meta) = done.result {
            let n = meta.bytes_received;
            if n > 0 {
                let now = self.station.now();
                let stride = usize::from(meta.gro_stride);
                let ecn = meta.ecn.map(io_to_quic_ecn);
                let bytes = &done.buf.bytes[..n];
                let mut events = take(&mut state.events_scratch);
                let mut transmits = take(&mut state.transmits_scratch);
                events.clear();
                transmits.clear();
                let max_gso = if state.gso_disabled {
                    1
                } else {
                    usize::from(state.udp_caps.max_gso_segments.max(1))
                };
                if stride > 0 && stride < n {
                    let mut offset = 0usize;
                    while offset < n {
                        let end = (offset + stride).min(n);
                        let mut bm = BytesMut::with_capacity(end - offset);
                        bm.extend_from_slice(&bytes[offset..end]);
                        state.core.handle_datagram(
                            now,
                            meta.peer,
                            meta.local_ip,
                            ecn,
                            bm,
                            &mut events,
                            &mut transmits,
                        );
                        offset = end;
                    }
                } else {
                    let mut bm = BytesMut::with_capacity(n);
                    bm.extend_from_slice(bytes);
                    state.core.handle_datagram(
                        now,
                        meta.peer,
                        meta.local_ip,
                        ecn,
                        bm,
                        &mut events,
                        &mut transmits,
                    );
                }
                state.core.poll_transmits(now, max_gso, &mut transmits);
                self.flush_h3_transmits(state, &mut transmits);
                self.process_h3_events(state, &mut events);
                state.events_scratch = events;
                state.transmits_scratch = transmits;
                self.sync_h3_timer(state);
            }
        }
        self.arm_udp_rx(state);
    }

    fn on_udp_send_done(
        self: &Arc<Self>,
        state: &mut QuicState<P>,
        send_id: u64,
        done: UdpSendDone,
    ) {
        let pending = state.pending_sends.remove(&send_id);
        if let Some(pending) = pending
            && let Err(err) = done.result
            && UdpGsoRejected::is(&err)
            && !state.closing
        {
            state.gso_disabled = true;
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
                self.submit_single_h3_transmit(state, single);
                offset = end;
            }
        }
    }

    fn on_quic_timeout(self: &Arc<Self>, state: &mut QuicState<P>, generation: u64) {
        if state
            .quic_timer
            .is_none_or(|(_, live)| live.generation != generation)
        {
            return;
        }
        state.quic_timer = None;
        if state.closing {
            return;
        }
        let now = self.station.now();
        let mut events = take(&mut state.events_scratch);
        let mut transmits = take(&mut state.transmits_scratch);
        events.clear();
        transmits.clear();
        state.core.handle_timeouts(now, &mut events, &mut transmits);
        self.flush_h3_transmits(state, &mut transmits);
        self.process_h3_events(state, &mut events);
        state.events_scratch = events;
        state.transmits_scratch = transmits;
        self.sync_h3_timer(state);
    }

    fn flush_h3_transmits(
        self: &Arc<Self>,
        state: &mut QuicState<P>,
        transmits: &mut Vec<H3Transmit>,
    ) {
        for tx in transmits.drain(..) {
            if tx.payload.is_empty() {
                continue;
            }
            if state.gso_disabled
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
                    self.submit_single_h3_transmit(state, single);
                    offset = end;
                }
            } else {
                self.submit_single_h3_transmit(state, tx);
            }
        }
    }

    fn submit_single_h3_transmit(self: &Arc<Self>, state: &mut QuicState<P>, tx: H3Transmit) {
        if state.closing {
            return;
        }
        let Some(io) = state.io.upgrade() else {
            return;
        };
        let Some(sock) = state.udp_sock.as_ref() else {
            return;
        };
        let gso_stride = if !state.gso_disabled && state.udp_caps.max_gso_segments > 1 {
            tx.segment_size
                .filter(|&s| s > 0 && tx.payload.len() > s)
                .and_then(|s| u16::try_from(s).ok())
                .and_then(NonZeroU16::new)
        } else {
            None
        };
        let send_id = state.next_send_id;
        state.next_send_id = state.next_send_id.wrapping_add(1);
        let bytes = tx.payload.to_vec();
        let filled = bytes.len();
        let meta = UdpSendMeta {
            peer: tx.destination,
            local_ip: tx.src_ip,
            ecn: tx.ecn.map(quic_to_io_ecn),
            gso_stride,
        };
        let frame = ClientUdpSendIoFrame::new(self, send_id);
        match io.send_udp_frame_with(
            raw_sock(sock),
            IoBuf { bytes, filled },
            meta,
            OpOptions { limit: None },
            frame,
        ) {
            Ok(op_id) => {
                state.pending_sends.insert(
                    send_id,
                    PendingUdpSend {
                        op_id,
                        transmit: tx,
                    },
                );
            }
            Err(mut refused) => {
                refused.then.disarm();
            }
        }
    }

    fn cancel_quic_timer(&self, state: &mut QuicState<P>) {
        if let Some((_, timer)) = state.quic_timer.take() {
            self.station.cancel(timer);
        }
    }

    fn sync_h3_timer(&self, state: &mut QuicState<P>) {
        if state.closing {
            self.cancel_quic_timer(state);
            return;
        }
        match (state.core.next_timeout(), state.quic_timer) {
            (None, _) => self.cancel_quic_timer(state),
            (Some(deadline), Some((armed, _))) if deadline >= armed => {}
            (Some(deadline), _) => {
                self.cancel_quic_timer(state);
                match self.station.arm_reserved(deadline, QuicEvent::TimeoutFired) {
                    Ok(timer) => state.quic_timer = Some((deadline, timer)),
                    Err(_) => self.abort_endpoint(state, NetError::TimerCapacity),
                }
            }
        }
    }

    fn process_h3_events(
        self: &Arc<Self>,
        state: &mut QuicState<P>,
        events: &mut Vec<H3EndpointEvent>,
    ) {
        for ev in events.drain(..) {
            match ev {
                H3EndpointEvent::Connected { handle } => {
                    let Some(call_id) = state.pending_connects.remove(&handle.0) else {
                        continue;
                    };
                    let Some(active) = state.calls.remove(&call_id) else {
                        continue;
                    };
                    let Some(&quic_conn_id) = state.handle_to_id.get(&handle.0) else {
                        continue;
                    };
                    state.live_handles.insert(handle.0);
                    if let Err((returned_call, err)) = self.open_h3_stream_local(
                        state,
                        handle,
                        quic_conn_id,
                        active.call,
                        |state, stream_opened| {
                            state.post_coord(CoordEvent::QuicConnActivated {
                                family: state.family,
                                quic_conn_id,
                                call_id,
                                stream_opened,
                            });
                        },
                    ) {
                        self.handle_h3_open_error(state, handle, quic_conn_id, returned_call, err);
                    }
                }
                H3EndpointEvent::ConnectionLost { handle, .. }
                | H3EndpointEvent::ConnectionDrained { handle } => {
                    self.abort_h3_connection(state, handle);
                }
                H3EndpointEvent::H3 { handle, event } => {
                    self.handle_h3_event(state, handle, event);
                }
            }
        }
    }

    fn handle_h3_event(
        self: &Arc<Self>,
        state: &mut QuicState<P>,
        handle: ConnectionHandle,
        event: H3Event,
    ) {
        match event {
            H3Event::RemoteSettings(_)
            | H3Event::RequestHeaders { .. }
            | H3Event::SendStopped { .. } => {}
            H3Event::InterimResponse { stream_id, head } => {
                let Some(&call_id) = state.streams.get(&(handle.0, stream_id)) else {
                    return;
                };
                let over = {
                    let Some(active) = state.calls.get_mut(&call_id) else {
                        return;
                    };
                    active.call.interim_seen += 1;
                    if active.call.interim_seen > state.config.max_interim_responses {
                        Some(NetError::TooManyInterimResponses {
                            max: state.config.max_interim_responses,
                        })
                    } else {
                        active
                            .call
                            .delivery
                            .deliver(ClientResponseEvent::InterimHead(head), self.station.ready());
                        None
                    }
                };
                if let Some(net_err) = over {
                    self.reset_and_fail_h3_stream(
                        state,
                        handle,
                        stream_id,
                        call_id,
                        H3ErrorCode::RequestCanceled,
                        net_err,
                    );
                }
            }
            H3Event::ResponseHeaders { stream_id, head } => {
                let Some(&call_id) = state.streams.get(&(handle.0, stream_id)) else {
                    return;
                };

                // 1. Redirect check.
                let redirect_step = match state.calls.get(&call_id) {
                    Some(a) => evaluate_redirect_for_call(&state.config.redirect, &a.call, &head),
                    None => return,
                };
                match redirect_step {
                    RedirectStep::NotRedirect => {}
                    RedirectStep::Follow {
                        next_request,
                        keep_body,
                    } => {
                        self.restart_h3_stream(
                            state,
                            handle,
                            stream_id,
                            call_id,
                            true,
                            CallRestartAction::Redirect {
                                next_request,
                                keep_body,
                            },
                        );
                        return;
                    }
                    RedirectStep::Failed(err) => {
                        self.reset_and_fail_h3_stream(
                            state,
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
                let now = self.station.now();
                let retry_step = match state.calls.get_mut(&call_id) {
                    Some(a) => evaluate_response_retry_for_call(
                        &state.config.retry_policy,
                        &mut a.call,
                        &head,
                        now,
                    ),
                    None => return,
                };
                match retry_step {
                    ResponseRetryStep::Deliver => {}
                    ResponseRetryStep::Retry { delay } => {
                        self.restart_h3_stream(
                            state,
                            handle,
                            stream_id,
                            call_id,
                            true,
                            CallRestartAction::RetryAfterDelay(delay),
                        );
                        return;
                    }
                    ResponseRetryStep::Failed(err) => {
                        self.reset_and_fail_h3_stream(
                            state,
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
                let (range_req, range_fb, strict_overrun) = match state.calls.get(&call_id) {
                    Some(a) => (
                        a.call.options.range,
                        a.call.options.range_fallback,
                        a.call.options.strict_framing_overrun,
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
                        self.reset_and_fail_h3_stream(
                            state,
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

                if let Some(active) = state.calls.get_mut(&call_id) {
                    if let QuicCallPhase::Active {
                        accounting: acc, ..
                    } = &mut active.phase
                    {
                        *acc = accounting;
                    }
                    active.call.head_delivered = true;
                    active.call.delivery.deliver(
                        ClientResponseEvent::Head {
                            head,
                            range_outcome,
                        },
                        self.station.ready(),
                    );
                }
            }
            H3Event::Data { stream_id, data } => {
                let data_len = data.len();
                let Some(&call_id) = state.streams.get(&(handle.0, stream_id)) else {
                    if data_len > 0 {
                        let now = self.station.now();
                        let mut extra_ev = Vec::new();
                        let mut extra_tx = Vec::new();
                        state.core.credit_stream_recv(
                            handle,
                            now,
                            stream_id,
                            data_len,
                            &mut extra_ev,
                            &mut extra_tx,
                        );
                        self.flush_h3_transmits(state, &mut extra_tx);
                        self.process_h3_events(state, &mut extra_ev);
                    }
                    return;
                };
                let rec = match state.calls.get_mut(&call_id) {
                    Some(active) => match &mut active.phase {
                        QuicCallPhase::Active { accounting, .. } => {
                            accounting.record_bytes(data_len as u64)
                        }
                        QuicCallPhase::Connecting { .. } => return,
                    },
                    None => return,
                };
                if let Err(err) = rec {
                    self.reset_and_fail_h3_stream(
                        state,
                        handle,
                        stream_id,
                        call_id,
                        H3ErrorCode::MessageError,
                        NetError::BodyAccounting(err),
                    );
                    return;
                }
                let defer_credit = if data_len > 0
                    && let Some(active) = state.calls.get_mut(&call_id)
                {
                    active.call.delivery.deliver(
                        ClientResponseEvent::Pieces(PieceChain::single(data)),
                        self.station.ready(),
                    );
                    if active.call.delivery.is_backpressured() {
                        active.call.deferred_recv_credit_bytes = active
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
                if data_len > 0 && !defer_credit {
                    let now = self.station.now();
                    let mut extra_ev = Vec::new();
                    let mut extra_tx = Vec::new();
                    state.core.credit_stream_recv(
                        handle,
                        now,
                        stream_id,
                        data_len,
                        &mut extra_ev,
                        &mut extra_tx,
                    );
                    self.flush_h3_transmits(state, &mut extra_tx);
                    self.process_h3_events(state, &mut extra_ev);
                }
            }
            H3Event::Trailers {
                stream_id,
                trailers,
            } => {
                if let Some(&call_id) = state.streams.get(&(handle.0, stream_id))
                    && let Some(active) = state.calls.get_mut(&call_id)
                    && let QuicCallPhase::Active {
                        pending_trailers, ..
                    } = &mut active.phase
                {
                    *pending_trailers = Some(trailers);
                }
            }
            H3Event::StreamFinished { stream_id } => {
                let Some(call_id) = state.streams.remove(&(handle.0, stream_id)) else {
                    return;
                };
                let Some(active) = state.calls.remove(&call_id) else {
                    return;
                };
                let QuicCallPhase::Active {
                    quic_conn_id,
                    accounting,
                    pending_trailers,
                    ..
                } = active.phase
                else {
                    return;
                };
                let draining = if let Err(err) = accounting.finish_eof() {
                    state.counters.inc_calls_failed();
                    self.deliver_terminal(
                        active.call.delivery,
                        ClientResponseEvent::Error(NetError::BodyAccounting(err)),
                    )
                } else {
                    state.counters.inc_calls_completed();
                    self.deliver_terminal(
                        active.call.delivery,
                        ClientResponseEvent::Complete {
                            trailers: pending_trailers,
                        },
                    )
                };
                state.post_coord(CoordEvent::QuicCallDone {
                    family: state.family,
                    quic_conn_id,
                    call_id,
                    draining_delivery: draining,
                });
            }
            H3Event::StreamReset {
                stream_id,
                error,
                guaranteed_unprocessed,
                ..
            } => {
                let Some(call_id) = state.streams.remove(&(handle.0, stream_id)) else {
                    return;
                };
                let Some(active) = state.calls.remove(&call_id) else {
                    return;
                };
                let QuicCallPhase::Active { quic_conn_id, .. } = active.phase else {
                    return;
                };
                if active.call.head_delivered {
                    state.counters.inc_calls_failed();
                    let draining = self.deliver_terminal(
                        active.call.delivery,
                        ClientResponseEvent::Error(NetError::Protocol {
                            stage: CallStage::ReceiveBody,
                            error,
                        }),
                    );
                    state.post_coord(CoordEvent::QuicCallDone {
                        family: state.family,
                        quic_conn_id,
                        call_id,
                        draining_delivery: draining,
                    });
                } else {
                    state.post_coord(CoordEvent::QuicCallRestart {
                        family: state.family,
                        quic_conn_id,
                        call: Box::new(active.call),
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
            H3Event::GoAway { id } => {
                state.draining_handles.insert(handle.0);
                if let Some(&quic_conn_id) = state.handle_to_id.get(&handle.0) {
                    state.post_coord(CoordEvent::QuicConnRetire {
                        family: state.family,
                        quic_conn_id,
                    });
                }
                let unprocessed: Vec<(u64, u64)> = state
                    .streams
                    .iter()
                    .filter(|&(&(h, sid), _)| h == handle.0 && sid >= id)
                    .map(|(&(_, sid), &cid)| (sid, cid))
                    .collect();
                for (sid, cid) in unprocessed {
                    state.streams.remove(&(handle.0, sid));
                    if let Some(active) = state.calls.remove(&cid)
                        && let QuicCallPhase::Active { quic_conn_id, .. } = active.phase
                    {
                        state.post_coord(CoordEvent::QuicCallRestart {
                            family: state.family,
                            quic_conn_id,
                            call: Box::new(active.call),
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
            H3Event::ConnectionClosed { .. } => {
                self.abort_h3_connection(state, handle);
            }
        }
    }

    fn restart_h3_stream(
        self: &Arc<Self>,
        state: &mut QuicState<P>,
        handle: ConnectionHandle,
        stream_id: u64,
        call_id: u64,
        send_reset: bool,
        action: CallRestartAction,
    ) {
        state.streams.remove(&(handle.0, stream_id));
        let Some(active) = state.calls.remove(&call_id) else {
            return;
        };
        let QuicCallPhase::Active { quic_conn_id, .. } = active.phase else {
            return;
        };
        if send_reset {
            let now = self.station.now();
            let mut ev = Vec::new();
            let mut tx = Vec::new();
            let _ = state.core.reset_stream(
                handle,
                now,
                stream_id,
                H3ErrorCode::RequestCanceled,
                &mut ev,
                &mut tx,
            );
            self.flush_h3_transmits(state, &mut tx);
            self.process_h3_events(state, &mut ev);
            self.drive_h3_connection(state, handle);
        }
        state.post_coord(CoordEvent::QuicCallRestart {
            family: state.family,
            quic_conn_id,
            call: Box::new(active.call),
            action,
        });
    }

    fn reset_and_fail_h3_stream(
        self: &Arc<Self>,
        state: &mut QuicState<P>,
        handle: ConnectionHandle,
        stream_id: u64,
        call_id: u64,
        code: H3ErrorCode,
        err: NetError,
    ) {
        state.streams.remove(&(handle.0, stream_id));
        let Some(active) = state.calls.remove(&call_id) else {
            return;
        };
        let QuicCallPhase::Active { quic_conn_id, .. } = active.phase else {
            return;
        };
        let now = self.station.now();
        let mut ev = Vec::new();
        let mut tx = Vec::new();
        let _ = state
            .core
            .reset_stream(handle, now, stream_id, code, &mut ev, &mut tx);
        self.flush_h3_transmits(state, &mut tx);
        self.process_h3_events(state, &mut ev);
        self.drive_h3_connection(state, handle);
        if matches!(err, NetError::Canceled) {
            state.counters.inc_calls_canceled();
        } else {
            state.counters.inc_calls_failed();
        }
        let draining = self.deliver_terminal(active.call.delivery, ClientResponseEvent::Error(err));
        state.post_coord(CoordEvent::QuicCallDone {
            family: state.family,
            quic_conn_id,
            call_id,
            draining_delivery: draining,
        });
    }

    fn abort_h3_connection(self: &Arc<Self>, state: &mut QuicState<P>, handle: ConnectionHandle) {
        state.live_handles.remove(&handle.0);
        state.draining_handles.remove(&handle.0);
        let quic_conn_id = state.handle_to_id.remove(&handle.0);
        if let Some(id) = quic_conn_id {
            state.id_to_handle.remove(&id);
        }

        if let Some(cid) = state.pending_connects.remove(&handle.0)
            && let Some(active) = state.calls.remove(&cid)
        {
            state.post_coord(CoordEvent::QuicConnectFailed {
                family: state.family,
                call_id: cid,
                call: Some(Box::new(active.call)),
                failure: Some(TransportFailure::Connect),
                net_err: NetError::PeerClosed(CallStage::Connect),
            });
        }

        if let Some(id) = quic_conn_id {
            state.post_coord(CoordEvent::QuicConnRetire {
                family: state.family,
                quic_conn_id: id,
            });
        }

        let keys: Vec<(usize, u64)> = state
            .streams
            .keys()
            .copied()
            .filter(|(h, _)| *h == handle.0)
            .collect();
        for k in keys {
            if let Some(cid) = state.streams.remove(&k)
                && let Some(active) = state.calls.remove(&cid)
                && let QuicCallPhase::Active {
                    quic_conn_id: call_conn_id,
                    ..
                } = active.phase
            {
                if active.call.head_delivered {
                    state.counters.inc_calls_failed();
                    let draining = self.deliver_terminal(
                        active.call.delivery,
                        ClientResponseEvent::Error(NetError::PeerClosed(CallStage::ReceiveBody)),
                    );
                    state.post_coord(CoordEvent::QuicCallDone {
                        family: state.family,
                        quic_conn_id: call_conn_id,
                        call_id: cid,
                        draining_delivery: draining,
                    });
                } else {
                    state.post_coord(CoordEvent::QuicCallRestart {
                        family: state.family,
                        quic_conn_id: call_conn_id,
                        call: Box::new(active.call),
                        action: CallRestartAction::TransportFailure {
                            stage: RetryCallStage::ReceiveHead,
                            guaranteed_unprocessed: false,
                            failure: TransportFailure::PeerClosed,
                            net_err: NetError::PeerClosed(CallStage::ReceiveHead),
                        },
                    });
                }
            }
        }
    }

    fn abort_endpoint(&self, state: &mut QuicState<P>, err: NetError) {
        if state.closing {
            return;
        }
        self.closing.store(true, Ordering::Release);
        state.closing = true;
        state.prepared_connects.clear();
        self.cancel_quic_timer(state);

        let calls: Vec<ActiveQuicCall> = take(&mut state.calls).into_values().collect();
        let retired_ids: Vec<u64> = take(&mut state.id_to_handle).into_keys().collect();
        state.handle_to_id.clear();
        state.pending_connects.clear();
        state.streams.clear();
        state.live_handles.clear();
        state.draining_handles.clear();

        for quic_conn_id in retired_ids {
            state.post_coord(CoordEvent::QuicConnRetire {
                family: state.family,
                quic_conn_id,
            });
        }

        let mut primary_err = Some(err);
        let mut iter = calls.into_iter().peekable();
        while let Some(active) = iter.next() {
            active.call.cancel_handle.cancel();
            state.counters.inc_calls_failed();
            let call_id = active.call.call_id;
            let stage = match active.phase {
                QuicCallPhase::Connecting { .. } => CallStage::Connect,
                QuicCallPhase::Active { .. } => CallStage::ReceiveHead,
            };
            let call_err = if iter.peek().is_none() {
                primary_err.take().unwrap_or(NetError::ClientStopped)
            } else if let Some(ref e) = primary_err {
                clone_net_error_lossy(e, stage)
            } else {
                NetError::ClientStopped
            };
            let coord_err = clone_net_error_lossy(&call_err, stage);
            let draining =
                self.deliver_terminal(active.call.delivery, ClientResponseEvent::Error(call_err));
            match active.phase {
                QuicCallPhase::Connecting { .. } => {
                    state.post_coord(CoordEvent::QuicConnectFailed {
                        family: state.family,
                        call_id,
                        call: None,
                        failure: None,
                        net_err: coord_err,
                    });
                    if let Some(d) = draining {
                        state.post_coord(CoordEvent::AttachDrainingDelivery {
                            call_id,
                            delivery: d,
                        });
                    }
                }
                QuicCallPhase::Active { quic_conn_id, .. } => {
                    state.post_coord(CoordEvent::QuicCallDone {
                        family: state.family,
                        quic_conn_id,
                        call_id,
                        draining_delivery: draining,
                    });
                }
            }
        }

        if let Some(io) = state.io.upgrade() {
            if let Some(op) = state.in_flight_rx {
                io.cancel(op);
            }
            for pending in state.pending_sends.values() {
                io.cancel(pending.op_id);
            }
        }
    }

    fn on_stop(self: &Arc<Self>, state: &mut QuicState<P>) {
        state.stopped = true;
        self.abort_endpoint(state, NetError::ClientStopped);
    }

    fn maybe_finish(&self, state: &mut QuicState<P>) {
        if state.finished || state.exit_notified || !state.closing {
            return;
        }
        if state.in_flight_rx.is_some() || !state.pending_sends.is_empty() {
            return;
        }
        self.cancel_quic_timer(state);
        state.exit_notified = true;
        if let Some(sock) = state.udp_sock.take() {
            if let Some(io) = state.io.upgrade() {
                io.forget_socket(raw_sock(&sock));
            }
            drop(sock);
        }
        if let Some(coord) = state.coordinator.upgrade() {
            // Keep the endpoint attached until the coordinator removes it and replies with
            // `QuicEvent::Finish`, so any late dispatch bounces cleanly instead of hanging.
            coord.post(CoordEvent::QuicEndpointExited {
                family: state.family,
            });
        } else {
            state.finished = true;
            self.station.finish();
            if self.station.is_complete() {
                self.notify_stop_done();
            }
        }
    }

    fn on_finish(&self, state: &mut QuicState<P>, mut detached_calls: Vec<u64>) {
        if state.finished {
            return;
        }
        self.cancel_quic_timer(state);
        state.finished = true;
        // Returned dispatches can already be owned by a retry when this acknowledgment arrives.
        state.late_dispatches.sort_unstable();
        detached_calls.retain(|id| state.late_dispatches.binary_search(id).is_err());
        state.late_dispatches.clear();
        state.post_coord(CoordEvent::QuicFinishAck(detached_calls));
        self.station.finish();
        if self.station.is_complete() {
            self.notify_stop_done();
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/client/h3.rs"]
pub(super) mod tests;
