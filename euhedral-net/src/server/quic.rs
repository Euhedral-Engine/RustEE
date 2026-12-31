//! QUIC / HTTP/3 endpoint `LatticeSource` (`QuicEndpointSource<H>`) wrapping
//! [`H3EndpointCore`] over `AsyncIo` UDP sockets with GRO receive splitting, GSO batch send with
//! automatic `UdpGsoRejected` fallback, demand-driven `RecvStream` credit, and a single shared
//! endpoint timer multiplexed via `IndexedHeap<Instant>`.

use euhedral_data_structures::sync::Callback;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::io;
use std::mem::take;
use std::net::SocketAddr;
use std::num::{NonZeroU16, NonZeroU32, NonZeroUsize};
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use bytes::{Bytes, BytesMut};
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, FrameSink, KeySlot, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::impls::FrameManager;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, QueuedBatch, Single};
use euhedral_graph::clock::Clock;
use euhedral_hashing::hasher_api::mix_with_zero_check;
use euhedral_io::{
    AsyncIo, Cancelled, EcnCodepoint as IoEcn, IoBuf, IoFrame, OpId, OpOptions, OwnedSock, RawSock,
    UdpCapabilities, UdpGsoRejected, UdpRecvDone, UdpSendDone, UdpSendMeta, UdpSocketOptions,
};
use quinn_proto::{
    ConnectionHandle, EcnCodepoint as QuicEcn, EndpointConfig as QuinnEndpointConfig,
    ServerConfig as QuinnServerConfig, TransportConfig,
};

use super::conn::open_stream_slot;
use crate::error::{
    ErrorReply, ErrorReplyContext, ServerErrorOrigin, StreamAbortReason, invoke_error_formatter,
};
use crate::frame::{
    CancelHandle, CommunicationMethod, ControlEvent, DrainHandle, HttpFrame, HttpFrameDispatch,
    HttpService, OutboundCmd, PeerEofHandle, RouteDecision, ServerInbound, ServerResponder,
    ShardWake, StreamCredit, StreamSourceHandle, StreamToken, StreamTxBudget, checkout_http_frame,
};
use crate::message::{KnownHeader, RequestHead, ResponseHead, Version};
use crate::piece::PieceChain;
use crate::proto::h3::frame::H3ErrorCode;
use crate::proto::h3::{H3EndpointCore, H3EndpointEvent, H3Event, H3Role, H3Transmit};
use crate::station::{ReadyQueue, WeakReadySink};
use crate::stream_state::StateSlot;
use crate::timeouts::{Timeouts, Timer};
use crate::tls::TlsServerConfig;

use super::{HttpServerConfig, HttpServerCounters, StopBarrier, StopPolicy};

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

fn build_quinn_server_config(tls_cfg: &TlsServerConfig) -> io::Result<Arc<QuinnServerConfig>> {
    let quic_crypto = tls_cfg.quic_server_config().ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidInput, "TLS config lacks TLS 1.3 QUIC")
    })?;
    let mut cfg = QuinnServerConfig::with_crypto(quic_crypto);
    let mut transport = TransportConfig::default();
    if let Ok(idle) = Duration::from_secs(30).try_into() {
        transport.max_idle_timeout(Some(idle));
    }
    cfg.transport_config(Arc::new(transport));
    Ok(Arc::new(cfg))
}

#[derive(Debug)]
struct QuicWakeImpl {
    events_pending: Arc<AtomicU64>,
}

impl ShardWake for QuicWakeImpl {
    #[inline]
    fn wake(&self) {
        self.events_pending.fetch_add(1, Ordering::Release);
    }
}

pub(crate) enum QuicControl {
    Start,
    ReloadTls(Arc<TlsServerConfig>),
    DrainOrStop(StopPolicy),
    EscalateNow,
    UdpRecvDone(UdpRecvDone),
    UdpSendDone { send_id: u64, done: UdpSendDone },
}

// ============================================================================
// Zero-closure UDP IoFrames
// ============================================================================

struct QuicUdpRecvFrame<H: HttpService> {
    owner: Arc<QuicEndpointSource<H>>,
    outcome: Option<UdpRecvDone>,
    delivered: bool,
}

impl<H: HttpService> QuicUdpRecvFrame<H> {
    fn new(owner: &Arc<QuicEndpointSource<H>>) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4833_5544_5052_5801);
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
        self.owner.post_control(QuicControl::UdpRecvDone(done));
    }
}

impl<H: HttpService> IoFrame<UdpRecvDone> for QuicUdpRecvFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: UdpRecvDone) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for QuicUdpRecvFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for QuicUdpRecvFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

struct QuicUdpSendFrame<H: HttpService> {
    owner: Arc<QuicEndpointSource<H>>,
    send_id: u64,
    outcome: Option<UdpSendDone>,
    delivered: bool,
}

impl<H: HttpService> QuicUdpSendFrame<H> {
    fn new(owner: &Arc<QuicEndpointSource<H>>, send_id: u64) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x4833_5544_5054_5802);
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
        self.owner.post_control(QuicControl::UdpSendDone {
            send_id: self.send_id,
            done,
        });
    }
}

impl<H: HttpService> IoFrame<UdpSendDone> for QuicUdpSendFrame<H> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: UdpSendDone) {
        self.outcome = Some(outcome);
    }
}

impl<H: HttpService> Frame for QuicUdpSendFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<H: HttpService> Drop for QuicUdpSendFrame<H> {
    fn drop(&mut self) {
        self.deliver();
    }
}

/// A timeout of the endpoint; the number is the generation the endpoint armed it with.
#[derive(Clone, Copy)]
enum QuicTimer {
    Endpoint(u64),
    GoAwayGrace(u64),
    DrainLimit(u64),
}

// ============================================================================
// Per-Stream & Endpoint State
// ============================================================================

struct H3ActiveStream {
    token: StreamToken,
    handle: ConnectionHandle,
    stream_id: u64,
    method: CommunicationMethod,
    ordered: bool,
    stream_id_hash: u64,
    max_body_bytes: Option<usize>,
    body_bytes_seen: usize,
    request_head: Option<RequestHead>,
    buffered_body: PieceChain,
    buffered_trailers: Option<crate::message::HeaderList>,
    request_ended: bool,
    response_head_sent: bool,
    response_done: bool,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
    drain_handle: DrainHandle,
    peer_eof_handle: PeerEofHandle,
    tx_budget: Option<Arc<StreamTxBudget>>,
    pending_h3_credits: VecDeque<(u64, usize)>,
    responder_state: Arc<AtomicU8>,
    credit: Option<Arc<StreamCredit>>,
    subgraph_source: Option<Arc<StreamSourceHandle>>,
    stream_state: Option<Arc<StateSlot>>,
}

impl H3ActiveStream {
    #[inline]
    fn close_tx_budget(&mut self) {
        self.pending_h3_credits.clear();
        if let Some(budget) = &self.tx_budget {
            budget.close();
        }
    }
}

struct H3StreamDispatch {
    token: StreamToken,
    method: CommunicationMethod,
    ordered: bool,
    stream_id_hash: u64,
    kill_switch: Arc<AtomicBool>,
    cancel_handle: CancelHandle,
    drain_handle: DrainHandle,
    peer_eof_handle: PeerEofHandle,
    tx_budget: Option<Arc<StreamTxBudget>>,
    responder_state: Arc<AtomicU8>,
    credit: Option<Arc<StreamCredit>>,
    subgraph_source: Option<Arc<StreamSourceHandle>>,
    stream_state: Option<Arc<StateSlot>>,
}

fn clone_h3_dispatch(s: &H3ActiveStream) -> H3StreamDispatch {
    H3StreamDispatch {
        token: s.token,
        method: s.method,
        ordered: s.ordered,
        stream_id_hash: s.stream_id_hash,
        kill_switch: Arc::clone(&s.kill_switch),
        cancel_handle: s.cancel_handle.clone(),
        drain_handle: s.drain_handle.clone(),
        peer_eof_handle: s.peer_eof_handle.clone(),
        tx_budget: s.tx_budget.clone(),
        responder_state: Arc::clone(&s.responder_state),
        credit: s.credit.clone(),
        subgraph_source: s.subgraph_source.clone(),
        stream_state: s.stream_state.clone(),
    }
}

struct PendingUdpSend {
    op_id: OpId,
    transmit: H3Transmit,
}

struct LiveConn {
    first_gen: u32,
    closed: bool,
}

struct QuicState<H: HttpService> {
    config: Arc<HttpServerConfig>,
    service: Option<H>,
    io: Weak<AsyncIo>,
    clock: Clock,
    timeouts: Timeouts<QuicTimer>,
    counters: Arc<HttpServerCounters>,
    control_rx: Consumer<QuicControl, Single>,
    frame_control_rx: Consumer<ControlEvent, Single>,
    outbound_rx: Consumer<OutboundCmd, Single>,
    core: H3EndpointCore,
    udp_sock: Option<OwnedSock>,
    udp_caps: UdpCapabilities,
    gso_disabled: bool,
    recv_op: Option<OpId>,
    pending_sends: BTreeMap<u64, PendingUdpSend>,
    next_send_id: u64,
    /// The deadline and generation of the armed endpoint timeout.
    quic_timer: Option<(Instant, Timer)>,
    goaway_grace: Option<u64>,
    drain_limit: Option<u64>,
    streams: BTreeMap<(usize, u64), H3ActiveStream>,
    token_to_stream: HashMap<StreamToken, (usize, u64)>,
    /// Live connections by handle: the first stream generation of the connection and whether a
    /// service already closed it. Handles are reused, so a token older than the generation is stale.
    live_conns: HashMap<usize, LiveConn>,
    has_pending_tx_credits: bool,
    next_stream_gen: u32,
    frame_manager: FrameManager<(), HttpFrame<H>>,
    events_scratch: Vec<H3EndpointEvent>,
    transmits_scratch: Vec<H3Transmit>,
    rng_seed: u64,
    stop_policy: Option<StopPolicy>,
    goaway_phase2_sent: bool,
    escalated: bool,
    closing_udp: bool,
    completed: bool,
}

impl<H: HttpService> QuicState<H> {
    fn now(&self) -> Instant {
        self.clock.now()
    }

    fn next_rng(&mut self) -> u64 {
        self.rng_seed = mix_with_zero_check(self.rng_seed.wrapping_add(0x9E37_79B9_7F4A_7C15));
        self.rng_seed
    }

    fn in_flight_ops(&self) -> usize {
        usize::from(self.recv_op.is_some()) + self.pending_sends.len()
    }
}

struct QuicKeyFrame<H: HttpService> {
    owner: Weak<QuicEndpointSource<H>>,
}

impl<H: HttpService> QuicKeyFrame<H> {
    fn new(owner: Weak<QuicEndpointSource<H>>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(owner.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { owner })
    }
}

impl<H: HttpService> Frame for QuicKeyFrame<H> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(owner) = self.owner.upgrade() {
            owner.pump();
        }
        Ok(())
    }

    fn recycle(frame: TypedFrame<Self>) {
        if let Some(owner) = frame.owner.upgrade() {
            owner.key.home(frame);
        }
    }
}

impl<H: HttpService> Drop for QuicKeyFrame<H> {
    fn drop(&mut self) {
        if let Some(owner) = self.owner.upgrade() {
            owner
                .key
                .home_replacement(QuicKeyFrame::new(self.owner.clone()), |k| {
                    k.owner = Weak::new()
                });
        }
    }
}

pub(crate) struct QuicEndpointSource<H: HttpService> {
    downstream: DownstreamSlot,
    ready: Arc<ReadyQueue>,
    ready_sink: Arc<dyn FrameSink>,
    events_pending: Arc<AtomicU64>,
    frame_seed: AtomicU64,
    key: KeySlot<QuicKeyFrame<H>>,
    control_tx: Producer<QuicControl, Multi>,
    frame_control_tx: Producer<ControlEvent, Multi>,
    outbound_tx: Producer<OutboundCmd, Multi>,
    wake: Arc<dyn ShardWake>,
    /// Whether a timeout is armed in `state`; a visit to an idle endpoint with none reads only.
    timer_armed: AtomicBool,
    barrier: Arc<StopBarrier>,
    intake_notified: AtomicBool,
    barrier_notified: AtomicBool,
    state: SourceCell<QuicState<H>>,
}

impl<H: HttpService> QuicEndpointSource<H> {
    pub(super) fn bind_socket(io: &AsyncIo, bind_addr: SocketAddr) -> io::Result<super::BoundUdp> {
        let udp_opts = UdpSocketOptions {
            dual_stack: false,
            broadcast: false,
            reuse_addr: false,
            recv_buf_bytes: None,
            send_buf_bytes: None,
            dont_fragment: false,
            enable_pktinfo: true,
            enable_ecn: true,
            enable_gro: true,
        };
        let (socket, capabilities) = io.udp_socket_bind(bind_addr, udp_opts)?;
        Ok((socket.into(), capabilities))
    }

    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn bind_and_start(
        bind_addr: SocketAddr,
        config: Arc<HttpServerConfig>,
        service: H,
        io: &Arc<AsyncIo>,
        clock: Clock,
        counters: Arc<HttpServerCounters>,
        barrier: Arc<StopBarrier>,
    ) -> io::Result<(Arc<Self>, SocketAddr)> {
        let mut socket = Some(Self::bind_socket(io, bind_addr)?);
        Self::from_socket(&mut socket, config, service, io, clock, counters, barrier)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn from_socket(
        socket: &mut Option<super::BoundUdp>,
        config: Arc<HttpServerConfig>,
        service: H,
        io: &Arc<AsyncIo>,
        clock: Clock,
        counters: Arc<HttpServerCounters>,
        barrier: Arc<StopBarrier>,
    ) -> io::Result<(Arc<Self>, SocketAddr)> {
        let tls_cfg = config
            .quic_tls
            .as_ref()
            .or(config.tls.as_ref())
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "missing QUIC TLS configuration",
                )
            })?;
        let quinn_server_cfg = build_quinn_server_config(tls_cfg)?;
        let core = H3EndpointCore::new(
            H3Role::Server,
            Arc::new(QuinnEndpointConfig::default()),
            Some(quinn_server_cfg),
            config.h3.clone(),
            false,
            None,
        )
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;

        let timeouts = Timeouts::with_capacity(3).map_err(io::Error::other)?;
        let local_addr = socket
            .as_ref()
            .ok_or(io::ErrorKind::InvalidInput)?
            .0
            .local_addr()?;
        let (socket, udp_caps) = socket
            .take()
            .expect("the local address was read from the socket");
        let owned_sock: OwnedSock = socket.into();

        let (_, control_q_producer, control_q_consumer) =
            MpscQueue::<QuicControl>::with_pool_and_handles(32, 2);
        let (_, frame_control_q_producer, frame_control_q_consumer) =
            MpscQueue::<ControlEvent>::with_pool_and_handles(32, 2);
        let (_, outbound_q_producer, outbound_q_consumer) =
            MpscQueue::<OutboundCmd>::with_pool_and_handles(64, 4);
        let events_pending = Arc::new(AtomicU64::new(0));
        let wake: Arc<dyn ShardWake> = Arc::new(QuicWakeImpl {
            events_pending: Arc::clone(&events_pending),
        });

        let ready = Arc::new(ReadyQueue::new());
        let ready_sink: Arc<dyn FrameSink> = Arc::new(WeakReadySink::new(&ready));

        let source = Arc::new_cyclic(|me: &Weak<Self>| {
            let seed = mix_with_zero_check(me.as_ptr().cast::<()>().addr() as u64 ^ 0x4833_5352);
            Self {
                downstream: DownstreamSlot::new(),
                ready,
                ready_sink,
                events_pending,
                frame_seed: AtomicU64::new(seed),
                key: KeySlot::with_key(QuicKeyFrame::new(me.clone())),
                control_tx: control_q_producer,
                frame_control_tx: frame_control_q_producer,
                outbound_tx: outbound_q_producer,
                wake,
                timer_armed: AtomicBool::new(false),
                barrier,
                intake_notified: AtomicBool::new(false),
                barrier_notified: AtomicBool::new(false),
                state: SourceCell::new(QuicState {
                    config,
                    service: Some(service),
                    io: Arc::downgrade(io),
                    clock,
                    timeouts,
                    counters,
                    control_rx: control_q_consumer,
                    frame_control_rx: frame_control_q_consumer,
                    outbound_rx: outbound_q_consumer,
                    core,
                    udp_sock: Some(owned_sock),
                    udp_caps,
                    gso_disabled: false,
                    recv_op: None,
                    pending_sends: BTreeMap::new(),
                    next_send_id: 1,
                    quic_timer: None,
                    goaway_grace: None,
                    drain_limit: None,
                    streams: BTreeMap::new(),
                    token_to_stream: HashMap::new(),
                    live_conns: HashMap::new(),
                    has_pending_tx_credits: false,
                    next_stream_gen: 1,
                    frame_manager: FrameManager::with_capacity(64)
                        .expect("the QUIC frame pool capacity is in range"),
                    events_scratch: Vec::with_capacity(16),
                    transmits_scratch: Vec::with_capacity(16),
                    rng_seed: seed,
                    stop_policy: None,
                    goaway_phase2_sent: false,
                    escalated: false,
                    closing_udp: false,
                    completed: false,
                }),
            }
        });

        Ok((source, local_addr))
    }

    #[inline]
    fn notify_intake_done(&self) {
        if !self.intake_notified.swap(true, Ordering::AcqRel) {
            self.barrier.intake_done();
        }
    }

    #[inline]
    pub(super) fn take_unstarted_socket(&self) -> Option<super::BoundUdp> {
        let mut state = self.state.enter();
        state
            .udp_sock
            .take()
            .map(|socket| (socket.into(), state.udp_caps))
    }

    fn notify_barrier_done(&self) {
        self.notify_intake_done();
        if !self.barrier_notified.swap(true, Ordering::AcqRel) {
            self.barrier.component_done();
        }
    }

    pub(crate) fn kick_start(&self) {
        self.post_control(QuicControl::Start);
    }

    pub(crate) fn post_control(&self, event: QuicControl) {
        let _ = self.control_tx.offer(event);
        self.events_pending.fetch_add(1, Ordering::Release);
    }

    fn pump(self: &Arc<Self>) {
        let mut state = self.state.enter();
        if state.completed {
            return;
        }
        self.events_pending.swap(0, Ordering::AcqRel);

        // A visit takes the events queued when it starts and the timeouts due by then, so a stream of posts
        // cannot hold a timeout back. What is left waits for the next visit.
        let started = state.now();
        let mut control = QueuedBatch::of(&state.control_rx);
        let mut frame_control = QueuedBatch::of(&state.frame_control_rx);

        // 1. Drain non-refusable ControlInbox events first.
        while let Some(ev) = control.next(&mut state.control_rx) {
            match ev {
                QuicControl::Start => {
                    self.arm_udp_recv(&mut state, None);
                }
                QuicControl::ReloadTls(tls_cfg) => {
                    if let Ok(quinn_cfg) = build_quinn_server_config(&tls_cfg) {
                        state.core.set_server_config(Some(quinn_cfg));
                    } else {
                        state.counters.inc_tls_errors();
                    }
                }
                QuicControl::DrainOrStop(policy) => {
                    self.on_drain_or_stop(&mut state, policy);
                }
                QuicControl::EscalateNow => {
                    self.on_escalate_now(&mut state);
                }
                QuicControl::UdpRecvDone(done) => {
                    state.recv_op = None;
                    self.on_udp_recv_done(&mut state, done);
                }
                QuicControl::UdpSendDone { send_id, done } => {
                    self.on_udp_send_done(&mut state, send_id, done);
                }
            }
        }

        // 2. Drain non-refusable frame ControlEvents.
        while let Some(ev) = frame_control.next(&mut state.frame_control_rx) {
            match ev {
                ControlEvent::StreamCreditReplenished { token } => {
                    self.on_stream_credit(&mut state, token);
                }
                ControlEvent::FailFromFrame { token, origin } => {
                    self.on_fail_from_frame(&mut state, token, origin);
                }
                ControlEvent::StreamStateChanged { token } => {
                    if let Some(&key) = state.token_to_stream.get(&token)
                        && let Some(stream) = state.streams.get_mut(&key)
                        && stream.cancel_handle.is_canceled()
                    {
                        stream.close_tx_budget();
                        stream.stream_state = None;
                    }
                }
            }
        }

        // Timeouts run after the events queued before their deadline.
        self.fire_timeouts(&mut state, started);

        // 3. Drain bounded batch of OutboundCmd items.
        let batch_limit = state
            .config
            .outbound_drain_batch
            .saturating_mul(state.core.active_connections().max(1));
        for _ in 0..batch_limit {
            let Some(cmd) = state.outbound_rx.poll() else {
                break;
            };
            self.on_outbound_cmd(&mut state, cmd);
        }
        if !self.outbound_tx.is_empty() {
            self.events_pending.fetch_add(1, Ordering::Release);
        }

        // 4. Poll any remaining outbound QUIC transmits and sync the single shared endpoint timer.
        let now = state.now();
        let max_gso = if state.gso_disabled {
            1
        } else {
            usize::from(state.udp_caps.max_gso_segments).max(1)
        };
        let mut transmits = take(&mut state.transmits_scratch);
        transmits.clear();
        state.core.poll_transmits(now, max_gso, &mut transmits);
        self.flush_transmits(&mut state, &mut transmits);
        state.transmits_scratch = transmits;
        self.reconcile_tx_budgets(&mut state);

        self.sync_endpoint_timer(&mut state);
        self.timer_armed
            .store(state.timeouts.next_deadline().is_some(), Ordering::Release);

        // 5. Check Phase 4 shutdown barrier (ready frames drain via `pull()` / `request()`).
        self.maybe_finish_stop(&mut state);
    }

    fn arm_udp_recv(self: &Arc<Self>, state: &mut QuicState<H>, reuse_buf: Option<Vec<u8>>) {
        if state.closing_udp || state.recv_op.is_some() {
            return;
        }
        let Some(sock) = state.udp_sock.as_ref() else {
            return;
        };
        let Some(io) = state.io.upgrade() else {
            state.closing_udp = true;
            return;
        };
        let mut bytes = reuse_buf.unwrap_or_else(|| vec![0u8; UDP_RECV_BUF_BYTES]);
        if bytes.len() < UDP_RECV_BUF_BYTES {
            bytes.resize(UDP_RECV_BUF_BYTES, 0);
        }
        let frame = QuicUdpRecvFrame::new(self);
        match io.recv_udp_frame_with(
            raw_sock(sock),
            IoBuf { bytes, filled: 0 },
            OpOptions { limit: None },
            frame,
        ) {
            Ok(op_id) => {
                state.recv_op = Some(op_id);
            }
            Err(mut refused) => {
                refused.then.disarm();
                state.closing_udp = true;
            }
        }
    }

    fn on_udp_recv_done(self: &Arc<Self>, state: &mut QuicState<H>, done: UdpRecvDone) {
        if state.closing_udp || state.escalated {
            return;
        }
        match done.result {
            Ok(meta) => {
                let total = meta.bytes_received.min(done.buf.bytes.len());
                let stride = usize::from(meta.gro_stride).max(1);
                let now = state.now();
                let mut events = take(&mut state.events_scratch);
                let mut transmits = take(&mut state.transmits_scratch);
                events.clear();
                transmits.clear();

                let mut offset = 0usize;
                while offset < total {
                    let end = (offset + stride).min(total);
                    let seg = BytesMut::from(&done.buf.bytes[offset..end]);
                    state.core.handle_datagram(
                        now,
                        meta.peer,
                        meta.local_ip,
                        meta.ecn.map(io_to_quic_ecn),
                        seg,
                        &mut events,
                        &mut transmits,
                    );
                    offset = end;
                }

                self.flush_transmits(state, &mut transmits);
                self.process_endpoint_events(state, &mut events);
                state.events_scratch = events;
                state.transmits_scratch = transmits;

                if !state.closing_udp {
                    self.arm_udp_recv(state, Some(done.buf.bytes));
                }
            }
            Err(err) if Cancelled::is(&err) => {}
            Err(_) => {
                if !state.closing_udp {
                    self.arm_udp_recv(state, Some(done.buf.bytes));
                }
            }
        }
    }

    fn on_udp_send_done(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        send_id: u64,
        done: UdpSendDone,
    ) {
        let Some(pending) = state.pending_sends.remove(&send_id) else {
            return;
        };
        if let Err(err) = done.result
            && UdpGsoRejected::is(&err)
        {
            // Latch GSO off permanently on this socket and retransmit as single datagrams.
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
                self.submit_single_transmit(state, single);
                offset = end;
            }
        }
    }

    fn flush_transmits(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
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
                    self.submit_single_transmit(state, single);
                    offset = end;
                }
            } else {
                self.submit_single_transmit(state, tx);
            }
        }
    }

    fn submit_single_transmit(self: &Arc<Self>, state: &mut QuicState<H>, tx: H3Transmit) {
        let Some(sock) = state.udp_sock.as_ref() else {
            return;
        };
        let Some(io) = state.io.upgrade() else {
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
        let frame = QuicUdpSendFrame::new(self, send_id);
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

    fn sync_endpoint_timer(&self, state: &mut QuicState<H>) {
        if state.closing_udp {
            Self::cancel_endpoint_timer(state);
            return;
        }
        match (state.core.next_timeout(), state.quic_timer) {
            (None, _) => Self::cancel_endpoint_timer(state),
            (Some(deadline), Some((armed, _))) if deadline >= armed => {}
            (Some(deadline), _) => {
                Self::cancel_endpoint_timer(state);
                let timer = state.timeouts.arm_reserved(deadline, QuicTimer::Endpoint);
                debug_assert!(timer.is_ok(), "endpoint clock owns one reserved slot");
                state.quic_timer = timer.ok().map(|timer| (deadline, timer));
            }
        }
    }

    fn cancel_endpoint_timer(state: &mut QuicState<H>) {
        if let Some((_, timer)) = state.quic_timer.take() {
            state.timeouts.cancel(timer);
        }
    }

    /// Runs the timeouts whose deadline has passed and whose generation the endpoint still holds.
    fn fire_timeouts(self: &Arc<Self>, state: &mut QuicState<H>, now: Instant) {
        while let Some(timer) = state.timeouts.pop_due(now) {
            match timer {
                QuicTimer::Endpoint(generation)
                    if state
                        .quic_timer
                        .is_some_and(|(_, live)| live.generation == generation) =>
                {
                    state.quic_timer = None;
                    let mut events = take(&mut state.events_scratch);
                    let mut transmits = take(&mut state.transmits_scratch);
                    events.clear();
                    transmits.clear();
                    state
                        .core
                        .handle_timeouts(state.now(), &mut events, &mut transmits);
                    self.flush_transmits(state, &mut transmits);
                    self.process_endpoint_events(state, &mut events);
                    state.events_scratch = events;
                    state.transmits_scratch = transmits;
                }
                QuicTimer::GoAwayGrace(generation) if state.goaway_grace == Some(generation) => {
                    state.goaway_grace = None;
                    self.on_goaway_grace_expired(state);
                }
                QuicTimer::DrainLimit(generation) if state.drain_limit == Some(generation) => {
                    state.drain_limit = None;
                    self.on_escalate_now(state);
                }
                QuicTimer::Endpoint(_) | QuicTimer::GoAwayGrace(_) | QuicTimer::DrainLimit(_) => {}
            }
        }
    }

    fn process_endpoint_events(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        events: &mut Vec<H3EndpointEvent>,
    ) {
        for ev in events.drain(..) {
            match ev {
                H3EndpointEvent::Connected { handle } => {
                    state.live_conns.insert(
                        handle.0,
                        LiveConn {
                            first_gen: state.next_stream_gen,
                            closed: false,
                        },
                    );
                    state.counters.inc_accepted();
                    state.counters.inc_quic_connection();
                }
                H3EndpointEvent::ConnectionLost { handle, .. } => {
                    self.abort_connection_streams(state, handle, StreamAbortReason::PeerClosed);
                }
                H3EndpointEvent::ConnectionDrained { handle } => {
                    if state.live_conns.remove(&handle.0).is_some() {
                        state.counters.dec_quic_connection();
                    }
                    self.abort_connection_streams(state, handle, StreamAbortReason::PeerClosed);
                }
                H3EndpointEvent::H3 { handle, event } => {
                    self.handle_h3_event(state, handle, event);
                }
            }
        }
    }

    fn end_h3_stream(
        &self,
        state: &mut QuicState<H>,
        mut stream: H3ActiveStream,
        reason: StreamAbortReason,
    ) {
        stream.close_tx_budget();
        stream.cancel_handle.cancel();
        if stream.method.is_client_streaming() && !stream.request_ended {
            // The stream's own kill switch is set above, and a frame carrying it would be
            // dropped unrun: the notice rides a live switch of its own.
            let mut dispatch = clone_h3_dispatch(&stream);
            dispatch.kill_switch = Arc::new(AtomicBool::new(false));
            self.emit_h3_frame(
                state,
                &dispatch,
                ServerInbound::StreamAborted { reason },
                true,
                0,
            );
        }
        if let Some(src) = &stream.subgraph_source {
            src.complete();
        }
    }

    fn abort_connection_streams(
        &self,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        reason: StreamAbortReason,
    ) {
        let keys: Vec<(usize, u64)> = state
            .streams
            .keys()
            .copied()
            .filter(|(h, _)| *h == handle.0)
            .collect();
        for key in keys {
            if let Some(stream) = state.streams.remove(&key) {
                state.token_to_stream.remove(&stream.token);
                if matches!(reason, StreamAbortReason::PeerClosed) {
                    stream.peer_eof_handle.mark_peer_eof();
                }
                self.end_h3_stream(state, stream, reason);
            }
        }
    }

    fn reconcile_tx_budgets(&self, state: &mut QuicState<H>) {
        if !state.has_pending_tx_credits {
            return;
        }
        let mut any_remaining = false;
        for stream in state.streams.values_mut() {
            if stream.pending_h3_credits.is_empty() {
                continue;
            }
            let consumed = state
                .core
                .stream_outbound_consumed(stream.handle, stream.stream_id);
            while let Some(&(watermark, bytes)) = stream.pending_h3_credits.front() {
                if consumed.is_none_or(|c| watermark <= c) {
                    let _ = stream.pending_h3_credits.pop_front();
                    if let Some(budget) = &stream.tx_budget {
                        budget.release(bytes);
                    }
                } else {
                    break;
                }
            }
            if !stream.pending_h3_credits.is_empty() {
                any_remaining = true;
            }
        }
        state.has_pending_tx_credits = any_remaining;
    }

    fn handle_h3_event(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        event: H3Event,
    ) {
        match event {
            H3Event::RequestHeaders { stream_id, head } => {
                state.counters.inc_requests();
                let Some(service) = state.service.as_ref() else {
                    return;
                };
                let decision = service.classify(&head);
                match decision {
                    RouteDecision::EarlyResponse {
                        head: resp_head,
                        body,
                    } => {
                        self.send_h3_response_and_body(
                            state, handle, stream_id, &resp_head, body, true,
                        );
                        self.stop_h3_recv(state, handle, stream_id);
                    }
                    RouteDecision::Handle {
                        method,
                        ordered,
                        max_body_bytes,
                    } => {
                        if let Some(limit) = max_body_bytes
                            && let Some(cl_val) = head.headers.get_known(KnownHeader::ContentLength)
                            && let Ok(cl) = cl_val.as_str().trim().parse::<u64>()
                            && cl > limit as u64
                        {
                            let reply = self.format_error_reply(
                                state,
                                413,
                                ServerErrorOrigin::Parse(crate::message::ParseError::BodyTooLarge),
                                Some(&head),
                            );
                            self.send_h3_error_reply(state, handle, stream_id, &reply);
                            self.stop_h3_recv(state, handle, stream_id);
                            return;
                        }
                        self.open_h3_stream(
                            state,
                            handle,
                            stream_id,
                            head,
                            method,
                            ordered,
                            max_body_bytes,
                            None,
                        );
                    }
                    RouteDecision::AttachSubgraph {
                        method,
                        ordered,
                        receiver,
                    } => {
                        self.open_h3_stream(
                            state,
                            handle,
                            stream_id,
                            head,
                            method,
                            ordered,
                            None,
                            Some(receiver),
                        );
                    }
                }
            }
            H3Event::Data { stream_id, data } => {
                let key = (handle.0, stream_id);
                let data_len = data.len();
                let over_limit = match state.streams.get_mut(&key) {
                    None => return,
                    Some(stream) => {
                        stream.body_bytes_seen = stream.body_bytes_seen.saturating_add(data_len);
                        stream
                            .max_body_bytes
                            .is_some_and(|limit| stream.body_bytes_seen > limit)
                    }
                };
                if over_limit {
                    let Some((already_sent, response_done, req_head)) =
                        state.streams.get(&key).map(|s| {
                            (
                                s.response_head_sent,
                                s.response_done,
                                s.request_head.clone(),
                            )
                        })
                    else {
                        return;
                    };
                    if response_done {
                        self.stop_h3_recv(state, handle, stream_id);
                    } else if already_sent {
                        self.reset_h3_stream(state, handle, stream_id, H3ErrorCode::ExcessiveLoad);
                    } else {
                        let reply = self.format_error_reply(
                            state,
                            413,
                            ServerErrorOrigin::Parse(crate::message::ParseError::BodyTooLarge),
                            req_head.as_ref(),
                        );
                        self.send_h3_error_reply(state, handle, stream_id, &reply);
                        self.stop_h3_recv(state, handle, stream_id);
                    }
                    if let Some(mut s) = state.streams.remove(&key) {
                        state.token_to_stream.remove(&s.token);
                        s.close_tx_budget();
                        s.cancel_handle.cancel();
                        if let Some(src) = &s.subgraph_source {
                            src.complete();
                        }
                    }
                    return;
                }

                let is_streaming = state
                    .streams
                    .get(&key)
                    .is_some_and(|s| s.method.is_client_streaming());
                if is_streaming {
                    let Some(dispatch) = state.streams.get(&key).map(clone_h3_dispatch) else {
                        return;
                    };
                    self.emit_h3_frame(
                        state,
                        &dispatch,
                        ServerInbound::StreamData {
                            pieces: if data.is_empty() {
                                PieceChain::empty()
                            } else {
                                PieceChain::single(data)
                            },
                            end_stream: false,
                        },
                        false,
                        data_len as u32,
                    );
                } else {
                    if let Some(stream) = state.streams.get_mut(&key)
                        && !data.is_empty()
                    {
                        stream.buffered_body.push(data);
                    }
                    // Replenish QUIC recv credit for buffered unary bodies so bodies larger than
                    // initial_stream_recv_credit_bytes never stall before StreamFinished.
                    if data_len > 0 {
                        let now = state.now();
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
                        self.flush_transmits(state, &mut extra_tx);
                        self.process_endpoint_events(state, &mut extra_ev);
                    }
                }
            }
            H3Event::Trailers {
                stream_id,
                trailers,
            } => {
                let key = (handle.0, stream_id);
                let is_streaming = state
                    .streams
                    .get(&key)
                    .is_some_and(|s| s.method.is_client_streaming());
                if is_streaming {
                    let Some(dispatch) = state.streams.get_mut(&key).map(|s| {
                        s.request_ended = true;
                        clone_h3_dispatch(s)
                    }) else {
                        return;
                    };
                    self.emit_h3_frame(
                        state,
                        &dispatch,
                        ServerInbound::StreamTrailers { trailers },
                        true,
                        0,
                    );
                    if state
                        .streams
                        .get(&key)
                        .is_some_and(|s| s.request_ended && s.response_done)
                        && let Some(mut s) = state.streams.remove(&key)
                    {
                        state.token_to_stream.remove(&s.token);
                        s.close_tx_budget();
                        if let Some(src) = &s.subgraph_source {
                            src.complete();
                        }
                    }
                } else if let Some(stream) = state.streams.get_mut(&key) {
                    stream.buffered_trailers = Some(trailers);
                }
            }
            H3Event::StreamFinished { stream_id } => {
                let key = (handle.0, stream_id);
                let is_streaming = state
                    .streams
                    .get(&key)
                    .is_some_and(|s| s.method.is_client_streaming());
                if is_streaming {
                    let already_ended = state.streams.get(&key).is_none_or(|s| s.request_ended);
                    if !already_ended
                        && let Some(dispatch) = state.streams.get_mut(&key).map(|s| {
                            s.request_ended = true;
                            clone_h3_dispatch(s)
                        })
                    {
                        self.emit_h3_frame(
                            state,
                            &dispatch,
                            ServerInbound::StreamData {
                                pieces: PieceChain::empty(),
                                end_stream: true,
                            },
                            true,
                            0,
                        );
                    }
                    if state
                        .streams
                        .get(&key)
                        .is_some_and(|s| s.request_ended && s.response_done)
                        && let Some(mut s) = state.streams.remove(&key)
                    {
                        state.token_to_stream.remove(&s.token);
                        s.close_tx_budget();
                        if let Some(src) = &s.subgraph_source {
                            src.complete();
                        }
                    }
                } else if let Some(stream) = state.streams.get_mut(&key) {
                    stream.request_ended = true;
                    let head = stream.request_head.clone().expect("unary head saved");
                    let body = take(&mut stream.buffered_body);
                    let trailers = stream.buffered_trailers.take();
                    let dispatch = clone_h3_dispatch(stream);
                    self.emit_h3_frame(
                        state,
                        &dispatch,
                        ServerInbound::Request {
                            head,
                            body,
                            trailers,
                        },
                        true,
                        0,
                    );
                }
            }
            H3Event::StreamReset {
                stream_id, error, ..
            } => {
                let key = (handle.0, stream_id);
                if let Some(stream) = state.streams.remove(&key) {
                    state.token_to_stream.remove(&stream.token);
                    self.end_h3_stream(state, stream, StreamAbortReason::PeerReset(error));
                }
            }
            H3Event::SendStopped { stream_id, .. } => {
                let key = (handle.0, stream_id);
                if let Some(stream) = state.streams.get_mut(&key) {
                    stream.close_tx_budget();
                    stream.cancel_handle.cancel();
                }
            }
            H3Event::ConnectionClosed { .. } => {
                self.abort_connection_streams(state, handle, StreamAbortReason::PeerClosed);
            }
            H3Event::RemoteSettings(_)
            | H3Event::InterimResponse { .. }
            | H3Event::ResponseHeaders { .. }
            | H3Event::GoAway { .. } => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn open_h3_stream(
        &self,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
        head: RequestHead,
        method: CommunicationMethod,
        ordered: bool,
        max_body_bytes: Option<usize>,
        subgraph_receiver: Option<Arc<dyn LatticeReceiver>>,
    ) {
        if method.is_server_streaming() || method.is_client_streaming() {
            state.counters.inc_streams();
        }
        let gen_id = state.next_stream_gen;
        let next_gen = gen_id.wrapping_add(1);
        state.next_stream_gen = if next_gen == 0 { 1 } else { next_gen };
        let token = StreamToken::new(handle.0 as u32, gen_id);
        let stream_id_hash = mix_with_zero_check(token.as_u64() ^ (stream_id << 8) ^ 0x4833);
        let ready_sink: Arc<dyn FrameSink> = Arc::clone(&self.ready_sink);
        let kill_switch = Arc::new(AtomicBool::new(false));
        let draining = Arc::new(AtomicBool::new(false));
        let cancel_handle = CancelHandle::with_control(
            token,
            Arc::clone(&kill_switch),
            Some(self.frame_control_tx.clone()),
            Some(Arc::clone(&self.wake)),
            Some(Arc::clone(&ready_sink)),
        );
        let drain_handle = DrainHandle::new(Arc::clone(&draining), Some(Arc::clone(&ready_sink)));
        let peer_eof_handle = PeerEofHandle::new(Some(Arc::clone(&ready_sink)));
        let tx_budget = if method.is_server_streaming() {
            state.config.max_stream_tx_bytes.map(|cap| {
                let budget = Arc::new(StreamTxBudget::new(cap, Some(Arc::clone(&ready_sink))));
                cancel_handle.attach_tx_budget(&budget);
                budget
            })
        } else {
            None
        };
        let threshold_raw = (state.config.h3.initial_stream_recv_credit_bytes / 2).max(1);
        let threshold =
            NonZeroU32::new(u32::try_from(threshold_raw).unwrap_or(u32::MAX)).expect("non-zero");
        let credit = Arc::new(StreamCredit::new(
            token,
            threshold,
            self.frame_control_tx.clone(),
            Some(Arc::clone(&self.wake)),
        ));
        let subgraph_source = subgraph_receiver.map(|rx| {
            let src = StreamSourceHandle::new(
                token,
                NonZeroUsize::new(64).unwrap(),
                Some(Arc::clone(&credit)),
                Some(Arc::clone(&self.wake)),
            );
            Arc::clone(&src).add_downstream(rx);
            src
        });

        let stream_state = open_stream_slot(state.service.as_ref(), &head);
        let stream = H3ActiveStream {
            token,
            handle,
            stream_id,
            method,
            ordered,
            stream_id_hash,
            max_body_bytes,
            body_bytes_seen: 0,
            request_head: Some(head.clone()),
            buffered_body: PieceChain::empty(),
            buffered_trailers: None,
            request_ended: false,
            response_head_sent: false,
            response_done: false,
            kill_switch,
            cancel_handle,
            drain_handle,
            peer_eof_handle,
            tx_budget,
            pending_h3_credits: VecDeque::new(),
            responder_state: ServerResponder::new_shared_state(),
            credit: Some(credit),
            subgraph_source,
            stream_state,
        };
        let dispatch = clone_h3_dispatch(&stream);
        let key = (handle.0, stream_id);
        state.token_to_stream.insert(token, key);
        state.streams.insert(key, stream);

        if method.is_client_streaming() {
            self.emit_h3_frame(
                state,
                &dispatch,
                ServerInbound::StreamOpen { head },
                false,
                0,
            );
        }
    }

    fn on_stream_credit(self: &Arc<Self>, state: &mut QuicState<H>, token: StreamToken) {
        let Some(&key) = state.token_to_stream.get(&token) else {
            return;
        };
        let Some((handle, stream_id, bytes)) = state.streams.get(&key).and_then(|s| {
            s.credit
                .as_ref()
                .map(|c| (s.handle, s.stream_id, c.take_recycled_bytes() as usize))
        }) else {
            return;
        };
        if bytes == 0 {
            return;
        }
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        state
            .core
            .credit_stream_recv(handle, now, stream_id, bytes, &mut events, &mut transmits);
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    fn on_fail_from_frame(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        token: StreamToken,
        origin: ServerErrorOrigin,
    ) {
        let Some(&key) = state.token_to_stream.get(&token) else {
            return;
        };
        let Some((handle, stream_id, already_sent, response_done, request_ended, req_head)) =
            state.streams.get(&key).map(|s| {
                (
                    s.handle,
                    s.stream_id,
                    s.response_head_sent,
                    s.response_done,
                    s.request_ended,
                    s.request_head.clone(),
                )
            })
        else {
            return;
        };

        if response_done {
            if !request_ended {
                self.stop_h3_recv(state, handle, stream_id);
            }
        } else if already_sent {
            self.reset_h3_stream(state, handle, stream_id, H3ErrorCode::InternalError);
        } else {
            let reply = self.format_error_reply(state, 500, origin, req_head.as_ref());
            self.send_h3_error_reply(state, handle, stream_id, &reply);
            if !request_ended {
                self.stop_h3_recv(state, handle, stream_id);
            }
        }

        if let Some(mut s) = state.streams.remove(&key) {
            state.token_to_stream.remove(&s.token);
            s.close_tx_budget();
            if (!response_done && already_sent) || !s.request_ended {
                s.cancel_handle.cancel();
            }
            if let Some(src) = &s.subgraph_source {
                src.complete();
            }
        }
    }

    fn on_outbound_cmd(self: &Arc<Self>, state: &mut QuicState<H>, cmd: OutboundCmd) {
        let token = match &cmd {
            OutboundCmd::Respond { token, .. }
            | OutboundCmd::OpenStream { token, .. }
            | OutboundCmd::SendPieces { token, .. }
            | OutboundCmd::SendTrailers { token, .. }
            | OutboundCmd::Complete { token }
            | OutboundCmd::Reset { token, .. }
            | OutboundCmd::CloseConnection { token }
            | OutboundCmd::AbortConnection { token }
            | OutboundCmd::SendError { token, .. } => *token,
        };
        if matches!(
            cmd,
            OutboundCmd::CloseConnection { .. } | OutboundCmd::AbortConnection { .. }
        ) {
            // Keyed on the connection, so it works after the stream has ended.
            let handle = ConnectionHandle(token.conn_slot() as usize);
            let Some(conn) = state.live_conns.get_mut(&handle.0) else {
                return;
            };
            // A token minted before this connection was accepted belongs to an earlier one.
            if token.stream_gen_id().wrapping_sub(conn.first_gen) > u32::MAX / 2 {
                return;
            }
            let abort = matches!(cmd, OutboundCmd::AbortConnection { .. });
            if conn.closed && !abort {
                return;
            }
            conn.closed = true;
            self.on_close_conn(state, handle);
            return;
        }
        let Some(&key) = state.token_to_stream.get(&token) else {
            return;
        };
        let Some((handle, stream_id)) = state.streams.get(&key).map(|s| (s.handle, s.stream_id))
        else {
            return;
        };

        let mut finished = false;
        let mut force_remove = false;
        let mut cancel_stream = false;
        match cmd {
            OutboundCmd::Respond {
                head,
                body,
                end_stream,
                ..
            } => {
                if let Some(s) = state.streams.get_mut(&key) {
                    s.response_head_sent = true;
                    s.response_done = end_stream;
                }
                self.send_h3_response_and_body(state, handle, stream_id, &head, body, end_stream);
                finished = end_stream;
            }
            OutboundCmd::OpenStream { head, .. } => {
                if let Some(s) = state.streams.get_mut(&key) {
                    s.response_head_sent = true;
                }
                self.send_h3_response_and_body(
                    state,
                    handle,
                    stream_id,
                    &head,
                    PieceChain::empty(),
                    false,
                );
            }
            OutboundCmd::SendPieces { pieces, .. } => {
                let n = pieces.len_bytes();
                let now = state.now();
                let mut events = Vec::new();
                let mut transmits = Vec::new();
                let sent = state
                    .core
                    .send_data(
                        handle,
                        now,
                        stream_id,
                        pieces,
                        false,
                        &mut events,
                        &mut transmits,
                    )
                    .is_ok();
                if sent {
                    let end = state.core.stream_outbound_end(handle, stream_id);
                    let consumed = state.core.stream_outbound_consumed(handle, stream_id);
                    if let Some(stream) = state.streams.get_mut(&key)
                        && let Some(budget) = &stream.tx_budget
                        && n > 0
                    {
                        match (end, consumed) {
                            (Some(end), Some(consumed)) if consumed < end => {
                                stream.pending_h3_credits.push_back((end, n));
                                state.has_pending_tx_credits = true;
                            }
                            _ => {
                                budget.release(n);
                            }
                        }
                    }
                } else if let Some(stream) = state.streams.get(&key)
                    && let Some(budget) = &stream.tx_budget
                {
                    budget.release(n);
                }
                self.flush_transmits(state, &mut transmits);
                self.process_endpoint_events(state, &mut events);
            }
            OutboundCmd::SendTrailers { trailers, .. } => {
                let now = state.now();
                let mut events = Vec::new();
                let mut transmits = Vec::new();
                let _ = state.core.send_trailers(
                    handle,
                    now,
                    stream_id,
                    &trailers,
                    &mut events,
                    &mut transmits,
                );
                self.flush_transmits(state, &mut transmits);
                self.process_endpoint_events(state, &mut events);
                finished = true;
            }
            OutboundCmd::Complete { .. } => {
                let now = state.now();
                let mut events = Vec::new();
                let mut transmits = Vec::new();
                let _ = state.core.send_data(
                    handle,
                    now,
                    stream_id,
                    PieceChain::empty(),
                    true,
                    &mut events,
                    &mut transmits,
                );
                self.flush_transmits(state, &mut transmits);
                self.process_endpoint_events(state, &mut events);
                finished = true;
            }
            OutboundCmd::Reset { error, .. } => {
                self.reset_h3_stream(
                    state,
                    handle,
                    stream_id,
                    H3ErrorCode::from_protocol_error(error),
                );
                finished = true;
                force_remove = true;
                cancel_stream = true;
            }
            // Taken out before dispatch by the connection's `on_outbound_cmd`.
            OutboundCmd::CloseConnection { .. } | OutboundCmd::AbortConnection { .. } => {}
            OutboundCmd::SendError {
                status,
                headers,
                body,
                ..
            } => {
                let mut request_ended = true;
                if let Some(s) = state.streams.get_mut(&key) {
                    request_ended = s.request_ended;
                    s.response_head_sent = true;
                }
                let reply = ErrorReply {
                    status,
                    headers,
                    body,
                };
                self.send_h3_error_reply(state, handle, stream_id, &reply);
                if !request_ended {
                    self.stop_h3_recv(state, handle, stream_id);
                }
                finished = true;
                force_remove = true;
                cancel_stream = !request_ended;
            }
        }

        if finished {
            if let Some(s) = state.streams.get_mut(&key) {
                s.response_done = true;
                s.close_tx_budget();
            }
            let can_remove = force_remove
                || state
                    .streams
                    .get(&key)
                    .is_some_and(|s| s.request_ended || !s.method.is_client_streaming());
            if can_remove && let Some(s) = state.streams.remove(&key) {
                state.token_to_stream.remove(&s.token);
                if cancel_stream {
                    s.cancel_handle.cancel();
                }
                if let Some(src) = &s.subgraph_source {
                    src.complete();
                }
            }
        }
    }

    fn send_h3_response_and_body(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
        head: &ResponseHead,
        body: PieceChain,
        end_stream: bool,
    ) {
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let has_body = !body.is_empty();
        if state
            .core
            .send_response(
                handle,
                now,
                stream_id,
                head,
                end_stream && !has_body,
                &mut events,
                &mut transmits,
            )
            .is_ok()
            && has_body
        {
            let _ = state.core.send_data(
                handle,
                now,
                stream_id,
                body,
                end_stream,
                &mut events,
                &mut transmits,
            );
        }
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    fn send_h3_error_reply(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
        reply: &ErrorReply,
    ) {
        let mut head = ResponseHead::new(reply.status).with_version(Version::Http3);
        head.headers = reply.headers.clone();
        self.send_h3_response_and_body(state, handle, stream_id, &head, reply.body.clone(), true);
    }

    fn stop_h3_recv(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
    ) {
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let _ = state.core.stop_recv(
            handle,
            now,
            stream_id,
            H3ErrorCode::NoError,
            &mut events,
            &mut transmits,
        );
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    fn reset_h3_stream(
        self: &Arc<Self>,
        state: &mut QuicState<H>,
        handle: ConnectionHandle,
        stream_id: u64,
        code: H3ErrorCode,
    ) {
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let _ = state
            .core
            .reset_stream(handle, now, stream_id, code, &mut events, &mut transmits);
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    fn format_error_reply(
        &self,
        state: &QuicState<H>,
        status: u16,
        origin: ServerErrorOrigin,
        request_head: Option<&RequestHead>,
    ) -> ErrorReply {
        let ctx = ErrorReplyContext {
            status,
            origin,
            version: Version::Http3,
            request_head,
        };
        let formatted = invoke_error_formatter(state.config.error_formatter.as_ref(), &ctx);
        if formatted.fallback.is_some() {
            state.counters.inc_error_format_fallbacks();
        }
        formatted.reply
    }

    fn emit_h3_frame(
        &self,
        state: &mut QuicState<H>,
        dispatch: &H3StreamDispatch,
        inbound: ServerInbound,
        end_of_stream: bool,
        consumed_bytes: u32,
    ) {
        let Some(service) = state.service.clone() else {
            return;
        };
        let responder = ServerResponder::new(
            dispatch.token,
            dispatch.method,
            self.outbound_tx.clone(),
            self.frame_control_tx.clone(),
            Some(Arc::clone(&self.wake)),
            dispatch.cancel_handle.clone(),
            dispatch.drain_handle.clone(),
            Arc::clone(&dispatch.responder_state),
        )
        .with_peer_eof(dispatch.peer_eof_handle.clone())
        .with_tx_budget(dispatch.tx_budget.clone())
        .with_stream_slot(dispatch.stream_state.clone());
        let rng_seed = state.next_rng();
        let frame = checkout_http_frame(
            &mut state.frame_manager,
            HttpFrameDispatch {
                context: service,
                method: dispatch.method,
                stream_token: dispatch.token,
                stream_id_hash: dispatch.stream_id_hash,
                ordered: dispatch.ordered,
                end_of_stream,
                consumed_bytes,
                kill_switch: Some(Arc::clone(&dispatch.kill_switch)),
                rng_seed,
                inbound,
                responder,
                credit: dispatch.credit.clone(),
            },
        );
        let boxed = frame.into_box();
        if let Some(src) = &dispatch.subgraph_source {
            let _ = src.enqueue(boxed);
        } else {
            let _ = self.ready.offer(boxed);
        }
    }

    fn on_drain_or_stop(self: &Arc<Self>, state: &mut QuicState<H>, policy: StopPolicy) {
        if state.stop_policy.is_some() {
            if policy.drain_limit == Some(Duration::ZERO) {
                self.on_escalate_now(state);
            }
            return;
        }
        state.stop_policy = Some(policy);

        // Phase 1 & 2: Refuse new QUIC handshakes + send Phase 1 H3 GOAWAY on all connections.
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        state
            .core
            .start_graceful_shutdown(now, &mut events, &mut transmits);
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);

        if policy.signal_active_streams {
            for stream in state.streams.values() {
                stream.drain_handle.trigger_drain();
            }
        }

        if policy.goaway_rtt_grace.is_zero() {
            self.on_goaway_grace_expired(state);
        } else if state.core.active_connections() > 0 {
            state.goaway_grace = now
                .checked_add(policy.goaway_rtt_grace)
                .and_then(|at| state.timeouts.arm_reserved(at, QuicTimer::GoAwayGrace).ok())
                .map(|timer| timer.generation);
            if state.goaway_grace.is_none() {
                self.on_goaway_grace_expired(state);
            }
        } else {
            state.goaway_phase2_sent = true;
            self.notify_intake_done();
        }

        if let Some(limit) = policy.drain_limit {
            if limit.is_zero() {
                self.on_escalate_now(state);
            } else if state.core.active_connections() > 0 {
                state.drain_limit = now
                    .checked_add(limit)
                    .and_then(|at| state.timeouts.arm_reserved(at, QuicTimer::DrainLimit).ok())
                    .map(|timer| timer.generation);
                if state.drain_limit.is_none() {
                    self.on_escalate_now(state);
                }
            }
        }
    }

    fn on_goaway_grace_expired(self: &Arc<Self>, state: &mut QuicState<H>) {
        state.goaway_phase2_sent = true;
        let now = state.now();
        let handles = state.core.active_handles();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        for handle in handles {
            let _ = state
                .core
                .finalize_graceful_shutdown(handle, now, &mut events, &mut transmits);
        }
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
        self.notify_intake_done();
    }

    fn on_escalate_now(self: &Arc<Self>, state: &mut QuicState<H>) {
        if state.escalated {
            return;
        }
        state.escalated = true;
        state.drain_limit = None;
        state.goaway_grace = None;
        state.core.stop_accepting();
        for stream in state.streams.values_mut() {
            stream.close_tx_budget();
            stream.cancel_handle.cancel();
            if let Some(src) = &stream.subgraph_source {
                src.complete();
            }
        }
        state.streams.clear();
        state.token_to_stream.clear();
        state.has_pending_tx_credits = false;

        let now = state.now();
        let handles = state.core.active_handles();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        for handle in handles {
            state.core.close_connection(
                handle,
                now,
                H3ErrorCode::NoError,
                Bytes::from_static(b"shutdown"),
                &mut events,
                &mut transmits,
            );
        }
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);

        self.begin_udp_close(state, true);
        self.notify_intake_done();
    }

    /// Closes the QUIC connection `handle` with `H3_NO_ERROR` and ends its streams.
    fn on_close_conn(self: &Arc<Self>, state: &mut QuicState<H>, handle: ConnectionHandle) {
        let now = state.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        state.core.close_connection(
            handle,
            now,
            H3ErrorCode::NoError,
            Bytes::from_static(b"closed-by-service"),
            &mut events,
            &mut transmits,
        );
        self.abort_connection_streams(state, handle, StreamAbortReason::LocalCancel);
        self.flush_transmits(state, &mut transmits);
        self.process_endpoint_events(state, &mut events);
    }

    fn begin_udp_close(&self, state: &mut QuicState<H>, cancel_sends: bool) {
        if !state.closing_udp {
            state.closing_udp = true;
            Self::cancel_endpoint_timer(state);
            if let Some(io) = state.io.upgrade()
                && let Some(op_id) = state.recv_op
            {
                io.cancel(op_id);
            }
        }
        if cancel_sends && let Some(io) = state.io.upgrade() {
            for pending in state.pending_sends.values() {
                io.cancel(pending.op_id);
            }
        }
    }

    fn maybe_finish_stop(self: &Arc<Self>, state: &mut QuicState<H>) {
        if state.completed || state.stop_policy.is_none() {
            return;
        }
        if state.core.active_connections() == 0 {
            state.goaway_grace = None;
            state.goaway_phase2_sent = true;
            self.notify_intake_done();
        }
        // Once Phase 2 GOAWAY has been sent and all active HTTP/3 streams have completed,
        // gracefully close any idle QUIC connections with H3_NO_ERROR so shutdown does not wait
        // for the 30s QUIC idle timeout.
        if state.goaway_phase2_sent
            && state.streams.is_empty()
            && state.core.active_connections() > 0
            && !state.closing_udp
            && state.pending_sends.is_empty()
        {
            let now = state.now();
            let handles = state.core.active_handles();
            let mut events = Vec::new();
            let mut transmits = Vec::new();
            for handle in handles {
                state.core.close_connection(
                    handle,
                    now,
                    H3ErrorCode::NoError,
                    Bytes::from_static(b"graceful-shutdown"),
                    &mut events,
                    &mut transmits,
                );
            }
            self.flush_transmits(state, &mut transmits);
            self.process_endpoint_events(state, &mut events);
            self.begin_udp_close(state, false);
        }

        // Once stopping and either escalated or all QUIC connections/streams have drained, stop UDP.
        if (state.escalated || (state.streams.is_empty() && state.core.active_connections() == 0))
            && !state.closing_udp
            && state.pending_sends.is_empty()
        {
            self.begin_udp_close(state, false);
        }

        if !state.closing_udp || state.in_flight_ops() > 0 {
            return;
        }

        state.completed = true;
        for _ in std::mem::take(&mut state.live_conns) {
            state.counters.dec_quic_connection();
        }
        self.notify_intake_done();
        if let Some(sock) = state.udp_sock.take() {
            if let Some(sockets) = self.barrier.handoff() {
                #[cfg(unix)]
                if let Some(io) = state.io.upgrade() {
                    io.forget_socket(raw_sock(&sock));
                }
                sockets.save_udp((sock.into(), state.udp_caps));
            } else if let Some(io) = state.io.upgrade() {
                io.forget_socket(raw_sock(&sock));
            }
        }
        state.service = None;
        state.io = Weak::new();
        if self.ready.finish(&self.downstream) {
            self.notify_barrier_done();
        }
    }
}

impl<H: HttpService> QuicEndpointSource<H> {
    /// Whether no event or outbound command is waiting for a pump.
    fn idle(&self) -> bool {
        self.events_pending.load(Ordering::Acquire) == 0
            && self.control_tx.is_empty()
            && self.frame_control_tx.is_empty()
            && self.outbound_tx.is_empty()
    }

    /// Whether a timeout is due. The caller holds the key, so no `pump` is inside the state.
    fn deadline_passed(&self) -> bool {
        let state = self.state.enter();
        state
            .timeouts
            .next_deadline()
            .is_some_and(|at| at <= state.now())
    }
}

impl<H: HttpService> LatticeSource for QuicEndpointSource<H> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let (pulled, completed) = self.ready.pull(&self.downstream, consumer, stop, demand);
        if completed {
            self.notify_barrier_done();
        }
        pulled
    }

    fn request(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() {
            return;
        }
        let Some(downstream) = self.downstream.fast_receiver() else {
            return;
        };
        let (pushed, completed) =
            self.ready
                .drain_to_receiver(&self.downstream, &downstream, demand);
        if completed {
            self.notify_barrier_done();
            return;
        }
        let remaining = demand.saturating_sub(pushed);
        if remaining == 0 || self.ready.is_finishing() || self.downstream.is_complete() {
            return;
        }
        if self.idle() && !self.timer_armed.load(Ordering::Acquire) {
            return;
        }
        let Some(mut key) = self.key.take() else {
            return;
        };
        if self.ready.is_finishing() {
            self.key.home(key);
            if self.ready.try_complete_if_drained(&self.downstream) {
                self.notify_barrier_done();
            }
            return;
        }
        if self.idle() && !self.deadline_passed() {
            self.key.home(key);
            return;
        }
        let seed = self.frame_seed.fetch_add(1, Ordering::Relaxed);
        key.header_mut().randomize_hash(seed.wrapping_add(1));
        downstream.push(key.into_box());
    }

    fn complete(&self) {
        self.ready.complete(&self.downstream);
        self.notify_barrier_done();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/server_quic.rs"]
mod tests;
