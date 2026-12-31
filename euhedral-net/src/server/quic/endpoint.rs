//! Binds the UDP socket and initializes endpoint state before intake starts.

use super::super::{HttpServerConfig, HttpServerCounters, StopBarrier};
use super::{QuicControl, QuicEndpointSource, QuicKeyFrame, QuicState, QuicWakeImpl};
use crate::frame::{ControlEvent, HttpService, OutboundCmd, ShardWake};
use crate::proto::h3::{H3EndpointCore, H3Role};
use crate::station::{ReadyQueue, WeakReadySink};
use crate::timeouts::Timeouts;
use crate::tls::TlsServerConfig;
use euhedral_core::generics::{DownstreamSlot, FrameSink, KeySlot, SourceCell};
use euhedral_core::impls::FrameManager;
use euhedral_data_structures::queues::MpscQueue;
use euhedral_graph::clock::Clock;
use euhedral_hashing::hasher_api::mix_with_zero_check;
use euhedral_io::{AsyncIo, OwnedSock, UdpSocketOptions};
use quinn_proto::{
    EndpointConfig as QuinnEndpointConfig, ServerConfig as QuinnServerConfig, TransportConfig,
};
use std::collections::{BTreeMap, HashMap};
use std::io;
use std::net::SocketAddr;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::Duration;

pub(super) fn build_quinn_server_config(
    tls_cfg: &TlsServerConfig,
) -> io::Result<Arc<QuinnServerConfig>> {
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

impl<H: HttpService> QuicEndpointSource<H> {
    pub(in crate::server) fn bind_socket(
        io: &AsyncIo,
        bind_addr: SocketAddr,
    ) -> io::Result<super::super::BoundUdp> {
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
        socket: &mut Option<super::super::BoundUdp>,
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
    pub(super) fn notify_intake_done(&self) {
        if !self.intake_notified.swap(true, Ordering::AcqRel) {
            self.barrier.intake_done();
        }
    }

    #[inline]
    pub(in crate::server) fn take_unstarted_socket(&self) -> Option<super::super::BoundUdp> {
        let mut state = self.state.enter();
        state
            .udp_sock
            .take()
            .map(|socket| (socket.into(), state.udp_caps))
    }

    pub(super) fn notify_barrier_done(&self) {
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
}
