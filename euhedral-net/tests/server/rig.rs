#[cfg(feature = "http2")]
use super::h2_wire::H2LoopbackClient;
use super::service::TestService;
#[cfg(feature = "http2")]
use super::support::PATIENCE;
use super::support::{SignalFrame, recv_patience, start_lattice};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use euhedral_graph::clock::Clock;
use euhedral_graph::testing::StepClock;
use euhedral_io::{AsyncIo, AsyncIoOptions};
use euhedral_net::frame::HttpService;
use euhedral_net::server::{EuhedralHttpServer, HttpServerConfig, HttpServerHandle};
use std::net::SocketAddr;
#[cfg(feature = "http2")]
use std::net::TcpStream;
use std::sync::Arc;

pub(super) struct ServerRig {
    pub(super) lattice: Arc<ControlPlaneLattice>,
    pub(super) io: Arc<AsyncIo>,
    pub(super) subgraph_sink: Arc<QueueIngestSink>,
    pub(super) handle: HttpServerHandle,
}

impl ServerRig {
    pub(super) fn start(config: HttpServerConfig, service: TestService) -> Self {
        Self::start_with_clock(config, service, Clock::wall(), false)
    }

    pub(super) fn start_stepped(
        config: HttpServerConfig,
        service: TestService,
        clock: Arc<StepClock>,
    ) -> Self {
        Self::start_with_clock(config, service, Clock::stepped(clock), false)
    }

    #[cfg(any(feature = "tls", feature = "http2"))]
    pub(super) fn start_stepped_io_deadlines(
        config: HttpServerConfig,
        service: TestService,
        clock: Arc<StepClock>,
    ) -> Self {
        // On Linux, io_uring enforces OpOptions::limit with kernel CLOCK_MONOTONIC
        // IORING_OP_LINK_TIMEOUT rather than AsyncIoOptions::clock; the positional engine
        // enforces OpOptions::limit directly against StepClock (ignored on Windows, where
        // AsyncIo already uses host StepClock deadlines).
        Self::start_with_clock(config, service, Clock::stepped(clock), true)
    }

    fn start_with_clock(
        config: HttpServerConfig,
        service: TestService,
        clock: Clock,
        positional_io: bool,
    ) -> Self {
        let lattice = start_lattice();
        let io = AsyncIo::attached(
            &lattice,
            AsyncIoOptions {
                clock: clock.clone(),
                positional_io,
                ..AsyncIoOptions::default()
            },
        )
        .expect("open AsyncIo");
        let subgraph_sink = Arc::new(QueueIngestSink::new());
        lattice.add_upstream(subgraph_sink.delegate()).unwrap();
        service.set_subgraph_sink(Arc::clone(&subgraph_sink));
        let handle = EuhedralHttpServer::serve(config, &lattice, &io, clock, service)
            .expect("serve EuhedralHttpServer");
        Self {
            lattice,
            io,
            subgraph_sink,
            handle,
        }
    }

    pub(super) fn start_custom<H: HttpService>(config: HttpServerConfig, service: H) -> Self {
        let lattice = start_lattice();
        let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
        let subgraph_sink = Arc::new(QueueIngestSink::new());
        lattice.add_upstream(subgraph_sink.delegate()).unwrap();
        let handle = EuhedralHttpServer::serve(config, &lattice, &io, Clock::wall(), service)
            .expect("serve EuhedralHttpServer");
        Self {
            lattice,
            io,
            subgraph_sink,
            handle,
        }
    }

    pub(super) fn tcp_addr(&self) -> SocketAddr {
        self.handle.tcp_addr().expect("tcp_addr configured")
    }

    #[cfg(feature = "http3")]
    pub(super) fn udp_addr(&self) -> SocketAddr {
        self.handle.udp_addr().expect("udp_addr configured")
    }

    pub(super) fn stop_now_and_verify(self) {
        let (stopped_frame, stopped_rx) = SignalFrame::pair();
        self.handle.stop_now(stopped_frame);
        recv_patience(&stopped_rx, "stop_now stopped frame");
        self.teardown_after_stopped();
    }

    pub(super) fn teardown_after_stopped(self) {
        assert_eq!(
            self.io.pending(),
            0,
            "AsyncIo must have zero pending operations after stopped fires"
        );
        drop(self.handle);
        self.io.complete_gracefully();
        self.subgraph_sink.complete_gracefully();
        self.lattice.close().wait();
    }
}

#[cfg(feature = "http2")]
pub(super) fn connect_h2c(rig: &ServerRig) -> H2LoopbackClient<TcpStream> {
    let tcp = TcpStream::connect(rig.tcp_addr()).expect("connect h2c");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    H2LoopbackClient::new(tcp)
}
