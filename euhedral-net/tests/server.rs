#![cfg(any(target_os = "linux", target_os = "android", windows))]
#![forbid(unsafe_code)]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "integration tests use std::sync channels, Mutex, and loopback blocking client sockets"
)]

use std::collections::HashMap;
use std::io::{self, Read, Write};
#[cfg(feature = "http3")]
use std::net::UdpSocket;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, Shutdown, SocketAddr, TcpListener, TcpStream};
use std::num::NonZeroU64;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::{Duration, Instant};

use bytes::Bytes;
#[cfg(feature = "http3")]
use bytes::BytesMut;
use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor};
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use euhedral_graph::clock::Clock;
use euhedral_graph::testing::StepClock;
use euhedral_hardware_utils::affinity;
use euhedral_io::{AsyncIo, AsyncIoOptions};
use euhedral_net::ManualHttpServer;
#[cfg(all(feature = "http2", any(target_os = "linux", target_os = "android")))]
use euhedral_net::conn_info::ConnInfoHandle;
#[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
use euhedral_net::error::StreamAbortReason;
use euhedral_net::error::{
    ErrorReply, ErrorReplyContext, ErrorReplyFormatter, ProtocolError, RefuseReason,
    ServerErrorOrigin,
};
use euhedral_net::frame::{
    CommunicationMethod, DetachedResponder, HttpService, RouteDecision, ServerInbound,
    ServerResponder, ServerStreamSender, StreamToken,
};
use euhedral_net::message::{HeaderList, HeaderName, HeaderValue, RequestHead, ResponseHead};
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::message::{KnownHeader, Method, Scheme, Version};
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::proto::h1::{H1Limits, TrailerPolicy};
use euhedral_net::server::{
    EuhedralHttpServer, HttpServerConfig, HttpServerConfigError, HttpServerHandle, StopPolicy,
};

#[cfg(feature = "http2")]
use euhedral_net::proto::h2::{
    H2Config, H2Conn, H2Event, H2Role,
    frame::{CLIENT_PREFACE, H2ErrorCode},
};
#[cfg(feature = "http3")]
use euhedral_net::proto::h3::{
    H3Config, H3EndpointCore, H3EndpointEvent, H3Event, H3Role, H3Transmit, frame::H3ErrorCode,
};
#[cfg(feature = "tls")]
use euhedral_net::tls::{
    AlpnProtocol, ServerCertSource, TlsOffloadMode, TlsProtocolVersion, TlsServerConfig,
    TlsServerOptions, provider,
};

#[cfg(feature = "http3")]
use quinn_proto::crypto::rustls::QuicClientConfig;
#[cfg(feature = "http3")]
use quinn_proto::{ClientConfig as QuinnClientConfig, EndpointConfig, TransportConfig};
#[cfg(feature = "tls")]
use rustls::RootCertStore;
#[cfg(feature = "tls")]
use rustls_pki_types::{CertificateDer, PrivateKeyDer, ServerName};

const PATIENCE: Duration = Duration::from_secs(20);

fn loopback_ephemeral() -> SocketAddr {
    SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0)
}

fn tcp_config(addr: SocketAddr) -> HttpServerConfig {
    HttpServerConfig {
        tcp_bind: Some(addr),
        ..HttpServerConfig::default()
    }
}

#[cfg(feature = "http3")]
fn udp_config(addr: SocketAddr, quic_tls: Arc<TlsServerConfig>) -> HttpServerConfig {
    HttpServerConfig {
        udp_bind: Some(addr),
        quic_tls: Some(quic_tls),
        ..HttpServerConfig::default()
    }
}

fn recv_patience<T>(rx: &mpsc::Receiver<T>, what: &str) -> T {
    rx.recv_timeout(PATIENCE)
        .unwrap_or_else(|err| panic!("timed out waiting for {what}: {err}"))
}

fn read_eintr<S: Read>(stream: &mut S, buf: &mut [u8]) -> io::Result<usize> {
    loop {
        match stream.read(buf) {
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}

fn write_all_eintr<S: Write>(stream: &mut S, mut data: &[u8]) -> io::Result<()> {
    while !data.is_empty() {
        match stream.write(data) {
            Ok(0) => return Err(io::Error::new(io::ErrorKind::WriteZero, "write zero")),
            Ok(n) => data = &data[n..],
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        }
    }
    loop {
        match stream.flush() {
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}

fn start_lattice() -> Arc<ControlPlaneLattice> {
    let allowed = affinity::base_mask();
    let cpus: Vec<usize> = allowed.iter().take(2).collect();
    assert!(!cpus.is_empty(), "this process must have at least one CPU");
    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    config.name = "net-http-server-test".into();
    config.shard_name = "net-http-server-test".into();
    config.allowed_cpus = cpus.into_iter().collect();
    config.shutdown_timeout = Duration::from_secs(5);
    config.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(config).unwrap();
    lattice.start().unwrap();
    lattice
}

// ---------------------------------------------------------------------------
// Signal frame helper (used for stopped, on_drain, and on_cancel callbacks)
// ---------------------------------------------------------------------------

struct SignalFrame {
    tx: Option<mpsc::Sender<()>>,
}

impl SignalFrame {
    fn pair() -> (FrameBox, mpsc::Receiver<()>) {
        let (tx, rx) = mpsc::channel();
        let frame = FrameBox::new(FrameHeader::new(7), Self { tx: Some(tx) });
        (frame, rx)
    }

    fn from_tx(tx: mpsc::Sender<()>) -> FrameBox {
        FrameBox::new(FrameHeader::new(7), Self { tx: Some(tx) })
    }
}

impl Frame for SignalFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(());
        }
        Ok(())
    }
}

struct DrainCompleteFrame {
    sender: Option<ServerStreamSender>,
    payload: &'static [u8],
    fired: Option<mpsc::Sender<()>>,
}

impl DrainCompleteFrame {
    fn into_box(
        sender: ServerStreamSender,
        payload: &'static [u8],
        fired: mpsc::Sender<()>,
    ) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(8),
            Self {
                sender: Some(sender),
                payload,
                fired: Some(fired),
            },
        )
    }
}

impl Frame for DrainCompleteFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(sender) = self.sender.take() {
            let _ = sender.send_pieces(PieceChain::single(Piece::from_static(self.payload)));
            let _ = sender.complete();
        }
        if let Some(tx) = self.fired.take() {
            let _ = tx.send(());
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Server rig with guaranteed clean shutdown & io.pending() == 0 check
// ---------------------------------------------------------------------------

struct ServerRig {
    lattice: Arc<ControlPlaneLattice>,
    io: Arc<AsyncIo>,
    subgraph_sink: Arc<QueueIngestSink>,
    handle: HttpServerHandle,
}

impl ServerRig {
    fn start(config: HttpServerConfig, service: TestService) -> Self {
        Self::start_with_clock(config, service, Clock::wall(), false)
    }

    fn start_stepped(
        config: HttpServerConfig,
        service: TestService,
        clock: Arc<StepClock>,
    ) -> Self {
        Self::start_with_clock(config, service, Clock::stepped(clock), false)
    }

    #[cfg(any(feature = "tls", feature = "http2"))]
    fn start_stepped_io_deadlines(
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

    fn start_custom<H: HttpService>(config: HttpServerConfig, service: H) -> Self {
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

    fn tcp_addr(&self) -> SocketAddr {
        self.handle.tcp_addr().expect("tcp_addr configured")
    }

    #[cfg(feature = "http3")]
    fn udp_addr(&self) -> SocketAddr {
        self.handle.udp_addr().expect("udp_addr configured")
    }

    fn stop_now_and_verify(self) {
        let (stopped_frame, stopped_rx) = SignalFrame::pair();
        self.handle.stop_now(stopped_frame);
        recv_patience(&stopped_rx, "stop_now stopped frame");
        self.teardown_after_stopped();
    }

    fn teardown_after_stopped(self) {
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

// ---------------------------------------------------------------------------
// Subgraph receiver test double for RouteDecision::AttachSubgraph
// ---------------------------------------------------------------------------

struct SubgraphTestReceiver {
    delivered: Arc<AtomicUsize>,
    sink: Arc<QueueIngestSink>,
    upstream: Mutex<Option<Arc<dyn LatticeSource>>>,
}

impl SubgraphTestReceiver {
    fn new(delivered: Arc<AtomicUsize>, sink: Arc<QueueIngestSink>) -> Arc<Self> {
        Arc::new(Self {
            delivered,
            sink,
            upstream: Mutex::new(None),
        })
    }
}

impl LatticeTerminal for SubgraphTestReceiver {
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
        upstream.request(16);
        *self.upstream.lock().expect("upstream lock") = Some(upstream);
    }
}

impl LatticeReceiver for SubgraphTestReceiver {
    fn push(&self, frame: FrameBox) {
        self.delivered.fetch_add(1, Ordering::AcqRel);
        let _ = self.sink.offer(frame);
    }

    fn on_complete(&self) {
        *self.upstream.lock().expect("upstream lock") = None;
    }

    fn on_error(&self, _error: Failure) {
        *self.upstream.lock().expect("upstream lock") = None;
    }
}

// ---------------------------------------------------------------------------
// Shared multi-route test service
// ---------------------------------------------------------------------------

struct ClientStreamAcc {
    body: Vec<u8>,
    trailer: Option<String>,
}

#[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AbortedNotice {
    reason: StreamAbortReason,
    canceled: bool,
}

struct ServiceGates {
    server_stream_sender: Mutex<Option<mpsc::Sender<ServerStreamSender>>>,
    parked_sender: Mutex<Option<mpsc::Sender<ServerStreamSender>>>,
    detached_responder: Mutex<Option<mpsc::Sender<DetachedResponder>>>,
    drain_stream_open: Mutex<Option<mpsc::Sender<()>>>,
    drain_callback_fired: Mutex<Option<mpsc::Sender<()>>>,
    hung_stream_open: Mutex<Option<mpsc::Sender<()>>>,
    hung_drain_fired: Mutex<Option<mpsc::Sender<()>>>,
    hung_cancel_fired: Mutex<Option<mpsc::Sender<()>>>,
    hung_kill_switch: Mutex<Option<Arc<AtomicBool>>>,
    #[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
    aborted: Mutex<Option<mpsc::Sender<AbortedNotice>>>,
    client_stream_data: Mutex<Option<mpsc::Sender<Vec<u8>>>>,
    subgraph_delivered: Arc<AtomicUsize>,
    subgraph_sink: Mutex<Option<Arc<QueueIngestSink>>>,
}

impl Default for ServiceGates {
    fn default() -> Self {
        Self {
            server_stream_sender: Mutex::new(None),
            parked_sender: Mutex::new(None),
            detached_responder: Mutex::new(None),
            drain_stream_open: Mutex::new(None),
            drain_callback_fired: Mutex::new(None),
            hung_stream_open: Mutex::new(None),
            hung_drain_fired: Mutex::new(None),
            hung_cancel_fired: Mutex::new(None),
            hung_kill_switch: Mutex::new(None),
            #[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
            aborted: Mutex::new(None),
            client_stream_data: Mutex::new(None),
            subgraph_delivered: Arc::new(AtomicUsize::new(0)),
            subgraph_sink: Mutex::new(None),
        }
    }
}

enum AsyncDetachedOp {
    Respond { status: u16, body: Vec<u8> },
    OpenStream { chunks: Vec<&'static [u8]> },
    SendError { status: u16, body: &'static [u8] },
    DropUnanswered,
}

struct AsyncDetachedFrame {
    detached: Option<DetachedResponder>,
    op: AsyncDetachedOp,
}

impl AsyncDetachedFrame {
    fn into_box(id_hash: u64, detached: DetachedResponder, op: AsyncDetachedOp) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(id_hash),
            Self {
                detached: Some(detached),
                op,
            },
        )
    }
}

impl Frame for AsyncDetachedFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(mut detached) = self.detached.take() else {
            return Ok(());
        };
        match &mut self.op {
            AsyncDetachedOp::Respond { status, body } => {
                let payload = std::mem::take(body);
                let _ = detached.respond(ResponseHead::new(*status), piece_from_vec(payload));
            }
            AsyncDetachedOp::OpenStream { chunks } => {
                if let Ok(sender) = detached.open_stream(ResponseHead::new(200)) {
                    for chunk in chunks.iter() {
                        let _ = sender.send_pieces(PieceChain::single(Piece::from_static(chunk)));
                    }
                    let _ = sender.complete();
                }
            }
            AsyncDetachedOp::SendError { status, body } => {
                let _ = detached.send_error(
                    *status,
                    ServerErrorOrigin::ServiceUnavailable,
                    HeaderList::new(),
                    PieceChain::single(Piece::from_static(body)),
                );
            }
            AsyncDetachedOp::DropUnanswered => {
                drop(detached);
            }
        }
        Ok(())
    }
}

struct TestServiceInner {
    gates: ServiceGates,
    client_streams: Mutex<HashMap<StreamToken, ClientStreamAcc>>,
    bidi_senders: Mutex<HashMap<StreamToken, ServerStreamSender>>,
    bidi_unary: Mutex<HashMap<StreamToken, Vec<u8>>>,
}

#[derive(Clone)]
struct TestService {
    inner: Arc<TestServiceInner>,
}

impl TestService {
    fn new() -> Self {
        Self {
            inner: Arc::new(TestServiceInner {
                gates: ServiceGates::default(),
                client_streams: Mutex::new(HashMap::new()),
                bidi_senders: Mutex::new(HashMap::new()),
                bidi_unary: Mutex::new(HashMap::new()),
            }),
        }
    }

    fn set_subgraph_sink(&self, sink: Arc<QueueIngestSink>) {
        *self.inner.gates.subgraph_sink.lock().unwrap() = Some(sink);
    }

    fn set_detached_gate(&self) -> mpsc::Receiver<DetachedResponder> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.detached_responder.lock().unwrap() = Some(tx);
        rx
    }

    fn schedule_async_detached(
        &self,
        id_hash: u64,
        detached: DetachedResponder,
        op: AsyncDetachedOp,
    ) {
        let sink = self
            .inner
            .gates
            .subgraph_sink
            .lock()
            .unwrap()
            .clone()
            .expect("subgraph sink configured");
        let _ = sink.offer(AsyncDetachedFrame::into_box(id_hash, detached, op));
    }

    fn set_server_stream_gate(&self) -> mpsc::Receiver<ServerStreamSender> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.server_stream_sender.lock().unwrap() = Some(tx);
        rx
    }

    #[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
    fn set_aborted_gate(&self) -> mpsc::Receiver<AbortedNotice> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.aborted.lock().unwrap() = Some(tx);
        rx
    }

    #[cfg(feature = "tls")]
    fn set_client_stream_data_gate(&self) -> mpsc::Receiver<Vec<u8>> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.client_stream_data.lock().unwrap() = Some(tx);
        rx
    }

    fn set_parked_gate(&self) -> mpsc::Receiver<ServerStreamSender> {
        let (tx, rx) = mpsc::channel();
        *self.inner.gates.parked_sender.lock().unwrap() = Some(tx);
        rx
    }

    fn set_drain_aware_gates(&self) -> (mpsc::Receiver<()>, mpsc::Receiver<()>) {
        let (open_tx, open_rx) = mpsc::channel();
        let (fired_tx, fired_rx) = mpsc::channel();
        *self.inner.gates.drain_stream_open.lock().unwrap() = Some(open_tx);
        *self.inner.gates.drain_callback_fired.lock().unwrap() = Some(fired_tx);
        (open_rx, fired_rx)
    }

    fn set_hung_stream_gates(
        &self,
    ) -> (mpsc::Receiver<()>, mpsc::Receiver<()>, mpsc::Receiver<()>) {
        let (open_tx, open_rx) = mpsc::channel();
        let (drain_tx, drain_rx) = mpsc::channel();
        let (cancel_tx, cancel_rx) = mpsc::channel();
        *self.inner.gates.hung_stream_open.lock().unwrap() = Some(open_tx);
        *self.inner.gates.hung_drain_fired.lock().unwrap() = Some(drain_tx);
        *self.inner.gates.hung_cancel_fired.lock().unwrap() = Some(cancel_tx);
        (open_rx, drain_rx, cancel_rx)
    }

    fn hung_kill_switch(&self) -> Option<Arc<AtomicBool>> {
        self.inner.gates.hung_kill_switch.lock().unwrap().clone()
    }

    fn subgraph_delivered(&self) -> usize {
        self.inner.gates.subgraph_delivered.load(Ordering::Acquire)
    }
}

fn chain_to_vec(chain: &PieceChain) -> Vec<u8> {
    let mut out = Vec::with_capacity(chain.len_bytes());
    for piece in chain.iter() {
        out.extend_from_slice(piece.as_slice());
    }
    out
}

fn piece_from_vec(data: Vec<u8>) -> PieceChain {
    if data.is_empty() {
        PieceChain::empty()
    } else {
        PieceChain::single(Piece::from_bytes(Bytes::from(data)))
    }
}

fn head_path(head: &RequestHead) -> &str {
    std::str::from_utf8(head.target.as_slice()).unwrap_or("")
}

impl HttpService for TestService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        match head_path(head) {
            "/unary" | "/expect-accept" | "/async-unary" | "/async-error" | "/async-drop-unary"
            | "/gated-detached" => RouteDecision::Handle {
                method: CommunicationMethod::SingleResponse,
                ordered: true,
                max_body_bytes: None,
            },
            "/limit-body" => RouteDecision::Handle {
                method: CommunicationMethod::SingleResponse,
                ordered: false,
                max_body_bytes: Some(16),
            },
            "/client-stream" | "/async-drop-cs" | "/async-error-cs" => RouteDecision::Handle {
                method: CommunicationMethod::ClientStream,
                ordered: true,
                max_body_bytes: None,
            },
            "/server-stream"
            | "/server-stream-unary"
            | "/server-stream-reject"
            | "/async-server-stream"
            | "/async-drop-ss"
            | "/parked"
            | "/drain-aware"
            | "/hung-stream" => RouteDecision::Handle {
                method: CommunicationMethod::ServerStream,
                ordered: true,
                max_body_bytes: None,
            },
            "/bidi" | "/bidi-reset" | "/bidi-early-done" | "/bidi-unary" | "/bidi-unary-early"
            | "/async-drop-bidi" | "/async-error-bidi" => RouteDecision::Handle {
                method: CommunicationMethod::Bidi,
                ordered: true,
                max_body_bytes: None,
            },
            "/bidi-limit" | "/bidi-limit-done" => RouteDecision::Handle {
                method: CommunicationMethod::Bidi,
                ordered: true,
                max_body_bytes: Some(16),
            },
            "/expect-reject" => {
                let head = ResponseHead::new(401);
                RouteDecision::EarlyResponse {
                    head,
                    body: PieceChain::single(Piece::from_static(b"denied")),
                }
            }
            "/subgraph" => {
                let sink = self
                    .inner
                    .gates
                    .subgraph_sink
                    .lock()
                    .unwrap()
                    .clone()
                    .expect("subgraph sink configured");
                RouteDecision::AttachSubgraph {
                    method: CommunicationMethod::SingleResponse,
                    ordered: true,
                    receiver: SubgraphTestReceiver::new(
                        Arc::clone(&self.inner.gates.subgraph_delivered),
                        sink,
                    ),
                }
            }
            _ => RouteDecision::EarlyResponse {
                head: ResponseHead::new(404),
                body: PieceChain::single(Piece::from_static(b"not-found")),
            },
        }
    }

    fn execute_frame(
        &self,
        header: &mut FrameHeader,
        method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        let token = responder.token();
        match (method, inbound) {
            (CommunicationMethod::SingleResponse, ServerInbound::Request { head, body, .. }) => {
                let path = head_path(head);
                match path {
                    "/async-unary" => {
                        let mut out = b"async-unary:".to_vec();
                        out.extend_from_slice(&chain_to_vec(body));
                        let detached = responder.take().expect("detach async-unary");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::Respond {
                                status: 200,
                                body: out,
                            },
                        );
                        return Ok(());
                    }
                    "/async-error" => {
                        let detached = responder.take().expect("detach async-error");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::SendError {
                                status: 503,
                                body: b"async-503",
                            },
                        );
                        return Ok(());
                    }
                    "/async-drop-unary" => {
                        let detached = responder.take().expect("detach async-drop-unary");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::DropUnanswered,
                        );
                        return Ok(());
                    }
                    "/gated-detached" => {
                        let detached = responder.take().expect("detach gated-detached");
                        if let Some(tx) = self.inner.gates.detached_responder.lock().unwrap().take()
                        {
                            let _ = tx.send(detached);
                        }
                        return Ok(());
                    }
                    _ => {}
                }
                let prefix = match path {
                    "/expect-accept" => b"accepted:".as_slice(),
                    "/subgraph" => b"subgraph:".as_slice(),
                    _ => b"unary:".as_slice(),
                };
                let mut out = Vec::with_capacity(prefix.len() + body.len_bytes());
                out.extend_from_slice(prefix);
                out.extend_from_slice(&chain_to_vec(body));

                let mut resp = ResponseHead::new(200);
                resp.headers.push(
                    HeaderName::from_bytes(b"x-method").unwrap(),
                    HeaderValue::from_bytes(b"unary").unwrap(),
                );
                if let Some(val) = head.headers.get_str("x-req") {
                    resp.headers
                        .push(HeaderName::from_bytes(b"x-req").unwrap(), val.clone());
                }
                let _ = responder.respond(resp, piece_from_vec(out));
                Ok(())
            }
            (CommunicationMethod::ClientStream, ServerInbound::StreamOpen { head }) => {
                match head_path(head) {
                    "/async-drop-cs" => {
                        let detached = responder.take().expect("detach async-drop-cs");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::DropUnanswered,
                        );
                        return Ok(());
                    }
                    "/async-error-cs" => {
                        let detached = responder.take().expect("detach async-error-cs");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::SendError {
                                status: 422,
                                body: b"async-cs-422",
                            },
                        );
                        return Ok(());
                    }
                    _ => {}
                }
                self.inner.client_streams.lock().unwrap().insert(
                    token,
                    ClientStreamAcc {
                        body: Vec::new(),
                        trailer: None,
                    },
                );
                Ok(())
            }
            (
                CommunicationMethod::ClientStream,
                ServerInbound::StreamData { pieces, end_stream },
            ) => {
                if responder.is_detached() || responder.has_responded() {
                    return Ok(());
                }
                let chunk = chain_to_vec(pieces);
                let mut map = self.inner.client_streams.lock().unwrap();
                let acc = map.entry(token).or_insert_with(|| ClientStreamAcc {
                    body: Vec::new(),
                    trailer: None,
                });
                acc.body.extend_from_slice(&chunk);
                if *end_stream {
                    let acc = map.remove(&token).unwrap();
                    drop(map);
                    if let Some(tx) = self.inner.gates.client_stream_data.lock().unwrap().take() {
                        let _ = tx.send(chunk);
                    }
                    let reply = format!(
                        "cs:{}|trailer={}",
                        String::from_utf8_lossy(&acc.body),
                        acc.trailer.as_deref().unwrap_or("none")
                    );
                    let _ = responder
                        .respond(ResponseHead::new(200), piece_from_vec(reply.into_bytes()));
                } else {
                    drop(map);
                    if let Some(tx) = self.inner.gates.client_stream_data.lock().unwrap().take() {
                        let _ = tx.send(chunk);
                    }
                }
                Ok(())
            }
            (CommunicationMethod::ClientStream, ServerInbound::StreamTrailers { trailers }) => {
                let mut map = self.inner.client_streams.lock().unwrap();
                let mut acc = map.remove(&token).unwrap_or(ClientStreamAcc {
                    body: Vec::new(),
                    trailer: None,
                });
                drop(map);
                if let Some(v) = trailers.get_str("x-trailer") {
                    acc.trailer = Some(String::from_utf8_lossy(v.as_bytes()).into_owned());
                }
                let reply = format!(
                    "cs:{}|trailer={}",
                    String::from_utf8_lossy(&acc.body),
                    acc.trailer.as_deref().unwrap_or("none")
                );
                let _ =
                    responder.respond(ResponseHead::new(200), piece_from_vec(reply.into_bytes()));
                Ok(())
            }
            (CommunicationMethod::ServerStream, ServerInbound::Request { head, body, .. }) => {
                match head_path(head) {
                    "/server-stream-unary" => {
                        let mut out = b"ss-unary:".to_vec();
                        out.extend_from_slice(&chain_to_vec(body));
                        responder
                            .respond(ResponseHead::new(200), piece_from_vec(out))
                            .expect("respond on ServerStream");
                        Ok(())
                    }
                    "/server-stream-reject" => {
                        responder
                            .respond(
                                ResponseHead::new(422),
                                PieceChain::single(Piece::from_static(b"ss-bad-body")),
                            )
                            .expect("respond 422 on ServerStream");
                        Ok(())
                    }
                    "/async-server-stream" => {
                        let detached = responder.take().expect("detach async-server-stream");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::OpenStream {
                                chunks: vec![b"async-c1:", b"async-c2"],
                            },
                        );
                        Ok(())
                    }
                    "/async-drop-ss" => {
                        let detached = responder.take().expect("detach async-drop-ss");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::DropUnanswered,
                        );
                        Ok(())
                    }
                    "/drain-aware" => {
                        let sender = responder
                            .open_stream(ResponseHead::new(200))
                            .expect("open drain-aware stream");
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"initial:")));
                        let fired_tx = self
                            .inner
                            .gates
                            .drain_callback_fired
                            .lock()
                            .unwrap()
                            .take()
                            .expect("drain callback tx");
                        let _ = responder
                            .drain_handle()
                            .on_drain(DrainCompleteFrame::into_box(
                                sender,
                                b"final-drain",
                                fired_tx,
                            ));
                        if let Some(tx) = self.inner.gates.drain_stream_open.lock().unwrap().take()
                        {
                            let _ = tx.send(());
                        }
                        Ok(())
                    }
                    "/hung-stream" => {
                        if let Some(ks) = header.kill_switch() {
                            *self.inner.gates.hung_kill_switch.lock().unwrap() =
                                Some(Arc::clone(ks));
                        }
                        let sender = responder
                            .open_stream(ResponseHead::new(200))
                            .expect("open hung stream");
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"started:")));
                        if let Some(tx) = self.inner.gates.hung_drain_fired.lock().unwrap().take() {
                            let _ = responder.drain_handle().on_drain(SignalFrame::from_tx(tx));
                        }
                        if let Some(tx) = self.inner.gates.hung_cancel_fired.lock().unwrap().take()
                        {
                            let _ = responder
                                .cancel_handle()
                                .on_cancel(SignalFrame::from_tx(tx));
                        }
                        if let Some(tx) = self.inner.gates.hung_stream_open.lock().unwrap().take() {
                            let _ = tx.send(());
                        }
                        // A test that wants the stream's sender takes it; otherwise it stays hung.
                        if let Some(tx) = self.inner.gates.parked_sender.lock().unwrap().take() {
                            let _ = tx.send(sender);
                        } else {
                            std::mem::forget(sender);
                        }
                        Ok(())
                    }
                    "/parked" => {
                        let sender = responder
                            .open_stream(ResponseHead::new(200))
                            .expect("open parked stream");
                        if let Some(tx) = self.inner.gates.parked_sender.lock().unwrap().take() {
                            let _ = tx.send(sender);
                        }
                        Ok(())
                    }
                    _ => {
                        let sender = responder
                            .open_stream(ResponseHead::new(200))
                            .expect("open server stream");
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"chunk-1:")));
                        if let Some(tx) =
                            self.inner.gates.server_stream_sender.lock().unwrap().take()
                        {
                            let _ = tx.send(sender);
                        } else {
                            let _ = sender
                                .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2:")));
                            let mut trailers = HeaderList::new();
                            trailers.push(
                                HeaderName::from_bytes(b"x-done").unwrap(),
                                HeaderValue::from_bytes(b"yes").unwrap(),
                            );
                            let _ = sender.send_trailers(trailers);
                        }
                        Ok(())
                    }
                }
            }
            (CommunicationMethod::Bidi, ServerInbound::StreamOpen { head }) => {
                match head_path(head) {
                    "/bidi-unary" => {
                        self.inner
                            .bidi_unary
                            .lock()
                            .unwrap()
                            .insert(token, Vec::new());
                        return Ok(());
                    }
                    "/bidi-unary-early" | "/bidi-limit-done" => {
                        responder
                            .respond(
                                ResponseHead::new(200),
                                PieceChain::single(Piece::from_static(b"bidi-early-unary")),
                            )
                            .expect("early respond on Bidi");
                        return Ok(());
                    }
                    "/async-drop-bidi" => {
                        let detached = responder.take().expect("detach async-drop-bidi");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::DropUnanswered,
                        );
                        return Ok(());
                    }
                    "/async-error-bidi" => {
                        let detached = responder.take().expect("detach async-error-bidi");
                        self.schedule_async_detached(
                            header.id_hash(),
                            detached,
                            AsyncDetachedOp::SendError {
                                status: 422,
                                body: b"async-bidi-422",
                            },
                        );
                        return Ok(());
                    }
                    _ => {}
                }
                let sender = responder
                    .open_stream(ResponseHead::new(200))
                    .expect("open bidi stream");
                match head_path(head) {
                    "/bidi-reset" => {
                        let _ = sender.reset(ProtocolError::Canceled);
                    }
                    "/bidi-early-done" => {
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"early-ok")));
                        let _ = sender.complete();
                    }
                    _ => {
                        self.inner
                            .bidi_senders
                            .lock()
                            .unwrap()
                            .insert(token, sender);
                    }
                }
                Ok(())
            }
            (CommunicationMethod::Bidi, ServerInbound::StreamData { pieces, end_stream }) => {
                let unary_done = {
                    let mut map = self.inner.bidi_unary.lock().unwrap();
                    if let Some(buf) = map.get_mut(&token) {
                        buf.extend_from_slice(&chain_to_vec(pieces));
                        if *end_stream {
                            map.remove(&token)
                        } else {
                            return Ok(());
                        }
                    } else {
                        None
                    }
                };
                if let Some(buf) = unary_done {
                    let mut out = b"bidi-unary:".to_vec();
                    out.extend_from_slice(&buf);
                    let _ = responder.respond(ResponseHead::new(200), piece_from_vec(out));
                    return Ok(());
                }
                let payload = chain_to_vec(pieces);
                if !payload.is_empty() {
                    let mut out = Vec::with_capacity(5 + payload.len());
                    out.extend_from_slice(b"echo:");
                    out.extend_from_slice(&payload);
                    if let Some(sender) = self.inner.bidi_senders.lock().unwrap().get(&token) {
                        let _ = sender.send_pieces(piece_from_vec(out));
                    }
                }
                if *end_stream
                    && let Some(sender) = self.inner.bidi_senders.lock().unwrap().remove(&token)
                {
                    let _ = sender.complete();
                }
                Ok(())
            }
            (CommunicationMethod::Bidi, ServerInbound::StreamTrailers { .. }) => {
                if let Some(buf) = self.inner.bidi_unary.lock().unwrap().remove(&token) {
                    let mut out = b"bidi-unary:".to_vec();
                    out.extend_from_slice(&buf);
                    let _ = responder.respond(ResponseHead::new(200), piece_from_vec(out));
                    return Ok(());
                }
                if let Some(sender) = self.inner.bidi_senders.lock().unwrap().remove(&token) {
                    let _ = sender.complete();
                }
                Ok(())
            }
            (_, ServerInbound::StreamAborted { reason }) => {
                #[cfg(any(feature = "tls", feature = "http2", feature = "http3"))]
                if let Some(tx) = self.inner.gates.aborted.lock().unwrap().take() {
                    let _ = tx.send(AbortedNotice {
                        reason: *reason,
                        canceled: responder.is_canceled(),
                    });
                }
                #[cfg(not(any(feature = "tls", feature = "http2", feature = "http3")))]
                let _ = reason;
                self.inner.client_streams.lock().unwrap().remove(&token);
                self.inner.bidi_senders.lock().unwrap().remove(&token);
                self.inner.bidi_unary.lock().unwrap().remove(&token);
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

// ---------------------------------------------------------------------------
// Custom and panicking ErrorReplyFormatter test doubles
// ---------------------------------------------------------------------------

struct CustomErrorFormatter;

impl ErrorReplyFormatter for CustomErrorFormatter {
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        let mut headers = HeaderList::new();
        headers.push(
            HeaderName::from_bytes(b"x-error-origin").unwrap(),
            HeaderValue::from_bytes(format!("{:?}", ctx.origin).as_bytes()).unwrap(),
        );
        let body = format!("custom-error-{}", ctx.status);
        ErrorReply {
            status: ctx.status,
            headers,
            body: piece_from_vec(body.into_bytes()),
        }
    }
}

struct PanickingErrorFormatter;

impl ErrorReplyFormatter for PanickingErrorFormatter {
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        panic!("intentional formatter panic for status {}", ctx.status);
    }
}

#[cfg(feature = "tls")]
#[path = "unit/test_certs.rs"]
mod test_certs;
#[cfg(feature = "tls")]
use test_certs::make_test_ca_and_leaf_cert;

#[cfg(feature = "tls")]
fn make_tcp_tls_server_config(
    ca: CertificateDer<'static>,
    leaf: CertificateDer<'static>,
    key: PrivateKeyDer<'static>,
    alpn: Vec<AlpnProtocol>,
    offload: TlsOffloadMode,
) -> Arc<TlsServerConfig> {
    let mut opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![leaf, ca],
        key,
    });
    opts.alpn_protocols = alpn;
    opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    opts.offload = offload;
    Arc::new(TlsServerConfig::new(opts).expect("build TlsServerConfig"))
}

#[cfg(feature = "http3")]
fn make_quic_tls_server_config(
    ca: CertificateDer<'static>,
    leaf: CertificateDer<'static>,
    key: PrivateKeyDer<'static>,
) -> Arc<TlsServerConfig> {
    let mut opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![leaf, ca],
        key,
    });
    opts.alpn_protocols = vec![AlpnProtocol::Http3];
    opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    opts.offload = TlsOffloadMode::UserspaceOnly;
    Arc::new(TlsServerConfig::new_for_quic(opts).expect("build QUIC TlsServerConfig"))
}

#[cfg(feature = "tls")]
fn make_rustls_client_config(
    ca: CertificateDer<'static>,
    alpn: &[&[u8]],
) -> Arc<rustls::ClientConfig> {
    let mut roots = RootCertStore::empty();
    roots.add(ca).expect("add test CA");
    let mut cfg = rustls::ClientConfig::builder_with_provider(Arc::clone(provider()))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("tls 1.3")
        .with_root_certificates(roots)
        .with_no_client_auth();
    cfg.alpn_protocols = alpn.iter().map(|p| p.to_vec()).collect();
    Arc::new(cfg)
}

#[cfg(feature = "tls")]
fn connect_tls(
    addr: SocketAddr,
    client_cfg: Arc<rustls::ClientConfig>,
) -> io::Result<rustls::StreamOwned<rustls::ClientConnection, TcpStream>> {
    let tcp = TcpStream::connect(addr)?;
    tcp.set_nodelay(true)?;
    tcp.set_read_timeout(Some(PATIENCE))?;
    tcp.set_write_timeout(Some(PATIENCE))?;
    let server_name = ServerName::try_from("localhost").expect("valid server name");
    let conn = rustls::ClientConnection::new(client_cfg, server_name)
        .map_err(|e| io::Error::other(e.to_string()))?;
    let mut stream = rustls::StreamOwned::new(conn, tcp);
    while stream.conn.is_handshaking() {
        match stream.conn.complete_io(&mut stream.sock) {
            Ok(_) => {}
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        }
    }
    Ok(stream)
}

// ---------------------------------------------------------------------------
// Minimal deterministic HTTP/1.1 client wire helpers (plain TCP & TLS)
// ---------------------------------------------------------------------------

struct H1Head {
    status: u16,
    headers: Vec<(String, String)>,
}

impl H1Head {
    fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }
}

fn read_until_marker<S: Read>(stream: &mut S, buf: &mut Vec<u8>, marker: &[u8]) -> usize {
    let mut tmp = [0u8; 4096];
    loop {
        if let Some(pos) = buf.windows(marker.len()).position(|w| w == marker) {
            return pos;
        }
        let n = read_eintr(stream, &mut tmp).expect("read while scanning for HTTP/1.1 marker");
        assert!(n > 0, "unexpected EOF while waiting for marker {marker:?}");
        buf.extend_from_slice(&tmp[..n]);
    }
}

fn h1_read_head<S: Read>(stream: &mut S, buf: &mut Vec<u8>) -> H1Head {
    let end = read_until_marker(stream, buf, b"\r\n\r\n");
    let head_bytes = buf.drain(..end + 4).collect::<Vec<u8>>();
    let text = std::str::from_utf8(&head_bytes[..end]).expect("utf8 head");
    let mut lines = text.split("\r\n");
    let status_line = lines.next().expect("status line");
    let status: u16 = status_line
        .split_whitespace()
        .nth(1)
        .expect("status code")
        .parse()
        .expect("numeric status");
    let mut headers = Vec::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            headers.push((k.trim().to_ascii_lowercase(), v.trim().to_string()));
        }
    }
    H1Head { status, headers }
}

fn h1_read_exact_body<S: Read>(stream: &mut S, buf: &mut Vec<u8>, len: usize) -> Vec<u8> {
    let mut tmp = [0u8; 4096];
    while buf.len() < len {
        let n = read_eintr(stream, &mut tmp).expect("read fixed body");
        assert!(n > 0, "unexpected EOF reading fixed body");
        buf.extend_from_slice(&tmp[..n]);
    }
    buf.drain(..len).collect()
}

fn h1_read_next_chunk<S: Read>(
    stream: &mut S,
    buf: &mut Vec<u8>,
) -> (Option<Vec<u8>>, Vec<(String, String)>) {
    let line_end = read_until_marker(stream, buf, b"\r\n");
    let size_line = buf.drain(..line_end + 2).collect::<Vec<u8>>();
    let size_str = std::str::from_utf8(&size_line[..line_end])
        .expect("utf8 chunk size")
        .split(';')
        .next()
        .unwrap()
        .trim();
    let size = usize::from_str_radix(size_str, 16).expect("hex chunk size");
    if size == 0 {
        let mut trailers = Vec::new();
        loop {
            let t_end = read_until_marker(stream, buf, b"\r\n");
            let t_line = buf.drain(..t_end + 2).collect::<Vec<u8>>();
            if t_end == 0 {
                break;
            }
            let s = std::str::from_utf8(&t_line[..t_end]).expect("utf8 trailer");
            if let Some((k, v)) = s.split_once(':') {
                trailers.push((k.trim().to_ascii_lowercase(), v.trim().to_string()));
            }
        }
        return (None, trailers);
    }
    let mut data = h1_read_exact_body(stream, buf, size + 2);
    assert_eq!(&data[size..], b"\r\n", "chunk CRLF terminator");
    data.truncate(size);
    (Some(data), Vec::new())
}

fn h1_exchange_fixed<S: Read + Write>(
    stream: &mut S,
    buf: &mut Vec<u8>,
    raw_request: &[u8],
) -> (H1Head, Vec<u8>) {
    write_all_eintr(stream, raw_request).expect("write h1 request");
    let head = h1_read_head(stream, buf);
    let body = if let Some(cl) = head.header("content-length") {
        let len: usize = cl.parse().expect("content-length");
        h1_read_exact_body(stream, buf, len)
    } else if head
        .header("transfer-encoding")
        .is_some_and(|v| v.to_ascii_lowercase().contains("chunked"))
    {
        let mut out = Vec::new();
        loop {
            let (chunk, _) = h1_read_next_chunk(stream, buf);
            match chunk {
                Some(c) => out.extend_from_slice(&c),
                None => break,
            }
        }
        out
    } else {
        Vec::new()
    };
    (head, body)
}

fn run_h1_four_shapes_suite<S: Read + Write>(
    mut stream: S,
    service: &TestService,
    expect_alt_svc: Option<&str>,
) {
    let mut buf = Vec::new();

    // 1. SingleResponse + header echo + Alt-Svc verification.
    let (head, body) = h1_exchange_fixed(
        &mut stream,
        &mut buf,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nX-Req: ping\r\nContent-Length: 5\r\n\r\nhello",
    );
    assert_eq!(head.status, 200);
    assert_eq!(head.header("x-method"), Some("unary"));
    assert_eq!(head.header("x-req"), Some("ping"));
    if let Some(expected_alt) = expect_alt_svc {
        assert_eq!(head.header("alt-svc"), Some(expected_alt));
    }
    assert_eq!(body, b"unary:hello");

    // 2. ClientStream with chunked body + trailers (on same keep-alive connection).
    let (head, body) = h1_exchange_fixed(
        &mut stream,
        &mut buf,
        b"POST /client-stream HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n\
          3\r\nfoo\r\n3\r\nbar\r\n0\r\nX-Trailer: tr-ok\r\n\r\n",
    );
    assert_eq!(head.status, 200);
    assert_eq!(body, b"cs:foobar|trailer=tr-ok");

    // 3. ServerStream with synchronization gate proving chunk 1 arrives BEFORE chunk 2 is sent.
    let sender_rx = service.set_server_stream_gate();
    write_all_eintr(
        &mut stream,
        b"GET /server-stream HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .expect("write server-stream req");
    let sender = recv_patience(&sender_rx, "server stream chunk 1 sent + sender");
    let head = h1_read_head(&mut stream, &mut buf);
    assert_eq!(head.status, 200);
    let (chunk1, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert_eq!(chunk1.as_deref(), Some(b"chunk-1:".as_slice()));

    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2:")))
        .expect("send chunk 2");
    let mut trailers = HeaderList::new();
    trailers.push(
        HeaderName::from_bytes(b"x-done").unwrap(),
        HeaderValue::from_bytes(b"yes").unwrap(),
    );
    sender.send_trailers(trailers).expect("send trailers");
    let (chunk2, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert_eq!(chunk2.as_deref(), Some(b"chunk-2:".as_slice()));
    let (end, trailers) = h1_read_next_chunk(&mut stream, &mut buf);
    assert!(end.is_none(), "expected terminating 0-chunk");
    assert!(
        trailers.iter().any(|(k, v)| k == "x-done" && v == "yes"),
        "expected x-done: yes trailer, got {trailers:?}"
    );

    // 4. Bidi full-duplex interleaved streaming over chunked HTTP/1.1.
    write_all_eintr(
        &mut stream,
        b"POST /bidi HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n\
          5\r\nfirst\r\n",
    )
    .expect("write bidi head + chunk 1");
    let head = h1_read_head(&mut stream, &mut buf);
    assert_eq!(head.status, 200);
    let (echo1, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert_eq!(echo1.as_deref(), Some(b"echo:first".as_slice()));

    write_all_eintr(&mut stream, b"6\r\nsecond\r\n0\r\n\r\n").expect("write bidi chunk 2 + end");
    let (echo2, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert_eq!(echo2.as_deref(), Some(b"echo:second".as_slice()));
    let (bidi_end, _) = h1_read_next_chunk(&mut stream, &mut buf);
    assert!(bidi_end.is_none(), "expected bidi stream end");

    // 5. RouteDecision::AttachSubgraph via StreamSourceHandle.
    let before = service.subgraph_delivered();
    let (head, body) = h1_exchange_fixed(
        &mut stream,
        &mut buf,
        b"POST /subgraph HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\nsub",
    );
    assert_eq!(head.status, 200);
    assert_eq!(body, b"subgraph:sub");
    assert_eq!(service.subgraph_delivered(), before + 1);
}

// ---------------------------------------------------------------------------
// HTTP/1.1 Tests (Plain TCP, Expect: 100-continue, ErrorFormatters, Sharding)
// ---------------------------------------------------------------------------

#[test]
fn h1_plain_four_shapes_and_alt_svc() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h1.trailer_policy = TrailerPolicy::Accept {
        max_bytes: 4096,
        max_headers: 16,
    };
    cfg.alt_svc = Some(HeaderValue::from_bytes(b"h3=\":443\"; ma=86400").unwrap());
    let rig = ServerRig::start(cfg, service.clone());

    let tcp = TcpStream::connect(rig.tcp_addr()).expect("connect h1 tcp");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();

    run_h1_four_shapes_suite(tcp, &service, Some("h3=\":443\"; ma=86400"));
    assert!(rig.handle.counters().accepted() >= 1);
    assert!(rig.handle.counters().requests() >= 5);
    rig.stop_now_and_verify();
}

#[test]
fn h1_expect_100_continue_accept_and_early_reject() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h1 = H1Limits {
        max_body_bytes: 32,
        ..H1Limits::default()
    };
    let rig = ServerRig::start(cfg, service);

    // 1. Accept: server sends 100 Continue -> client writes body -> server replies 200 OK.
    {
        let mut tcp = TcpStream::connect(rig.tcp_addr()).expect("connect");
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        write_all_eintr(
            &mut tcp,
            b"POST /expect-accept HTTP/1.1\r\nHost: localhost\r\nExpect: 100-continue\r\nContent-Length: 4\r\n\r\n",
        )
        .unwrap();
        let interim = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(interim.status, 100, "expected 100 Continue");
        write_all_eintr(&mut tcp, b"body").unwrap();
        let final_head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(final_head.status, 200);
        let cl: usize = final_head
            .header("content-length")
            .unwrap()
            .parse()
            .unwrap();
        let body = h1_read_exact_body(&mut tcp, &mut buf, cl);
        assert_eq!(body, b"accepted:body");
    }

    // 2. Early reject by RouteDecision::EarlyResponse (401 without 100 Continue).
    {
        let mut tcp = TcpStream::connect(rig.tcp_addr()).expect("connect");
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        write_all_eintr(
            &mut tcp,
            b"POST /expect-reject HTTP/1.1\r\nHost: localhost\r\nExpect: 100-continue\r\nContent-Length: 4\r\n\r\n",
        )
        .unwrap();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 401, "must skip 100 Continue and reply 401");
        let cl: usize = head.header("content-length").unwrap().parse().unwrap();
        let body = h1_read_exact_body(&mut tcp, &mut buf, cl);
        assert_eq!(body, b"denied");
    }

    // 3. Early reject by max_body_bytes limit (413 without 100 Continue).
    {
        let mut tcp = TcpStream::connect(rig.tcp_addr()).expect("connect");
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        write_all_eintr(
            &mut tcp,
            b"POST /limit-body HTTP/1.1\r\nHost: localhost\r\nExpect: 100-continue\r\nContent-Length: 100\r\n\r\n",
        )
        .unwrap();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 413, "must skip 100 Continue and reply 413");
    }

    rig.stop_now_and_verify();
}

#[test]
fn h1_custom_and_panicking_error_reply_formatters() {
    // 1. Custom formatter produces custom header and body on 413 Payload Too Large.
    {
        let service = TestService::new();
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.error_formatter = Arc::new(CustomErrorFormatter);
        let rig = ServerRig::start(cfg, service);

        let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        let (head, body) = h1_exchange_fixed(
            &mut tcp,
            &mut buf,
            b"POST /limit-body HTTP/1.1\r\nHost: localhost\r\nContent-Length: 64\r\n\r\n",
        );
        assert_eq!(head.status, 413);
        assert!(head.header("x-error-origin").is_some());
        assert_eq!(body, b"custom-error-413");
        assert_eq!(rig.handle.counters().error_format_fallbacks(), 0);
        rig.stop_now_and_verify();
    }

    // 2. Panicking formatter is caught via catch_unwind, emits safe fallback reply, and
    //    increments counters.error_format_fallbacks().
    {
        let service = TestService::new();
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.error_formatter = Arc::new(PanickingErrorFormatter);
        let rig = ServerRig::start(cfg, service);

        let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        let (head, _body) = h1_exchange_fixed(
            &mut tcp,
            &mut buf,
            b"POST /limit-body HTTP/1.1\r\nHost: localhost\r\nContent-Length: 64\r\n\r\n",
        );
        assert_eq!(head.status, 413);
        assert!(
            rig.handle.counters().error_format_fallbacks() >= 1,
            "panicking ErrorReplyFormatter must increment error_format_fallbacks"
        );
        rig.stop_now_and_verify();
    }
}

#[test]
fn h1_max_connections_cap_rejects_excess() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.max_connections = 1;
    let rig = ServerRig::start(cfg, service);

    let mut c1 = TcpStream::connect(rig.tcp_addr()).unwrap();
    c1.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut buf1 = Vec::new();
    let (h1, b1) = h1_exchange_fixed(
        &mut c1,
        &mut buf1,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nok",
    );
    assert_eq!(h1.status, 200);
    assert_eq!(b1, b"unary:ok");

    let mut c2 = TcpStream::connect(rig.tcp_addr()).unwrap();
    c2.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut tmp = [0u8; 16];
    let res = read_eintr(&mut c2, &mut tmp);
    assert!(
        matches!(res, Ok(0) | Err(_)),
        "excess connection must be closed/reset, got {res:?}"
    );
    assert!(
        rig.handle.counters().rejected_at_cap() >= 1,
        "rejected_at_cap counter must increment"
    );

    drop(c1);
    drop(c2);
    rig.stop_now_and_verify();
}

// ---------------------------------------------------------------------------
// HTTP/1.1 over TLS (UserspaceOnly + Auto kTLS) & Live reload_tls
// ---------------------------------------------------------------------------

#[cfg(feature = "tls")]
#[test]
fn h1_tls_userspace_and_auto_ktls_four_shapes() {
    for offload in [TlsOffloadMode::UserspaceOnly, TlsOffloadMode::Auto] {
        let (ca, leaf, key) = make_test_ca_and_leaf_cert([0x11; 32], [0x22; 32], b"EuhedralTestCA");
        let server_tls =
            make_tcp_tls_server_config(ca.clone(), leaf, key, vec![AlpnProtocol::Http11], offload);
        let service = TestService::new();
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.h1.trailer_policy = TrailerPolicy::Accept {
            max_bytes: 4096,
            max_headers: 16,
        };
        cfg.tls = Some(server_tls);
        let rig = ServerRig::start(cfg, service.clone());

        let client_cfg = make_rustls_client_config(ca, &[b"http/1.1"]);
        let stream = connect_tls(rig.tcp_addr(), client_cfg).expect("connect h1 tls");
        assert_eq!(stream.conn.alpn_protocol(), Some(b"http/1.1".as_slice()));
        run_h1_four_shapes_suite(stream, &service, None);

        rig.stop_now_and_verify();
    }
}

#[cfg(feature = "tls")]
#[test]
fn live_reload_tls_switches_new_connections_while_keeping_existing_alive() {
    let (ca_a, leaf_a, key_a) =
        make_test_ca_and_leaf_cert([0x31; 32], [0x32; 32], b"EuhedralTestCA-A");
    let (ca_b, leaf_b, key_b) =
        make_test_ca_and_leaf_cert([0x41; 32], [0x42; 32], b"EuhedralTestCA-B");

    let tls_a = make_tcp_tls_server_config(
        ca_a.clone(),
        leaf_a,
        key_a,
        vec![AlpnProtocol::Http11],
        TlsOffloadMode::UserspaceOnly,
    );
    let tls_b = make_tcp_tls_server_config(
        ca_b.clone(),
        leaf_b,
        key_b,
        vec![AlpnProtocol::Http11],
        TlsOffloadMode::UserspaceOnly,
    );

    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.tls = Some(tls_a);
    let rig = ServerRig::start(cfg, service);

    let client_a = make_rustls_client_config(ca_a, &[b"http/1.1"]);
    let client_b = make_rustls_client_config(ca_b, &[b"http/1.1"]);

    // 1. Establish keep-alive connection A verified against CA A and complete request 1.
    let mut conn_a = connect_tls(rig.tcp_addr(), Arc::clone(&client_a)).expect("connect cert A");
    let mut buf_a = Vec::new();
    let (h1, b1) = h1_exchange_fixed(
        &mut conn_a,
        &mut buf_a,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\na1",
    );
    assert_eq!(h1.status, 200);
    assert_eq!(b1, b"unary:a1");

    // 2. Live reload to cert B via ControlInbox (zero locks, zero restart).
    rig.handle.reload_tls(tls_b);

    // 3. New connection B must present cert B (verified against CA B).
    let deadline = Instant::now() + PATIENCE;
    let mut conn_b = loop {
        match connect_tls(rig.tcp_addr(), Arc::clone(&client_b)) {
            Ok(s) => break s,
            Err(_) if Instant::now() < deadline => {
                std::thread::yield_now();
            }
            Err(err) => panic!("new connection never observed reloaded cert B: {err}"),
        }
    };
    let mut buf_b = Vec::new();
    let (hb, bb) = h1_exchange_fixed(
        &mut conn_b,
        &mut buf_b,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nb1",
    );
    assert_eq!(hb.status, 200);
    assert_eq!(bb, b"unary:b1");

    // 4. Confirm new connections trusting only CA A fail verification after reload.
    assert!(
        connect_tls(rig.tcp_addr(), client_a).is_err(),
        "new connection trusting only CA A must fail after reload_tls to CA B"
    );

    // 5. Existing keep-alive connection A MUST still serve request 2 cleanly!
    let (h2, b2) = h1_exchange_fixed(
        &mut conn_a,
        &mut buf_a,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\na2",
    );
    assert_eq!(h2.status, 200);
    assert_eq!(b2, b"unary:a2");

    drop(conn_a);
    drop(conn_b);
    rig.stop_now_and_verify();
}

// ---------------------------------------------------------------------------
// HTTP/2 Loopback Client & Tests (h2c prior knowledge + TLS ALPN h2)
// ---------------------------------------------------------------------------

#[cfg(feature = "http2")]
#[derive(Default)]
struct H2StreamState {
    status: Option<u16>,
    headers: HeaderList,
    body: Vec<u8>,
    trailers: Option<HeaderList>,
    ended: bool,
    reset: bool,
    reset_raw_code: Option<u32>,
}

#[cfg(feature = "http2")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum H2DrainOutcome {
    Matched,
    PeerEof,
    PeerAborted,
}

#[cfg(feature = "http2")]
struct H2LoopbackClient<S: Read + Write> {
    stream: S,
    h2: H2Conn,
    events: Vec<H2Event>,
    streams: HashMap<u32, H2StreamState>,
    goaway_seen: bool,
}

#[cfg(feature = "http2")]
impl<S: Read + Write> H2LoopbackClient<S> {
    fn new(stream: S) -> Self {
        let mut client = Self {
            stream,
            h2: H2Conn::new(H2Role::Client, H2Config::default()).expect("client H2Conn"),
            events: Vec::new(),
            streams: HashMap::new(),
            goaway_seen: false,
        };
        client.flush_out();
        client
    }

    fn flush_out(&mut self) {
        let mut chain = PieceChain::empty();
        while self.h2.has_pending_write() {
            let wrote = self.h2.poll_write(&mut chain, 64 * 1024);
            if wrote == 0 {
                break;
            }
        }
        if !chain.is_empty() {
            let flat = chain_to_vec(&chain);
            write_all_eintr(&mut self.stream, &flat).expect("write h2 bytes");
        }
    }

    fn feed_wire_bytes(&mut self, bytes: &[u8]) {
        let piece = Piece::from_bytes(Bytes::copy_from_slice(bytes));
        self.h2
            .feed(piece, &mut self.events)
            .expect("feed h2 bytes");
        let drained = std::mem::take(&mut self.events);
        for ev in drained {
            match ev {
                H2Event::ResponseHeaders {
                    stream_id,
                    head,
                    end_stream,
                } => {
                    let st = self.streams.entry(stream_id).or_default();
                    st.status = Some(head.status);
                    st.headers = head.headers;
                    if end_stream {
                        st.ended = true;
                    }
                }
                H2Event::Data {
                    stream_id,
                    data,
                    end_stream,
                } => {
                    let len = data.len() as u32;
                    let st = self.streams.entry(stream_id).or_default();
                    st.body.extend_from_slice(data.as_slice());
                    if end_stream {
                        st.ended = true;
                    }
                    if len > 0 {
                        self.h2.credit_stream_recv(stream_id, len);
                    }
                }
                H2Event::Trailers {
                    stream_id,
                    trailers,
                } => {
                    let st = self.streams.entry(stream_id).or_default();
                    st.trailers = Some(trailers);
                    st.ended = true;
                }
                H2Event::StreamReset {
                    stream_id,
                    raw_code,
                    ..
                } => {
                    let st = self.streams.entry(stream_id).or_default();
                    st.reset = true;
                    st.reset_raw_code = Some(raw_code);
                    st.ended = true;
                }
                H2Event::GoAway { .. } => {
                    self.goaway_seen = true;
                }
                _ => {}
            }
        }
    }

    fn pump_once(&mut self) {
        self.flush_out();
        let mut buf = [0u8; 16 * 1024];
        let n = read_eintr(&mut self.stream, &mut buf).expect("read h2 wire bytes");
        assert!(n > 0, "unexpected EOF on HTTP/2 connection");
        self.feed_wire_bytes(&buf[..n]);
        self.flush_out();
    }

    /// Reads frames from a closing connection without writing back to the socket (writing
    /// `SETTINGS ACK` or `WINDOW_UPDATE` into a peer-closed socket triggers a TCP RST).
    fn drain_read_only_until<F: Fn(&Self) -> bool>(
        &mut self,
        what: &str,
        pred: F,
    ) -> H2DrainOutcome {
        let deadline = Instant::now() + PATIENCE;
        let mut buf = [0u8; 16 * 1024];
        while !pred(self) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for H2: {what}"
            );
            match read_eintr(&mut self.stream, &mut buf) {
                Ok(0) => return H2DrainOutcome::PeerEof,
                Ok(n) => self.feed_wire_bytes(&buf[..n]),
                Err(err)
                    if matches!(
                        err.kind(),
                        io::ErrorKind::ConnectionReset | io::ErrorKind::ConnectionAborted
                    ) =>
                {
                    return H2DrainOutcome::PeerAborted;
                }
                Err(err) => panic!("read h2 wire bytes ({what}): {err}"),
            }
        }
        H2DrainOutcome::Matched
    }

    fn drive_until<F: Fn(&Self) -> bool>(&mut self, what: &str, pred: F) {
        let deadline = Instant::now() + PATIENCE;
        while !pred(self) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for H2: {what}"
            );
            self.pump_once();
        }
    }

    fn drive_while_progressing(
        &mut self,
        what: &str,
        pred: impl Fn(&Self) -> bool,
        progress: impl Fn(&Self) -> usize,
    ) {
        let mut deadline = Instant::now() + PATIENCE;
        let mut last = progress(self);
        while !pred(self) {
            assert!(
                Instant::now() < deadline,
                "timed out with no progress waiting for H2: {what} (stuck at {last} bytes)"
            );
            self.pump_once();
            let now = progress(self);
            if now != last {
                last = now;
                deadline = Instant::now() + PATIENCE;
            }
        }
    }

    fn queue_request(&mut self, method: Method, path: &str, end_stream: bool) -> u32 {
        let mut head = RequestHead::new(
            method,
            Piece::from_bytes(Bytes::copy_from_slice(path.as_bytes())),
        )
        .with_version(Version::Http2)
        .with_scheme(Scheme::Http);
        head.headers.push(
            HeaderName::Known(KnownHeader::Host),
            HeaderValue::from_bytes(b"localhost").unwrap(),
        );
        self.h2
            .open_request(&head, end_stream)
            .expect("send h2 request")
    }

    fn send_request(&mut self, method: Method, path: &str, end_stream: bool) -> u32 {
        let sid = self.queue_request(method, path, end_stream);
        self.flush_out();
        sid
    }
}

#[cfg(feature = "http2")]
fn run_h2_full_suite<S: Read + Write>(stream: S, service: &TestService) {
    let mut client = H2LoopbackClient::new(stream);

    // 1. SingleResponse.
    let s1 = client.send_request(Method::Post, "/unary", false);
    client
        .h2
        .send_data(s1, PieceChain::single(Piece::from_static(b"h2-body")), true)
        .unwrap();
    client.drive_until("h2 unary complete", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended)
    });
    let st1 = client.streams.remove(&s1).unwrap();
    assert_eq!(st1.status, Some(200));
    assert_eq!(st1.body, b"unary:h2-body");

    // 2. ClientStream + trailers.
    let s2 = client.send_request(Method::Post, "/client-stream", false);
    client
        .h2
        .send_data(s2, PieceChain::single(Piece::from_static(b"ab")), false)
        .unwrap();
    client
        .h2
        .send_data(s2, PieceChain::single(Piece::from_static(b"cd")), false)
        .unwrap();
    let mut req_trailers = HeaderList::new();
    req_trailers.push(
        HeaderName::from_bytes(b"x-trailer").unwrap(),
        HeaderValue::from_bytes(b"h2-tr").unwrap(),
    );
    client.h2.send_trailers(s2, &req_trailers).unwrap();
    client.drive_until("h2 client-stream complete", |c| {
        c.streams.get(&s2).is_some_and(|s| s.ended)
    });
    let st2 = client.streams.remove(&s2).unwrap();
    assert_eq!(st2.status, Some(200));
    assert_eq!(st2.body, b"cs:abcd|trailer=h2-tr");

    // 3. ServerStream with gate proving chunk 1 arrives BEFORE chunk 2 is sent and before end.
    let sender_rx = service.set_server_stream_gate();
    let s3 = client.send_request(Method::Get, "/server-stream", true);
    let sender = recv_patience(&sender_rx, "h2 server-stream chunk 1 sent + sender");
    client.drive_until("h2 chunk 1 arrives before completion", |c| {
        c.streams
            .get(&s3)
            .is_some_and(|s| s.body == b"chunk-1:" && !s.ended)
    });
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2:")))
        .expect("send h2 chunk 2");
    let mut resp_trailers = HeaderList::new();
    resp_trailers.push(
        HeaderName::from_bytes(b"x-done").unwrap(),
        HeaderValue::from_bytes(b"yes").unwrap(),
    );
    sender
        .send_trailers(resp_trailers)
        .expect("send h2 trailers");
    client.drive_until("h2 server-stream complete", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    let st3 = client.streams.remove(&s3).unwrap();
    assert_eq!(st3.status, Some(200));
    assert_eq!(st3.body, b"chunk-1:chunk-2:");
    let tr3 = st3.trailers.expect("h2 response trailers");
    assert_eq!(tr3.get_str("x-done").unwrap().as_bytes(), b"yes");

    // 4. Bidi full-duplex streaming on HTTP/2.
    let s4 = client.send_request(Method::Post, "/bidi", false);
    client
        .h2
        .send_data(s4, PieceChain::single(Piece::from_static(b"one")), false)
        .unwrap();
    client.drive_until("h2 bidi first echo", |c| {
        c.streams
            .get(&s4)
            .is_some_and(|s| s.body == b"echo:one" && !s.ended)
    });
    client
        .h2
        .send_data(s4, PieceChain::single(Piece::from_static(b"two")), true)
        .unwrap();
    client.drive_until("h2 bidi complete", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    let st4 = client.streams.remove(&s4).unwrap();
    assert_eq!(st4.body, b"echo:oneecho:two");

    // 5. Sibling-stream non-starvation: keep stream A open on a non-blocking ServerStreamSender
    //    while sibling stream B completes on the SAME HTTP/2 connection!
    let parked_rx = service.set_parked_gate();
    let s_parked = client.send_request(Method::Get, "/parked", true);
    let parked_sender = recv_patience(&parked_rx, "h2 parked stream opened");

    let s_sibling = client.send_request(Method::Post, "/unary", false);
    client
        .h2
        .send_data(
            s_sibling,
            PieceChain::single(Piece::from_static(b"fast-sibling")),
            true,
        )
        .unwrap();
    client.drive_until(
        "h2 sibling stream completes while peer stream is parked",
        |c| c.streams.get(&s_sibling).is_some_and(|s| s.ended),
    );
    let st_sib = client.streams.remove(&s_sibling).unwrap();
    assert_eq!(st_sib.status, Some(200));
    assert_eq!(st_sib.body, b"unary:fast-sibling");
    assert!(
        !client.streams.get(&s_parked).is_some_and(|s| s.ended),
        "parked stream must still be open before sender completes"
    );

    parked_sender
        .send_pieces(PieceChain::single(Piece::from_static(b"unparked")))
        .expect("send unparked body");
    parked_sender.complete().expect("complete parked stream");
    client.drive_until("h2 parked stream finishes after release", |c| {
        c.streams.get(&s_parked).is_some_and(|s| s.ended)
    });
    let st_parked = client.streams.remove(&s_parked).unwrap();
    assert_eq!(st_parked.status, Some(200));
    assert_eq!(st_parked.body, b"unparked");
}

#[cfg(feature = "http2")]
#[test]
fn h2c_prior_knowledge_four_shapes_and_sibling_non_starvation() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    let rig = ServerRig::start(cfg, service.clone());

    let tcp = TcpStream::connect(rig.tcp_addr()).expect("connect h2c");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();

    run_h2_full_suite(tcp, &service);
    rig.stop_now_and_verify();
}

#[cfg(all(feature = "http2", feature = "tls"))]
#[test]
fn h2_tls_alpn_four_shapes_and_sibling_non_starvation() {
    let (ca, leaf, key) = make_test_ca_and_leaf_cert([0x51; 32], [0x52; 32], b"EuhedralTestCA-H2");
    let server_tls = make_tcp_tls_server_config(
        ca.clone(),
        leaf,
        key,
        vec![AlpnProtocol::Http2, AlpnProtocol::Http11],
        TlsOffloadMode::UserspaceOnly,
    );
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.tls = Some(server_tls);
    let rig = ServerRig::start(cfg, service.clone());

    let client_cfg = make_rustls_client_config(ca, &[b"h2", b"http/1.1"]);
    let stream = connect_tls(rig.tcp_addr(), client_cfg).expect("connect h2 tls");
    assert_eq!(stream.conn.alpn_protocol(), Some(b"h2".as_slice()));

    run_h2_full_suite(stream, &service);
    rig.stop_now_and_verify();
}

// ---------------------------------------------------------------------------
// HTTP/3 Loopback Client & Tests (Four Shapes + GOAWAY Graceful Drain)
// ---------------------------------------------------------------------------

#[cfg(feature = "http3")]
#[derive(Debug, Default)]
struct H3StreamState {
    status: Option<u16>,
    body: Vec<u8>,
    trailers: Option<HeaderList>,
    ended: bool,
    reset: bool,
    reset_raw_code: Option<u64>,
    send_stopped: Option<u64>,
}

#[cfg(feature = "http3")]
struct H3LoopbackClient {
    sock: UdpSocket,
    core: H3EndpointCore,
    handle: quinn_proto::ConnectionHandle,
    connected: bool,
    conn_lost: bool,
    goaway_seen: bool,
    streams: HashMap<u64, H3StreamState>,
}

#[cfg(feature = "http3")]
impl H3LoopbackClient {
    fn connect(server_addr: SocketAddr, ca: CertificateDer<'static>) -> Self {
        let sock = UdpSocket::bind(loopback_ephemeral()).expect("bind client udp");
        sock.set_read_timeout(Some(Duration::from_millis(50)))
            .expect("udp read timeout");

        let client_tls = make_rustls_client_config(ca, &[b"h3"]);
        let quic_crypto = QuicClientConfig::try_from(client_tls).expect("QuicClientConfig");
        let mut quinn_client = QuinnClientConfig::new(Arc::new(quic_crypto));
        let mut transport = TransportConfig::default();
        transport.max_idle_timeout(Some(Duration::from_secs(30).try_into().unwrap()));
        quinn_client.transport_config(Arc::new(transport));

        let mut core = H3EndpointCore::new(
            H3Role::Client,
            Arc::new(EndpointConfig::default()),
            None,
            H3Config::default(),
            false,
            None,
        )
        .expect("client H3EndpointCore");
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let handle = core
            .connect(
                Instant::now(),
                quinn_client,
                server_addr,
                "localhost",
                &mut events,
                &mut transmits,
            )
            .expect("h3 client connect");

        let mut client = Self {
            sock,
            core,
            handle,
            connected: false,
            conn_lost: false,
            goaway_seen: false,
            streams: HashMap::new(),
        };
        client.flush_transmits(&mut transmits);
        client.process_events(&mut events);
        client.drive_until("h3 handshake connected", |c| c.connected);
        client
    }

    fn send_udp_eintr(&self, data: &[u8], dest: SocketAddr) {
        loop {
            match self.sock.send_to(data, dest) {
                Ok(_) => return,
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(err) => panic!("udp send failed: {err}"),
            }
        }
    }

    fn flush_transmits(&self, transmits: &mut Vec<H3Transmit>) {
        for tx in transmits.drain(..) {
            if let Some(stride) = tx.segment_size
                && stride > 0
                && tx.payload.len() > stride
            {
                for chunk in tx.payload.chunks(stride) {
                    self.send_udp_eintr(chunk, tx.destination);
                }
            } else {
                self.send_udp_eintr(&tx.payload, tx.destination);
            }
        }
    }

    fn process_events(&mut self, events: &mut Vec<H3EndpointEvent>) {
        for ev in events.drain(..) {
            match ev {
                H3EndpointEvent::Connected { .. } => {
                    self.connected = true;
                }
                H3EndpointEvent::ConnectionLost { .. }
                | H3EndpointEvent::ConnectionDrained { .. } => {
                    self.conn_lost = true;
                }
                H3EndpointEvent::H3 { event, .. } => match event {
                    H3Event::ResponseHeaders { stream_id, head } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.status = Some(head.status);
                    }
                    H3Event::Data { stream_id, data } => {
                        let len = data.len();
                        let st = self.streams.entry(stream_id).or_default();
                        st.body.extend_from_slice(data.as_slice());
                        if len > 0 {
                            let mut sub_ev = Vec::new();
                            let mut sub_tx = Vec::new();
                            self.core.credit_stream_recv(
                                self.handle,
                                Instant::now(),
                                stream_id,
                                len,
                                &mut sub_ev,
                                &mut sub_tx,
                            );
                            self.flush_transmits(&mut sub_tx);
                            self.process_events(&mut sub_ev);
                        }
                    }
                    H3Event::Trailers {
                        stream_id,
                        trailers,
                    } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.trailers = Some(trailers);
                    }
                    H3Event::StreamFinished { stream_id } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.ended = true;
                    }
                    H3Event::StreamReset {
                        stream_id,
                        raw_code,
                        ..
                    } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.reset = true;
                        st.reset_raw_code = Some(raw_code);
                        st.ended = true;
                    }
                    H3Event::SendStopped {
                        stream_id,
                        raw_code,
                        ..
                    } => {
                        let st = self.streams.entry(stream_id).or_default();
                        st.send_stopped = Some(raw_code);
                    }
                    H3Event::GoAway { .. } => {
                        self.goaway_seen = true;
                    }
                    _ => {}
                },
            }
        }
    }

    fn pump_once(&mut self) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let mut buf = [0u8; 64 * 1024];
        match self.sock.recv_from(&mut buf) {
            Ok((n, peer)) => {
                let data = BytesMut::from(&buf[..n]);
                self.core.handle_datagram(
                    Instant::now(),
                    peer,
                    None,
                    None,
                    data,
                    &mut events,
                    &mut transmits,
                );
            }
            Err(err)
                if err.kind() == io::ErrorKind::WouldBlock
                    || err.kind() == io::ErrorKind::TimedOut
                    || err.kind() == io::ErrorKind::Interrupted =>
            {
                self.core
                    .handle_timeouts(Instant::now(), &mut events, &mut transmits);
            }
            Err(err) => panic!("h3 client udp recv error: {err}"),
        }
        self.core
            .handle_timeouts(Instant::now(), &mut events, &mut transmits);
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }

    fn drive_until<F: Fn(&Self) -> bool>(&mut self, what: &str, pred: F) {
        let deadline = Instant::now() + PATIENCE;
        while !pred(self) {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for H3: {what}; streams={:?}",
                self.streams
            );
            self.pump_once();
        }
    }

    fn send_request(&mut self, method: Method, path: &str, end_stream: bool) -> u64 {
        let mut head = RequestHead::new(
            method,
            Piece::from_bytes(Bytes::copy_from_slice(path.as_bytes())),
        )
        .with_version(Version::Http3)
        .with_scheme(Scheme::Https);
        head.headers.push(
            HeaderName::Known(KnownHeader::Host),
            HeaderValue::from_bytes(b"localhost").unwrap(),
        );
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let sid = self
            .core
            .open_request(
                self.handle,
                Instant::now(),
                &head,
                end_stream,
                &mut events,
                &mut transmits,
            )
            .expect("send h3 request");
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
        sid
    }

    fn send_data(&mut self, stream_id: u64, data: &'static [u8], end_stream: bool) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.core
            .send_data(
                self.handle,
                Instant::now(),
                stream_id,
                PieceChain::single(Piece::from_static(data)),
                end_stream,
                &mut events,
                &mut transmits,
            )
            .expect("send h3 data");
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }

    fn send_trailers(&mut self, stream_id: u64, trailers: &HeaderList) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.core
            .send_trailers(
                self.handle,
                Instant::now(),
                stream_id,
                trailers,
                &mut events,
                &mut transmits,
            )
            .expect("send h3 trailers");
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }

    fn reset_stream(&mut self, stream_id: u64, code: H3ErrorCode) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.core
            .reset_stream(
                self.handle,
                Instant::now(),
                stream_id,
                code,
                &mut events,
                &mut transmits,
            )
            .expect("reset h3 stream");
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }

    fn close_connection(&mut self, code: H3ErrorCode) {
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.core.close_connection(
            self.handle,
            Instant::now(),
            code,
            Bytes::from_static(b"client-close"),
            &mut events,
            &mut transmits,
        );
        self.flush_transmits(&mut transmits);
        self.process_events(&mut events);
    }
}

#[cfg(feature = "http3")]
#[test]
fn h3_loopback_four_shapes_and_goaway_graceful_drain() {
    let (ca, leaf, key) = make_test_ca_and_leaf_cert([0x61; 32], [0x62; 32], b"EuhedralTestCA-H3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service.clone());
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    // 1. SingleResponse.
    let s1 = client.send_request(Method::Post, "/unary", false);
    client.send_data(s1, b"h3-hello", true);
    client.drive_until("h3 unary complete", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended)
    });
    let st1 = client.streams.remove(&s1).unwrap();
    assert_eq!(st1.status, Some(200));
    assert_eq!(st1.body, b"unary:h3-hello");

    // 2. ClientStream + trailers.
    let s2 = client.send_request(Method::Post, "/client-stream", false);
    client.send_data(s2, b"xy", false);
    client.send_data(s2, b"zw", false);
    let mut req_tr = HeaderList::new();
    req_tr.push(
        HeaderName::from_bytes(b"x-trailer").unwrap(),
        HeaderValue::from_bytes(b"h3-tr").unwrap(),
    );
    client.send_trailers(s2, &req_tr);
    client.drive_until("h3 client-stream complete", |c| {
        c.streams.get(&s2).is_some_and(|s| s.ended)
    });
    let st2 = client.streams.remove(&s2).unwrap();
    assert_eq!(st2.status, Some(200));
    assert_eq!(st2.body, b"cs:xyzw|trailer=h3-tr");

    // 3. ServerStream with gate proving incremental arrival before completion.
    let sender_rx = service.set_server_stream_gate();
    let s3 = client.send_request(Method::Get, "/server-stream", true);
    let sender = recv_patience(&sender_rx, "h3 server-stream chunk 1 sent + sender");
    client.drive_until("h3 chunk 1 arrives before completion", |c| {
        c.streams
            .get(&s3)
            .is_some_and(|s| s.body == b"chunk-1:" && !s.ended)
    });
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2:")))
        .expect("send h3 chunk 2");
    let mut h3_trailers = HeaderList::new();
    h3_trailers.push(
        HeaderName::from_bytes(b"x-done").unwrap(),
        HeaderValue::from_bytes(b"yes").unwrap(),
    );
    sender.send_trailers(h3_trailers).expect("send h3 trailers");
    client.drive_until("h3 server-stream complete", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    let st3 = client.streams.remove(&s3).unwrap();
    assert_eq!(st3.status, Some(200));
    assert_eq!(st3.body, b"chunk-1:chunk-2:");
    assert_eq!(
        st3.trailers
            .as_ref()
            .and_then(|t| t.get_str("x-done"))
            .map(HeaderValue::as_bytes),
        Some(b"yes".as_slice())
    );

    // 4. Bidi full-duplex streaming on HTTP/3.
    let s4 = client.send_request(Method::Post, "/bidi", false);
    client.send_data(s4, b"alpha", false);
    client.drive_until("h3 bidi echo 1", |c| {
        c.streams
            .get(&s4)
            .is_some_and(|s| s.body == b"echo:alpha" && !s.ended)
    });
    client.send_data(s4, b"beta", true);
    client.drive_until("h3 bidi complete", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    let st4 = client.streams.remove(&s4).unwrap();
    assert_eq!(st4.body, b"echo:alphaecho:beta");

    // 5. GOAWAY graceful drain: start a drain-aware ServerStream, call stop(), verify GOAWAY
    //    reaches client, active stream emits final-drain and finishes cleanly, and stopped fires
    //    with io.pending() == 0.
    let (open_rx, drain_fired_rx) = service.set_drain_aware_gates();
    let s5 = client.send_request(Method::Get, "/drain-aware", true);
    recv_patience(&open_rx, "h3 drain-aware stream open");
    client.drive_until("h3 drain-aware initial chunk", |c| {
        c.streams
            .get(&s5)
            .is_some_and(|s| s.body == b"initial:" && !s.ended)
    });

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    recv_patience(&drain_fired_rx, "h3 on_drain callback fired");

    client.drive_until(
        "h3 client receives GOAWAY and full final-drain stream",
        |c| c.goaway_seen && c.streams.get(&s5).is_some_and(|s| s.ended),
    );
    let st5 = client.streams.remove(&s5).unwrap();
    assert_eq!(st5.body, b"initial:final-drain");

    recv_patience(&stopped_rx, "h3 graceful stop finished");
    rig.teardown_after_stopped();
}

// ---------------------------------------------------------------------------
// Deterministic StepClock StopPolicy Graceful Drain & Escalation Tests
// ---------------------------------------------------------------------------

#[test]
fn step_clock_graceful_stop_drains_active_stream_cleanly() {
    let clock = StepClock::new();
    let service = TestService::new();
    let (open_rx, drain_fired_rx) = service.set_drain_aware_gates();

    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.header_read_limit = None;
    cfg.idle_limit = None;
    cfg.body_read_limit = None;
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(
        &mut tcp,
        b"GET /drain-aware HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .unwrap();

    recv_patience(&open_rx, "drain-aware stream open");
    let mut buf = Vec::new();
    let head = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(head.status, 200);
    let (c1, _) = h1_read_next_chunk(&mut tcp, &mut buf);
    assert_eq!(c1.as_deref(), Some(b"initial:".as_slice()));

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    recv_patience(&drain_fired_rx, "on_drain callback fired");

    let (c2, _) = h1_read_next_chunk(&mut tcp, &mut buf);
    assert_eq!(c2.as_deref(), Some(b"final-drain".as_slice()));
    let (end, _) = h1_read_next_chunk(&mut tcp, &mut buf);
    assert!(end.is_none());

    recv_patience(&stopped_rx, "graceful stop settled cleanly");
    drop(tcp);
    rig.teardown_after_stopped();
}

#[test]
fn step_clock_stop_policy_escalates_hung_stream_at_exact_drain_limit() {
    let clock = StepClock::new();
    let service = TestService::new();
    let (open_rx, drain_rx, cancel_rx) = service.set_hung_stream_gates();
    let sender_rx = service.set_parked_gate();

    let drain_limit = Duration::from_secs(5);
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.header_read_limit = None;
    cfg.idle_limit = None;
    cfg.body_read_limit = None;
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(drain_limit),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, service.clone(), Arc::clone(&clock));

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(
        &mut tcp,
        b"GET /hung-stream HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .unwrap();

    recv_patience(&open_rx, "hung stream open");
    let sender = recv_patience(&sender_rx, "hung stream sender");
    let mut buf = Vec::new();
    let head = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(head.status, 200);
    let (c1, _) = h1_read_next_chunk(&mut tcp, &mut buf);
    assert_eq!(c1.as_deref(), Some(b"started:".as_slice()));

    let ks = service
        .hung_kill_switch()
        .expect("hung stream kill_switch recorded");
    assert!(!ks.load(Ordering::Acquire));

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);

    // The drain_limit deadline is taken before on_drain is signalled.
    recv_patience(&drain_rx, "hung stream on_drain notification");

    // Advance virtual clock just short of drain_limit: must NOT escalate yet. A piece sent on the
    // stream after the advance reaches the client only through a visit of the shard, which would
    // have escalated by then had the deadline been armed early.
    clock.advance_by(drain_limit - Duration::from_millis(1));
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"tick:")))
        .expect("send a piece after the advance");
    let (tick, _) = h1_read_next_chunk(&mut tcp, &mut buf);
    assert_eq!(tick.as_deref(), Some(b"tick:".as_slice()));
    assert!(
        cancel_rx.try_recv().is_err(),
        "must not cancel before drain_limit"
    );
    assert!(!ks.load(Ordering::Acquire));
    assert!(
        stopped_rx.try_recv().is_err(),
        "must not finish stop before drain_limit"
    );

    // Cross drain_limit deterministically: Phase 3 escalation fires on_cancel + kill_switch and
    // settles stopped with io.pending() == 0.
    clock.advance_by(Duration::from_millis(1));

    recv_patience(&cancel_rx, "Phase 3 escalation on_cancel callback");
    assert!(
        ks.load(Ordering::Acquire),
        "escalation must set stream kill_switch"
    );
    recv_patience(&stopped_rx, "Phase 4 stopped frame after escalation");

    drop(tcp);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http2")]
struct CountingSignalFrame {
    tx: mpsc::Sender<()>,
    hits: Arc<AtomicUsize>,
}

#[cfg(feature = "http2")]
struct CountingSignal {
    frame: FrameBox,
    rx: mpsc::Receiver<()>,
    hits: Arc<AtomicUsize>,
}

#[cfg(feature = "http2")]
impl CountingSignal {
    fn new() -> Self {
        let (tx, rx) = mpsc::channel();
        let hits = Arc::new(AtomicUsize::new(0));
        let frame = FrameBox::new(
            FrameHeader::new(9),
            CountingSignalFrame {
                tx,
                hits: Arc::clone(&hits),
            },
        );
        Self { frame, rx, hits }
    }
}

#[cfg(feature = "http2")]
impl Frame for CountingSignalFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.hits.fetch_add(1, Ordering::AcqRel);
        let _ = self.tx.send(());
        Ok(())
    }
}

#[cfg(feature = "http2")]
#[test]
fn step_clock_stop_now_escalates_running_graceful_stop_and_delivers_stopped_once() {
    let service = TestService::new();

    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.max_stream_tx_bytes = Some(128 * 1024);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        ..StopPolicy::default()
    };
    let rig = ServerRig::start_stepped_io_deadlines(cfg, service.clone(), StepClock::new());

    // 1. Active HTTP/2 stream in flight, reading normally.
    let (active_open_rx, active_drain_rx, active_cancel_rx) = service.set_hung_stream_gates();
    let active_sender_rx = service.set_parked_gate();
    let mut active_client = connect_h2c(&rig);
    let active_sid = active_client.send_request(Method::Get, "/hung-stream", true);
    recv_patience(&active_open_rx, "active stream open");
    let active_sender = recv_patience(&active_sender_rx, "active stream sender");
    let active_ks = service
        .hung_kill_switch()
        .expect("active stream kill_switch recorded");
    active_client.drive_until("active stream receives initial chunk", |c| {
        c.streams
            .get(&active_sid)
            .is_some_and(|s| s.status == Some(200) && s.body == b"started:")
    });

    // 2. HTTP/2 stream whose outbound send is blocked on a peer that stopped reading.
    let (blocked_open_rx, blocked_drain_rx, blocked_cancel_rx) = service.set_hung_stream_gates();
    let blocked_sender_rx = service.set_parked_gate();
    let mut blocked_client = connect_h2c(&rig);
    let _blocked_sid = blocked_client.send_request(Method::Get, "/hung-stream", true);
    recv_patience(&blocked_open_rx, "blocked-send stream open");
    let blocked_sender = recv_patience(&blocked_sender_rx, "blocked-send stream sender");
    let blocked_ks = service
        .hung_kill_switch()
        .expect("blocked-send stream kill_switch recorded");
    let mut hit_queue_full = false;
    for _ in 0..64 {
        let chunk = PieceChain::single(Piece::from_bytes(Bytes::from(vec![b'b'; 16 * 1024])));
        match blocked_sender.send_pieces(chunk) {
            Ok(()) => {}
            Err(refused) => {
                assert_eq!(refused.reason, RefuseReason::QueueFull);
                hit_queue_full = true;
                break;
            }
        }
    }
    assert!(
        hit_queue_full,
        "silent peer must fill stream TX budget and block outbound sends"
    );
    assert!(blocked_sender.unsent_bytes() > 0);

    // 3. TCP connection still in its HTTP/2 client connection preface: send the 24-byte magic
    //    without the client's initial SETTINGS frame and read the server's opening SETTINGS frame
    //    header to prove the server moved the socket into ConnProto::Http2 (AwaitingPeerSettings).
    let mut preface_tcp = TcpStream::connect(rig.tcp_addr()).expect("connect h2 preface");
    preface_tcp.set_nodelay(true).unwrap();
    preface_tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    preface_tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(&mut preface_tcp, CLIENT_PREFACE).expect("write h2 client preface magic");
    let mut settings_hdr = [0u8; 9];
    preface_tcp
        .read_exact(&mut settings_hdr)
        .expect("read server opening SETTINGS header");
    assert_eq!(
        settings_hdr[3], 0x04,
        "expected server opening SETTINGS frame after HTTP/2 preface magic"
    );
    assert_eq!(rig.handle.counters().active_tcp_connections(), 3);

    // Start graceful stop with drain_limit = None: active streams receive on_drain and all three
    // connections stay open across graceful stop (preface_tcp waits on goaway_rtt_grace).
    let graceful_stopped = CountingSignal::new();
    rig.handle.stop(graceful_stopped.frame);

    recv_patience(&active_drain_rx, "active stream on_drain");
    recv_patience(&blocked_drain_rx, "blocked-send stream on_drain");

    // Round-trip one piece on the active stream after on_drain to prove the connection pumped
    // again during graceful drain without escalating or completing stop.
    active_sender
        .send_pieces(PieceChain::single(Piece::from_static(b"draining:")))
        .expect("send piece during graceful drain");
    active_client.drive_until("active stream sees GOAWAY and piece during drain", |c| {
        c.goaway_seen
            && c.streams
                .get(&active_sid)
                .is_some_and(|s| s.body == b"started:draining:")
    });
    assert!(active_sender.is_draining());
    assert!(!active_sender.is_canceled());
    assert!(!active_ks.load(Ordering::Acquire));
    assert!(active_cancel_rx.try_recv().is_err());
    assert!(blocked_sender.is_draining());
    assert!(!blocked_sender.is_canceled());
    assert!(!blocked_ks.load(Ordering::Acquire));
    assert!(blocked_cancel_rx.try_recv().is_err());
    assert!(blocked_sender.unsent_bytes() > 0);
    assert!(
        graceful_stopped.rx.try_recv().is_err(),
        "graceful stop must not finish while streams remain open"
    );
    assert_eq!(graceful_stopped.hits.load(Ordering::Acquire), 0);
    assert_eq!(
        rig.handle.counters().active_tcp_connections(),
        3,
        "all three connections must stay open across graceful stop until stop_now"
    );

    // Escalate the running graceful stop with stop_now: every connection is killed and both the
    // original stop frame and the stop_now frame are delivered once.
    let escalated_stopped = CountingSignal::new();
    rig.handle.stop_now(escalated_stopped.frame);

    recv_patience(&active_cancel_rx, "active stream on_cancel after stop_now");
    recv_patience(
        &blocked_cancel_rx,
        "blocked-send stream on_cancel after stop_now",
    );
    assert!(active_ks.load(Ordering::Acquire));
    assert!(active_sender.is_canceled());
    assert!(blocked_ks.load(Ordering::Acquire));
    assert!(blocked_sender.is_canceled());
    assert_eq!(
        active_sender
            .send_pieces(PieceChain::single(Piece::from_static(b"late")))
            .unwrap_err()
            .reason,
        RefuseReason::Canceled
    );
    assert_eq!(
        blocked_sender
            .send_pieces(PieceChain::single(Piece::from_static(b"late")))
            .unwrap_err()
            .reason,
        RefuseReason::Canceled
    );

    recv_patience(
        &graceful_stopped.rx,
        "original graceful stopped frame delivered after stop_now",
    );
    recv_patience(
        &escalated_stopped.rx,
        "stop_now stopped frame delivered after escalation",
    );
    assert_eq!(
        rig.handle.counters().active_tcp_connections(),
        0,
        "all TCP connections must be closed once stopped fires"
    );

    read_until_peer_closed(&mut active_client.stream);
    read_until_peer_closed(&mut blocked_client.stream);
    read_until_peer_closed(&mut preface_tcp);
    drop(active_client);
    drop(blocked_client);
    drop(preface_tcp);
    drop(active_sender);
    drop(blocked_sender);

    rig.teardown_after_stopped();
    assert_eq!(
        graceful_stopped.hits.load(Ordering::Acquire),
        1,
        "original stop frame must be delivered exactly once"
    );
    assert_eq!(
        escalated_stopped.hits.load(Ordering::Acquire),
        1,
        "stop_now frame must be delivered exactly once"
    );
    assert!(
        graceful_stopped.rx.try_recv().is_err(),
        "no duplicate original stop notification"
    );
    assert!(
        escalated_stopped.rx.try_recv().is_err(),
        "no duplicate stop_now notification"
    );
}

// ---------------------------------------------------------------------------
// Regression Tests for Review Findings (Half-Close, Bidi Reset/Early-Done,
// Dropped Handle After Stop, Burst Cap, Partial Startup Rollback)
// ---------------------------------------------------------------------------

#[test]
fn h1_client_half_close_after_complete_request_delivers_response_and_cleans_up() {
    let service = TestService::new();
    let cfg = tcp_config(loopback_ephemeral());
    let rig = ServerRig::start(cfg, service);

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();

    // Send complete HTTP/1.1 request and immediately half-close the client write half.
    write_all_eintr(
        &mut tcp,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 10\r\n\r\nhalf-close",
    )
    .unwrap();
    tcp.shutdown(Shutdown::Write).expect("client half-close");

    let mut buf = Vec::new();
    let head = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(head.status, 200);
    let cl: usize = head.header("content-length").unwrap().parse().unwrap();
    let body = h1_read_exact_body(&mut tcp, &mut buf, cl);
    assert_eq!(body, b"unary:half-close");

    // Server closes cleanly after flushing the response.
    let mut eof_buf = [0u8; 16];
    let n = read_eintr(&mut tcp, &mut eof_buf).expect("read server EOF");
    assert_eq!(n, 0, "expected clean EOF after half-closed H1 response");
    drop(tcp);

    // Wait for server active_tcp_connections to drop back to 0 without leaking.
    let deadline = Instant::now() + PATIENCE;
    while rig.handle.counters().active_tcp_connections() != 0 {
        assert!(
            Instant::now() < deadline,
            "timed out waiting for active_tcp_connections to return to 0 after half-close"
        );
        std::thread::yield_now();
    }

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2_bidi_early_response_and_server_reset_drain_cleanly() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);

    let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);

    // 1. Server resets a Bidi stream BEFORE client sends END_STREAM.
    let s_reset = client.send_request(Method::Post, "/bidi-reset", false);
    client.drive_until("h2 bidi-reset receives StreamReset", |c| {
        c.streams.get(&s_reset).is_some_and(|s| s.reset)
    });

    // 2. Server completes response on a Bidi stream BEFORE client sends END_STREAM.
    let s_early = client.send_request(Method::Post, "/bidi-early-done", false);
    client.drive_until("h2 bidi-early-done response finishes", |c| {
        c.streams
            .get(&s_early)
            .is_some_and(|s| s.ended && s.body == b"early-ok")
    });
    // Client now sends trailing END_STREAM on its half; server must remove the stream cleanly.
    client
        .h2
        .send_data(s_early, PieceChain::empty(), true)
        .unwrap();
    client.flush_out();

    // Graceful stop must drain immediately without hitting the 10s drain_limit.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful stop GOAWAY", |c| c.goaway_seen);
    drop(client);

    recv_patience(
        &stopped_rx,
        "h2 graceful stop after bidi reset + early done",
    );
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_stop_policy_escalates_hung_stream_at_exact_drain_limit() {
    let clock = StepClock::new();
    let service = TestService::new();
    let (open_rx, drain_rx, cancel_rx) = service.set_hung_stream_gates();
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x73; 32], [0x74; 32], b"EuhedralTestCA-DrainLimit");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);

    let drain_limit = Duration::from_secs(5);
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(drain_limit),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let sender_rx = service.set_parked_gate();
    let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let stream = client.send_request(Method::Get, "/hung-stream", true);
    client.drive_until("hung stream open", |_| open_rx.try_recv().is_ok());
    let sender = recv_patience(&sender_rx, "hung stream sender");
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    // The drain deadline is taken before the stream is told to drain.
    client.drive_until("hung stream on_drain", |_| drain_rx.try_recv().is_ok());

    // A piece sent after the advance reaches the client only through a visit of the endpoint,
    // which would have escalated by then had the deadline been armed early.
    clock.advance_by(drain_limit - Duration::from_millis(1));
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"tick:")))
        .expect("send a piece after the advance");
    client.drive_until("a piece sent after the advance", |c| {
        c.streams
            .get(&stream)
            .is_some_and(|s| s.body.ends_with(b"tick:"))
    });
    assert!(
        cancel_rx.try_recv().is_err(),
        "must not cancel before drain_limit"
    );
    clock.advance_by(Duration::from_millis(1));
    recv_patience(&cancel_rx, "h3 escalation on_cancel callback");

    drop(client);
    recv_patience(&stopped_rx, "h3 stopped frame after escalation");
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_idle_endpoint_escalates_when_the_drain_limit_passes() {
    let clock = StepClock::new();
    let service = TestService::new();
    let (open_rx, drain_rx, cancel_rx) = service.set_hung_stream_gates();
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x75; 32], [0x76; 32], b"EuhedralTestCA-IdleDrainLimit");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);

    let drain_limit = Duration::from_secs(5);
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(drain_limit),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let _sender_rx = service.set_parked_gate();
    let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    client.send_request(Method::Get, "/hung-stream", true);
    client.drive_until("hung stream open", |_| open_rx.try_recv().is_ok());
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("hung stream on_drain", |_| drain_rx.try_recv().is_ok());

    // Nothing reaches the endpoint now: the only thing left to do is the drain deadline, which
    // an otherwise idle visit has to notice.
    clock.advance_by(drain_limit);
    recv_patience(&cancel_rx, "h3 escalation on an idle endpoint");

    drop(client);
    recv_patience(&stopped_rx, "h3 stopped frame after escalation");
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_bidi_early_response_and_server_reset_drain_cleanly() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x71; 32], [0x72; 32], b"EuhedralTestCA-Bidi");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    // 1. Server resets a Bidi stream BEFORE client sends FIN.
    let s_reset = client.send_request(Method::Post, "/bidi-reset", false);
    client.drive_until("h3 bidi-reset receives StreamReset", |c| {
        c.streams.get(&s_reset).is_some_and(|s| s.reset)
    });

    // 2. Server completes response on a Bidi stream BEFORE client sends FIN.
    let s_early = client.send_request(Method::Post, "/bidi-early-done", false);
    client.drive_until("h3 bidi-early-done response finishes", |c| {
        c.streams
            .get(&s_early)
            .is_some_and(|s| s.ended && s.body == b"early-ok")
    });
    // Client closes its send half after server already completed response.
    client.send_data(s_early, b"", true);

    // Confirm server processed client FIN by completing one tiny unary request, then call
    // graceful stop: because neither Bidi stream leaked in QuicState.streams, stop completes
    // immediately without waiting for the 10s drain_limit!
    let s_sync = client.send_request(Method::Post, "/unary", false);
    client.send_data(s_sync, b"sync", true);
    client.drive_until("h3 sync unary completes", |c| {
        c.streams.get(&s_sync).is_some_and(|s| s.ended)
    });

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful stop GOAWAY", |c| c.goaway_seen);
    drop(client);

    recv_patience(
        &stopped_rx,
        "h3 graceful stop after bidi reset + early done",
    );
    rig.teardown_after_stopped();
}

#[test]
fn dropping_handle_after_stop_still_delivers_stopped_frame_on_drain_complete() {
    let clock = StepClock::new();
    let service = TestService::new();
    let (open_rx, drain_rx, _cancel_rx) = service.set_hung_stream_gates();
    let sender_rx = service.set_parked_gate();

    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.header_read_limit = None;
    cfg.idle_limit = None;
    cfg.body_read_limit = None;
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(
        &mut tcp,
        b"GET /hung-stream HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .unwrap();

    recv_patience(&open_rx, "hung stream open");
    let sender = recv_patience(&sender_rx, "hung stream sender");
    let mut buf = Vec::new();
    let head = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(head.status, 200);
    let (c1, _) = h1_read_next_chunk(&mut tcp, &mut buf);
    assert_eq!(c1.as_deref(), Some(b"started:".as_slice()));

    // Decompose rig so we can drop `handle` IMMEDIATELY after calling `stop(stopped_frame)`,
    // BEFORE the active stream finishes draining!
    let ServerRig {
        lattice,
        io,
        subgraph_sink,
        handle,
    } = rig;

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop(stopped_frame);
    drop(handle);

    // The shard has taken the stop up and signalled the stream by now, so a stop that ignored the open
    // stream would already have settled.
    recv_patience(&drain_rx, "hung stream on_drain notification");
    // A piece sent now reaches the client only through a later visit of the shard, which ends by finishing
    // the shard if the stop had nothing left to wait for.
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"tick:")))
        .expect("send a piece after the stop");
    let (tick, _) = h1_read_next_chunk(&mut tcp, &mut buf);
    assert_eq!(tick.as_deref(), Some(b"tick:".as_slice()));
    assert!(
        stopped_rx.try_recv().is_err(),
        "stopped must not fire before active stream completes"
    );

    // Now finish the active stream and verify stopped_frame is still delivered cleanly!
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2:")))
        .expect("send chunk 2");
    sender.complete().expect("complete stream");

    let (c2, _) = h1_read_next_chunk(&mut tcp, &mut buf);
    assert_eq!(c2.as_deref(), Some(b"chunk-2:".as_slice()));
    let (end, _) = h1_read_next_chunk(&mut tcp, &mut buf);
    assert!(end.is_none());

    recv_patience(
        &stopped_rx,
        "stopped frame must still fire after handle was dropped",
    );
    assert_eq!(io.pending(), 0);
    drop(tcp);
    io.complete_gracefully();
    subgraph_sink.complete_gracefully();
    lattice.close().wait();
}

#[test]
fn tcp_max_connections_burst_never_exceeds_cap() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.max_connections = 2;
    let rig = ServerRig::start(cfg, service);

    // Hold 2 active connections at the cap.
    let mut held = Vec::new();
    for _ in 0..2 {
        let mut s = TcpStream::connect(rig.tcp_addr()).unwrap();
        s.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut buf = Vec::new();
        let (head, body) = h1_exchange_fixed(
            &mut s,
            &mut buf,
            b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nhi",
        );
        assert_eq!(head.status, 200);
        assert_eq!(body, b"unary:hi");
        held.push(s);
    }
    assert_eq!(rig.handle.counters().active_tcp_connections(), 2);

    // Burst 6 additional simultaneous connections; every single one must be rejected at the cap
    // and active_tcp_connections must NEVER exceed 2.
    let mut burst = Vec::new();
    for _ in 0..6 {
        let s = TcpStream::connect(rig.tcp_addr()).unwrap();
        s.set_read_timeout(Some(PATIENCE)).unwrap();
        burst.push(s);
        assert!(
            rig.handle.counters().active_tcp_connections() <= 2,
            "active_tcp_connections exceeded cap during burst"
        );
    }
    for mut s in burst {
        let mut tmp = [0u8; 16];
        let res = read_eintr(&mut s, &mut tmp);
        assert!(
            matches!(res, Ok(0) | Err(_)),
            "burst excess connection must be closed, got {res:?}"
        );
        assert!(rig.handle.counters().active_tcp_connections() <= 2);
    }
    assert!(
        rig.handle.counters().rejected_at_cap() >= 6,
        "expected at least 6 rejected_at_cap, got {}",
        rig.handle.counters().rejected_at_cap()
    );

    drop(held);
    let deadline = Instant::now() + PATIENCE;
    while rig.handle.counters().active_tcp_connections() != 0 {
        assert!(
            Instant::now() < deadline,
            "active_tcp_connections never returned to 0 after closing held sockets"
        );
        std::thread::yield_now();
    }

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn partial_startup_udp_bind_failure_leaks_no_tcp_listener_or_ops() {
    // Occupy a loopback UDP port so QUIC bind fails deterministically while TCP bind succeeds.
    let occupied_udp = UdpSocket::bind(loopback_ephemeral()).expect("bind occupied udp");
    let occupied_addr = occupied_udp.local_addr().unwrap();

    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x81; 32], [0x82; 32], b"EuhedralTestCA-Fail");
    let quic_tls = make_quic_tls_server_config(ca, leaf, key);

    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");

    let cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        udp_bind: Some(occupied_addr),
        quic_tls: Some(quic_tls),
        ..HttpServerConfig::default()
    };
    let err = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), TestService::new())
        .expect_err("serve must fail when udp_bind is already occupied");
    assert_eq!(err.kind(), io::ErrorKind::AddrInUse);

    // Zero AsyncIo ops may be pending (no leaked TCP accept op or listener).
    assert_eq!(
        io.pending(),
        0,
        "partial startup failure must leave zero pending AsyncIo ops"
    );

    drop(occupied_udp);
    io.complete_gracefully();
    lattice.close().wait();
}

// ---------------------------------------------------------------------------
// Regression Tests: Unary respond() on ServerStream & Bidi, DetachedResponder
// Async Lattice Completion, and Post-Request Read Limit Disarm
// ---------------------------------------------------------------------------

#[test]
fn h1_respond_on_server_stream_and_bidi_preserves_keep_alive_and_drains_cleanly() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut buf = Vec::new();

    // 1. Unary 200 reply via responder.respond() on a ServerStream route.
    let (head1, body1) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /server-stream-unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nping",
    );
    assert_eq!(head1.status, 200);
    assert_eq!(body1, b"ss-unary:ping");

    // 2. Early 422 unary error via responder.respond() on a ServerStream route (same connection).
    let (head2, body2) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /server-stream-reject HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\nbad",
    );
    assert_eq!(head2.status, 422);
    assert_eq!(body2, b"ss-bad-body");

    // 3. Unary 200 reply via responder.respond() on a Bidi route (same keep-alive connection).
    let (head3, body3) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /bidi-unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nbidi",
    );
    assert_eq!(head3.status, 200);
    assert_eq!(body3, b"bidi-unary:bidi");

    // 4. Subsequent keep-alive request on the same connection proves h1_active_gen cleared cleanly.
    let (head4, body4) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 5\r\n\r\nafter",
    );
    assert_eq!(head4.status, 200);
    assert_eq!(body4, b"unary:after");

    // 5. Graceful drain settles while tcp remains connected with drain_limit: None.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    recv_patience(
        &stopped_rx,
        "h1 graceful stop after ServerStream/Bidi respond",
    );
    drop(tcp);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http2")]
#[test]
fn h2_respond_on_server_stream_and_bidi_delivers_end_stream_and_drains() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);

    let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);

    // 1. ServerStream route calling responder.respond(200, ...).
    let s1 = client.send_request(Method::Post, "/server-stream-unary", false);
    client
        .h2
        .send_data(s1, PieceChain::single(Piece::from_static(b"h2")), true)
        .unwrap();
    client.drive_until("h2 ServerStream unary respond END_STREAM", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s1].status, Some(200));
    assert_eq!(client.streams[&s1].body, b"ss-unary:h2");

    // 2. ServerStream route calling responder.respond(422, ...).
    let s2 = client.send_request(Method::Post, "/server-stream-reject", true);
    client.drive_until("h2 ServerStream 422 respond END_STREAM", |c| {
        c.streams.get(&s2).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s2].status, Some(422));
    assert_eq!(client.streams[&s2].body, b"ss-bad-body");

    // 3. Bidi route calling responder.respond() both after multi-frame END_STREAM and early before END_STREAM.
    let s3 = client.send_request(Method::Post, "/bidi-unary", false);
    client
        .h2
        .send_data(s3, PieceChain::single(Piece::from_static(b"fu")), false)
        .unwrap();
    client.flush_out();
    client
        .h2
        .send_data(s3, PieceChain::single(Piece::from_static(b"ll")), true)
        .unwrap();
    client.drive_until("h2 Bidi unary respond END_STREAM", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s3].status, Some(200));
    assert_eq!(client.streams[&s3].body, b"bidi-unary:full");

    let s4 = client.send_request(Method::Post, "/bidi-unary-early", false);
    client.drive_until("h2 Bidi early unary respond END_STREAM", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s4].status, Some(200));
    assert_eq!(client.streams[&s4].body, b"bidi-early-unary");
    client.h2.send_data(s4, PieceChain::empty(), true).unwrap();
    client.flush_out();

    let s_sync = client.queue_request(Method::Post, "/unary", false);
    client
        .h2
        .send_data(s_sync, PieceChain::single(Piece::from_static(b"ok")), true)
        .unwrap();
    client.flush_out();
    client.drive_until("h2 sync unary", |c| {
        c.streams.get(&s_sync).is_some_and(|s| s.ended)
    });

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_rx,
        "h2 graceful stop after ServerStream/Bidi respond",
    );
    drop(client);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_respond_on_server_stream_and_bidi_delivers_fin_and_drains() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x91; 32], [0x92; 32], b"EuhedralTestCA-RespondH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let s1 = client.send_request(Method::Post, "/server-stream-unary", false);
    client.send_data(s1, b"h3", true);
    client.drive_until("h3 ServerStream unary respond FIN", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s1].status, Some(200));
    assert_eq!(client.streams[&s1].body, b"ss-unary:h3");

    let s2 = client.send_request(Method::Post, "/server-stream-reject", true);
    client.drive_until("h3 ServerStream 422 respond FIN", |c| {
        c.streams.get(&s2).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s2].status, Some(422));
    assert_eq!(client.streams[&s2].body, b"ss-bad-body");

    let s3 = client.send_request(Method::Post, "/bidi-unary", false);
    client.send_data(s3, b"full", true);
    client.drive_until("h3 Bidi unary respond FIN", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s3].status, Some(200));
    assert_eq!(client.streams[&s3].body, b"bidi-unary:full");

    let s4 = client.send_request(Method::Post, "/bidi-unary-early", false);
    client.drive_until("h3 Bidi early unary respond FIN", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s4].status, Some(200));
    assert_eq!(client.streams[&s4].body, b"bidi-early-unary");
    client.send_data(s4, b"", true);

    let s_sync = client.send_request(Method::Post, "/unary", false);
    client.send_data(s_sync, b"ok", true);
    client.drive_until("h3 sync unary", |c| {
        c.streams.get(&s_sync).is_some_and(|s| s.ended)
    });

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_rx,
        "h3 graceful stop after ServerStream/Bidi respond",
    );
    drop(client);
    rig.teardown_after_stopped();
}

#[test]
fn h1_detached_responder_async_lattice_completion_read_limit_and_unanswered_drop() {
    let service = TestService::new();
    let detached_rx = service.set_detached_gate();

    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.header_read_limit = None;
    cfg.idle_limit = None;
    cfg.body_read_limit = Some(Duration::ZERO);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service.clone());

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut buf = Vec::new();

    // 1. Async respond, open_stream, and send_error executed on downstream lattice frames.
    let (h1, b1) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /async-unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nwork",
    );
    assert_eq!(h1.status, 200);
    assert_eq!(b1, b"async-unary:work");

    write_all_eintr(
        &mut tcp,
        b"GET /async-server-stream HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .unwrap();
    let hs = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(hs.status, 200);
    let mut streamed = Vec::new();
    while let (Some(chunk), _) = h1_read_next_chunk(&mut tcp, &mut buf) {
        streamed.extend_from_slice(&chunk);
    }
    assert_eq!(streamed, b"async-c1:async-c2");

    let (he, be) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"GET /async-error HTTP/1.1\r\nHost: localhost\r\n\r\n",
    );
    assert_eq!(he.status, 503);
    assert_eq!(be, b"async-503");

    // 2. With body_read_limit = Duration::ZERO, once request_ended == true the server disarms
    //    body_read_limit; completing a barrier request on a second connection proves the pending
    //    post-request recv never aborts the active response.
    write_all_eintr(
        &mut tcp,
        b"POST /gated-detached HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nslow",
    )
    .unwrap();
    let detached = recv_patience(&detached_rx, "h1 gated DetachedResponder");
    {
        let mut barrier = TcpStream::connect(rig.tcp_addr()).unwrap();
        barrier.set_nodelay(true).unwrap();
        barrier.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut bbuf = Vec::new();
        let (bh, bb) = h1_exchange_fixed(
            &mut barrier,
            &mut bbuf,
            b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nok",
        );
        assert_eq!(bh.status, 200);
        assert_eq!(bb, b"unary:ok");
    }
    assert!(
        !detached.is_canceled(),
        "complete request must not time out on body_read_limit while computing response"
    );
    service.schedule_async_detached(
        0x1543,
        detached,
        AsyncDetachedOp::Respond {
            status: 200,
            body: b"delayed-ok".to_vec(),
        },
    );
    let hd = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(hd.status, 200);
    let cl: usize = hd
        .headers
        .iter()
        .find(|(k, _)| k == "content-length")
        .unwrap()
        .1
        .parse()
        .unwrap();
    let bd = h1_read_exact_body(&mut tcp, &mut buf, cl);
    assert_eq!(bd, b"delayed-ok");

    // Stalled mid-body client (!request_ended) still hits body_read_limit and aborts.
    {
        let mut stalled = TcpStream::connect(rig.tcp_addr()).unwrap();
        stalled.set_nodelay(true).unwrap();
        stalled.set_read_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(
            &mut stalled,
            b"POST /client-stream HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhalf!\r\n",
        )
        .unwrap();
        let mut tmp = [0u8; 64];
        let res = read_eintr(&mut stalled, &mut tmp);
        assert!(
            matches!(res, Ok(0) | Err(_)),
            "stalled mid-body HTTP/1.1 connection must abort on body_read_limit, got {res:?}"
        );
    }

    // 3. Dropping an unanswered DetachedResponder emits 500 across all 4 CommunicationMethods.
    for req in [
        b"GET /async-drop-unary HTTP/1.1\r\nHost: localhost\r\n\r\n".as_slice(),
        b"GET /async-drop-ss HTTP/1.1\r\nHost: localhost\r\n\r\n".as_slice(),
        b"POST /async-drop-cs HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\ncs"
            .as_slice(),
        b"POST /async-drop-bidi HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nbd"
            .as_slice(),
    ] {
        let mut s = TcpStream::connect(rig.tcp_addr()).unwrap();
        s.set_nodelay(true).unwrap();
        s.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut sbuf = Vec::new();
        let (head, _) = h1_exchange_fixed(&mut s, &mut sbuf, req);
        assert_eq!(head.status, 500);
    }

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    recv_patience(
        &stopped_rx,
        "h1 graceful stop after detached responder tests",
    );
    drop(tcp);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http2")]
#[test]
fn h2_detached_responder_async_lattice_completion_read_limit_and_unanswered_drop() {
    let service = TestService::new();
    let detached_rx = service.set_detached_gate();

    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.header_read_limit = None;
    cfg.idle_limit = None;
    cfg.body_read_limit = Some(Duration::ZERO);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service.clone());

    let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);

    // 1. Async respond, open_stream, and send_error on downstream lattice frames.
    //    Queue unary request + data into one single write so request_ended == true on arrival.
    let s1 = client.queue_request(Method::Post, "/async-unary", false);
    client
        .h2
        .send_data(s1, PieceChain::single(Piece::from_static(b"h2")), true)
        .unwrap();
    client.flush_out();
    let s2 = client.send_request(Method::Get, "/async-server-stream", true);
    let s3 = client.send_request(Method::Get, "/async-error", true);
    client.drive_until("h2 async respond/open_stream/send_error complete", |c| {
        [s1, s2, s3]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    assert_eq!(client.streams[&s1].status, Some(200));
    assert_eq!(client.streams[&s1].body, b"async-unary:h2");
    assert_eq!(client.streams[&s2].status, Some(200));
    assert_eq!(client.streams[&s2].body, b"async-c1:async-c2");
    assert_eq!(client.streams[&s3].status, Some(503));
    assert_eq!(client.streams[&s3].body, b"async-503");

    // 2. With body_read_limit = Duration::ZERO, a complete H2 request (end_stream = true) disarms
    //    body_read_limit while DetachedResponder holds the reply open.
    let s_slow = client.send_request(Method::Get, "/gated-detached", true);
    let detached = recv_patience(&detached_rx, "h2 gated DetachedResponder");
    {
        let btcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        btcp.set_nodelay(true).unwrap();
        btcp.set_read_timeout(Some(PATIENCE)).unwrap();
        btcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut bclient = H2LoopbackClient::new(btcp);
        let sb = bclient.send_request(Method::Get, "/async-error", true);
        bclient.drive_until("h2 barrier request", |c| {
            c.streams.get(&sb).is_some_and(|s| s.ended)
        });
    }
    assert!(
        !detached.is_canceled(),
        "complete H2 request must not time out on body_read_limit while computing response"
    );
    service.schedule_async_detached(
        0x2543,
        detached,
        AsyncDetachedOp::Respond {
            status: 200,
            body: b"h2-delayed-ok".to_vec(),
        },
    );
    client.drive_until("h2 delayed detached response", |c| {
        c.streams.get(&s_slow).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s_slow].status, Some(200));
    assert_eq!(client.streams[&s_slow].body, b"h2-delayed-ok");

    // Stalled mid-body H2 stream (end_stream = false) still hits body_read_limit and aborts.
    {
        let stcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        stcp.set_nodelay(true).unwrap();
        stcp.set_read_timeout(Some(PATIENCE)).unwrap();
        stcp.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut sclient = H2LoopbackClient::new(stcp);
        let _ = sclient.send_request(Method::Post, "/client-stream", false);
        let mut raw_stream = sclient.stream;
        let deadline = Instant::now() + PATIENCE;
        let mut tmp = [0u8; 256];
        loop {
            assert!(
                Instant::now() < deadline,
                "stalled H2 mid-body connection never closed on body_read_limit"
            );
            match read_eintr(&mut raw_stream, &mut tmp) {
                Ok(0) | Err(_) => break,
                Ok(_) => continue,
            }
        }
    }

    // 3. Dropping an unanswered DetachedResponder emits 500 across all 4 CommunicationMethods,
    //    including open ClientStream and Bidi streams (end_stream = false) on a connection with
    //    body_read_limit = None so only RST_STREAM(NO_ERROR) closes the open protocol streams.
    let mut cfg_open = tcp_config(loopback_ephemeral());
    cfg_open.h2.enable_h2c_prior_knowledge = true;
    cfg_open.h2.max_concurrent_streams = 2;
    cfg_open.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig_open = ServerRig::start(cfg_open, TestService::new());
    let tcp_open = TcpStream::connect(rig_open.tcp_addr()).unwrap();
    tcp_open.set_nodelay(true).unwrap();
    tcp_open.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp_open.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client_open = H2LoopbackClient::new(tcp_open);

    let d1 = client.send_request(Method::Get, "/async-drop-unary", true);
    let d2 = client.send_request(Method::Get, "/async-drop-ss", true);
    let d3 = client.send_request(Method::Post, "/async-drop-cs", true);
    let d4 = client.send_request(Method::Post, "/async-drop-bidi", true);
    client.drive_until("h2 unanswered DetachedResponder 500s", |c| {
        [d1, d2, d3, d4]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    for id in [d1, d2, d3, d4] {
        assert_eq!(client.streams[&id].status, Some(500));
    }

    // Open ClientStream and Bidi with end_stream = false (exceeding max_concurrent_streams = 2
    // across responder-dropped 500s AND detached.send_error(422, ...) to prove slots are freed!)
    // and keep client_open connected through stop().
    for _ in 0..2 {
        let o_cs = client_open.send_request(Method::Post, "/async-drop-cs", false);
        let o_bd = client_open.send_request(Method::Post, "/async-drop-bidi", false);
        client_open.drive_until(
            "h2 open end_stream=false /async-drop-cs and /async-drop-bidi 500 + RST_STREAM",
            |c| {
                [o_cs, o_bd].iter().all(|id| {
                    c.streams
                        .get(id)
                        .is_some_and(|s| s.status == Some(500) && s.ended && s.reset)
                })
            },
        );
    }

    let e_cs = client_open.queue_request(Method::Post, "/async-error-cs", false);
    client_open
        .h2
        .send_data(
            e_cs,
            PieceChain::single(Piece::from_static(b"partial-cs")),
            false,
        )
        .unwrap();
    let e_bd = client_open.queue_request(Method::Post, "/async-error-bidi", false);
    client_open
        .h2
        .send_data(
            e_bd,
            PieceChain::single(Piece::from_static(b"partial-bidi")),
            false,
        )
        .unwrap();
    client_open.flush_out();
    client_open.drive_until(
        "h2 open end_stream=false /async-error-cs and /async-error-bidi 422 + RST_STREAM",
        |c| {
            [e_cs, e_bd].iter().all(|id| {
                c.streams
                    .get(id)
                    .is_some_and(|s| s.status == Some(422) && s.ended && s.reset)
            })
        },
    );
    assert_eq!(client_open.streams[&e_cs].body, b"async-cs-422");
    assert_eq!(client_open.streams[&e_bd].body, b"async-bidi-422");

    let (stopped_open_frame, stopped_open_rx) = SignalFrame::pair();
    rig_open.handle.stop(stopped_open_frame);
    client_open.drive_until("h2 open-stream graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_open_rx,
        "h2 graceful stop while client_open remains connected",
    );
    drop(client_open);
    rig_open.teardown_after_stopped();

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_rx,
        "h2 graceful stop while client remains connected",
    );
    drop(client);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_detached_responder_async_lattice_completion_and_unanswered_drop() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x93; 32], [0x94; 32], b"EuhedralTestCA-DetachedH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start(cfg, service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let s1 = client.send_request(Method::Post, "/async-unary", false);
    client.send_data(s1, b"h3", true);
    let s2 = client.send_request(Method::Get, "/async-server-stream", true);
    let s3 = client.send_request(Method::Get, "/async-error", true);
    client.drive_until("h3 async respond/open_stream/send_error complete", |c| {
        [s1, s2, s3]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    assert_eq!(client.streams[&s1].status, Some(200));
    assert_eq!(client.streams[&s1].body, b"async-unary:h3");
    assert_eq!(client.streams[&s2].status, Some(200));
    assert_eq!(client.streams[&s2].body, b"async-c1:async-c2");
    assert_eq!(client.streams[&s3].status, Some(503));
    assert_eq!(client.streams[&s3].body, b"async-503");

    let d1 = client.send_request(Method::Get, "/async-drop-unary", true);
    let d2 = client.send_request(Method::Get, "/async-drop-ss", true);
    let d3 = client.send_request(Method::Post, "/async-drop-cs", true);
    let d4 = client.send_request(Method::Post, "/async-drop-bidi", true);
    client.drive_until("h3 unanswered DetachedResponder 500s", |c| {
        [d1, d2, d3, d4]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    for id in [d1, d2, d3, d4] {
        assert_eq!(client.streams[&id].status, Some(500));
    }

    // Open ClientStream and Bidi with end_stream = false (no client FIN) and verify both
    // ResponderDropped (500) and detached.send_error(422, ...) deliver FIN + STOP_SENDING
    // (H3_NO_ERROR, raw code 0x0100), plus graceful drain while connected.
    let o_cs = client.send_request(Method::Post, "/async-drop-cs", false);
    client.send_data(o_cs, b"partial-cs", false);
    let o_bd = client.send_request(Method::Post, "/async-drop-bidi", false);
    client.send_data(o_bd, b"partial-bidi", false);
    let e_cs = client.send_request(Method::Post, "/async-error-cs", false);
    client.send_data(e_cs, b"partial-err-cs", false);
    let e_bd = client.send_request(Method::Post, "/async-error-bidi", false);
    client.send_data(e_bd, b"partial-err-bidi", false);
    client.drive_until("h3 open end_stream=false 500 and 422 + STOP_SENDING", |c| {
        [o_cs, o_bd].iter().all(|id| {
            c.streams.get(id).is_some_and(|s| {
                s.status == Some(500)
                    && s.ended
                    && s.send_stopped == Some(H3ErrorCode::NoError as u64)
            })
        }) && [e_cs, e_bd].iter().all(|id| {
            c.streams.get(id).is_some_and(|s| {
                s.status == Some(422)
                    && s.ended
                    && s.send_stopped == Some(H3ErrorCode::NoError as u64)
            })
        })
    });
    assert_eq!(client.streams[&e_cs].body, b"async-cs-422");
    assert_eq!(client.streams[&e_bd].body, b"async-bidi-422");

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(
        &stopped_rx,
        "h3 graceful stop while client remains connected",
    );
    drop(client);
    rig.teardown_after_stopped();
}

#[cfg(feature = "tls")]
#[test]
fn tls_userspace_and_ktls_post_request_disarm_and_rearm_rx_read_limit() {
    for offload in [TlsOffloadMode::UserspaceOnly, TlsOffloadMode::Auto] {
        let (ca, leaf, key) =
            make_test_ca_and_leaf_cert([0x95; 32], [0x96; 32], b"EuhedralTestCA-TlsRearm");
        let server_tls =
            make_tcp_tls_server_config(ca.clone(), leaf, key, vec![AlpnProtocol::Http11], offload);
        let clock = StepClock::new();
        let service = TestService::new();
        let detached_rx = service.set_detached_gate();
        let req2_data_rx = service.set_client_stream_data_gate();
        let aborted_rx = service.set_aborted_gate();
        let body_limit = Duration::from_secs(5);

        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.tls = Some(server_tls);
        cfg.header_read_limit = None;
        cfg.body_read_limit = Some(body_limit);
        cfg.idle_limit = None;
        cfg.stop_policy = StopPolicy {
            drain_limit: None,
            goaway_rtt_grace: Duration::ZERO,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        let rig = ServerRig::start_stepped_io_deadlines(cfg, service.clone(), Arc::clone(&clock));
        let client_cfg = make_rustls_client_config(ca, &[b"http/1.1"]);
        let mut tls_stream = connect_tls(rig.tcp_addr(), client_cfg).expect("connect tls");

        // Pipeline a complete request 1 followed by an incomplete mid-body request 2 in one write:
        // request 1 parks TLS/kTLS recv with limit: None; once request 1's DetachedResponder
        // responds (with no further client write), rx_leftover activates request 2 (!request_ended),
        // canceling limit: None and re-arming body_read_limit on TLS/kTLS.
        write_all_eintr(
            &mut tls_stream,
            b"POST /gated-detached HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\ntls!\
              POST /client-stream HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhalf!\r\n",
        )
        .unwrap();
        let detached = recv_patience(&detached_rx, "tls gated DetachedResponder");
        assert!(!detached.is_canceled());
        clock.advance_by(body_limit + Duration::from_secs(1));
        assert!(
            !detached.is_canceled(),
            "complete request 1 must disarm body_read_limit"
        );
        assert!(aborted_rx.try_recv().is_err());

        service.schedule_async_detached(
            0x3543,
            detached,
            AsyncDetachedOp::Respond {
                status: 200,
                body: b"tls-delayed-ok".to_vec(),
            },
        );
        let mut buf = Vec::new();
        let head = h1_read_head(&mut tls_stream, &mut buf);
        assert_eq!(head.status, 200);
        let bd = h1_read_exact_body(&mut tls_stream, &mut buf, 14);
        assert_eq!(bd, b"tls-delayed-ok");

        // Wait deterministically for rx_leftover to activate request 2 and verify it stays open
        // until the stepped clock crosses body_read_limit.
        let req2_chunk = recv_patience(&req2_data_rx, "pipelined request 2 StreamData");
        assert_eq!(req2_chunk, b"half!");
        assert!(
            aborted_rx.try_recv().is_err(),
            "request 2 must not close before body_read_limit elapses"
        );
        assert_eq!(rig.handle.counters().active_tcp_connections(), 1);

        // Advance the stepped clock past body_read_limit; if the old limit: None recv was still
        // finishing cancellation during the first advance, re-advance until the re-armed recv
        // fires its deadline.
        let deadline = Instant::now() + PATIENCE;
        let notice = loop {
            clock.advance_by(body_limit + Duration::from_secs(1));
            match aborted_rx.recv_timeout(Duration::from_millis(20)) {
                Ok(notice) => break notice,
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    assert!(
                        Instant::now() < deadline,
                        "pipelined stalled TLS/kTLS mid-body request did not time out on re-armed body_read_limit"
                    );
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    panic!("aborted_rx disconnected before body_read_limit fired");
                }
            }
        };
        assert_eq!(notice.reason, StreamAbortReason::TimedOut);
        assert!(notice.canceled);

        let mut tmp = [0u8; 64];
        let res = read_eintr(&mut tls_stream, &mut tmp);
        assert!(
            matches!(res, Ok(0) | Err(_)),
            "pipelined stalled TLS/kTLS mid-body request must close on re-armed body_read_limit, got {res:?}"
        );
        drop(tls_stream);
        rig.stop_now_and_verify();
    }
}

// ---------------------------------------------------------------------------
// Pre-bound TcpListener, Peer-EOF Notification, and Per-Stream TX Backpressure
// ---------------------------------------------------------------------------

#[test]
fn serve_with_listener_validates_config_serves_h1_h2_ipv6_and_rolls_back_on_error() {
    // 1. Config validation refuses max_stream_tx_bytes == Some(0).
    let zero_tx_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        max_stream_tx_bytes: Some(0),
        ..HttpServerConfig::default()
    };
    assert_eq!(
        zero_tx_cfg.validate(),
        Err(HttpServerConfigError::ZeroMaxStreamTxBytes)
    );

    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");

    // 2. serve_with_listener refuses conflicting tcp_bind == Some(_) with InvalidInput.
    let prebound_conflict = TcpListener::bind(loopback_ephemeral()).expect("bind conflict");
    let conflict_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let err = EuhedralHttpServer::serve_with_listener(
        conflict_cfg,
        prebound_conflict,
        &lattice,
        &io,
        Clock::wall(),
        TestService::new(),
    )
    .expect_err("conflicting tcp_bind must be refused");
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(
        err.into_inner()
            .and_then(|e| e.downcast::<HttpServerConfigError>().ok())
            .map(|e| *e),
        Some(HttpServerConfigError::ConflictingTcpBind)
    );
    assert_eq!(
        io.pending(),
        0,
        "refused startup must leak zero AsyncIo ops"
    );

    // 3. serve_with_listener refuses ZeroMaxStreamTxBytes cleanly without touching sockets.
    let prebound_zero = TcpListener::bind(loopback_ephemeral()).expect("bind zero");
    let zero_cfg = HttpServerConfig {
        max_stream_tx_bytes: Some(0),
        ..HttpServerConfig::default()
    };
    let err_zero = EuhedralHttpServer::serve_with_listener(
        zero_cfg,
        prebound_zero,
        &lattice,
        &io,
        Clock::wall(),
        TestService::new(),
    )
    .expect_err("ZeroMaxStreamTxBytes must be refused");
    assert_eq!(err_zero.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(io.pending(), 0);

    // 4. Startup failure after adopting pre-bound TCP listener (e.g. UDP bind conflict) leaks 0 ops.
    #[cfg(feature = "http3")]
    {
        let occupied_udp = UdpSocket::bind(loopback_ephemeral()).expect("occupy udp port");
        let occupied_addr = occupied_udp.local_addr().unwrap();
        let (ca, leaf, key) =
            make_test_ca_and_leaf_cert([0xA1; 32], [0xA2; 32], b"EuhedralTestCA-PreboundErr");
        let quic_tls = make_quic_tls_server_config(ca, leaf, key);
        let prebound_ok = TcpListener::bind(loopback_ephemeral()).expect("bind tcp");
        let bad_udp_cfg = HttpServerConfig {
            udp_bind: Some(occupied_addr),
            quic_tls: Some(quic_tls),
            ..HttpServerConfig::default()
        };
        let err_udp = EuhedralHttpServer::serve_with_listener(
            bad_udp_cfg,
            prebound_ok,
            &lattice,
            &io,
            Clock::wall(),
            TestService::new(),
        )
        .expect_err("occupied UDP port must fail startup");
        assert!(
            matches!(
                err_udp.kind(),
                io::ErrorKind::AddrInUse | io::ErrorKind::PermissionDenied
            ),
            "unexpected UDP bind error: {err_udp:?}"
        );
        assert_eq!(
            io.pending(),
            0,
            "UDP bind failure must leak zero AsyncIo ops"
        );
        drop(occupied_udp);
    }

    // 5. Serve HTTP/1.1 and HTTP/2 over a caller-bound IPv4 TcpListener with graceful stop.
    let prebound_v4 = TcpListener::bind(loopback_ephemeral()).expect("bind v4");
    let expected_v4 = prebound_v4.local_addr().expect("v4 local_addr");
    #[cfg_attr(not(feature = "http2"), allow(unused_mut))]
    let mut cfg_v4 = HttpServerConfig {
        stop_policy: StopPolicy {
            drain_limit: None,
            goaway_rtt_grace: Duration::ZERO,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        },
        ..HttpServerConfig::default()
    };
    #[cfg(feature = "http2")]
    {
        cfg_v4.h2.enable_h2c_prior_knowledge = true;
    }
    let handle_v4 = EuhedralHttpServer::serve_with_listener(
        cfg_v4,
        prebound_v4,
        &lattice,
        &io,
        Clock::wall(),
        TestService::new(),
    )
    .expect("serve_with_listener v4");
    assert_eq!(handle_v4.tcp_addr(), Some(expected_v4));

    let mut tcp = TcpStream::connect(expected_v4).expect("connect v4");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut buf = Vec::new();
    let (head, body) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /unary HTTP/1.1\r\nHost: localhost\r\nContent-Length: 8\r\nConnection: close\r\n\r\nprebound",
    );
    assert_eq!(head.status, 200);
    assert_eq!(body, b"unary:prebound");
    drop(tcp);

    #[cfg(feature = "http2")]
    {
        let tcp_h2 = TcpStream::connect(expected_v4).expect("connect h2 v4");
        tcp_h2.set_nodelay(true).unwrap();
        tcp_h2.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp_h2.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut h2 = H2LoopbackClient::new(tcp_h2);
        let sid = h2.send_request(Method::Post, "/unary", false);
        h2.h2
            .send_data(
                sid,
                PieceChain::single(Piece::from_static(b"h2-prebound")),
                true,
            )
            .expect("h2 send_data");
        h2.flush_out();
        h2.drive_until("h2 prebound unary reply", |c| {
            c.streams.get(&sid).is_some_and(|s| s.ended)
        });
        assert_eq!(h2.streams[&sid].status, Some(200));
        assert_eq!(h2.streams[&sid].body, b"unary:h2-prebound");
        drop(h2);
    }

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle_v4.stop(stopped_frame);
    recv_patience(&stopped_rx, "v4 graceful stop");
    assert_eq!(io.pending(), 0);
    drop(handle_v4);

    // 6. Serve HTTP/1.1 over a caller-bound IPv6 TcpListener if IPv6 loopback is available.
    if let Ok(prebound_v6) = TcpListener::bind(SocketAddr::new(IpAddr::V6(Ipv6Addr::LOCALHOST), 0))
    {
        let expected_v6 = prebound_v6.local_addr().expect("v6 local_addr");
        let cfg_v6 = HttpServerConfig {
            stop_policy: StopPolicy {
                drain_limit: None,
                goaway_rtt_grace: Duration::ZERO,
                stop_linger_limit: Duration::ZERO,
                signal_active_streams: true,
            },
            ..HttpServerConfig::default()
        };
        let handle_v6 = EuhedralHttpServer::serve_with_listener(
            cfg_v6,
            prebound_v6,
            &lattice,
            &io,
            Clock::wall(),
            TestService::new(),
        )
        .expect("serve_with_listener v6");
        assert_eq!(handle_v6.tcp_addr(), Some(expected_v6));

        let mut tcp6 = TcpStream::connect(expected_v6).expect("connect v6");
        tcp6.set_nodelay(true).unwrap();
        tcp6.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp6.set_write_timeout(Some(PATIENCE)).unwrap();
        let mut buf6 = Vec::new();
        let (head6, body6) = h1_exchange_fixed(
            &mut tcp6,
            &mut buf6,
            b"GET /unary HTTP/1.1\r\nHost: [::1]\r\nConnection: close\r\n\r\n",
        );
        assert_eq!(head6.status, 200);
        assert_eq!(body6, b"unary:");
        drop(tcp6);

        let (stopped_v6, stopped_v6_rx) = SignalFrame::pair();
        handle_v6.stop(stopped_v6);
        recv_patience(&stopped_v6_rx, "v6 graceful stop");
        assert_eq!(io.pending(), 0);
        drop(handle_v6);
    }

    io.complete_gracefully();
    lattice.close().wait();
}

#[derive(Clone)]
struct PeerEofTestService {
    detached_tx: Arc<Mutex<mpsc::Sender<DetachedResponder>>>,
    stream_tx: Arc<Mutex<mpsc::Sender<DetachedResponder>>>,
}

impl HttpService for PeerEofTestService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        let method = if head.target.as_slice() == b"/stream" {
            CommunicationMethod::ServerStream
        } else {
            CommunicationMethod::SingleResponse
        };
        RouteDecision::Handle {
            method,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if let ServerInbound::Request { head, .. } = inbound {
            match head.target.as_slice() {
                b"/detached" => {
                    if let Some(d) = responder.take() {
                        let _ = self.detached_tx.lock().unwrap().send(d);
                    }
                }
                b"/stream" => {
                    if let Some(d) = responder.take() {
                        let _ = self.stream_tx.lock().unwrap().send(d);
                    }
                }
                b"/pipe" => {
                    let body = if responder.is_peer_eof() {
                        Piece::from_static(b"eof=true")
                    } else {
                        Piece::from_static(b"eof=false")
                    };
                    let _ = responder.respond(ResponseHead::new(200), PieceChain::single(body));
                }
                _ => {
                    let _ = responder.respond(ResponseHead::new(404), PieceChain::empty());
                }
            }
        }
        Ok(())
    }
}

#[test]
fn h1_peer_eof_notifies_detached_preserves_half_closed_stream_and_fires_on_pipelined() {
    let (detached_tx, detached_rx) = mpsc::channel();
    let (stream_tx, stream_rx) = mpsc::channel();
    let service = PeerEofTestService {
        detached_tx: Arc::new(Mutex::new(detached_tx)),
        stream_tx: Arc::new(Mutex::new(stream_tx)),
    };

    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = tcp_config(loopback_ephemeral());
    // Cap pipelining to 1 so sub-test (c) deterministically holds `/pipe` in `rx_leftover` until
    // `/detached` finishes after the client's FIN.
    cfg.max_h1_pipelined_requests = 1;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve PeerEofTestService");
    let addr = handle.tcp_addr().unwrap();

    // (a) DetachedResponder: client shutdown(Write) after request_ended fires on_peer_eof and
    //     sets is_peer_eof() == true WITHOUT canceling is_canceled().
    {
        let mut tcp = TcpStream::connect(addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(
            &mut tcp,
            b"GET /detached HTTP/1.1\r\nHost: localhost\r\n\r\n",
        )
        .unwrap();

        let mut detached = recv_patience(&detached_rx, "detached responder (a)");
        assert!(!detached.is_peer_eof());
        assert!(!detached.is_canceled());
        let (eof_frame, eof_rx) = SignalFrame::pair();
        detached
            .on_peer_eof(eof_frame)
            .expect("register on_peer_eof");

        tcp.shutdown(Shutdown::Write).expect("client half-close");
        recv_patience(&eof_rx, "on_peer_eof wakeup on detached responder");
        assert!(detached.is_peer_eof());
        assert!(!detached.is_canceled());

        detached
            .respond(
                ResponseHead::new(200),
                PieceChain::single(Piece::from_static(b"after-eof")),
            )
            .expect("respond after peer EOF");

        let mut buf = Vec::new();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 200);
        let cl: usize = head.header("content-length").unwrap().parse().unwrap();
        assert_eq!(h1_read_exact_body(&mut tcp, &mut buf, cl), b"after-eof");
        let mut eof = [0u8; 8];
        assert_eq!(read_eintr(&mut tcp, &mut eof).unwrap(), 0);
    }

    // (b) Half-closed ServerStream: client half-closes after request, server observes
    //     is_peer_eof() == true on ServerStreamSender and still streams all chunks cleanly.
    {
        let mut tcp = TcpStream::connect(addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(&mut tcp, b"GET /stream HTTP/1.1\r\nHost: localhost\r\n\r\n").unwrap();
        tcp.shutdown(Shutdown::Write).expect("client half-close");

        let mut detached = recv_patience(&stream_rx, "stream responder (b)");
        let sender = detached
            .open_stream(ResponseHead::new(200))
            .expect("open ServerStream");
        let (eof_frame, eof_rx) = SignalFrame::pair();
        sender.on_peer_eof(eof_frame).expect("register on_peer_eof");
        recv_patience(&eof_rx, "on_peer_eof wakeup on ServerStreamSender");
        assert!(sender.is_peer_eof());
        assert!(!sender.is_canceled());

        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"chunk-1|")))
            .expect("chunk 1");
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"chunk-2|")))
            .expect("chunk 2");
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"chunk-3")))
            .expect("chunk 3");
        sender.complete().expect("complete stream");

        let mut buf = Vec::new();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 200);
        let mut body = Vec::new();
        loop {
            let (chunk, _) = h1_read_next_chunk(&mut tcp, &mut buf);
            match chunk {
                Some(c) => body.extend_from_slice(&c),
                None => break,
            }
        }
        assert_eq!(body, b"chunk-1|chunk-2|chunk-3");
        let mut eof = [0u8; 8];
        assert_eq!(read_eintr(&mut tcp, &mut eof).unwrap(), 0);
    }

    // (c) Pipelined request parsed from rx_leftover after FIN sees is_peer_eof() == true immediately.
    {
        let mut tcp = TcpStream::connect(addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(
            &mut tcp,
            b"GET /detached HTTP/1.1\r\nHost: localhost\r\n\r\n\
              GET /pipe HTTP/1.1\r\nHost: localhost\r\n\r\n",
        )
        .unwrap();
        tcp.shutdown(Shutdown::Write).expect("client half-close");

        let mut first = recv_patience(&detached_rx, "first pipelined request");
        let (eof_frame, eof_rx) = SignalFrame::pair();
        first.on_peer_eof(eof_frame).expect("register on_peer_eof");
        recv_patience(&eof_rx, "peer EOF observed before responding to request 1");
        assert!(first.is_peer_eof());
        assert!(!first.is_canceled());

        // Responding to request 1 triggers pump_h1_rx on /pipe while conn.peer_eof is already true.
        first
            .respond(
                ResponseHead::new(200),
                PieceChain::single(Piece::from_static(b"first-ok")),
            )
            .expect("respond request 1");

        let mut buf = Vec::new();
        let head1 = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head1.status, 200);
        let cl1: usize = head1.header("content-length").unwrap().parse().unwrap();
        assert_eq!(h1_read_exact_body(&mut tcp, &mut buf, cl1), b"first-ok");

        let head2 = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head2.status, 200);
        let cl2: usize = head2.header("content-length").unwrap().parse().unwrap();
        assert_eq!(
            h1_read_exact_body(&mut tcp, &mut buf, cl2),
            b"eof=true",
            "pipelined request after FIN must observe is_peer_eof() == true immediately"
        );
        let mut eof = [0u8; 8];
        assert_eq!(read_eintr(&mut tcp, &mut eof).unwrap(), 0);
    }

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "peer-eof server stop");
    assert_eq!(io.pending(), 0);
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

#[derive(Clone)]
struct BackpressureStreamService {
    tx: Arc<Mutex<mpsc::Sender<DetachedResponder>>>,
}

impl HttpService for BackpressureStreamService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::ServerStream,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if matches!(inbound, ServerInbound::Request { .. })
            && let Some(d) = responder.take()
        {
            let _ = self.tx.lock().unwrap().send(d);
        }
        Ok(())
    }
}

#[test]
fn server_stream_tx_backpressure_h1_h2_and_h3_bound_unsent_and_wake_on_writable() {
    let (stream_tx, stream_rx) = mpsc::channel();
    let service = BackpressureStreamService {
        tx: Arc::new(Mutex::new(stream_tx)),
    };

    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");

    const CAP: usize = 8 * 1024;
    #[cfg_attr(not(any(feature = "http2", feature = "http3")), allow(unused_mut))]
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        max_stream_tx_bytes: Some(CAP),
        ..HttpServerConfig::default()
    };
    #[cfg(feature = "http2")]
    {
        cfg.h2.enable_h2c_prior_knowledge = true;
    }
    #[cfg(feature = "http3")]
    let h3_ca = {
        let (ca, leaf, key) =
            make_test_ca_and_leaf_cert([0xB1; 32], [0xB2; 32], b"EuhedralTestCA-H3Backpressure");
        cfg.udp_bind = Some(loopback_ephemeral());
        cfg.quic_tls = Some(make_quic_tls_server_config(ca.clone(), leaf, key));
        ca
    };

    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve BackpressureStreamService");
    let tcp_addr = handle.tcp_addr().unwrap();

    // 1. HTTP/1.1 slow reader: stop reading until kernel TCP buffers + max_stream_tx_bytes fill.
    {
        let mut tcp = TcpStream::connect(tcp_addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(&mut tcp, b"GET /stream HTTP/1.1\r\nHost: localhost\r\n\r\n").unwrap();

        let mut detached = recv_patience(&stream_rx, "h1 backpressure responder");
        let sender = detached
            .open_stream(ResponseHead::new(200))
            .expect("open h1 stream");
        assert_eq!(sender.max_tx_bytes(), Some(CAP));

        let mut expected_total: usize = 0;
        let mut refused_piece: Option<PieceChain> = None;
        for i in 0u32..4096 {
            let chunk = vec![(i & 0xFF) as u8; 4096];
            match sender.send_pieces(PieceChain::single(Piece::from(chunk))) {
                Ok(()) => {
                    expected_total += 4096;
                    assert!(sender.unsent_bytes() <= CAP);
                }
                Err(refused) => {
                    assert_eq!(refused.reason, RefuseReason::QueueFull);
                    assert_eq!(refused.payload.len_bytes(), 4096);
                    assert!(sender.unsent_bytes() <= CAP);
                    refused_piece = Some(refused.payload);
                    break;
                }
            }
        }
        let refused_piece = refused_piece.expect("stalled H1 reader must trigger QueueFull");
        let (wake_frame, wake_rx) = SignalFrame::pair();
        sender
            .on_writable(4096 + 6, wake_frame)
            .expect("arm h1 on_writable");

        // Resume reading on client socket until on_writable fires.
        let mut buf = Vec::new();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 200);
        let mut received_total: usize = 0;
        let deadline = Instant::now() + PATIENCE;
        loop {
            if wake_rx.try_recv().is_ok() {
                break;
            }
            if received_total >= expected_total {
                recv_patience(&wake_rx, "h1 on_writable after draining client");
                break;
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for h1 on_writable"
            );
            let (chunk, _) = h1_read_next_chunk(&mut tcp, &mut buf);
            let data = chunk.expect("stream not completed yet");
            received_total += data.len();
        }

        // Send the previously refused chunk + final marker and complete cleanly.
        sender
            .send_pieces(refused_piece)
            .expect("resend refused chunk after on_writable");
        expected_total += 4096;
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"h1-end")))
            .expect("final chunk");
        expected_total += 6;
        sender.complete().expect("complete h1 stream");

        let mut tail = Vec::new();
        loop {
            let (chunk, _) = h1_read_next_chunk(&mut tcp, &mut buf);
            match chunk {
                Some(data) => {
                    received_total += data.len();
                    tail = data;
                }
                None => break,
            }
        }
        assert_eq!(received_total, expected_total);
        assert!(tail.ends_with(b"h1-end"));
        drop(tcp);
    }

    // 2. HTTP/2 slow reader: tiny initial_stream_window_bytes stalls H2Conn deterministically.
    #[cfg(feature = "http2")]
    {
        let tcp_h2 = TcpStream::connect(tcp_addr).unwrap();
        tcp_h2.set_nodelay(true).unwrap();
        tcp_h2.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp_h2.set_write_timeout(Some(PATIENCE)).unwrap();
        let h2_cfg = H2Config {
            initial_stream_window_bytes: 4096,
            stream_window_update_threshold: 2048,
            ..H2Config::default()
        };
        let mut h2 = H2LoopbackClient {
            stream: tcp_h2,
            h2: H2Conn::new(H2Role::Client, h2_cfg).expect("h2 client"),
            events: Vec::new(),
            streams: HashMap::new(),
            goaway_seen: false,
        };
        h2.flush_out();
        let sid = h2.send_request(Method::Get, "/stream", true);

        let mut detached = recv_patience(&stream_rx, "h2 backpressure responder");
        let sender = detached
            .open_stream(ResponseHead::new(200))
            .expect("open h2 stream");

        let mut expected_total: usize = 0;
        let mut refused_piece: Option<PieceChain> = None;
        for i in 0u32..512 {
            let chunk = vec![(i & 0xFF) as u8; 2048];
            match sender.send_pieces(PieceChain::single(Piece::from(chunk))) {
                Ok(()) => {
                    expected_total += 2048;
                    assert!(sender.unsent_bytes() <= CAP);
                }
                Err(refused) => {
                    assert_eq!(refused.reason, RefuseReason::QueueFull);
                    assert_eq!(refused.payload.len_bytes(), 2048);
                    assert!(sender.unsent_bytes() <= CAP);
                    refused_piece = Some(refused.payload);
                    break;
                }
            }
        }
        let refused_piece = refused_piece.expect("stalled H2 reader must trigger QueueFull");
        let (wake_frame, wake_rx) = SignalFrame::pair();
        sender
            .on_writable(2048 + 6, wake_frame)
            .expect("arm h2 on_writable");

        let deadline = Instant::now() + PATIENCE;
        loop {
            if wake_rx.try_recv().is_ok() {
                break;
            }
            if h2.streams.get(&sid).map_or(0, |s| s.body.len()) >= expected_total {
                recv_patience(&wake_rx, "h2 on_writable after draining client");
                break;
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for h2 on_writable"
            );
            h2.pump_once();
        }

        sender
            .send_pieces(refused_piece)
            .expect("resend refused h2 chunk");
        expected_total += 2048;
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"h2-end")))
            .expect("final h2 chunk");
        expected_total += 6;
        sender.complete().expect("complete h2 stream");

        h2.drive_until("h2 backpressure stream completes", |c| {
            c.streams.get(&sid).is_some_and(|s| s.ended)
        });
        assert_eq!(h2.streams[&sid].body.len(), expected_total);
        assert!(h2.streams[&sid].body.ends_with(b"h2-end"));
        drop(h2);
    }

    // 3. HTTP/3 slow reader: small QUIC stream_receive_window stalls H3Conn deterministically.
    #[cfg(feature = "http3")]
    {
        let udp_addr = handle.udp_addr().unwrap();
        let sock = UdpSocket::bind(loopback_ephemeral()).expect("bind client udp");
        sock.set_read_timeout(Some(Duration::from_millis(50)))
            .expect("udp read timeout");
        let client_tls = make_rustls_client_config(h3_ca, &[b"h3"]);
        let quic_crypto = QuicClientConfig::try_from(client_tls).expect("QuicClientConfig");
        let mut quinn_client = QuinnClientConfig::new(Arc::new(quic_crypto));
        let mut transport = TransportConfig::default();
        transport.max_idle_timeout(Some(Duration::from_secs(30).try_into().unwrap()));
        transport.stream_receive_window(4096u32.into());
        transport.receive_window(8192u32.into());
        quinn_client.transport_config(Arc::new(transport));

        let mut core = H3EndpointCore::new(
            H3Role::Client,
            Arc::new(EndpointConfig::default()),
            None,
            H3Config::default(),
            false,
            None,
        )
        .expect("client H3EndpointCore");
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        let c_handle = core
            .connect(
                Instant::now(),
                quinn_client,
                udp_addr,
                "localhost",
                &mut events,
                &mut transmits,
            )
            .expect("h3 connect");
        let mut h3 = H3LoopbackClient {
            sock,
            core,
            handle: c_handle,
            conn_lost: false,
            connected: false,
            goaway_seen: false,
            streams: HashMap::new(),
        };
        h3.flush_transmits(&mut transmits);
        h3.process_events(&mut events);
        h3.drive_until("h3 backpressure connected", |c| c.connected);

        let sid = h3.send_request(Method::Get, "/stream", true);
        let mut detached = recv_patience(&stream_rx, "h3 backpressure responder");
        let sender = detached
            .open_stream(ResponseHead::new(200))
            .expect("open h3 stream");

        let mut expected_total: usize = 0;
        let mut refused_piece: Option<PieceChain> = None;
        for i in 0u32..512 {
            let chunk = vec![(i & 0xFF) as u8; 2048];
            match sender.send_pieces(PieceChain::single(Piece::from(chunk))) {
                Ok(()) => {
                    expected_total += 2048;
                    assert!(sender.unsent_bytes() <= CAP);
                }
                Err(refused) => {
                    assert_eq!(refused.reason, RefuseReason::QueueFull);
                    assert_eq!(refused.payload.len_bytes(), 2048);
                    assert!(sender.unsent_bytes() <= CAP);
                    refused_piece = Some(refused.payload);
                    break;
                }
            }
        }
        let refused_piece = refused_piece.expect("stalled H3 reader must trigger QueueFull");
        let (wake_frame, wake_rx) = SignalFrame::pair();
        sender
            .on_writable(2048 + 6, wake_frame)
            .expect("arm h3 on_writable");

        let deadline = Instant::now() + PATIENCE;
        loop {
            if wake_rx.try_recv().is_ok() {
                break;
            }
            if h3.streams.get(&sid).map_or(0, |s| s.body.len()) >= expected_total {
                recv_patience(&wake_rx, "h3 on_writable after draining client");
                break;
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for h3 on_writable"
            );
            h3.pump_once();
        }

        sender
            .send_pieces(refused_piece)
            .expect("resend refused h3 chunk");
        expected_total += 2048;
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"h3-end")))
            .expect("final h3 chunk");
        expected_total += 6;
        sender.complete().expect("complete h3 stream");

        h3.drive_until("h3 backpressure stream completes", |c| {
            c.streams.get(&sid).is_some_and(|s| s.ended)
        });
        assert_eq!(h3.streams[&sid].body.len(), expected_total);
        assert!(h3.streams[&sid].body.ends_with(b"h3-end"));
        drop(h3);
    }

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "backpressure server stop");
    assert_eq!(io.pending(), 0);
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

#[cfg(feature = "http2")]
#[test]
fn h2_burst_of_small_sends_is_bounded_only_by_bytes_and_on_writable_wakes_the_sender() {
    let stepped = Clock::stepped(StepClock::new());
    let (stream_tx, stream_rx) = mpsc::channel();
    let service = BackpressureStreamService {
        tx: Arc::new(Mutex::new(stream_tx)),
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(
        &lattice,
        AsyncIoOptions {
            clock: stepped.clone(),
            positional_io: true,
            ..AsyncIoOptions::default()
        },
    )
    .expect("open AsyncIo");

    const CAP: usize = 8 * 1024;
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        max_stream_tx_bytes: Some(CAP),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, stepped, service)
        .expect("serve burst service");

    let tcp = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    // Match the client H2Conn's local receive window to the CAP-byte raw WINDOW_UPDATE sent below
    // so receiving the full burst in a single read never drops recv_window below zero.
    let h2_cfg = H2Config {
        initial_stream_window_bytes: CAP as u32,
        stream_window_update_threshold: (CAP / 2) as u32,
        ..H2Config::default()
    };
    let mut h2 = H2LoopbackClient {
        stream: tcp,
        h2: H2Conn::new(H2Role::Client, h2_cfg).expect("h2 client"),
        events: Vec::new(),
        streams: HashMap::new(),
        goaway_seen: false,
    };
    h2.flush_out();
    // Shut the peer's stream window to zero before the request, so no body byte leaves until
    // the window is opened below: the server reads this SETTINGS before the request.
    h2.stream
        .write_all(&[0, 0, 6, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0])
        .expect("send zero stream window");
    let sid = h2.send_request(Method::Get, "/stream", true);

    let mut detached = recv_patience(&stream_rx, "burst responder");
    let sender = detached
        .open_stream(ResponseHead::new(200))
        .expect("open stream");

    // One-byte sends while no byte can leave: only the byte budget may refuse, never a count, so
    // exactly CAP sends are accepted.
    let mut sent: usize = 0;
    loop {
        match sender.send_pieces(PieceChain::single(Piece::from_static(b"x"))) {
            Ok(()) => sent += 1,
            Err(refused) => {
                assert_eq!(refused.reason, RefuseReason::QueueFull);
                break;
            }
        }
        assert!(sent <= 1 << 20, "byte budget never refused the burst");
    }
    assert_eq!(
        sent, CAP,
        "the burst was refused before the byte budget was full"
    );
    assert_eq!(sender.unsent_bytes(), CAP);

    let (wake_frame, wake_rx) = SignalFrame::pair();
    sender
        .on_writable(1024, wake_frame)
        .expect("arm on_writable");
    // Open the stream window: the connection sends, and the freed bytes wake the sender.
    let mut window_update = vec![0, 0, 4, 8, 0];
    window_update.extend_from_slice(&sid.to_be_bytes());
    window_update.extend_from_slice(&(CAP as u32).to_be_bytes());
    h2.stream
        .write_all(&window_update)
        .expect("open stream window");
    let deadline = Instant::now() + PATIENCE;
    loop {
        if wake_rx.try_recv().is_ok() {
            break;
        }
        if h2.streams.get(&sid).map_or(0, |s| s.body.len()) >= sent {
            recv_patience(&wake_rx, "on_writable after draining client");
            break;
        }
        assert!(Instant::now() < deadline, "on_writable never woke");
        h2.pump_once();
    }
    sender.complete().expect("complete stream");
    h2.drive_until("burst stream completes", |c| {
        c.streams.get(&sid).is_some_and(|s| s.ended)
    });
    assert_eq!(h2.streams[&sid].body.len(), sent);
    drop(h2);

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "burst server stop");
    assert_eq!(io.pending(), 0);
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

/// What a stream's state saw, reported when the state is dropped.
#[cfg(feature = "http2")]
#[derive(Debug, PartialEq, Eq)]
struct StateReport {
    name: String,
    opened_first: bool,
    bytes: usize,
    aborted: bool,
    ended: bool,
}

#[cfg(feature = "http2")]
struct Tally {
    name: String,
    opened: bool,
    saw_open_first: Option<bool>,
    bytes: usize,
    aborted: bool,
    ended: bool,
    sender: Option<ServerStreamSender>,
    reports: mpsc::Sender<StateReport>,
}

#[cfg(feature = "http2")]
impl Drop for Tally {
    fn drop(&mut self) {
        let _ = self.reports.send(StateReport {
            name: std::mem::take(&mut self.name),
            opened_first: self.saw_open_first == Some(true),
            bytes: self.bytes,
            aborted: self.aborted,
            ended: self.ended,
        });
    }
}

#[cfg(feature = "http2")]
#[derive(Clone)]
struct StateService {
    reports: Arc<Mutex<mpsc::Sender<StateReport>>>,
}

#[cfg(feature = "http2")]
impl HttpService for StateService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::Bidi,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn open_stream_state(
        &self,
        head: &RequestHead,
    ) -> Option<euhedral_net::stream_state::StreamState> {
        Some(euhedral_net::stream_state::StreamState::new(Tally {
            name: head_path(head).to_owned(),
            opened: false,
            saw_open_first: None,
            bytes: 0,
            aborted: false,
            ended: false,
            sender: None,
            reports: self.reports.lock().unwrap().clone(),
        }))
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        let sender = if matches!(inbound, ServerInbound::StreamOpen { .. }) {
            Some(
                responder
                    .open_stream(ResponseHead::new(200))
                    .map_err(|_| FrameError::failed("open_stream refused"))?,
            )
        } else {
            None
        };
        let mut kill = None;
        let mut finish = None;
        responder
            .with_state::<Tally, _>(|tally| {
                let is_open = matches!(inbound, ServerInbound::StreamOpen { .. });
                tally.saw_open_first.get_or_insert(is_open);
                tally.opened |= is_open;
                match inbound {
                    ServerInbound::StreamData { pieces, end_stream } => {
                        tally.bytes += pieces.len_bytes();
                        if *end_stream {
                            tally.ended = true;
                            finish = tally.sender.take();
                        }
                        // Tells the peer its bytes were seen, so its reset or loss cannot overtake them.
                        if (tally.name == "/reset" && tally.bytes >= 4
                            || tally.name == "/lost" && tally.bytes >= 3)
                            && let Some(sender) = &tally.sender
                        {
                            let _ =
                                sender.send_pieces(PieceChain::single(Piece::from_static(b"k")));
                        }
                        if tally.name == "/kill" && tally.bytes >= 2 {
                            kill = tally.sender.as_ref().map(|s| s.cancel_handle());
                        }
                    }
                    ServerInbound::StreamAborted { .. } => tally.aborted = true,
                    _ => {}
                }
                if sender.is_some() {
                    tally.sender = sender;
                }
            })
            .map_err(|_| FrameError::failed("stream state unreachable"))?;
        if let Some(sender) = finish {
            let _ = sender.complete();
        }
        if let Some(cancel) = kill {
            cancel.cancel();
        }
        Ok(())
    }
}

#[cfg(feature = "http2")]
fn send_h2_bytes<S: Read + Write>(
    client: &mut H2LoopbackClient<S>,
    sid: u32,
    len: usize,
    end_stream: bool,
) {
    client
        .h2
        .send_data(
            sid,
            PieceChain::single(Piece::from(vec![7u8; len])),
            end_stream,
        )
        .expect("send h2 data");
    client.flush_out();
}

#[cfg(feature = "http2")]
#[test]
fn stream_state_reaches_only_its_own_frames_and_is_dropped_after_its_last_frame_on_end_reset_cancel_and_loss()
 {
    let (report_tx, report_rx) = mpsc::channel();
    let service = StateService {
        reports: Arc::new(Mutex::new(report_tx)),
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve state service");
    let addr = handle.tcp_addr().unwrap();
    let connect = || {
        let tcp = TcpStream::connect(addr).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        tcp.set_write_timeout(Some(PATIENCE)).unwrap();
        H2LoopbackClient::new(tcp)
    };
    let mut reports = Vec::new();

    // End: two interleaved streams must each see only their own bytes.
    let mut c = connect();
    let a = c.send_request(Method::Post, "/end-a", false);
    let b = c.send_request(Method::Post, "/end-b", false);
    send_h2_bytes(&mut c, a, 1, false);
    send_h2_bytes(&mut c, b, 5, false);
    send_h2_bytes(&mut c, a, 2, true);
    send_h2_bytes(&mut c, b, 0, true);
    c.drive_until("both streams end", |c| {
        c.streams.get(&a).is_some_and(|s| s.ended) && c.streams.get(&b).is_some_and(|s| s.ended)
    });
    reports.push(recv_patience(&report_rx, "state of the first ended stream"));
    reports.push(recv_patience(
        &report_rx,
        "state of the second ended stream",
    ));
    reports.sort_by(|x, y| x.name.cmp(&y.name));
    assert_eq!(
        reports,
        vec![
            StateReport {
                name: "/end-a".to_owned(),
                opened_first: true,
                bytes: 3,
                aborted: false,
                ended: true,
            },
            StateReport {
                name: "/end-b".to_owned(),
                opened_first: true,
                bytes: 5,
                aborted: false,
                ended: true,
            },
        ]
    );
    reports.clear();

    // Reset: the peer's reset cancels the stream, and the state is dropped once.
    let r = c.send_request(Method::Post, "/reset", false);
    send_h2_bytes(&mut c, r, 4, false);
    c.drive_until("the app has seen the reset stream's bytes", |c| {
        c.streams.get(&r).is_some_and(|s| !s.body.is_empty())
    });
    c.h2.reset_stream(r, euhedral_net::proto::h2::frame::H2ErrorCode::Cancel)
        .expect("reset stream");
    c.flush_out();
    reports.push(recv_patience(&report_rx, "state of the reset stream"));
    assert_eq!(reports[0].name, "/reset");
    assert!(reports[0].opened_first);
    assert_eq!(reports[0].bytes, 4);
    reports.clear();

    // Kill: the application resets the stream from inside a frame.
    let k = c.send_request(Method::Post, "/kill", false);
    send_h2_bytes(&mut c, k, 2, false);
    reports.push(recv_patience(&report_rx, "state of the killed stream"));
    assert_eq!(reports[0].name, "/kill");
    assert!(reports[0].opened_first);
    assert_eq!(reports[0].bytes, 2);
    reports.clear();

    // Connection loss: the whole connection goes away with a stream open.
    let mut lost = connect();
    let l = lost.send_request(Method::Post, "/lost", false);
    send_h2_bytes(&mut lost, l, 3, false);
    lost.drive_until("the app has seen the lost stream's bytes", |c| {
        c.streams.get(&l).is_some_and(|s| !s.body.is_empty())
    });
    drop(c);
    drop(lost);
    reports.push(recv_patience(
        &report_rx,
        "state of the stream on a lost connection",
    ));
    assert_eq!(reports[0].name, "/lost");
    assert!(reports[0].opened_first);
    assert_eq!(reports[0].bytes, 3);

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "state server stop");
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
    assert!(
        report_rx.try_recv().is_err(),
        "a stream's state was reported after the server stopped"
    );
}

/// Hands each stream's connection readout to the test and keeps the stream open.
#[cfg(all(feature = "http2", any(target_os = "linux", target_os = "android")))]
#[derive(Clone)]
struct InfoService {
    handles: Arc<Mutex<mpsc::Sender<ConnInfoHandle>>>,
}

#[cfg(all(feature = "http2", any(target_os = "linux", target_os = "android")))]
impl HttpService for InfoService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::Bidi,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        if matches!(inbound, ServerInbound::StreamOpen { .. }) {
            let handle = responder
                .conn_info()
                .ok_or(FrameError::failed("no connection info on TCP"))?;
            let _ = self.handles.lock().unwrap().send(handle);
            let _ = responder
                .open_stream(ResponseHead::new(200))
                .map_err(|_| FrameError::failed("open_stream refused"))?;
        }
        Ok(())
    }
}

#[cfg(all(feature = "http2", any(target_os = "linux", target_os = "android")))]
#[test]
fn server_stream_reads_its_connection_info_on_request() {
    let (handle_tx, handle_rx) = mpsc::channel();
    let service = InfoService {
        handles: Arc::new(Mutex::new(handle_tx)),
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve info service");
    let tcp = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);
    let sid = client.send_request(Method::Post, "/info", false);
    client.drive_until("info stream is opened by the app", |c| {
        c.streams.get(&sid).is_some_and(|s| s.status == Some(200))
    });
    let info = recv_patience(&handle_rx, "connection info handle");
    assert!(
        info.latest().is_none(),
        "nothing is sampled before a request"
    );
    info.request().expect("server streams are on a connection");
    let deadline = Instant::now() + PATIENCE;
    let sample = loop {
        if let Some(sample) = info.latest() {
            break sample;
        }
        assert!(
            Instant::now() < deadline,
            "the connection never took the requested sample"
        );
        std::thread::yield_now();
    };
    assert_eq!(sample.sequence, 1);
    assert!(sample.min_rtt_us.is_some(), "this kernel reports min_rtt");

    drop(client);
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "info server stop");
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

/// Counts a bidi stream's request bytes; at the target it acknowledges and hands its sender to
/// the test, which then streams the response.
#[cfg(feature = "http2")]
struct UploadCount {
    bytes: usize,
    sender: Option<ServerStreamSender>,
}

#[cfg(feature = "http2")]
#[derive(Clone)]
struct LongBidiService {
    target: usize,
    uploaded: Arc<AtomicUsize>,
    senders: Arc<Mutex<mpsc::Sender<ServerStreamSender>>>,
}

#[cfg(feature = "http2")]
impl HttpService for LongBidiService {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        RouteDecision::Handle {
            method: CommunicationMethod::Bidi,
            ordered: true,
            max_body_bytes: None,
        }
    }

    fn open_stream_state(
        &self,
        _head: &RequestHead,
    ) -> Option<euhedral_net::stream_state::StreamState> {
        Some(euhedral_net::stream_state::StreamState::new(UploadCount {
            bytes: 0,
            sender: None,
        }))
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        let opened = if matches!(inbound, ServerInbound::StreamOpen { .. }) {
            Some(
                responder
                    .open_stream(ResponseHead::new(200))
                    .map_err(|_| FrameError::failed("open_stream refused"))?,
            )
        } else {
            None
        };
        let added = match inbound {
            ServerInbound::StreamData { pieces, .. } => pieces.len_bytes(),
            _ => 0,
        };
        let target = self.target;
        let uploaded = &self.uploaded;
        let reached = responder
            .with_state::<UploadCount, _>(|count| {
                if opened.is_some() {
                    count.sender = opened;
                }
                count.bytes += added;
                if added > 0 {
                    uploaded.store(count.bytes, Ordering::Relaxed);
                }
                if count.bytes >= target {
                    count.sender.take()
                } else {
                    None
                }
            })
            .map_err(|_| FrameError::failed("stream state unreachable"))?;
        if let Some(sender) = reached {
            let _ = sender.send_pieces(PieceChain::single(Piece::from_static(b"!")));
            let _ = self.senders.lock().unwrap().send(sender);
        }
        Ok(())
    }
}

#[cfg(feature = "http2")]
#[test]
fn h2_bidi_stream_carries_more_than_the_default_body_cap_each_way_when_uncapped() {
    const TARGET: usize = 17 * 1024 * 1024;
    const PIECE: usize = 64 * 1024;
    let (sender_tx, sender_rx) = mpsc::channel();
    let uploaded = Arc::new(AtomicUsize::new(0));
    let service = LongBidiService {
        target: TARGET,
        uploaded: Arc::clone(&uploaded),
        senders: Arc::new(Mutex::new(sender_tx)),
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.h2.max_body_bytes = u64::MAX;
    assert!(
        TARGET as u64 > H2Config::default().max_body_bytes,
        "the test must exceed the default cap"
    );
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve long bidi service");

    let tcp = TcpStream::connect(handle.tcp_addr().unwrap()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let h2_cfg = H2Config {
        max_body_bytes: u64::MAX,
        ..H2Config::default()
    };
    let mut client = H2LoopbackClient {
        stream: tcp,
        h2: H2Conn::new(H2Role::Client, h2_cfg).expect("h2 client"),
        events: Vec::new(),
        streams: HashMap::new(),
        goaway_seen: false,
    };
    client.flush_out();
    let sid = client.send_request(Method::Post, "/long", false);

    // Upload past the default cap; the server acknowledges once it has counted every byte.
    for _ in 0..TARGET / PIECE {
        client
            .h2
            .send_data(
                sid,
                PieceChain::single(Piece::from(vec![1u8; PIECE])),
                false,
            )
            .expect("queue upload");
    }
    client.drive_while_progressing(
        "server counted the whole upload",
        |c| c.streams.get(&sid).is_some_and(|s| !s.body.is_empty()),
        |_| uploaded.load(Ordering::Relaxed),
    );
    assert_eq!(client.streams[&sid].body, b"!");

    // Download past the default cap on the same stream.
    let sender = recv_patience(&sender_rx, "response sender");
    let mut sent = 0;
    let mut pending = PieceChain::single(Piece::from(vec![2u8; PIECE]));
    while sent < TARGET {
        match sender.send_pieces(pending) {
            Ok(()) => {
                sent += PIECE;
                pending = PieceChain::single(Piece::from(vec![2u8; PIECE]));
            }
            Err(refused) => {
                assert_eq!(refused.reason, RefuseReason::QueueFull);
                pending = refused.payload;
                client.pump_once();
            }
        }
    }
    sender.complete().expect("complete response");
    client.drive_while_progressing(
        "whole download arrives",
        |c| c.streams.get(&sid).is_some_and(|s| s.ended),
        |c| c.streams.get(&sid).map_or(0, |s| s.body.len()),
    );
    let stream = &client.streams[&sid];
    assert!(!stream.reset, "the stream must not be reset by a body cap");
    assert_eq!(stream.body.len(), 1 + TARGET);

    drop(client);
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "long bidi server stop");
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

#[test]
fn h1_pipelined_unary_requests_execute_out_of_order_and_reply_in_order() {
    #[derive(Clone)]
    struct PipelineGateService {
        req1_tx: mpsc::Sender<DetachedResponder>,
        req2_done_tx: mpsc::Sender<()>,
    }

    impl HttpService for PipelineGateService {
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
            inbound: &mut ServerInbound,
            responder: &mut ServerResponder,
        ) -> Result<(), FrameError> {
            let ServerInbound::Request { head, .. } = inbound else {
                return Ok(());
            };
            match head.target.as_slice() {
                b"/p1" => {
                    let detached = responder.take().expect("detach /p1");
                    let _ = self.req1_tx.send(detached);
                }
                b"/p2" => {
                    responder
                        .respond(
                            ResponseHead::new(200),
                            PieceChain::single(Piece::from_static(b"resp2")),
                        )
                        .expect("respond /p2 immediately");
                    let _ = self.req2_done_tx.send(());
                }
                _ => {
                    let _ = responder.respond(ResponseHead::new(404), PieceChain::empty());
                }
            }
            Ok(())
        }
    }

    let (req1_tx, req1_rx) = mpsc::channel();
    let (req2_done_tx, req2_done_rx) = mpsc::channel();
    let service = PipelineGateService {
        req1_tx,
        req2_done_tx,
    };
    let lattice = start_lattice();
    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.max_h1_pipelined_requests = 4;
    let handle = EuhedralHttpServer::serve(cfg, &lattice, &io, Clock::wall(), service)
        .expect("serve pipelined server");

    let mut tcp =
        TcpStream::connect(handle.tcp_addr().expect("tcp_addr")).expect("connect pipelined tcp");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();

    // Send both requests back-to-back in one pipelined write.
    write_all_eintr(
        &mut tcp,
        b"GET /p1 HTTP/1.1\r\nHost: localhost\r\n\r\n\
          GET /p2 HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n",
    )
    .expect("write pipelined requests");

    // Deterministic out-of-order gate: /p2 executes and responds BEFORE /p1 replies!
    let mut req1 = recv_patience(&req1_rx, "/p1 detached responder");
    recv_patience(&req2_done_rx, "/p2 responded ahead of /p1");

    // Now release /p1: Sequencer must deliver [resp1, resp2] strictly in arrival order.
    req1.respond(
        ResponseHead::new(200),
        PieceChain::single(Piece::from_static(b"resp1")),
    )
    .expect("respond /p1 after /p2");

    let mut buf = Vec::new();
    let h1 = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(h1.status, 200);
    let cl1: usize = h1.header("content-length").unwrap().parse().unwrap();
    let b1 = h1_read_exact_body(&mut tcp, &mut buf, cl1);
    assert_eq!(b1, b"resp1", "first response on wire must be resp1");

    let h2 = h1_read_head(&mut tcp, &mut buf);
    assert_eq!(h2.status, 200);
    assert_eq!(h2.header("connection"), Some("close"));
    let cl2: usize = h2.header("content-length").unwrap().parse().unwrap();
    let b2 = h1_read_exact_body(&mut tcp, &mut buf, cl2);
    assert_eq!(b2, b"resp2", "second response on wire must be resp2");

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    handle.stop_now(stopped_frame);
    recv_patience(&stopped_rx, "pipelined server stop via StopBarrier");
    assert_eq!(io.pending(), 0);
    drop(handle);
    io.complete_gracefully();
    lattice.close().wait();
}

// ---------------------------------------------------------------------------
// A service closing the connection of one of its streams
// ---------------------------------------------------------------------------

fn wait_active_tcp(rig: &ServerRig, expected: u64, what: &str) {
    let deadline = Instant::now() + PATIENCE;
    while rig.handle.counters().active_tcp_connections() != expected {
        assert!(Instant::now() < deadline, "never happened: {what}");
        std::thread::yield_now();
    }
}

#[cfg(feature = "http2")]
fn read_until_peer_closed(stream: &mut TcpStream) {
    let mut buf = [0u8; 4096];
    loop {
        match read_eintr(stream, &mut buf) {
            Ok(0) => return,
            Ok(_) => {}
            Err(err) => {
                assert!(
                    !matches!(
                        err.kind(),
                        io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
                    ),
                    "timed out waiting for peer to close socket: {err}"
                );
                return;
            }
        }
    }
}

#[cfg(feature = "http2")]
fn connect_h2c(rig: &ServerRig) -> H2LoopbackClient<TcpStream> {
    let tcp = TcpStream::connect(rig.tcp_addr()).expect("connect h2c");
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    H2LoopbackClient::new(tcp)
}

#[cfg(feature = "http2")]
fn open_parked_h2(
    client: &mut H2LoopbackClient<TcpStream>,
    service: &TestService,
) -> (u32, ServerStreamSender) {
    let parked_rx = service.set_parked_gate();
    let sid = client.send_request(Method::Get, "/parked", true);
    (sid, recv_patience(&parked_rx, "parked stream opened"))
}

#[cfg(feature = "http2")]
fn h2c_cap_two_config() -> HttpServerConfig {
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.max_connections = 2;
    cfg
}

#[cfg(feature = "http2")]
#[test]
fn h2c_closing_silent_connections_frees_their_slots_for_a_third_client() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut silent = Vec::new();
    for _ in 0..2 {
        let mut client = connect_h2c(&rig);
        let (_sid, sender) = open_parked_h2(&mut client, &service);
        silent.push((client, sender));
    }
    assert_eq!(rig.handle.counters().active_tcp_connections(), 2);

    for (client, sender) in &mut silent {
        sender.close_connection().expect("close silent connection");
        let outcome =
            client.drain_read_only_until("GOAWAY from the closed connection", |c| c.goaway_seen);
        assert_ne!(
            outcome,
            H2DrainOutcome::PeerEof,
            "closed silent connection sent EOF without GOAWAY"
        );
        if outcome == H2DrainOutcome::Matched {
            read_until_peer_closed(&mut client.stream);
        }
    }
    wait_active_tcp(&rig, 0, "both closed connections give their slots back");

    let mut third = connect_h2c(&rig);
    let sid = third.send_request(Method::Post, "/unary", false);
    third
        .h2
        .send_data(sid, PieceChain::single(Piece::from_static(b"hi")), true)
        .unwrap();
    third.drive_until("third client answered", |c| {
        c.streams.get(&sid).is_some_and(|s| s.ended)
    });
    assert_eq!(third.streams[&sid].body, b"unary:hi");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_close_ends_every_other_stream_on_the_connection() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let (sid_a, sender_a) = open_parked_h2(&mut client, &service);
    let (sid_b, sender_b) = open_parked_h2(&mut client, &service);
    let (cancel_tx, cancel_rx) = mpsc::channel();
    sender_b
        .cancel_handle()
        .on_cancel(SignalFrame::from_tx(cancel_tx))
        .expect("register cancel callback");

    sender_a.close_connection().expect("close from stream A");

    recv_patience(&cancel_rx, "stream B cancel callback");
    let _ = sid_a;
    let outcome = client.drain_read_only_until("GOAWAY and stream B reset after the close", |c| {
        c.goaway_seen && c.streams.get(&sid_b).is_some_and(|s| s.reset)
    });
    assert_eq!(outcome, H2DrainOutcome::Matched);
    assert!(sender_b.is_canceled());
    assert_eq!(
        sender_b
            .send_pieces(PieceChain::single(Piece::from_static(b"late")))
            .unwrap_err()
            .reason,
        RefuseReason::Canceled
    );
    read_until_peer_closed(&mut client.stream);
    wait_active_tcp(&rig, 0, "closed connection gives its slot back");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_close_twice_and_after_the_peer_left_are_harmless() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let (_sid, sender) = open_parked_h2(&mut client, &service);
    sender.close_connection().expect("first close");
    sender.close_connection().expect("second close");
    let outcome = client.drain_read_only_until("GOAWAY after the close", |c| c.goaway_seen);
    assert_ne!(
        outcome,
        H2DrainOutcome::PeerEof,
        "closed connection sent EOF without GOAWAY"
    );
    if outcome == H2DrainOutcome::Matched {
        read_until_peer_closed(&mut client.stream);
    }
    wait_active_tcp(&rig, 0, "closed connection gives its slot back");
    sender.close_connection().expect("close after the close");

    let mut leaver = connect_h2c(&rig);
    let (_sid, sender) = open_parked_h2(&mut leaver, &service);
    drop(leaver);
    wait_active_tcp(&rig, 0, "peer's own close gives the slot back");
    sender
        .close_connection()
        .expect("close after the peer left");

    let mut next = connect_h2c(&rig);
    let sid = next.send_request(Method::Post, "/unary", false);
    next.h2
        .send_data(sid, PieceChain::single(Piece::from_static(b"ok")), true)
        .unwrap();
    next.drive_until("new connection untouched by the stale closes", |c| {
        c.streams.get(&sid).is_some_and(|s| s.ended)
    });
    assert_eq!(next.streams[&sid].body, b"unary:ok");

    rig.stop_now_and_verify();
}

#[test]
fn h1_close_ends_the_connection_without_completing_the_response() {
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.max_connections = 1;
    let rig = ServerRig::start(cfg, service.clone());

    let parked_rx = service.set_parked_gate();
    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(&mut tcp, b"GET /parked HTTP/1.1\r\nHost: localhost\r\n\r\n").unwrap();
    let sender = recv_patience(&parked_rx, "h1 parked stream opened");

    sender.close_connection().expect("close h1 connection");
    let mut seen = Vec::new();
    let mut buf = [0u8; 4096];
    loop {
        match read_eintr(&mut tcp, &mut buf) {
            Ok(0) | Err(_) => break,
            Ok(n) => seen.extend_from_slice(&buf[..n]),
        }
    }
    assert!(
        seen.starts_with(b"HTTP/1.1 200") && !seen.ends_with(b"0\r\n\r\n"),
        "the opened head arrives and the response is not completed by the close: {seen:?}"
    );
    wait_active_tcp(&rig, 0, "closed h1 connection gives its slot back");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_bytes_sent_before_a_close_reach_the_peer() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let (sid, sender) = open_parked_h2(&mut client, &service);
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"last-words")))
        .expect("send before close");
    sender.close_connection().expect("close after send");

    let outcome = client.drain_read_only_until("body sent before the close and GOAWAY", |c| {
        c.streams.get(&sid).is_some_and(|s| s.body == b"last-words") && c.goaway_seen
    });
    assert_eq!(outcome, H2DrainOutcome::Matched);
    read_until_peer_closed(&mut client.stream);
    wait_active_tcp(&rig, 0, "closed connection gives its slot back");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_close_after_the_response_still_closes_the_connection() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let detached_rx = service.set_detached_gate();
    let mut client = connect_h2c(&rig);
    let sid = client.send_request(Method::Get, "/gated-detached", true);
    let mut detached = recv_patience(&detached_rx, "detached responder");
    detached
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"done")),
        )
        .expect("respond");
    client.drive_until("response", |c| c.streams.get(&sid).is_some_and(|s| s.ended));
    assert_eq!(client.streams[&sid].body, b"done");

    detached.close_connection().expect("close after response");
    let outcome = client.drain_read_only_until("GOAWAY after the close", |c| c.goaway_seen);
    assert_eq!(outcome, H2DrainOutcome::Matched);
    read_until_peer_closed(&mut client.stream);
    wait_active_tcp(&rig, 0, "closed connection gives its slot back");

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_close_cancels_a_client_streaming_sibling_with_local_cancel() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let (_sid, sender) = open_parked_h2(&mut client, &service);
    let bidi = client.send_request(Method::Post, "/bidi", false);
    client
        .h2
        .send_data(bidi, PieceChain::single(Piece::from_static(b"one")), false)
        .unwrap();
    client.drive_until("bidi sibling is live on the server", |c| {
        c.streams.get(&bidi).is_some_and(|s| s.body == b"echo:one")
    });
    let aborted_rx = service.set_aborted_gate();

    sender.close_connection().expect("close");
    let notice = recv_patience(&aborted_rx, "StreamAborted on the bidi sibling");
    assert_eq!(notice.reason, StreamAbortReason::LocalCancel);
    assert!(notice.canceled);

    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_stream_reset_delivers_stream_aborted_to_service() {
    let service = TestService::new();
    let rig = ServerRig::start(h2c_cap_two_config(), service.clone());

    let mut client = connect_h2c(&rig);
    let bidi = client.send_request(Method::Post, "/bidi", false);
    client
        .h2
        .send_data(bidi, PieceChain::single(Piece::from_static(b"one")), false)
        .unwrap();
    client.drive_until("bidi stream is live on the server", |c| {
        c.streams.get(&bidi).is_some_and(|s| s.body == b"echo:one")
    });
    let aborted_rx = service.set_aborted_gate();

    client
        .h2
        .reset_stream(bidi, H2ErrorCode::Cancel)
        .expect("send h2 RST_STREAM");
    client.flush_out();

    let notice = recv_patience(&aborted_rx, "StreamAborted on H2 RST_STREAM");
    assert_eq!(
        notice.reason,
        StreamAbortReason::PeerReset(ProtocolError::Canceled)
    );
    assert!(
        notice.canceled,
        "responder must observe is_canceled() == true when handling StreamAborted"
    );

    drop(client);
    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_abort_frees_the_slot_of_a_peer_that_never_reads() {
    let service = TestService::new();
    let mut cfg = h2c_cap_two_config();
    cfg.max_connections = 1;
    cfg.write_limit = None;
    let rig = ServerRig::start(cfg, service.clone());

    let tcp = TcpStream::connect(rig.tcp_addr()).expect("connect h2c");
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);
    let (_sid, sender) = open_parked_h2(&mut client, &service);
    // More than the peer's initial window, and the peer reads nothing: the graceful close
    // cannot finish writing.
    sender
        .send_pieces(PieceChain::single(Piece::from_bytes(Bytes::from(vec![
            7u8;
            200_000
        ]))))
        .expect("send beyond the peer window");
    sender.close_connection().expect("graceful close");
    sender.abort_connection().expect("abort");
    wait_active_tcp(&rig, 0, "abort frees the slot of a peer that never reads");

    let mut third = connect_h2c(&rig);
    let sid = third.send_request(Method::Post, "/unary", false);
    third
        .h2
        .send_data(sid, PieceChain::single(Piece::from_static(b"hi")), true)
        .unwrap();
    third.drive_until("third client answered", |c| {
        c.streams.get(&sid).is_some_and(|s| s.ended)
    });

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
fn h3_rig_with_parked_stream(seed: u8) -> (ServerRig, H3LoopbackClient, u64, ServerStreamSender) {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([seed; 32], [seed + 1; 32], b"EuhedralTestCA-Close");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let parked_rx = service.set_parked_gate();
    let rig = ServerRig::start(udp_config(loopback_ephemeral(), quic_tls), service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);
    let sid = client.send_request(Method::Get, "/parked", true);
    let sender = recv_patience(&parked_rx, "h3 parked stream opened");
    (rig, client, sid, sender)
}

#[cfg(feature = "http3")]
#[test]
fn h3_close_ends_the_connection_and_keeps_bytes_sent_before_it() {
    let (rig, mut client, sid, sender) = h3_rig_with_parked_stream(0x81);
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"last-words")))
        .expect("send before close");
    sender.close_connection().expect("close");

    client.drive_until("bytes sent before the close", |c| {
        c.streams.get(&sid).is_some_and(|s| s.body == b"last-words")
    });
    client.drive_until("h3 connection closed", |c| c.conn_lost);
    assert!(sender.is_canceled());
    drop(client);

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn h3_abort_ends_the_connection() {
    let (rig, mut client, _sid, sender) = h3_rig_with_parked_stream(0x91);
    sender.abort_connection().expect("abort");
    client.drive_until("h3 connection closed", |c| c.conn_lost);
    drop(client);

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn h3_close_after_the_response_still_closes_the_connection() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xa1; 32], [0xa2; 32], b"EuhedralTestCA-Close");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let detached_rx = service.set_detached_gate();
    let rig = ServerRig::start(udp_config(loopback_ephemeral(), quic_tls), service);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);
    let sid = client.send_request(Method::Get, "/gated-detached", true);
    let mut detached = recv_patience(&detached_rx, "h3 detached responder");
    detached
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"done")),
        )
        .expect("respond");
    client.drive_until("response", |c| c.streams.get(&sid).is_some_and(|s| s.ended));
    assert_eq!(client.streams[&sid].body, b"done");

    detached.close_connection().expect("close after response");
    client.drive_until("h3 connection closed", |c| c.conn_lost);
    drop(client);

    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn h3_stream_reset_delivers_stream_aborted_to_service() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xa5; 32], [0xa6; 32], b"EuhedralTestCA-H3ResetAbort");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let rig = ServerRig::start(udp_config(loopback_ephemeral(), quic_tls), service.clone());
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let bidi = client.send_request(Method::Post, "/bidi", false);
    client.send_data(bidi, b"one", false);
    client.drive_until("h3 bidi stream is live on the server", |c| {
        c.streams.get(&bidi).is_some_and(|s| s.body == b"echo:one")
    });
    let aborted_rx = service.set_aborted_gate();

    client.reset_stream(bidi, H3ErrorCode::RequestCanceled);

    let notice = recv_patience(&aborted_rx, "StreamAborted on H3 StreamReset");
    assert_eq!(
        notice.reason,
        StreamAbortReason::PeerReset(ProtocolError::Canceled)
    );
    assert!(
        notice.canceled,
        "responder must observe is_canceled() == true when handling StreamAborted"
    );

    drop(client);
    rig.stop_now_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn h3_connection_close_delivers_stream_aborted_to_service() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xa7; 32], [0xa8; 32], b"EuhedralTestCA-H3CloseAbort");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let service = TestService::new();
    let rig = ServerRig::start(udp_config(loopback_ephemeral(), quic_tls), service.clone());
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let bidi = client.send_request(Method::Post, "/bidi", false);
    client.send_data(bidi, b"one", false);
    client.drive_until("h3 bidi stream is live on the server", |c| {
        c.streams.get(&bidi).is_some_and(|s| s.body == b"echo:one")
    });
    let aborted_rx = service.set_aborted_gate();

    client.close_connection(H3ErrorCode::NoError);

    let notice = recv_patience(&aborted_rx, "StreamAborted on H3 peer connection close");
    assert_eq!(notice.reason, StreamAbortReason::PeerClosed);
    assert!(
        notice.canceled,
        "responder must observe is_canceled() == true when handling StreamAborted"
    );

    drop(client);
    rig.stop_now_and_verify();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_early_response_and_413_on_unfinished_uploads_reset_stream_and_drain_cleanly() {
    let clock = Arc::new(StepClock::new());
    let service = TestService::new();
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.h2.max_concurrent_streams = 2;
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::from_secs(5),
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));

    let mut client = connect_h2c(&rig);

    // 1. RouteDecision::EarlyResponse (401 "denied") on an unfinished POST stream.
    let s1 = client.send_request(Method::Post, "/expect-reject", false);
    client.drive_until("early 401 response and RST_STREAM(NO_ERROR)", |c| {
        c.streams.get(&s1).is_some_and(|s| s.ended && s.reset)
    });
    assert_eq!(client.streams[&s1].status, Some(401));
    assert_eq!(client.streams[&s1].body, b"denied");

    // 2. Content-Length > max_body_bytes (413) on an unfinished POST stream.
    let mut cl_head = RequestHead::new(Method::Post, Piece::from_static(b"/limit-body"))
        .with_version(Version::Http2)
        .with_scheme(Scheme::Http);
    cl_head.headers.push(
        HeaderName::Known(KnownHeader::Host),
        HeaderValue::from_static("localhost").unwrap(),
    );
    cl_head.headers.push(
        HeaderName::Known(KnownHeader::ContentLength),
        HeaderValue::from_static("1024").unwrap(),
    );
    let s3 = client.h2.open_request(&cl_head, false).unwrap();
    client.flush_out();
    client.drive_until(
        "Content-Length 413 response and RST_STREAM(NO_ERROR)",
        |c| c.streams.get(&s3).is_some_and(|s| s.ended && s.reset),
    );
    assert_eq!(client.streams[&s3].status, Some(413));

    // 3. Mid-body DATA exceeding max_body_bytes (16) on an unfinished POST stream. Because
    //    max_concurrent_streams == 2, opening this third stream proves s1 and s3 freed their slots.
    let s5 = client.send_request(Method::Post, "/limit-body", false);
    client
        .h2
        .send_data(
            s5,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
        )
        .unwrap();
    client.flush_out();
    client.drive_until("mid-body 413 response and RST_STREAM(NO_ERROR)", |c| {
        c.streams.get(&s5).is_some_and(|s| s.ended && s.reset)
    });
    assert_eq!(client.streams[&s5].status, Some(413));
    assert_eq!(client.h2.active_stream_count(), 0);

    // Graceful stop with drain_limit: None must complete while the client keeps TCP open (no
    // HalfClosedLocal streams remain to stall h2.is_drained()).
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("graceful GOAWAY after early rejections", |c| c.goaway_seen);
    read_until_peer_closed(&mut client.stream);
    recv_patience(
        &stopped_rx,
        "graceful stop drains cleanly after early rejections",
    );
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_early_response_and_413_on_unfinished_uploads_stop_sending_and_drain_cleanly() {
    let clock = Arc::new(StepClock::new());
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xb1; 32], [0xb2; 32], b"EuhedralTestCA-EarlyH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::from_secs(5),
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, TestService::new(), Arc::clone(&clock));
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);
    let h3_no_error = H3ErrorCode::NoError as u64;

    // 1. RouteDecision::EarlyResponse (401 "denied") on an unfinished POST stream.
    let s0 = client.send_request(Method::Post, "/expect-reject", false);
    client.drive_until("h3 early 401 and STOP_SENDING(H3_NO_ERROR)", |c| {
        c.streams
            .get(&s0)
            .is_some_and(|s| s.ended && s.send_stopped == Some(h3_no_error))
    });
    assert_eq!(client.streams[&s0].status, Some(401));
    assert_eq!(client.streams[&s0].body, b"denied");

    // 2. Content-Length > max_body_bytes (413) on an unfinished POST stream.
    let mut cl_head = RequestHead::new(Method::Post, Piece::from_static(b"/limit-body"))
        .with_version(Version::Http3)
        .with_scheme(Scheme::Https);
    cl_head.headers.push(
        HeaderName::Known(KnownHeader::Host),
        HeaderValue::from_static("localhost").unwrap(),
    );
    cl_head.headers.push(
        HeaderName::Known(KnownHeader::ContentLength),
        HeaderValue::from_static("1024").unwrap(),
    );
    let mut evs = Vec::new();
    let mut txs = Vec::new();
    let s4 = client
        .core
        .open_request(
            client.handle,
            Instant::now(),
            &cl_head,
            false,
            &mut evs,
            &mut txs,
        )
        .unwrap();
    client.flush_transmits(&mut txs);
    client.process_events(&mut evs);
    client.drive_until("h3 Content-Length 413 and STOP_SENDING(H3_NO_ERROR)", |c| {
        c.streams
            .get(&s4)
            .is_some_and(|s| s.ended && s.send_stopped == Some(h3_no_error))
    });
    assert_eq!(client.streams[&s4].status, Some(413));

    // 3. Mid-body DATA exceeding max_body_bytes (16) on an unfinished POST stream.
    let s8 = client.send_request(Method::Post, "/limit-body", false);
    let mut evs = Vec::new();
    let mut txs = Vec::new();
    client
        .core
        .send_data(
            client.handle,
            Instant::now(),
            s8,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
            &mut evs,
            &mut txs,
        )
        .unwrap();
    client.flush_transmits(&mut txs);
    client.process_events(&mut evs);
    client.drive_until("h3 mid-body 413 and STOP_SENDING(H3_NO_ERROR)", |c| {
        c.streams
            .get(&s8)
            .is_some_and(|s| s.ended && s.send_stopped == Some(h3_no_error))
    });
    assert_eq!(client.streams[&s8].status, Some(413));
    assert_eq!(
        client
            .core
            .h3_conn(client.handle)
            .unwrap()
            .active_stream_count(),
        0
    );

    // Graceful stop with drain_limit: None must complete cleanly.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful GOAWAY and close", |c| c.conn_lost);
    drop(client);
    recv_patience(
        &stopped_rx,
        "h3 graceful stop drains cleanly after early rejections",
    );
    rig.teardown_after_stopped();
}

#[cfg(feature = "http2")]
#[test]
fn h2c_mid_body_limit_after_open_stream_resets_and_drains_cleanly() {
    let clock = Arc::new(StepClock::new());
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.h2.max_concurrent_streams = 1;
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::from_secs(5),
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, TestService::new(), Arc::clone(&clock));
    let mut client = connect_h2c(&rig);

    // 1. Bidi stream opens response headers (response_head_sent = true, response_done = false),
    //    then client upload exceeds max_body_bytes (16) -> server resets stream with
    //    ENHANCE_YOUR_CALM instead of leaking it in H2Conn::streams.
    let s1 = client.send_request(Method::Post, "/bidi-limit", false);
    client.drive_until("h2 bidi-limit 200 head", |c| {
        c.streams.get(&s1).is_some_and(|s| s.status == Some(200))
    });
    client
        .h2
        .send_data(
            s1,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
        )
        .unwrap();
    client.flush_out();
    client.drive_until("h2 bidi-limit reset with ENHANCE_YOUR_CALM", |c| {
        c.streams.get(&s1).is_some_and(|s| s.reset)
    });
    assert_eq!(
        client.streams[&s1].reset_raw_code,
        Some(H2ErrorCode::EnhanceYourCalm as u32)
    );
    assert_eq!(client.h2.active_stream_count(), 0);

    // 2. Bidi stream finishes response early (response_done = true), then client upload exceeds
    //    max_body_bytes -> server stops recv with NO_ERROR without attempting a second 413.
    let s3 = client.send_request(Method::Post, "/bidi-limit-done", false);
    client.drive_until("h2 bidi-limit-done finished 200 response", |c| {
        c.streams.get(&s3).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s3].status, Some(200));
    assert_eq!(client.streams[&s3].body, b"bidi-early-unary");
    client
        .h2
        .send_data(
            s3,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
        )
        .unwrap();
    client.flush_out();
    client.drive_until("h2 bidi-limit-done RST_STREAM(NO_ERROR)", |c| {
        c.streams.get(&s3).is_some_and(|s| s.reset)
    });
    assert_eq!(
        client.streams[&s3].reset_raw_code,
        Some(H2ErrorCode::NoError as u32)
    );
    assert_eq!(client.streams[&s3].status, Some(200));
    assert_eq!(client.h2.active_stream_count(), 0);

    // 3. With max_concurrent_streams = 1, a follow-up request proves zero slots leaked.
    let s5 = client.send_request(Method::Post, "/unary", false);
    client
        .h2
        .send_data(s5, PieceChain::single(Piece::from_static(b"ok")), true)
        .unwrap();
    client.flush_out();
    client.drive_until("h2 follow-up unary succeeds", |c| {
        c.streams.get(&s5).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s5].status, Some(200));
    assert_eq!(client.streams[&s5].body, b"unary:ok");

    // 4. Graceful stop with drain_limit: None must complete cleanly while TCP stays open.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful GOAWAY after bidi over-limit", |c| {
        c.goaway_seen
    });
    read_until_peer_closed(&mut client.stream);
    recv_patience(
        &stopped_rx,
        "h2 graceful stop drains cleanly after bidi mid-body limit",
    );
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_mid_body_limit_after_open_stream_resets_and_drains_cleanly() {
    let clock = Arc::new(StepClock::new());
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0xc1; 32], [0xc2; 32], b"EuhedralTestCA-BidiLimitH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::from_secs(5),
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, TestService::new(), Arc::clone(&clock));
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    // 1. Bidi stream opens response headers (response_head_sent = true, response_done = false),
    //    then client upload exceeds max_body_bytes (16) -> server resets stream with
    //    H3_EXCESSIVE_LOAD instead of leaking it in H3Conn::streams.
    let s0 = client.send_request(Method::Post, "/bidi-limit", false);
    client.drive_until("h3 bidi-limit 200 head", |c| {
        c.streams.get(&s0).is_some_and(|s| s.status == Some(200))
    });
    let mut evs = Vec::new();
    let mut txs = Vec::new();
    client
        .core
        .send_data(
            client.handle,
            Instant::now(),
            s0,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
            &mut evs,
            &mut txs,
        )
        .unwrap();
    client.flush_transmits(&mut txs);
    client.process_events(&mut evs);
    client.drive_until("h3 bidi-limit reset with H3_EXCESSIVE_LOAD", |c| {
        c.streams.get(&s0).is_some_and(|s| s.reset)
    });
    assert_eq!(
        client.streams[&s0].reset_raw_code,
        Some(H3ErrorCode::ExcessiveLoad as u64)
    );
    assert_eq!(
        client
            .core
            .h3_conn(client.handle)
            .unwrap()
            .active_stream_count(),
        0
    );

    // 2. Bidi stream finishes response early (response_done = true), then client upload exceeds
    //    max_body_bytes -> server sends STOP_SENDING(H3_NO_ERROR) without sending a second 413.
    let s4 = client.send_request(Method::Post, "/bidi-limit-done", false);
    client.drive_until("h3 bidi-limit-done finished 200 response", |c| {
        c.streams.get(&s4).is_some_and(|s| s.ended)
    });
    assert_eq!(client.streams[&s4].status, Some(200));
    assert_eq!(client.streams[&s4].body, b"bidi-early-unary");
    let mut evs = Vec::new();
    let mut txs = Vec::new();
    client
        .core
        .send_data(
            client.handle,
            Instant::now(),
            s4,
            PieceChain::single(Piece::from_static(b"0123456789abcdef0123456789")),
            false,
            &mut evs,
            &mut txs,
        )
        .unwrap();
    client.flush_transmits(&mut txs);
    client.process_events(&mut evs);
    client.drive_until("h3 bidi-limit-done STOP_SENDING(H3_NO_ERROR)", |c| {
        c.streams
            .get(&s4)
            .is_some_and(|s| s.send_stopped == Some(H3ErrorCode::NoError as u64))
    });
    assert!(!client.streams[&s4].reset);
    assert_eq!(client.streams[&s4].status, Some(200));
    assert_eq!(
        client
            .core
            .h3_conn(client.handle)
            .unwrap()
            .active_stream_count(),
        0
    );

    // 3. Graceful stop with drain_limit: None completes cleanly.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful GOAWAY and close", |c| c.conn_lost);
    drop(client);
    recv_patience(
        &stopped_rx,
        "h3 graceful stop drains cleanly after bidi mid-body limit",
    );
    rig.teardown_after_stopped();
}

#[derive(Clone)]
struct UnansweredSyncStreamService;

impl HttpService for UnansweredSyncStreamService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        match head_path(head) {
            "/ss-unanswered" => RouteDecision::Handle {
                method: CommunicationMethod::ServerStream,
                ordered: true,
                max_body_bytes: None,
            },
            "/bidi-unanswered" => RouteDecision::Handle {
                method: CommunicationMethod::Bidi,
                ordered: true,
                max_body_bytes: None,
            },
            _ => RouteDecision::EarlyResponse {
                head: ResponseHead::new(404),
                body: PieceChain::empty(),
            },
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        _method: CommunicationMethod,
        _inbound: &mut ServerInbound,
        _responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        // Intentionally return Ok(()) without responding, opening a stream, or detaching.
        Ok(())
    }
}

struct OriginRecordingFormatter {
    origins: Arc<Mutex<Vec<ServerErrorOrigin>>>,
}

impl ErrorReplyFormatter for OriginRecordingFormatter {
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        self.origins.lock().unwrap().push(ctx.origin);
        ErrorReply {
            status: ctx.status,
            headers: HeaderList::new(),
            body: piece_from_vec(format!("{:?}", ctx.origin).into_bytes()),
        }
    }
}

#[test]
fn h1_unanswered_sync_server_stream_and_ordered_bidi_emit_responder_dropped() {
    let origins = Arc::new(Mutex::new(Vec::new()));
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.error_formatter = Arc::new(OriginRecordingFormatter {
        origins: Arc::clone(&origins),
    });
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_custom(cfg, UnansweredSyncStreamService);

    let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    let mut buf = Vec::new();

    let (head1, body1) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /ss-unanswered HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\n\r\nhi",
    );
    assert_eq!(head1.status, 500);
    assert_eq!(body1, b"ResponderDropped");

    let (head2, body2) = h1_exchange_fixed(
        &mut tcp,
        &mut buf,
        b"POST /bidi-unanswered HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4\r\n\r\nbidi",
    );
    assert_eq!(head2.status, 500);
    assert_eq!(body2, b"ResponderDropped");

    assert_eq!(
        *origins.lock().unwrap(),
        vec![
            ServerErrorOrigin::ResponderDropped,
            ServerErrorOrigin::ResponderDropped,
        ]
    );

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    recv_patience(&stopped_rx, "h1 graceful stop after unanswered streams");
    drop(tcp);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http2")]
#[test]
fn h2_unanswered_sync_server_stream_and_ordered_bidi_emit_responder_dropped() {
    let origins = Arc::new(Mutex::new(Vec::new()));
    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.h2.enable_h2c_prior_knowledge = true;
    cfg.error_formatter = Arc::new(OriginRecordingFormatter {
        origins: Arc::clone(&origins),
    });
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_custom(cfg, UnansweredSyncStreamService);

    let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
    tcp.set_nodelay(true).unwrap();
    tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    tcp.set_write_timeout(Some(PATIENCE)).unwrap();
    let mut client = H2LoopbackClient::new(tcp);

    let s1 = client.send_request(Method::Post, "/ss-unanswered", false);
    client
        .h2
        .send_data(s1, PieceChain::single(Piece::from_static(b"hi")), true)
        .unwrap();
    let s2 = client.send_request(Method::Post, "/bidi-unanswered", false);
    client
        .h2
        .send_data(s2, PieceChain::single(Piece::from_static(b"a")), false)
        .unwrap();
    client
        .h2
        .send_data(s2, PieceChain::single(Piece::from_static(b"b")), true)
        .unwrap();
    client.flush_out();

    client.drive_until("h2 unanswered ServerStream and ordered Bidi 500s", |c| {
        [s1, s2]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    for id in [s1, s2] {
        assert_eq!(client.streams[&id].status, Some(500));
        assert_eq!(client.streams[&id].body, b"ResponderDropped");
    }
    assert_eq!(
        *origins.lock().unwrap(),
        vec![
            ServerErrorOrigin::ResponderDropped,
            ServerErrorOrigin::ResponderDropped,
        ]
    );

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h2 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(&stopped_rx, "h2 graceful stop after unanswered streams");
    drop(client);
    rig.teardown_after_stopped();
}

#[cfg(feature = "http3")]
#[test]
fn h3_unanswered_sync_server_stream_and_ordered_bidi_emit_responder_dropped() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x97; 32], [0x98; 32], b"EuhedralTestCA-UnansweredSyncH3");
    let quic_tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let origins = Arc::new(Mutex::new(Vec::new()));
    let mut cfg = udp_config(loopback_ephemeral(), quic_tls);
    cfg.error_formatter = Arc::new(OriginRecordingFormatter {
        origins: Arc::clone(&origins),
    });
    cfg.stop_policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_custom(cfg, UnansweredSyncStreamService);
    let mut client = H3LoopbackClient::connect(rig.udp_addr(), ca);

    let s1 = client.send_request(Method::Post, "/ss-unanswered", false);
    client.send_data(s1, b"hi", true);
    let s2 = client.send_request(Method::Post, "/bidi-unanswered", false);
    client.send_data(s2, b"a", false);
    client.send_data(s2, b"b", true);

    client.drive_until("h3 unanswered ServerStream and ordered Bidi 500s", |c| {
        [s1, s2]
            .iter()
            .all(|id| c.streams.get(id).is_some_and(|s| s.ended))
    });
    for id in [s1, s2] {
        assert_eq!(client.streams[&id].status, Some(500));
        assert_eq!(client.streams[&id].body, b"ResponderDropped");
    }
    assert_eq!(
        *origins.lock().unwrap(),
        vec![
            ServerErrorOrigin::ResponderDropped,
            ServerErrorOrigin::ResponderDropped,
        ]
    );

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.stop(stopped_frame);
    client.drive_until("h3 graceful stop GOAWAY", |c| c.goaway_seen);
    recv_patience(&stopped_rx, "h3 graceful stop after unanswered streams");
    drop(client);
    rig.teardown_after_stopped();
}

// ---------------------------------------------------------------------------
// Intake-Closed Notification Tests (on_intake_closed / is_intake_closed)
// ---------------------------------------------------------------------------

#[test]
fn graceful_stop_delivers_intake_closed_before_stopped_and_refuses_new_h1_requests() {
    let clock = StepClock::new();
    let service = TestService::new();
    let (open_rx, drain_rx, _cancel_rx) = service.set_hung_stream_gates();
    let sender_rx = service.set_parked_gate();

    let mut cfg = tcp_config(loopback_ephemeral());
    cfg.header_read_limit = None;
    cfg.idle_limit = None;
    cfg.body_read_limit = None;
    cfg.stop_policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));
    let addr = rig.tcp_addr();

    // Connection 1: active long-lived streaming request.
    let mut active_tcp = TcpStream::connect(addr).unwrap();
    active_tcp.set_nodelay(true).unwrap();
    active_tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(
        &mut active_tcp,
        b"GET /hung-stream HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .unwrap();
    recv_patience(&open_rx, "active stream open");
    let sender = recv_patience(&sender_rx, "active stream sender");
    let mut active_buf = Vec::new();
    let head = h1_read_head(&mut active_tcp, &mut active_buf);
    assert_eq!(head.status, 200);
    let (c1, _) = h1_read_next_chunk(&mut active_tcp, &mut active_buf);
    assert_eq!(c1.as_deref(), Some(b"started:".as_slice()));

    // Connection 2: already-open idle keep-alive HTTP/1.1 connection.
    let mut idle_tcp = TcpStream::connect(addr).unwrap();
    idle_tcp.set_nodelay(true).unwrap();
    idle_tcp.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(
        &mut idle_tcp,
        b"GET /unary HTTP/1.1\r\nHost: localhost\r\nConnection: keep-alive\r\n\r\n",
    )
    .unwrap();
    let mut idle_buf = Vec::new();
    let warmup_head = h1_read_head(&mut idle_tcp, &mut idle_buf);
    assert_eq!(warmup_head.status, 200);
    let warmup_len: usize = warmup_head
        .header("content-length")
        .unwrap()
        .parse()
        .unwrap();
    let _ = h1_read_exact_body(&mut idle_tcp, &mut idle_buf, warmup_len);
    let requests_before_stop = rig.handle.counters().requests();
    assert!(!rig.handle.is_intake_closed());

    // Register on_intake_closed and initiate graceful stop.
    let (intake_frame, intake_rx) = SignalFrame::pair();
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.handle.on_intake_closed(intake_frame);
    rig.handle.stop(stopped_frame);

    // Intake closes while the active long-lived stream is still open.
    recv_patience(&intake_rx, "intake_closed fires before stopped");
    assert!(rig.handle.is_intake_closed());
    recv_patience(&drain_rx, "active stream on_drain");
    assert!(
        stopped_rx.try_recv().is_err(),
        "stopped must not fire while the long-lived stream is still in flight"
    );

    // (a) A new TCP connection is refused because the listener socket is already dropped.
    assert!(
        TcpStream::connect(addr).is_err(),
        "new TCP connect must be refused once intake_closed fires"
    );

    // (b) Sending a new HTTP/1.1 request on the previously-idle open connection is refused /
    // closed without ever reaching HttpService.
    let write_res = write_all_eintr(
        &mut idle_tcp,
        b"GET /unary HTTP/1.1\r\nHost: localhost\r\n\r\n",
    );
    if write_res.is_ok() {
        let mut resp_buf = [0u8; 64];
        match read_eintr(&mut idle_tcp, &mut resp_buf) {
            Ok(0) => {}
            Err(err)
                if matches!(
                    err.kind(),
                    io::ErrorKind::ConnectionReset
                        | io::ErrorKind::ConnectionAborted
                        | io::ErrorKind::BrokenPipe
                ) => {}
            other => panic!(
                "expected EOF or reset on idle connection after intake_closed, got {other:?}"
            ),
        }
    }
    assert_eq!(
        rig.handle.counters().requests(),
        requests_before_stop,
        "no new request may be dispatched after intake_closed"
    );

    // Finish the in-flight stream -> it completes cleanly and then `stopped` fires.
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"finished")))
        .expect("send final chunk");
    sender.complete().expect("complete stream");
    let (c2, _) = h1_read_next_chunk(&mut active_tcp, &mut active_buf);
    assert_eq!(c2.as_deref(), Some(b"finished".as_slice()));
    let (end, _) = h1_read_next_chunk(&mut active_tcp, &mut active_buf);
    assert!(end.is_none());

    recv_patience(&stopped_rx, "stopped fires after active stream completes");
    drop(idle_tcp);
    drop(active_tcp);
    rig.teardown_after_stopped();
}

#[test]
fn on_intake_closed_supports_multiple_late_registrations_and_handle_drop() {
    // Part A: multiple pre-stop registrations + late registration after intake closed while
    // an active stream continues draining.
    {
        let clock = StepClock::new();
        let service = TestService::new();
        let (open_rx, drain_rx, _cancel_rx) = service.set_hung_stream_gates();
        let sender_rx = service.set_parked_gate();

        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.header_read_limit = None;
        cfg.idle_limit = None;
        cfg.body_read_limit = None;
        cfg.stop_policy = StopPolicy {
            drain_limit: Some(Duration::from_secs(10)),
            goaway_rtt_grace: Duration::ZERO,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));

        let mut tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        write_all_eintr(
            &mut tcp,
            b"GET /hung-stream HTTP/1.1\r\nHost: localhost\r\n\r\n",
        )
        .unwrap();
        recv_patience(&open_rx, "stream open");
        let sender = recv_patience(&sender_rx, "stream sender");
        let mut buf = Vec::new();
        let head = h1_read_head(&mut tcp, &mut buf);
        assert_eq!(head.status, 200);
        let _ = h1_read_next_chunk(&mut tcp, &mut buf);

        let (i1, i1_rx) = SignalFrame::pair();
        let (i2, i2_rx) = SignalFrame::pair();
        let (stopped_frame, stopped_rx) = SignalFrame::pair();
        rig.handle.on_intake_closed(i1);
        rig.handle.on_intake_closed(i2);
        rig.handle.stop(stopped_frame);

        recv_patience(&i1_rx, "first intake_closed waiter");
        recv_patience(&i2_rx, "second intake_closed waiter");
        recv_patience(&drain_rx, "active stream drain");
        assert!(rig.handle.is_intake_closed());
        assert!(stopped_rx.try_recv().is_err());

        // Register a late waiter AFTER intake has already closed while stream is still draining.
        let (i3, i3_rx) = SignalFrame::pair();
        rig.handle.on_intake_closed(i3);
        recv_patience(&i3_rx, "late intake_closed waiter delivered on next visit");
        assert!(stopped_rx.try_recv().is_err());

        sender.complete().expect("complete stream");
        let (end, _) = h1_read_next_chunk(&mut tcp, &mut buf);
        assert!(end.is_none());
        recv_patience(&stopped_rx, "stopped fires after stream completes");
        drop(tcp);
        rig.teardown_after_stopped();
    }

    // Part B: dropping the last HttpServerHandle without calling stop() still delivers
    // previously registered on_intake_closed frames and completes StopBarrier cleanly.
    {
        let clock = StepClock::new();
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.header_read_limit = None;
        cfg.idle_limit = None;
        cfg.body_read_limit = None;
        let rig = ServerRig::start_stepped(cfg, TestService::new(), Arc::clone(&clock));
        let ServerRig {
            lattice,
            io,
            subgraph_sink,
            handle,
        } = rig;

        let (intake_frame, intake_rx) = SignalFrame::pair();
        handle.on_intake_closed(intake_frame);
        drop(handle);

        recv_patience(&intake_rx, "intake_closed delivered on last handle drop");
        io.complete_gracefully();
        subgraph_sink.complete_gracefully();
        lattice.close().wait();
        assert_eq!(io.pending(), 0);
    }
}

#[cfg(feature = "http2")]
#[test]
fn h2_intake_closed_waits_for_phase2_goaway_and_refuses_new_streams() {
    // Raw HTTP/2 HEADERS frame (END_STREAM | END_HEADERS) for GET http://localhost/ on `stream_id`.
    let encode_raw_get_headers = |stream_id: u32| -> Vec<u8> {
        // :method: GET (0x82), :scheme: http (0x86), :path: / (0x84),
        // :authority literal indexed name 1 (0x41), len 9, "localhost".
        let mut hpack = vec![0x82, 0x86, 0x84, 0x41, 9];
        hpack.extend_from_slice(b"localhost");
        let len = hpack.len() as u32;
        let mut frame = Vec::with_capacity(9 + hpack.len());
        frame.push(((len >> 16) & 0xFF) as u8);
        frame.push(((len >> 8) & 0xFF) as u8);
        frame.push((len & 0xFF) as u8);
        frame.push(0x01); // HEADERS
        frame.push(0x05); // END_STREAM | END_HEADERS
        frame.extend_from_slice(&stream_id.to_be_bytes());
        frame.extend_from_slice(&hpack);
        frame
    };

    // Subtest 1: goaway_rtt_grace > 0, no client PING ACK -> intake_closed waits for StepClock
    // grace expiry, then fires while stream 1 is still active, and stream 3 gets REFUSED_STREAM.
    {
        let clock = StepClock::new();
        let service = TestService::new();
        let (open_rx, drain_rx, _cancel_rx) = service.set_hung_stream_gates();
        let sender_rx = service.set_parked_gate();

        let grace = Duration::from_secs(5);
        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.header_read_limit = None;
        cfg.idle_limit = None;
        cfg.body_read_limit = None;
        cfg.h2.enable_h2c_prior_knowledge = true;
        cfg.stop_policy = StopPolicy {
            drain_limit: Some(Duration::from_secs(30)),
            goaway_rtt_grace: grace,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));

        let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut client = H2LoopbackClient::new(tcp);

        let s1 = client.send_request(Method::Get, "/hung-stream", true);
        recv_patience(&open_rx, "h2 active stream open");
        let sender = recv_patience(&sender_rx, "h2 active stream sender");
        client.drive_until("h2 stream 1 initial chunk", |c| {
            c.streams
                .get(&s1)
                .is_some_and(|st| st.status == Some(200) && st.body == b"started:")
        });
        let reqs_before = rig.handle.counters().requests();

        let (intake_frame, intake_rx) = SignalFrame::pair();
        let (stopped_frame, stopped_rx) = SignalFrame::pair();
        rig.handle.on_intake_closed(intake_frame);
        rig.handle.stop(stopped_frame);
        recv_patience(&drain_rx, "h2 stream 1 on_drain");

        // Read Phase 1 GOAWAY without flushing PING ACK back to the server.
        assert_eq!(
            client.drain_read_only_until("h2 phase 1 GOAWAY", |c| c.goaway_seen),
            H2DrainOutcome::Matched
        );
        assert!(
            !rig.handle.is_intake_closed(),
            "H2 intake must stay open during Phase 1 GOAWAY grace"
        );
        assert!(intake_rx.try_recv().is_err());

        // Advance StepClock past goaway_rtt_grace -> Phase 2 GOAWAY sent -> intake_closed fires!
        clock.advance_by(grace);
        recv_patience(&intake_rx, "h2 intake_closed after goaway_rtt_grace");
        assert!(rig.handle.is_intake_closed());
        assert!(
            stopped_rx.try_recv().is_err(),
            "stopped must not fire while H2 stream 1 is still draining"
        );

        // Sending a new H2 stream (ID 3) after Phase 2 GOAWAY gets RST_STREAM(REFUSED_STREAM = 7).
        // Because stream 3 bypasses `client.h2` (which already saw GOAWAY), scan raw H2 frames
        // from the wire for stream 3's RST_STREAM while forwarding other frames into `client.h2`.
        let raw_s3 = encode_raw_get_headers(3);
        write_all_eintr(&mut client.stream, &raw_s3).expect("write raw stream 3 HEADERS");
        let mut raw_buf = Vec::new();
        let mut saw_refused_s3 = false;
        let deadline = Instant::now() + PATIENCE;
        while !saw_refused_s3 {
            assert!(
                Instant::now() < deadline,
                "timed out waiting for RST_STREAM(REFUSED_STREAM) on stream 3"
            );
            while raw_buf.len() >= 9 {
                let len = ((raw_buf[0] as usize) << 16)
                    | ((raw_buf[1] as usize) << 8)
                    | (raw_buf[2] as usize);
                if raw_buf.len() < 9 + len {
                    break;
                }
                let frame: Vec<u8> = raw_buf.drain(..9 + len).collect();
                let frame_type = frame[3];
                let sid = u32::from_be_bytes([frame[5] & 0x7F, frame[6], frame[7], frame[8]]);
                if frame_type == 0x03 && sid == 3 {
                    assert_eq!(len, 4, "RST_STREAM payload must be 4 bytes");
                    let code = u32::from_be_bytes([frame[9], frame[10], frame[11], frame[12]]);
                    assert_eq!(
                        code, 7,
                        "new stream after Phase 2 GOAWAY must be reset with REFUSED_STREAM (7)"
                    );
                    saw_refused_s3 = true;
                } else {
                    client.feed_wire_bytes(&frame);
                }
            }
            if !saw_refused_s3 {
                let mut tmp = [0u8; 4096];
                let n = read_eintr(&mut client.stream, &mut tmp).expect("read h2 wire bytes");
                assert!(n > 0, "unexpected EOF waiting for stream 3 RST_STREAM");
                raw_buf.extend_from_slice(&tmp[..n]);
            }
        }
        if !raw_buf.is_empty() {
            client.feed_wire_bytes(&raw_buf);
        }
        assert_eq!(
            rig.handle.counters().requests(),
            reqs_before,
            "refused stream must not reach HttpService"
        );

        // Complete stream 1 cleanly -> stopped fires.
        sender
            .send_pieces(PieceChain::single(Piece::from_static(b"done")))
            .expect("send h2 final data");
        sender.complete().expect("complete h2 stream 1");
        assert_eq!(
            client.drain_read_only_until("h2 stream 1 finished", |c| {
                c.streams.get(&s1).is_some_and(|st| st.ended)
            }),
            H2DrainOutcome::Matched
        );
        assert_eq!(client.streams[&s1].body, b"started:done");
        recv_patience(&stopped_rx, "h2 stopped after stream 1 drains");
        drop(client);
        rig.teardown_after_stopped();
    }

    // Subtest 2: goaway_rtt_grace > 0, client replies with PING ACK -> intake_closed fires
    // immediately without advancing StepClock while stream 1 is still active.
    {
        let clock = StepClock::new();
        let service = TestService::new();
        let (open_rx, drain_rx, _cancel_rx) = service.set_hung_stream_gates();
        let sender_rx = service.set_parked_gate();

        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.header_read_limit = None;
        cfg.idle_limit = None;
        cfg.body_read_limit = None;
        cfg.h2.enable_h2c_prior_knowledge = true;
        cfg.stop_policy = StopPolicy {
            drain_limit: Some(Duration::from_secs(30)),
            goaway_rtt_grace: Duration::from_secs(10),
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));

        let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut client = H2LoopbackClient::new(tcp);

        let s1 = client.send_request(Method::Get, "/hung-stream", true);
        recv_patience(&open_rx, "h2 ping-ack stream open");
        let sender = recv_patience(&sender_rx, "h2 ping-ack stream sender");
        client.drive_until("h2 ping-ack stream 1 initial chunk", |c| {
            c.streams
                .get(&s1)
                .is_some_and(|st| st.status == Some(200) && st.body == b"started:")
        });

        let (intake_frame, intake_rx) = SignalFrame::pair();
        let (stopped_frame, stopped_rx) = SignalFrame::pair();
        rig.handle.on_intake_closed(intake_frame);
        rig.handle.stop(stopped_frame);
        recv_patience(&drain_rx, "h2 ping-ack stream on_drain");

        // Drive client to receive Phase 1 GOAWAY + PING and flush PING ACK back.
        client.drive_until("h2 receive phase 1 GOAWAY and flush PING ACK", |c| {
            c.goaway_seen
        });
        recv_patience(
            &intake_rx,
            "h2 intake_closed on PING ACK without clock step",
        );
        assert!(rig.handle.is_intake_closed());
        assert!(stopped_rx.try_recv().is_err());

        sender.complete().expect("complete h2 stream 1");
        client.drive_until("h2 ping-ack stream 1 ended", |c| {
            c.streams.get(&s1).is_some_and(|st| st.ended)
        });
        recv_patience(&stopped_rx, "h2 ping-ack stopped");
        drop(client);
        rig.teardown_after_stopped();
    }

    // Subtest 3: goaway_rtt_grace == 0 -> intake_closed fires immediately while stream 1 drains.
    {
        let clock = StepClock::new();
        let service = TestService::new();
        let (open_rx, _drain_rx, _cancel_rx) = service.set_hung_stream_gates();
        let sender_rx = service.set_parked_gate();

        let mut cfg = tcp_config(loopback_ephemeral());
        cfg.header_read_limit = None;
        cfg.idle_limit = None;
        cfg.body_read_limit = None;
        cfg.h2.enable_h2c_prior_knowledge = true;
        cfg.stop_policy = StopPolicy {
            drain_limit: Some(Duration::from_secs(30)),
            goaway_rtt_grace: Duration::ZERO,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        let rig = ServerRig::start_stepped(cfg, service, Arc::clone(&clock));

        let tcp = TcpStream::connect(rig.tcp_addr()).unwrap();
        tcp.set_nodelay(true).unwrap();
        tcp.set_read_timeout(Some(PATIENCE)).unwrap();
        let mut client = H2LoopbackClient::new(tcp);

        let s1 = client.send_request(Method::Get, "/hung-stream", true);
        recv_patience(&open_rx, "h2 zero-grace stream open");
        let sender = recv_patience(&sender_rx, "h2 zero-grace stream sender");
        client.drive_until("h2 zero-grace stream 1 initial chunk", |c| {
            c.streams
                .get(&s1)
                .is_some_and(|st| st.status == Some(200) && st.body == b"started:")
        });

        let (intake_frame, intake_rx) = SignalFrame::pair();
        let (stopped_frame, stopped_rx) = SignalFrame::pair();
        rig.handle.on_intake_closed(intake_frame);
        rig.handle.stop(stopped_frame);

        recv_patience(&intake_rx, "h2 intake_closed immediately with zero grace");
        assert!(rig.handle.is_intake_closed());
        assert!(stopped_rx.try_recv().is_err());

        sender.complete().expect("complete h2 zero-grace stream");
        assert_eq!(
            client.drain_read_only_until("h2 zero-grace stream 1 ended", |c| {
                c.streams.get(&s1).is_some_and(|st| st.ended)
            }),
            H2DrainOutcome::Matched
        );
        recv_patience(&stopped_rx, "h2 zero-grace stopped");
        drop(client);
        rig.teardown_after_stopped();
    }
}

#[test]
fn an_accept_backoff_outside_the_startup_clock_range_refuses_server_startup() {
    let lattice = start_lattice();
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let occupied = TcpListener::bind(loopback_ephemeral()).unwrap();
    let config = HttpServerConfig {
        accept_backoff: Duration::MAX,
        tcp_bind: Some(occupied.local_addr().unwrap()),
        ..HttpServerConfig::default()
    };
    let err = EuhedralHttpServer::serve(
        config,
        &lattice,
        &io,
        Clock::stepped(euhedral_graph::testing::StepClock::new()),
        TestService::new(),
    )
    .expect_err("unrepresentable backoff must refuse before binding");
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(
        err.get_ref()
            .and_then(|err| err.downcast_ref::<HttpServerConfigError>()),
        Some(&HttpServerConfigError::AcceptBackoffOutOfRange),
    );
    assert_eq!(io.pending(), 0);
    lattice.close().wait();
}

fn drive_http_until<T>(
    server: &mut ManualHttpServer,
    what: &str,
    mut ready: impl FnMut() -> Option<T>,
) -> T {
    let deadline = Instant::now() + PATIENCE;
    let budget = NonZeroU64::MIN;
    loop {
        if let Some(value) = ready() {
            return value;
        }
        assert!(Instant::now() < deadline, "{what}");
        assert!(server.drive(budget) <= budget.get());
    }
}

const GATED_REQUEST: &[u8] = b"GET /gated-detached HTTP/1.1\r\nHost: localhost\r\n\r\n";

fn assert_handoff_response(client: &mut TcpStream) {
    let mut buf = Vec::new();
    let response = h1_read_head(client, &mut buf);
    assert_eq!(response.status, 200);
    assert_eq!(h1_read_exact_body(client, &mut buf, 6), b"unary:");
}

#[test]
fn live_manual_connections_survive_attach_refusal_and_lattice_handoff() {
    let listener = TcpListener::bind(loopback_ephemeral()).unwrap();
    let addr = listener.local_addr().unwrap();
    let mut client = TcpStream::connect(addr).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    let (stream, _) = listener.accept().unwrap();
    let service = TestService::new();
    let gate = service.set_detached_gate();
    let mut server = EuhedralHttpServer::serve_manual_with_listener(
        HttpServerConfig::default(),
        listener,
        AsyncIoOptions::default(),
        Clock::wall(),
        service.clone(),
    )
    .unwrap();
    server.adopt_tcp(stream).expect("adopt the accepted client");
    write_all_eintr(&mut client, GATED_REQUEST).unwrap();
    let adopted_responder = drive_http_until(
        &mut server,
        "adopted request did not reach the service",
        || gate.try_recv().ok(),
    );

    let gate = service.set_detached_gate();
    let mut listener_client = TcpStream::connect(addr).unwrap();
    listener_client.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(&mut listener_client, GATED_REQUEST).unwrap();
    let listener_responder = drive_http_until(
        &mut server,
        "listener-accepted request did not reach the service",
        || gate.try_recv().ok(),
    );

    let closed = start_lattice();
    closed.close().wait();
    let server = match server.attach(&closed) {
        Err((_, server)) => server,
        Ok(_) => panic!("closed lattice accepted the live server"),
    };
    assert_eq!(server.handle().tcp_addr(), Some(addr));

    let lattice = start_lattice();
    let handle = match server.attach(&lattice) {
        Ok(handle) => handle,
        Err((err, _)) => panic!("attach to running lattice failed: {err}"),
    };
    for (mut responder, client) in [
        (adopted_responder, &mut client),
        (listener_responder, &mut listener_client),
    ] {
        responder
            .respond(
                ResponseHead::new(200),
                PieceChain::single(Piece::from_static(b"unary:")),
            )
            .unwrap();
        assert_handoff_response(client);
    }

    write_all_eintr(
        &mut client,
        b"GET /unary HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .unwrap();
    assert_handoff_response(&mut client);
    let (stopped, rx) = SignalFrame::pair();
    handle.stop_now(stopped);
    assert!(handle.detach(StopPolicy::immediate()).is_err());
    recv_patience(&rx, "attached server stopped");
    lattice.close().wait();
}

#[test]
fn detached_listener_restarts_after_the_old_lattice_closes() {
    let service = TestService::new();
    let gate = service.set_detached_gate();
    let server = EuhedralHttpServer::serve_manual(
        tcp_config(loopback_ephemeral()),
        AsyncIoOptions::default(),
        Clock::wall(),
        service,
    )
    .unwrap();
    let lattice = start_lattice();
    let handle = match server.attach(&lattice) {
        Ok(handle) => handle,
        Err((err, _)) => panic!("attach to running lattice failed: {err}"),
    };
    let clone = handle.clone();
    let addr = handle.tcp_addr().unwrap();
    let mut client = TcpStream::connect(addr).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(&mut client, GATED_REQUEST).unwrap();
    let mut responder = recv_patience(&gate, "request held during detach");

    let policy = StopPolicy {
        drain_limit: None,
        goaway_rtt_grace: Duration::ZERO,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    let (intake_closed, intake_rx) = SignalFrame::pair();
    handle.on_intake_closed(intake_closed);
    let mut completion = clone.detach(policy).expect("detach bound listener");
    recv_patience(&intake_rx, "detach closed intake");
    assert!(
        handle.detach(policy).is_err(),
        "second detach claimed the listener"
    );
    assert!(
        completion.try_take().is_none(),
        "detach released an active request"
    );
    let (stopped, stopped_rx) = SignalFrame::pair();
    handle.stop_with(policy, stopped);
    responder
        .respond(
            ResponseHead::new(200),
            PieceChain::single(Piece::from_static(b"unary:")),
        )
        .unwrap();
    assert_handoff_response(&mut client);
    recv_patience(&stopped_rx, "detaching server stopped");
    let deadline = Instant::now() + PATIENCE;
    let sockets = loop {
        if let Some(sockets) = completion.try_take() {
            break sockets;
        }
        assert!(
            Instant::now() < deadline,
            "detached listener did not become available"
        );
        std::thread::yield_now();
    };
    assert!(
        completion.try_take().is_none(),
        "detached listener was returned twice"
    );
    lattice.close().wait();

    let service = TestService::new();
    let gate = service.set_detached_gate();
    let mut server = EuhedralHttpServer::serve_manual_with_sockets(
        HttpServerConfig::default(),
        sockets,
        Clock::wall(),
        service,
    )
    .unwrap();
    assert_eq!(server.handle().tcp_addr(), Some(addr));
    let mut client = TcpStream::connect(addr).unwrap();
    write_all_eintr(&mut client, GATED_REQUEST).unwrap();
    let responder = drive_http_until(
        &mut server,
        "restarted listener did not serve the client",
        || gate.try_recv().ok(),
    );
    let handle = server.handle().clone();
    let mut completion = handle.detach(StopPolicy::immediate()).unwrap();
    let sockets = drive_http_until(
        &mut server,
        "immediate detach did not release the listener",
        || completion.try_take(),
    );
    assert!(responder.is_canceled());

    let refusal_listener = TcpListener::bind(loopback_ephemeral()).unwrap();
    let mut peer = TcpStream::connect(refusal_listener.local_addr().unwrap()).unwrap();
    let (stream, _) = refusal_listener.accept().unwrap();
    stream.set_read_timeout(Some(PATIENCE)).unwrap();
    let (_, mut returned) = server
        .adopt_tcp(stream)
        .expect_err("a detaching server must refuse a new connection");
    write_all_eintr(&mut peer, b"owner").unwrap();
    let mut payload = [0; 5];
    returned.read_exact(&mut payload).unwrap();
    assert_eq!(&payload, b"owner");

    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        let (tcp, udp) = sockets.into_std();
        assert_eq!(tcp.unwrap().local_addr().unwrap(), addr);
        assert!(udp.is_none());
    }
    #[cfg(windows)]
    drop(sockets);
}

#[cfg(feature = "http3")]
#[test]
fn detached_http3_socket_restarts_on_its_bound_address() {
    let (ca, leaf, key) =
        make_test_ca_and_leaf_cert([0x91; 32], [0x92; 32], b"EuhedralTestCA-Detach");
    let tls = make_quic_tls_server_config(ca.clone(), leaf, key);
    let mut server = EuhedralHttpServer::serve_manual(
        udp_config(loopback_ephemeral(), Arc::clone(&tls)),
        AsyncIoOptions::default(),
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    let addr = server.handle().udp_addr().unwrap();
    let mut completion = server.handle().detach(StopPolicy::immediate()).unwrap();
    let sockets = drive_http_until(
        &mut server,
        "detach did not release the QUIC socket",
        || completion.try_take(),
    );
    let config = HttpServerConfig {
        quic_tls: Some(tls),
        ..HttpServerConfig::default()
    };
    let server = EuhedralHttpServer::serve_manual_with_sockets(
        config,
        sockets,
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    assert_eq!(server.handle().udp_addr(), Some(addr));
    let lattice = start_lattice();
    let handle = match server.attach(&lattice) {
        Ok(handle) => handle,
        Err((err, _)) => panic!("attach to running lattice failed: {err}"),
    };
    let mut client = H3LoopbackClient::connect(addr, ca);
    let stream = client.send_request(Method::Get, "/unary", true);
    client.drive_until(
        "restarted QUIC socket did not serve the request",
        |client| client.streams.get(&stream).is_some_and(|state| state.ended),
    );
    assert_eq!(client.streams[&stream].status, Some(200));
    assert_eq!(client.streams[&stream].body, b"unary:");
    let (stopped, rx) = SignalFrame::pair();
    handle.stop_now(stopped);
    recv_patience(&rx, "restarted HTTP/3 server stopped");
    lattice.close().wait();
}

#[cfg(any(target_os = "linux", target_os = "android"))]
#[test]
fn legacy_detach_preserves_the_listener_and_a_client_queued_before_restart() {
    use std::io::Cursor;

    let rig = ServerRig::start(tcp_config(loopback_ephemeral()), TestService::new());
    let addr = rig.tcp_addr();
    let (stopped, stopped_rx) = SignalFrame::pair();
    let mut completion = rig.handle.detach(StopPolicy::immediate()).unwrap();
    rig.handle.stop_now(stopped);
    recv_patience(&stopped_rx, "legacy server detached");
    let deadline = Instant::now() + PATIENCE;
    let sockets = loop {
        if let Some(sockets) = completion.try_take() {
            break sockets;
        }
        assert!(
            Instant::now() < deadline,
            "legacy listener was not released"
        );
        std::thread::yield_now();
    };
    rig.teardown_after_stopped();

    // A connection queued before restart can only be served by the original listener.
    let mut client = TcpStream::connect(addr).unwrap();
    write_all_eintr(
        &mut client,
        b"GET /unary HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .unwrap();
    client.set_nonblocking(true).unwrap();
    let mut server = EuhedralHttpServer::serve_manual_with_sockets(
        HttpServerConfig::default(),
        sockets,
        Clock::wall(),
        TestService::new(),
    )
    .unwrap();
    let mut response = Vec::new();
    drive_http_until(
        &mut server,
        "manual server did not finish the response",
        || {
            let mut chunk = [0; 512];
            match client.read(&mut chunk) {
                Ok(0) => panic!("manual server closed before completing the response"),
                Ok(n) => response.extend_from_slice(&chunk[..n]),
                Err(err)
                    if matches!(
                        err.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                    ) => {}
                Err(err) => panic!("reading manual server response failed: {err}"),
            }
            response.ends_with(b"\r\n\r\nunary:").then_some(())
        },
    );
    let mut response = Cursor::new(response);
    let mut buf = Vec::new();
    assert_eq!(h1_read_head(&mut response, &mut buf).status, 200);
    assert_eq!(h1_read_exact_body(&mut response, &mut buf, 6), b"unary:");
    let (stopped, rx) = SignalFrame::pair();
    server.handle().stop_now(stopped);
    drive_http_until(&mut server, "manual server did not stop", || {
        rx.try_recv().ok()
    });
}

#[cfg(windows)]
#[test]
fn windows_legacy_detach_refusal_leaves_the_server_running() {
    let rig = ServerRig::start(tcp_config(loopback_ephemeral()), TestService::new());
    assert!(rig.handle.detach(StopPolicy::immediate()).is_err());
    let mut client = TcpStream::connect(rig.tcp_addr()).unwrap();
    client.set_read_timeout(Some(PATIENCE)).unwrap();
    write_all_eintr(
        &mut client,
        b"GET /unary HTTP/1.1\r\nHost: localhost\r\n\r\n",
    )
    .unwrap();
    assert_handoff_response(&mut client);
    let (stopped, rx) = SignalFrame::pair();
    rig.handle.stop_now(stopped);
    recv_patience(&rx, "legacy server stopped");
    rig.teardown_after_stopped();
}
