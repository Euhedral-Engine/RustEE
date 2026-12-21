#![cfg(any(target_os = "linux", target_os = "android", windows))]
#![forbid(unsafe_code)]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "integration tests use std::sync channels, Mutex, and loopback test servers"
)]

use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::{IpAddr, Ipv4Addr, Shutdown, SocketAddr, TcpListener};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor};
use euhedral_graph::clock::Clock;
use euhedral_graph::testing::StepClock;
use euhedral_hardware_utils::affinity;
use euhedral_io::{AsyncIo, AsyncIoOptions};
use euhedral_net::client::{
    AlpnPreference, CallOptions, CallStage, ClientConfig, ClientResponseEvent, ClientResponseFrame,
    ClientResponseHandler, CredentialStripRule, EuhedralHttpClient, NetError, NoRetryPolicy,
    PoolConfig, RangeFallbackPolicy, RedirectConfig, RetryContext, RetryDecision, RetryPolicy,
    RetryTrigger,
};
use euhedral_net::dns::DnsResolverConfig;
use euhedral_net::error::{ErrorReply, ErrorReplyContext, ErrorReplyFormatter, RefuseReason};
use euhedral_net::frame::{
    CommunicationMethod, HttpService, RouteDecision, ServerInbound, ServerResponder,
    ServerStreamSender, StreamToken,
};
use euhedral_net::message::{
    Authority, ByteRange, HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead,
    ResponseHead, RetryAfter, Scheme,
};
use euhedral_net::piece::{Piece, PieceChain};
use euhedral_net::proto::h1::{H1Limits, TrailerPolicy};
#[cfg(feature = "http2")]
use euhedral_net::proto::h2::{H2Config, H2Conn, H2Event, H2Role};
use euhedral_net::server::{EuhedralHttpServer, HttpServerConfig, HttpServerHandle};
use euhedral_net::stream_state::StreamState;
#[cfg(feature = "http3")]
use euhedral_net::tls::TlsProtocolVersion;
#[cfg(feature = "tls")]
use euhedral_net::tls::{
    AlpnProtocol, ClientTrust, ServerCertSource, TlsClientConfig, TlsClientOptions, TlsOffloadMode,
    TlsServerConfig, TlsServerOptions,
};
#[cfg(feature = "tls")]
use rustls::RootCertStore;
#[cfg(feature = "tls")]
use rustls_pki_types::{CertificateDer, PrivateKeyDer};

const PATIENCE: Duration = Duration::from_secs(20);

fn loopback_ephemeral() -> SocketAddr {
    SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0)
}

fn chain_to_vec(chain: &PieceChain) -> Vec<u8> {
    let mut out = Vec::with_capacity(chain.len_bytes());
    for piece in chain.iter() {
        out.extend_from_slice(piece.as_slice());
    }
    out
}

fn recv_patience<T>(rx: &mpsc::Receiver<T>, what: &str) -> T {
    rx.recv_timeout(PATIENCE)
        .unwrap_or_else(|err| panic!("timed out waiting for {what}: {err}"))
}

fn start_lattice() -> Arc<ControlPlaneLattice> {
    let allowed = affinity::base_mask();
    let cpus: Vec<usize> = allowed.iter().take(2).collect();
    assert!(!cpus.is_empty(), "process must have at least one CPU");
    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    config.name = "net-client-test".into();
    config.shard_name = "net-client-test".into();
    config.allowed_cpus = cpus.into_iter().collect();
    config.shutdown_timeout = Duration::from_secs(5);
    config.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(config).unwrap();
    lattice.start().unwrap();
    lattice
}

struct SignalFrame {
    tx: Option<mpsc::Sender<()>>,
}

impl SignalFrame {
    fn pair() -> (FrameBox, mpsc::Receiver<()>) {
        let (tx, rx) = mpsc::channel();
        let frame = FrameBox::new(FrameHeader::new(42), Self { tx: Some(tx) });
        (frame, rx)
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

#[cfg(feature = "tls")]
#[path = "unit/test_certs.rs"]
mod test_certs;

#[cfg(feature = "tls")]
fn make_test_certs() -> (
    CertificateDer<'static>,
    CertificateDer<'static>,
    PrivateKeyDer<'static>,
) {
    test_certs::make_test_ca_and_leaf_cert([0x11; 32], [0x22; 32], b"TestCA")
}

#[cfg(feature = "tls")]
fn make_tls_pair(
    alpn: Vec<AlpnProtocol>,
    offload: TlsOffloadMode,
) -> (Arc<TlsServerConfig>, Arc<TlsClientConfig>) {
    let (ca, leaf, key) = make_test_certs();
    let mut roots = RootCertStore::empty();
    roots.add(ca.clone()).expect("add CA");

    let mut srv_opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![leaf, ca],
        key,
    });
    srv_opts.alpn_protocols = alpn.clone();
    srv_opts.offload = offload;
    let server_tls = Arc::new(TlsServerConfig::new(srv_opts).expect("TlsServerConfig"));

    let mut cli_opts = TlsClientOptions::new(ClientTrust::RootStore(Arc::new(roots)));
    cli_opts.alpn_protocols = alpn;
    cli_opts.offload = offload;
    let client_tls = Arc::new(TlsClientConfig::new(cli_opts).expect("TlsClientConfig"));

    (server_tls, client_tls)
}

#[cfg(feature = "http3")]
fn make_quic_tls_pair() -> (
    Arc<TlsServerConfig>,
    Arc<euhedral_net::tls::QuicClientConfig>,
) {
    let (ca, leaf, key) = make_test_certs();
    let mut roots = RootCertStore::empty();
    roots.add(ca.clone()).expect("add CA");

    let mut srv_opts = TlsServerOptions::new(ServerCertSource::Single {
        certs: vec![leaf, ca],
        key,
    });
    srv_opts.alpn_protocols = vec![AlpnProtocol::Http3];
    srv_opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    let server_tls = Arc::new(TlsServerConfig::new_for_quic(srv_opts).expect("QUIC server TLS"));

    let mut cli_opts = TlsClientOptions::new(ClientTrust::RootStore(Arc::new(roots)));
    cli_opts.alpn_protocols = vec![AlpnProtocol::Http3];
    cli_opts.tls_versions = vec![TlsProtocolVersion::Tls13];
    let client_quic = Arc::new(TlsClientConfig::new_quic(cli_opts).expect("QUIC client TLS"));

    (server_tls, client_quic)
}

// ---------------------------------------------------------------------------
// Collecting ClientResponseHandler + Gate Support
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct CollectedResponse {
    status: u16,
    headers: HeaderList,
    body: Vec<u8>,
    trailers: Option<HeaderList>,
}

#[derive(Debug)]
struct CollectHandler {
    status: u16,
    headers: HeaderList,
    body: Vec<u8>,
    on_piece: Option<mpsc::Sender<Vec<u8>>>,
    done_tx: Option<mpsc::Sender<Result<CollectedResponse, NetError>>>,
}

impl CollectHandler {
    fn pair() -> (Self, mpsc::Receiver<Result<CollectedResponse, NetError>>) {
        let (tx, rx) = mpsc::channel();
        (
            Self {
                status: 0,
                headers: HeaderList::new(),
                body: Vec::new(),
                on_piece: None,
                done_tx: Some(tx),
            },
            rx,
        )
    }

    fn with_piece_channel() -> (
        Self,
        mpsc::Receiver<Vec<u8>>,
        mpsc::Receiver<Result<CollectedResponse, NetError>>,
    ) {
        let (piece_tx, piece_rx) = mpsc::channel();
        let (done_tx, done_rx) = mpsc::channel();
        (
            Self {
                status: 0,
                headers: HeaderList::new(),
                body: Vec::new(),
                on_piece: Some(piece_tx),
                done_tx: Some(done_tx),
            },
            piece_rx,
            done_rx,
        )
    }
}

impl ClientResponseHandler for CollectHandler {
    fn on_head(&mut self, head: ResponseHead, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.status = head.status;
        self.headers = head.headers;
        Ok(())
    }

    fn on_pieces(
        &mut self,
        pieces: PieceChain,
        _header: &mut FrameHeader,
    ) -> Result<(), FrameError> {
        let bytes = chain_to_vec(&pieces);
        if !bytes.is_empty() {
            self.body.extend_from_slice(&bytes);
            if let Some(tx) = &self.on_piece {
                let _ = tx.send(bytes);
            }
        }
        Ok(())
    }

    fn on_complete(
        &mut self,
        trailers: Option<HeaderList>,
        _header: &mut FrameHeader,
    ) -> Result<(), FrameError> {
        if let Some(tx) = self.done_tx.take() {
            let _ = tx.send(Ok(CollectedResponse {
                status: self.status,
                headers: std::mem::take(&mut self.headers),
                body: std::mem::take(&mut self.body),
                trailers,
            }));
        }
        Ok(())
    }

    fn on_error(&mut self, error: NetError) {
        if let Some(tx) = self.done_tx.take() {
            let _ = tx.send(Err(error));
        }
    }
}

// ---------------------------------------------------------------------------
// Multi-shape Test HttpService
// ---------------------------------------------------------------------------

#[derive(Default)]
struct ServiceState {
    client_bufs: Mutex<HashMap<StreamToken, Vec<u8>>>,
    bidi_senders: Mutex<HashMap<StreamToken, ServerStreamSender>>,
    gated_sender: Mutex<Option<mpsc::Sender<ServerStreamSender>>>,
    parked_opened: Mutex<Option<mpsc::Sender<()>>>,
    parked_senders: Mutex<Vec<ServerStreamSender>>,
    retry_counter: AtomicUsize,
    redirect_target: Mutex<Option<String>>,
    seen_auth_headers: Mutex<Vec<Option<String>>>,
    seen_cookie_headers: Mutex<Vec<Option<String>>>,
}

#[derive(Clone, Default)]
struct ClientTestService {
    inner: Arc<ServiceState>,
}

impl HttpService for ClientTestService {
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        let path = std::str::from_utf8(head.target.as_slice()).unwrap_or("/");
        match path {
            "/client-stream" => RouteDecision::Handle {
                method: CommunicationMethod::ClientStream,
                ordered: true,
                max_body_bytes: None,
            },
            "/server-stream" | "/gated-stream" | "/parked-stream" => RouteDecision::Handle {
                method: CommunicationMethod::ServerStream,
                ordered: true,
                max_body_bytes: None,
            },
            "/bidi" => RouteDecision::Handle {
                method: CommunicationMethod::Bidi,
                ordered: true,
                max_body_bytes: None,
            },
            "/small-limit" => RouteDecision::Handle {
                method: CommunicationMethod::SingleResponse,
                ordered: true,
                max_body_bytes: Some(8),
            },
            _ => RouteDecision::Handle {
                method: CommunicationMethod::SingleResponse,
                ordered: true,
                max_body_bytes: None,
            },
        }
    }

    fn execute_frame(
        &self,
        _header: &mut FrameHeader,
        method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        let token = responder.token();
        match (method, inbound) {
            (CommunicationMethod::SingleResponse, ServerInbound::Request { head, body, .. }) => {
                let path = std::str::from_utf8(head.target.as_slice()).unwrap_or("/");
                match path {
                    "/echo" => {
                        let data = std::mem::take(body);
                        let _ = responder.respond(ResponseHead::new(200), data);
                    }
                    "/redirect-302" => {
                        let target = self
                            .inner
                            .redirect_target
                            .lock()
                            .unwrap()
                            .clone()
                            .expect("redirect target configured");
                        let mut resp = ResponseHead::new(302);
                        resp.headers.push(
                            KnownHeader::Location,
                            HeaderValue::from_bytes(target.as_bytes()).unwrap(),
                        );
                        let _ = responder.respond(resp, PieceChain::empty());
                    }
                    "/redirect-307" => {
                        let target = self
                            .inner
                            .redirect_target
                            .lock()
                            .unwrap()
                            .clone()
                            .expect("redirect target configured");
                        let mut resp = ResponseHead::new(307);
                        resp.headers.push(
                            KnownHeader::Location,
                            HeaderValue::from_bytes(target.as_bytes()).unwrap(),
                        );
                        let _ = responder.respond(resp, PieceChain::empty());
                    }
                    "/inspect-creds" => {
                        let auth = head
                            .headers
                            .get_known(KnownHeader::Authorization)
                            .map(|v| v.as_str().to_owned());
                        let cookie = head
                            .headers
                            .get_known(KnownHeader::Cookie)
                            .map(|v| v.as_str().to_owned());
                        self.inner.seen_auth_headers.lock().unwrap().push(auth);
                        self.inner.seen_cookie_headers.lock().unwrap().push(cookie);
                        let reply = std::mem::take(body);
                        let payload = if reply.is_empty() {
                            PieceChain::single(Piece::from_static(b"dest-ok"))
                        } else {
                            reply
                        };
                        let _ = responder.respond(ResponseHead::new(200), payload);
                    }
                    "/flaky-429" => {
                        let n = self.inner.retry_counter.fetch_add(1, Ordering::AcqRel);
                        if n == 0 {
                            let mut resp = ResponseHead::new(429);
                            resp.headers.push(
                                KnownHeader::RetryAfter,
                                HeaderValue::from_static("1").unwrap(),
                            );
                            let _ = responder.respond(resp, PieceChain::empty());
                        } else {
                            let _ = responder.respond(
                                ResponseHead::new(200),
                                PieceChain::single(Piece::from_static(b"retried-ok")),
                            );
                        }
                    }
                    "/auth-refresh" => {
                        let auth_count = head
                            .headers
                            .get_all_known(KnownHeader::Authorization)
                            .count();
                        let auth_val = head
                            .headers
                            .get_known(KnownHeader::Authorization)
                            .map(HeaderValue::as_str);
                        if auth_val == Some("Bearer refreshed") && auth_count == 1 {
                            let _ = responder.respond(
                                ResponseHead::new(200),
                                PieceChain::single(Piece::from_static(b"auth-ok")),
                            );
                        } else {
                            let _ = responder.respond(ResponseHead::new(401), PieceChain::empty());
                        }
                    }
                    "/range-206" => {
                        let mut resp = ResponseHead::new(206);
                        resp.headers.push(
                            KnownHeader::ContentRange,
                            HeaderValue::from_static("bytes 0-3/10").unwrap(),
                        );
                        let _ = responder
                            .respond(resp, PieceChain::single(Piece::from_static(b"abcd")));
                    }
                    "/range-200" => {
                        let _ = responder.respond(
                            ResponseHead::new(200),
                            PieceChain::single(Piece::from_static(b"0123456789")),
                        );
                    }
                    "/range-416" => {
                        let mut resp = ResponseHead::new(416);
                        resp.headers.push(
                            KnownHeader::ContentRange,
                            HeaderValue::from_static("bytes */10").unwrap(),
                        );
                        let _ = responder.respond(resp, PieceChain::empty());
                    }
                    "/range-bad-206" => {
                        // Declares 4-byte span 0-3/10 but sends 2 bytes ("ab") -> Content-Length 2 != 4!
                        let mut resp = ResponseHead::new(206);
                        resp.headers.push(
                            KnownHeader::ContentRange,
                            HeaderValue::from_static("bytes 0-3/10").unwrap(),
                        );
                        let _ =
                            responder.respond(resp, PieceChain::single(Piece::from_static(b"ab")));
                    }
                    _ => {
                        let _ = responder.respond(
                            ResponseHead::new(200),
                            PieceChain::single(Piece::from_static(b"ok")),
                        );
                    }
                }
                Ok(())
            }
            (CommunicationMethod::ClientStream, ServerInbound::StreamOpen { .. }) => {
                self.inner
                    .client_bufs
                    .lock()
                    .unwrap()
                    .insert(token, Vec::new());
                Ok(())
            }
            (
                CommunicationMethod::ClientStream,
                ServerInbound::StreamData { pieces, end_stream },
            ) => {
                let bytes = chain_to_vec(pieces);
                let mut map = self.inner.client_bufs.lock().unwrap();
                if let Some(buf) = map.get_mut(&token) {
                    buf.extend_from_slice(&bytes);
                }
                if *end_stream {
                    let full = map.remove(&token).unwrap_or_default();
                    drop(map);
                    let _ = responder.respond(
                        ResponseHead::new(200),
                        PieceChain::single(Piece::from(full)),
                    );
                }
                Ok(())
            }
            (CommunicationMethod::ClientStream, ServerInbound::StreamTrailers { .. }) => {
                let full = self
                    .inner
                    .client_bufs
                    .lock()
                    .unwrap()
                    .remove(&token)
                    .unwrap_or_default();
                let _ = responder.respond(
                    ResponseHead::new(200),
                    PieceChain::single(Piece::from(full)),
                );
                Ok(())
            }
            (CommunicationMethod::ServerStream, ServerInbound::Request { head, .. }) => {
                let path = std::str::from_utf8(head.target.as_slice()).unwrap_or("/");
                let sender = responder
                    .open_stream(ResponseHead::new(200))
                    .expect("open server stream");
                match path {
                    "/gated-stream" => {
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"part-1:")));
                        if let Some(tx) = self.inner.gated_sender.lock().unwrap().take() {
                            let _ = tx.send(sender);
                        } else {
                            let _ = sender.complete();
                        }
                    }
                    "/parked-stream" => {
                        let _ =
                            sender.send_pieces(PieceChain::single(Piece::from_static(b"held:")));
                        self.inner.parked_senders.lock().unwrap().push(sender);
                        if let Some(tx) = self.inner.parked_opened.lock().unwrap().take() {
                            let _ = tx.send(());
                        }
                    }
                    _ => {
                        let _ = sender.send_pieces(PieceChain::single(Piece::from_static(b"s1:")));
                        let _ = sender.send_pieces(PieceChain::single(Piece::from_static(b"s2")));
                        let mut trailers = HeaderList::new();
                        trailers.push(
                            HeaderName::from_bytes(b"x-stream-end").unwrap(),
                            HeaderValue::from_static("true").unwrap(),
                        );
                        let _ = sender.send_trailers(trailers);
                    }
                }
                Ok(())
            }
            (CommunicationMethod::Bidi, ServerInbound::StreamOpen { .. }) => {
                let sender = responder
                    .open_stream(ResponseHead::new(200))
                    .expect("open bidi stream");
                self.inner
                    .bidi_senders
                    .lock()
                    .unwrap()
                    .insert(token, sender);
                Ok(())
            }
            (CommunicationMethod::Bidi, ServerInbound::StreamData { pieces, end_stream }) => {
                let payload = chain_to_vec(pieces);
                if !payload.is_empty() {
                    let upper: Vec<u8> = payload.iter().map(u8::to_ascii_uppercase).collect();
                    if let Some(sender) = self.inner.bidi_senders.lock().unwrap().get(&token) {
                        let _ = sender.send_pieces(PieceChain::single(Piece::from(upper)));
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
                if let Some(sender) = self.inner.bidi_senders.lock().unwrap().remove(&token) {
                    let _ = sender.complete();
                }
                Ok(())
            }
            (_, ServerInbound::StreamAborted { .. }) => {
                self.inner.client_bufs.lock().unwrap().remove(&token);
                self.inner.bidi_senders.lock().unwrap().remove(&token);
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

struct JsonErrorFormatter;

impl ErrorReplyFormatter for JsonErrorFormatter {
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply {
        let mut headers = HeaderList::new();
        headers.push(
            KnownHeader::ContentType,
            HeaderValue::from_static("application/json").unwrap(),
        );
        let body = format!("{{\"status\":{}}}", ctx.status);
        ErrorReply {
            status: ctx.status,
            headers,
            body: PieceChain::single(Piece::from(body.into_bytes())),
        }
    }
}

// ---------------------------------------------------------------------------
// Shared Client + Server Rig verifying io.pending() == 0 at shutdown
// ---------------------------------------------------------------------------

struct Rig<P: RetryPolicy = NoRetryPolicy> {
    lattice: Arc<ControlPlaneLattice>,
    io: Arc<AsyncIo>,
    servers: Vec<HttpServerHandle>,
    client: EuhedralHttpClient<P>,
}

impl<P: RetryPolicy> Rig<P> {
    fn start(
        server_cfgs: Vec<(HttpServerConfig, ClientTestService)>,
        client_cfg: ClientConfig<P>,
        clock: Clock,
    ) -> Self {
        let lattice = start_lattice();
        let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open AsyncIo");
        let mut servers = Vec::with_capacity(server_cfgs.len());
        for (cfg, svc) in server_cfgs {
            let h = EuhedralHttpServer::serve(cfg, &lattice, &io, clock.clone(), svc)
                .expect("serve EuhedralHttpServer");
            servers.push(h);
        }
        let client = EuhedralHttpClient::start(client_cfg, &lattice, &io, clock)
            .expect("start EuhedralHttpClient");
        Self {
            lattice,
            io,
            servers,
            client,
        }
    }

    fn shutdown_and_verify(self) {
        let (cli_frame, cli_rx) = SignalFrame::pair();
        self.client.stop(cli_frame);
        recv_patience(&cli_rx, "client stop");

        for srv in &self.servers {
            let (srv_frame, srv_rx) = SignalFrame::pair();
            srv.stop_now(srv_frame);
            recv_patience(&srv_rx, "server stop");
        }

        assert_eq!(
            self.io.pending(),
            0,
            "AsyncIo must have zero pending operations after client and server stop"
        );
        drop(self.client);
        drop(self.servers);
        self.io.complete_gracefully();
        self.lattice.close().wait();
    }
}

fn run_four_shapes<P: RetryPolicy>(
    client: &EuhedralHttpClient<P>,
    addr: SocketAddr,
    scheme: Scheme,
    authority: &'static str,
    alpn: AlpnPreference,
) {
    let base_opts = || {
        CallOptions::default()
            .with_explicit_addr(addr)
            .with_scheme(scheme)
            .with_alpn(alpn)
    };

    // 1. Unary
    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Post, Piece::from_static(b"/echo"))
        .with_scheme(scheme)
        .with_authority(Authority::parse_static(authority).unwrap());
    let mut body = PieceChain::empty();
    body.push(Piece::from_static(b"hello-"));
    body.push(Piece::from_static(b"unary"));
    let _cancel = client
        .unary(req, body, base_opts(), h)
        .expect("unary accepted");
    let resp = recv_patience(&rx, "unary response").expect("unary ok");
    assert_eq!(resp.status, 200);
    assert_eq!(resp.body, b"hello-unary");

    // 2. ClientStream
    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Post, Piece::from_static(b"/client-stream"))
        .with_scheme(scheme)
        .with_authority(Authority::parse_static(authority).unwrap());
    let stream = client
        .client_stream(req, base_opts(), h)
        .expect("client_stream accepted");
    stream
        .send_pieces(PieceChain::single(Piece::from_static(b"cs-1:")))
        .expect("send cs-1");
    stream
        .send_pieces(PieceChain::single(Piece::from_static(b"cs-2")))
        .expect("send cs-2");
    stream.complete().expect("complete client stream");
    let resp = recv_patience(&rx, "client_stream response").expect("client_stream ok");
    assert_eq!(resp.status, 200);
    assert_eq!(resp.body, b"cs-1:cs-2");

    // 3. ServerStream (with trailers)
    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/server-stream"))
        .with_scheme(scheme)
        .with_authority(Authority::parse_static(authority).unwrap());
    let _cancel = client
        .server_stream(req, PieceChain::empty(), base_opts(), h)
        .expect("server_stream accepted");
    let resp = recv_patience(&rx, "server_stream response").expect("server_stream ok");
    assert_eq!(resp.status, 200);
    assert_eq!(resp.body, b"s1:s2");
    let trailers = resp.trailers.expect("trailers delivered");
    assert_eq!(
        trailers.get_str("x-stream-end").map(HeaderValue::as_str),
        Some("true")
    );

    // 4. Bidi (true full-duplex round-trip: wait for echo of "one" before sending "two")
    let (h, piece_rx, rx) = CollectHandler::with_piece_channel();
    let req = RequestHead::new(Method::Post, Piece::from_static(b"/bidi"))
        .with_scheme(scheme)
        .with_authority(Authority::parse_static(authority).unwrap());
    let stream = client
        .bidi_stream(req, base_opts(), h)
        .expect("bidi_stream accepted");
    stream
        .send_pieces(PieceChain::single(Piece::from_static(b"one:")))
        .expect("send bidi one");
    let first_echo = recv_patience(&piece_rx, "bidi first round-trip echo");
    assert_eq!(first_echo, b"ONE:");
    stream
        .send_pieces(PieceChain::single(Piece::from_static(b"two")))
        .expect("send bidi two");
    stream.complete().expect("complete bidi");
    let resp = recv_patience(&rx, "bidi response").expect("bidi ok");
    assert_eq!(resp.status, 200);
    assert_eq!(resp.body, b"ONE:TWO");
}

// ---------------------------------------------------------------------------
// 4-Shape x 3-Protocol Integration Tests
// ---------------------------------------------------------------------------

#[test]
fn http1_plain_four_shapes_and_keep_alive_reuse() {
    let mut srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    srv_cfg.h1.trailer_policy = TrailerPolicy::Accept {
        max_bytes: 4096,
        max_headers: 16,
    };
    let mut cli_cfg = ClientConfig::default();
    cli_cfg.h1.trailer_policy = TrailerPolicy::Accept {
        max_bytes: 4096,
        max_headers: 16,
    };

    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        cli_cfg,
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    run_four_shapes(
        &rig.client,
        addr,
        Scheme::Http,
        "localhost",
        AlpnPreference::Http1Only,
    );

    // All 4 sequential clean H1 exchanges reuse the single pooled keep-alive connection.
    assert_eq!(rig.client.counters().connections_opened(), 1);
    assert_eq!(rig.client.counters().connections_reused(), 3);
    assert_eq!(rig.client.counters().calls_completed(), 4);

    rig.shutdown_and_verify();
}

#[cfg(feature = "tls")]
#[test]
fn http1_tls_userspace_and_auto_ktls_four_shapes() {
    for offload in [TlsOffloadMode::UserspaceOnly, TlsOffloadMode::Auto] {
        let (server_tls, client_tls) = make_tls_pair(vec![AlpnProtocol::Http11], offload);
        let mut srv_cfg = HttpServerConfig {
            tcp_bind: Some(loopback_ephemeral()),
            tls: Some(server_tls),
            ..HttpServerConfig::default()
        };
        srv_cfg.h1.trailer_policy = TrailerPolicy::Accept {
            max_bytes: 4096,
            max_headers: 16,
        };
        let mut cli_cfg = ClientConfig {
            tls: Some(client_tls),
            ..ClientConfig::default()
        };
        cli_cfg.h1.trailer_policy = TrailerPolicy::Accept {
            max_bytes: 4096,
            max_headers: 16,
        };

        let rig = Rig::start(
            vec![(srv_cfg, ClientTestService::default())],
            cli_cfg,
            Clock::wall(),
        );
        let addr = rig.servers[0].tcp_addr().unwrap();
        run_four_shapes(
            &rig.client,
            addr,
            Scheme::Https,
            "localhost",
            AlpnPreference::Http1Only,
        );
        assert_eq!(rig.client.counters().connections_opened(), 1);
        assert_eq!(rig.client.counters().connections_reused(), 3);
        rig.shutdown_and_verify();
    }
}

#[cfg(all(feature = "tls", feature = "http2"))]
#[test]
fn http2_tls_four_shapes_and_single_connection_multiplexing() {
    let (server_tls, client_tls) = make_tls_pair(
        vec![AlpnProtocol::Http2, AlpnProtocol::Http11],
        TlsOffloadMode::Auto,
    );
    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        tls: Some(server_tls),
        ..HttpServerConfig::default()
    };
    let cli_cfg = ClientConfig {
        tls: Some(client_tls),
        ..ClientConfig::default()
    };

    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        cli_cfg,
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    run_four_shapes(
        &rig.client,
        addr,
        Scheme::Https,
        "localhost",
        AlpnPreference::Http2Only,
    );

    // Multiplex 4 concurrent unary streams over the same already-pooled H2 connection.
    let mut rxs = Vec::new();
    for i in 0..4u32 {
        let (h, rx) = CollectHandler::pair();
        let req = RequestHead::new(Method::Post, Piece::from_static(b"/echo"))
            .with_scheme(Scheme::Https)
            .with_authority(Authority::parse_static("localhost").unwrap());
        let body = PieceChain::single(Piece::from(format!("mux-{i}").into_bytes()));
        let opts = CallOptions::default()
            .with_explicit_addr(addr)
            .with_scheme(Scheme::Https)
            .with_alpn(AlpnPreference::Http2Only);
        let _c = rig.client.unary(req, body, opts, h).unwrap();
        rxs.push((i, rx));
    }
    for (i, rx) in rxs {
        let resp = recv_patience(&rx, "h2 mux response").expect("h2 mux ok");
        assert_eq!(resp.status, 200);
        assert_eq!(resp.body, format!("mux-{i}").as_bytes());
    }

    assert_eq!(rig.client.counters().connections_opened(), 1);
    assert!(rig.client.counters().connections_reused() >= 7);
    assert_eq!(rig.client.counters().calls_completed(), 8);

    rig.shutdown_and_verify();
}

#[cfg(feature = "http3")]
#[test]
fn http3_quic_four_shapes_and_single_connection_multiplexing() {
    let (server_tls, client_quic) = make_quic_tls_pair();
    let srv_cfg = HttpServerConfig {
        udp_bind: Some(loopback_ephemeral()),
        quic_tls: Some(server_tls),
        ..HttpServerConfig::default()
    };
    let cli_cfg = ClientConfig {
        quic_tls: Some(client_quic),
        ..ClientConfig::default()
    };

    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        cli_cfg,
        Clock::wall(),
    );
    let addr = rig.servers[0].udp_addr().unwrap();

    run_four_shapes(
        &rig.client,
        addr,
        Scheme::Https,
        "localhost",
        AlpnPreference::Http3Only,
    );

    // Multiplex 4 concurrent unary streams over the same QUIC connection.
    let mut rxs = Vec::new();
    for i in 0..4u32 {
        let (h, rx) = CollectHandler::pair();
        let req = RequestHead::new(Method::Post, Piece::from_static(b"/echo"))
            .with_scheme(Scheme::Https)
            .with_authority(Authority::parse_static("localhost").unwrap());
        let body = PieceChain::single(Piece::from(format!("h3-mux-{i}").into_bytes()));
        let opts = CallOptions::default()
            .with_explicit_addr(addr)
            .with_scheme(Scheme::Https)
            .with_alpn(AlpnPreference::Http3Only);
        let _c = rig.client.unary(req, body, opts, h).unwrap();
        rxs.push((i, rx));
    }
    for (i, rx) in rxs {
        let resp = recv_patience(&rx, "h3 mux response").expect("h3 mux ok");
        assert_eq!(resp.status, 200);
        assert_eq!(resp.body, format!("h3-mux-{i}").as_bytes());
    }

    assert_eq!(rig.client.counters().connections_opened(), 1);
    assert!(rig.client.counters().connections_reused() >= 7);
    assert_eq!(rig.client.counters().calls_completed(), 8);

    rig.shutdown_and_verify();
}

// ---------------------------------------------------------------------------
// Incremental Streaming Delivery & Read-To-Close Tests
// ---------------------------------------------------------------------------

/// A call whose reply proves the client's source was visited after it was made.
fn barrier_call<P: RetryPolicy>(rig: &Rig<P>, addr: SocketAddr) {
    barrier_call_to(rig, addr, "localhost");
}

/// A barrier call to `authority`: a call to another authority takes no idle connection of `localhost`.
fn barrier_call_to<P: RetryPolicy>(rig: &Rig<P>, addr: SocketAddr, authority: &'static str) {
    let (h, brx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Post, Piece::from_static(b"/echo"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static(authority).unwrap());
    let opts = CallOptions::default()
        .with_explicit_addr(addr)
        .with_alpn(AlpnPreference::Http1Only);
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::single(Piece::from_static(b"sync")),
            opts,
            h,
        )
        .unwrap();
    let resp = recv_patience(&brx, "barrier reply").expect("barrier ok");
    assert_eq!(resp.body, b"sync");
}

#[test]
fn a_call_deadline_fires_at_its_deadline_and_not_before() {
    const DEADLINE: Duration = Duration::from_secs(5);
    let svc = ClientTestService::default();
    let (sender_tx, sender_rx) = mpsc::channel();
    *svc.inner.gated_sender.lock().unwrap() = Some(sender_tx);
    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let clock = StepClock::new();
    let rig = Rig::start(
        vec![(srv_cfg, svc)],
        ClientConfig::default(),
        Clock::stepped(Arc::clone(&clock)),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    let (handler, first_piece_rx, done_rx) = CollectHandler::with_piece_channel();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/gated-stream"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c = rig
        .client
        .server_stream(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only)
                .with_deadline(DEADLINE),
            handler,
        )
        .unwrap();

    // The stream opens after the call armed its deadline.
    let _sender = recv_patience(&sender_rx, "gated server sender");
    recv_patience(&first_piece_rx, "first piece");
    clock.advance_by(DEADLINE - Duration::from_millis(1));
    barrier_call(&rig, addr);
    assert!(done_rx.try_recv().is_err(), "deadline fired early");
    clock.advance_by(Duration::from_millis(1));
    let outcome = recv_patience(&done_rx, "deadline outcome");
    assert!(
        matches!(outcome, Err(NetError::DeadlineExceeded(_))),
        "expected DeadlineExceeded, got {outcome:?}"
    );

    rig.shutdown_and_verify();
}

#[test]
fn incremental_piece_delivery_arrives_before_server_sends_second_chunk() {
    let svc = ClientTestService::default();
    let (sender_tx, sender_rx) = mpsc::channel();
    *svc.inner.gated_sender.lock().unwrap() = Some(sender_tx);

    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(vec![(srv_cfg, svc)], ClientConfig::default(), Clock::wall());
    let addr = rig.servers[0].tcp_addr().unwrap();

    let (handler, first_piece_rx, done_rx) = CollectHandler::with_piece_channel();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/gated-stream"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c = rig
        .client
        .server_stream(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            handler,
        )
        .unwrap();

    // Server opened the stream and sent ONLY "part-1:".
    let sender = recv_patience(&sender_rx, "gated server sender");
    // Client MUST deliver "part-1:" incrementally while piece 2 has not even been written!
    let first = recv_patience(&first_piece_rx, "incremental first piece");
    assert_eq!(first, b"part-1:");

    // Now release piece 2 and finish the stream.
    sender
        .send_pieces(PieceChain::single(Piece::from_static(b"part-2")))
        .unwrap();
    sender.complete().unwrap();

    let resp = recv_patience(&done_rx, "gated stream completion").expect("stream ok");
    assert_eq!(resp.status, 200);
    assert_eq!(resp.body, b"part-1:part-2");

    rig.shutdown_and_verify();
}

#[test]
fn http1_read_to_close_streams_incrementally_and_is_never_pooled() {
    let listener = TcpListener::bind(loopback_ephemeral()).expect("bind raw listener");
    let addr = listener.local_addr().unwrap();
    let (gate_tx, gate_rx) = mpsc::channel::<()>();

    let server_thread = thread::spawn(move || {
        // Accept 1st connection: ReadToClose response in two gated pieces.
        let (mut sock, _) = listener.accept().expect("accept 1");
        let mut req_buf = [0u8; 512];
        let _ = sock.read(&mut req_buf).unwrap();
        sock.write_all(b"HTTP/1.1 200 OK\r\nConnection: close\r\n\r\nalpha-")
            .unwrap();
        sock.flush().unwrap();
        recv_patience(&gate_rx, "read-to-close part 2 gate");
        sock.write_all(b"omega").unwrap();
        sock.flush().unwrap();
        let _ = sock.shutdown(Shutdown::Both);
        drop(sock);

        // Accept 2nd connection: proves client opened a NEW socket instead of pooling the RTC one.
        let (mut sock2, _) = listener.accept().expect("accept 2");
        let _ = sock2.read(&mut req_buf).unwrap();
        sock2
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
            .unwrap();
        sock2.flush().unwrap();
    });

    let rig = Rig::start(vec![], ClientConfig::default(), Clock::wall());

    let (h1, first_rx, done1_rx) = CollectHandler::with_piece_channel();
    let req1 = RequestHead::new(Method::Get, Piece::from_static(b"/rtc"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c1 = rig
        .client
        .server_stream(
            req1,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h1,
        )
        .unwrap();

    let first = recv_patience(&first_rx, "rtc first piece");
    assert_eq!(first, b"alpha-");
    gate_tx.send(()).unwrap();

    let resp1 = recv_patience(&done1_rx, "rtc complete").expect("rtc ok");
    assert_eq!(resp1.status, 200);
    assert_eq!(resp1.body, b"alpha-omega");

    // Second request MUST open a brand-new connection (connections_reused == 0).
    let (h2, done2_rx) = CollectHandler::pair();
    let req2 = RequestHead::new(Method::Get, Piece::from_static(b"/after-rtc"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c2 = rig
        .client
        .unary(
            req2,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h2,
        )
        .unwrap();
    let resp2 = recv_patience(&done2_rx, "after rtc").expect("second ok");
    assert_eq!(resp2.body, b"ok");
    assert_eq!(rig.client.counters().connections_opened(), 2);
    assert_eq!(rig.client.counters().connections_reused(), 0);

    server_thread.join().unwrap();
    rig.shutdown_and_verify();
}

// ---------------------------------------------------------------------------
// Redirects + Cross-Origin Credential Stripping
// ---------------------------------------------------------------------------

#[test]
fn redirect_follows_cross_origin_and_strips_authorization_and_cookie() {
    let svc_a = ClientTestService::default();
    let svc_b = ClientTestService::default();

    let rig = Rig::start(
        vec![
            (
                HttpServerConfig {
                    tcp_bind: Some(loopback_ephemeral()),
                    ..HttpServerConfig::default()
                },
                svc_a.clone(),
            ),
            (
                HttpServerConfig {
                    tcp_bind: Some(loopback_ephemeral()),
                    ..HttpServerConfig::default()
                },
                svc_b.clone(),
            ),
        ],
        ClientConfig {
            redirect: RedirectConfig {
                max_redirects: 5,
                allow_https_to_http: false,
                credential_rule: CredentialStripRule::CrossOriginOrSchemeDowngrade,
                extra_sensitive_headers: Vec::new(),
            },
            ..ClientConfig::default()
        },
        Clock::wall(),
    );
    let addr_a = rig.servers[0].tcp_addr().unwrap();
    let addr_b = rig.servers[1].tcp_addr().unwrap();

    // Server A redirects cross-origin (different port on 127.0.0.1) to Server B /inspect-creds.
    *svc_a.inner.redirect_target.lock().unwrap() =
        Some(format!("http://127.0.0.1:{}/inspect-creds", addr_b.port()));

    // 1. 302 cross-origin GET strips Authorization & Cookie.
    let (h, rx) = CollectHandler::pair();
    let mut req = RequestHead::new(Method::Get, Piece::from_static(b"/redirect-302"))
        .with_scheme(Scheme::Http)
        .with_authority(
            Authority::parse(Piece::from(
                format!("127.0.0.1:{}", addr_a.port()).into_bytes(),
            ))
            .unwrap(),
        );
    req.headers.push(
        KnownHeader::Authorization,
        HeaderValue::from_static("Bearer top-secret").unwrap(),
    );
    req.headers.push(
        KnownHeader::Cookie,
        HeaderValue::from_static("session=abc123").unwrap(),
    );
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::empty(),
            CallOptions::default().with_alpn(AlpnPreference::Http1Only),
            h,
        )
        .unwrap();
    let resp = recv_patience(&rx, "302 redirect response").expect("redirect ok");
    assert_eq!(resp.status, 200);
    assert_eq!(resp.body, b"dest-ok");
    assert_eq!(*svc_b.inner.seen_auth_headers.lock().unwrap(), vec![None]);
    assert_eq!(*svc_b.inner.seen_cookie_headers.lock().unwrap(), vec![None]);
    assert_eq!(rig.client.counters().redirects_followed(), 1);

    // 2. 307 cross-origin POST preserves body while still stripping credentials.
    let (h2, rx2) = CollectHandler::pair();
    let mut req2 = RequestHead::new(Method::Post, Piece::from_static(b"/redirect-307"))
        .with_scheme(Scheme::Http)
        .with_authority(
            Authority::parse(Piece::from(
                format!("127.0.0.1:{}", addr_a.port()).into_bytes(),
            ))
            .unwrap(),
        );
    req2.headers.push(
        KnownHeader::Authorization,
        HeaderValue::from_static("Bearer secret-2").unwrap(),
    );
    let _c2 = rig
        .client
        .unary(
            req2,
            PieceChain::single(Piece::from_static(b"replayed-body")),
            CallOptions::default().with_alpn(AlpnPreference::Http1Only),
            h2,
        )
        .unwrap();
    let resp2 = recv_patience(&rx2, "307 redirect response").expect("307 ok");
    assert_eq!(resp2.status, 200);
    assert_eq!(resp2.body, b"replayed-body");
    assert_eq!(
        *svc_b.inner.seen_auth_headers.lock().unwrap(),
        vec![None, None]
    );

    rig.shutdown_and_verify();
}

// ---------------------------------------------------------------------------
// Caller-Supplied RetryPolicy (429 Retry-After with StepClock, 401 refresh, PeerClosed)
// ---------------------------------------------------------------------------

struct TestRetryPolicy {
    retry_429_armed: Option<mpsc::Sender<()>>,
}

impl RetryPolicy for TestRetryPolicy {
    fn decide(&self, ctx: &RetryContext<'_>) -> RetryDecision {
        if ctx.attempt >= 3 {
            return RetryDecision::DoNotRetry;
        }
        match ctx.trigger {
            RetryTrigger::Response {
                status: 429,
                retry_after,
                ..
            } => {
                let delay = match retry_after {
                    Some(RetryAfter::DelaySeconds(secs)) => Duration::from_secs(secs),
                    _ => Duration::from_millis(50),
                };
                if let Some(tx) = &self.retry_429_armed {
                    let _ = tx.send(());
                }
                RetryDecision::Retry {
                    delay,
                    header_updates: None,
                }
            }
            RetryTrigger::Response { status: 401, .. } => {
                let mut updates = HeaderList::new();
                updates.push(
                    KnownHeader::Authorization,
                    HeaderValue::from_static("Bearer refreshed")
                        .unwrap()
                        .with_sensitive(true),
                );
                RetryDecision::Retry {
                    delay: Duration::ZERO,
                    header_updates: Some(updates),
                }
            }
            RetryTrigger::Transport { .. } if ctx.is_idempotent_method => RetryDecision::Retry {
                delay: Duration::ZERO,
                header_updates: None,
            },
            _ => RetryDecision::DoNotRetry,
        }
    }
}

#[test]
fn retry_policy_handles_429_retry_after_with_step_clock_and_401_header_replacement() {
    let clock = StepClock::new();
    let (retry_armed_tx, retry_armed_rx) = mpsc::channel();

    let policy = TestRetryPolicy {
        retry_429_armed: Some(retry_armed_tx),
    };
    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        ClientConfig::with_retry_policy(policy),
        Clock::stepped(Arc::clone(&clock)),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    // 1. 429 with `Retry-After: 1` driven deterministically via StepClock (zero sleeps).
    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/flaky-429"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h,
        )
        .unwrap();

    // A later call is handled after the visit that armed the backoff, so its reply is the sync point for
    // stepping the clock. It goes to another authority, so it leaves the idle connection of the 429 call alone:
    // a retry that fired in that visit would reuse that connection at once, and the reuse count shows it. The
    // first barrier call opens the connection of the other authority and the second reuses it.
    recv_patience(&retry_armed_rx, "429 retry decision");
    let reused = || rig.client.counters().connections_reused();
    let barrier = || barrier_call_to(&rig, addr, "other.localhost");
    let reused_before = reused();
    barrier();
    assert_eq!(
        reused(),
        reused_before,
        "retried before the backoff elapsed"
    );
    clock.advance_by(Duration::from_millis(999));
    barrier();
    assert_eq!(
        reused(),
        reused_before + 1,
        "retried before the backoff elapsed"
    );
    assert!(rx.try_recv().is_err(), "retried before the backoff elapsed");
    clock.advance_by(Duration::from_millis(1));
    let resp = recv_patience(&rx, "429 retried response").expect("retried ok");
    assert_eq!(resp.status, 200);
    assert_eq!(resp.body, b"retried-ok");

    // 2. 401 token refresh replaces stale duplicate Authorization headers cleanly.
    let (h2, rx2) = CollectHandler::pair();
    let mut req2 = RequestHead::new(Method::Get, Piece::from_static(b"/auth-refresh"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    req2.headers.push(
        KnownHeader::Authorization,
        HeaderValue::from_static("Bearer expired-1").unwrap(),
    );
    req2.headers.push(
        KnownHeader::Authorization,
        HeaderValue::from_static("Bearer expired-2").unwrap(),
    );
    let _c2 = rig
        .client
        .unary(
            req2,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h2,
        )
        .unwrap();
    let resp2 = recv_patience(&rx2, "401 refreshed response").expect("auth refresh ok");
    assert_eq!(resp2.status, 200);
    assert_eq!(resp2.body, b"auth-ok");
    assert_eq!(rig.client.counters().retries_attempted(), 2);

    rig.shutdown_and_verify();
}

#[test]
fn retry_policy_recovers_from_connection_reset_on_idempotent_get() {
    let listener = TcpListener::bind(loopback_ephemeral()).expect("bind reset server");
    let addr = listener.local_addr().unwrap();

    let srv_thread = thread::spawn(move || {
        // 1st attempt: accept and immediately close without writing a response.
        let (mut s1, _) = listener.accept().expect("accept 1");
        let mut buf = [0u8; 256];
        let _ = s1.read(&mut buf);
        drop(s1);

        // 2nd attempt: succeed with 200 OK.
        let (mut s2, _) = listener.accept().expect("accept 2");
        let _ = s2.read(&mut buf);
        s2.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nrecovered")
            .unwrap();
        s2.flush().unwrap();
    });

    let rig = Rig::start(
        vec![],
        ClientConfig::with_retry_policy(TestRetryPolicy {
            retry_429_armed: None,
        }),
        Clock::wall(),
    );

    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/reset-once"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h,
        )
        .unwrap();

    let resp = recv_patience(&rx, "reset retry response").expect("recovered ok");
    assert_eq!(resp.status, 200);
    assert_eq!(resp.body, b"recovered");
    assert_eq!(rig.client.counters().retries_attempted(), 1);

    srv_thread.join().unwrap();
    rig.shutdown_and_verify();
}

// ---------------------------------------------------------------------------
// Range Requests (206, 200 fallback Accept vs Abort, 416, bad 206)
// ---------------------------------------------------------------------------

#[test]
fn range_requests_validate_206_200_fallback_416_and_mismatched_length() {
    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        ClientConfig::default(),
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();
    let range = ByteRange::from_to(0, 3).unwrap();

    // 1. Valid 206 Partial Content
    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/range-206"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only)
                .with_range(range, RangeFallbackPolicy::AcceptFullBody),
            h,
        )
        .unwrap();
    let r = recv_patience(&rx, "206 range").expect("206 ok");
    assert_eq!(r.status, 206);
    assert_eq!(r.body, b"abcd");

    // 2. 200 OK fallback accepted when AcceptFullBody
    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/range-200"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only)
                .with_range(range, RangeFallbackPolicy::AcceptFullBody),
            h,
        )
        .unwrap();
    let r = recv_patience(&rx, "200 range accept").expect("200 fallback ok");
    assert_eq!(r.status, 200);
    assert_eq!(r.body, b"0123456789");

    // 3. 200 OK rejected when AbortOnFullBody
    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/range-200"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only)
                .with_range(range, RangeFallbackPolicy::AbortOnFullBody),
            h,
        )
        .unwrap();
    let err = recv_patience(&rx, "200 range abort").expect_err("must abort");
    assert!(matches!(err, NetError::Range(_)), "got {err:?}");

    // 4. 416 Range Not Satisfiable delivered cleanly
    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/range-416"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only)
                .with_range(range, RangeFallbackPolicy::AcceptFullBody),
            h,
        )
        .unwrap();
    let r = recv_patience(&rx, "416 range").expect("416 delivered");
    assert_eq!(r.status, 416);

    // 5. Mismatched 206 Content-Length vs Content-Range rejected
    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/range-bad-206"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only)
                .with_range(range, RangeFallbackPolicy::AcceptFullBody),
            h,
        )
        .unwrap();
    let err = recv_patience(&rx, "bad 206 range").expect_err("must fail mismatch");
    assert!(matches!(err, NetError::Range(_)), "got {err:?}");

    rig.shutdown_and_verify();
}

// ---------------------------------------------------------------------------
// Mid-Flight Cancellation, Demand-Driven Sources, Custom ErrorReplyFormatter, Refusal
// ---------------------------------------------------------------------------

#[test]
fn mid_flight_cancel_aborts_stream_and_evicts_dirty_h1_socket() {
    let svc = ClientTestService::default();
    let (opened_tx, opened_rx) = mpsc::channel();
    *svc.inner.parked_opened.lock().unwrap() = Some(opened_tx);

    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, svc.clone())],
        ClientConfig::default(),
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    let (handler, first_rx, done_rx) = CollectHandler::with_piece_channel();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/parked-stream"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let cancel = rig
        .client
        .server_stream(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            handler,
        )
        .unwrap();

    recv_patience(&opened_rx, "parked stream opened");
    let first = recv_patience(&first_rx, "parked stream first piece");
    assert_eq!(first, b"held:");

    // Cancel mid-stream!
    cancel.cancel();
    let err = recv_patience(&done_rx, "canceled stream error").expect_err("must cancel");
    assert!(matches!(err, NetError::Canceled), "got {err:?}");
    assert_eq!(rig.client.counters().calls_canceled(), 1);

    // Subsequent clean request MUST NOT reuse the canceled/dirty H1 socket.
    let (h2, rx2) = CollectHandler::pair();
    let req2 = RequestHead::new(Method::Get, Piece::from_static(b"/echo"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c2 = rig
        .client
        .unary(
            req2,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h2,
        )
        .unwrap();
    let r2 = recv_patience(&rx2, "post-cancel request").expect("post-cancel ok");
    assert_eq!(r2.status, 200);
    assert_eq!(rig.client.counters().connections_opened(), 2);
    assert_eq!(rig.client.counters().connections_reused(), 0);

    // Release parked sender before shutdown so server drains cleanly.
    svc.inner.parked_senders.lock().unwrap().clear();
    rig.shutdown_and_verify();
}

#[test]
fn bidi_stream_source_delivers_events_via_lattice_source_pull() {
    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        ClientConfig::default(),
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    let req = RequestHead::new(Method::Post, Piece::from_static(b"/bidi"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let (stream, source) = rig
        .client
        .bidi_stream_source(
            req,
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
        )
        .expect("bidi_stream_source accepted");

    let cancel_after_complete = stream.cancel_handle();
    assert!(!cancel_after_complete.is_canceled());
    stream
        .send_pieces(PieceChain::single(Piece::from_static(b"pull-me")))
        .unwrap();
    stream.complete().unwrap();

    // Pull events deterministically from `ClientResponseSource` (`LatticeSource::pull`).
    let mut got_head = false;
    let mut body = Vec::new();
    let mut got_complete = false;
    let deadline = std::time::Instant::now() + PATIENCE;
    while !got_complete {
        assert!(
            std::time::Instant::now() < deadline,
            "timed out pulling ClientResponseSource frames"
        );
        let pulled = source.pull(
            &mut |frame| {
                let mut typed = frame
                    .downcast::<ClientResponseFrame>()
                    .expect("ClientResponseFrame");
                match typed.take_event().expect("event present") {
                    ClientResponseEvent::Head { head, .. } => {
                        assert_eq!(head.status, 200);
                        got_head = true;
                    }
                    ClientResponseEvent::Pieces(pieces) => {
                        body.extend_from_slice(&chain_to_vec(&pieces));
                    }
                    ClientResponseEvent::Complete { .. } => {
                        got_complete = true;
                    }
                    ClientResponseEvent::Error(err) => panic!("unexpected error: {err}"),
                    ClientResponseEvent::InterimHead(_) => {}
                }
            },
            &mut |_| false,
            16,
        );
        if pulled == 0 {
            thread::yield_now();
        }
    }
    assert!(got_head);
    assert_eq!(body, b"PULL-ME");

    rig.shutdown_and_verify();
}

/// A client stream's state: counts the frames that reach it and reports once when dropped.
struct CallProbe {
    frames: usize,
    dropped: mpsc::Sender<usize>,
}

impl Drop for CallProbe {
    fn drop(&mut self) {
        let _ = self.dropped.send(self.frames);
    }
}

#[test]
fn client_stream_state_reaches_each_frame_and_is_dropped_once_after_the_call() {
    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        ClientConfig::default(),
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();
    let (dropped_tx, dropped_rx) = mpsc::channel();

    let req = RequestHead::new(Method::Post, Piece::from_static(b"/bidi"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let (stream, source) = rig
        .client
        .bidi_stream_source_with_state(
            req,
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            StreamState::new(CallProbe {
                frames: 0,
                dropped: dropped_tx,
            }),
        )
        .expect("bidi_stream_source_with_state accepted");
    #[cfg(any(target_os = "linux", target_os = "android"))]
    let info = stream.conn_info().expect("a bidi stream has a readout");
    stream
        .send_pieces(PieceChain::single(Piece::from_static(b"state")))
        .unwrap();

    // The kernel readout exists on Linux and Android only.
    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        // The request is still open, so the call stays on its connection while the readout is taken.
        let deadline = std::time::Instant::now() + PATIENCE;
        while info.request().is_err() {
            assert!(
                std::time::Instant::now() < deadline,
                "the call never reached a connection"
            );
            thread::yield_now();
        }
        let sample = loop {
            if let Some(sample) = info.latest() {
                break sample;
            }
            assert!(
                std::time::Instant::now() < deadline,
                "the connection never published its readout"
            );
            thread::yield_now();
        };
        assert_eq!(sample.sequence, 1, "one request, one sample");
    }
    stream.complete().unwrap();

    let mut frames = 0;
    let mut got_complete = false;
    let deadline = std::time::Instant::now() + PATIENCE;
    while !got_complete {
        assert!(
            std::time::Instant::now() < deadline,
            "timed out pulling ClientResponseSource frames"
        );
        let pulled = source.pull(
            &mut |frame| {
                let mut typed = frame
                    .downcast::<ClientResponseFrame>()
                    .expect("ClientResponseFrame");
                typed
                    .with_state::<CallProbe, _>(|probe| probe.frames += 1)
                    .expect("the call's state reaches its frame");
                frames += 1;
                if let ClientResponseEvent::Complete { .. } = typed.take_event().expect("event") {
                    got_complete = true;
                }
            },
            &mut |_| false,
            16,
        );
        if pulled == 0 {
            thread::yield_now();
        }
    }
    assert!(frames >= 2, "head and completion are separate frames");
    assert_eq!(
        recv_patience(&dropped_rx, "the call's state dropped"),
        frames,
        "every frame ran against the one state"
    );

    drop(source);
    rig.shutdown_and_verify();
    assert!(
        dropped_rx.try_recv().is_err(),
        "the state was dropped more than once"
    );
}

#[test]
fn client_receives_custom_server_error_reply_formatter_json_body() {
    let h1 = H1Limits {
        max_body_bytes: 8,
        ..H1Limits::default()
    };
    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        h1,
        error_formatter: Arc::new(JsonErrorFormatter),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        ClientConfig::default(),
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    let (h, rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Post, Piece::from_static(b"/echo"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let big_body = PieceChain::single(Piece::from_static(b"this-exceeds-8-bytes"));
    let _c = rig
        .client
        .unary(
            req,
            big_body,
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h,
        )
        .unwrap();

    let resp = recv_patience(&rx, "413 custom error reply").expect("413 delivered");
    assert_eq!(resp.status, 413);
    assert_eq!(
        resp.headers
            .get_known(KnownHeader::ContentType)
            .map(HeaderValue::as_str),
        Some("application/json")
    );
    assert_eq!(resp.body, b"{\"status\":413}");

    rig.shutdown_and_verify();
}

#[test]
fn stopped_client_refuses_calls_returning_caller_inputs_untouched() {
    let rig = Rig::start(
        vec![],
        ClientConfig {
            pool: PoolConfig::default(),
            ..ClientConfig::default()
        },
        Clock::wall(),
    );

    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.client.stop(stopped_frame);
    recv_patience(&stopped_rx, "client stopped");
    assert!(rig.client.is_stopped());

    let (h, _rx) = CollectHandler::pair();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/untouched"));
    let body = PieceChain::single(Piece::from_static(b"keep-me"));
    let refused = rig
        .client
        .unary(req.clone(), body.clone(), CallOptions::default(), h)
        .expect_err("stopped client must refuse");
    assert_eq!(refused.reason, RefuseReason::Closed);
    let (returned_req, returned_body, _, _) = refused.into_payload();
    assert_eq!(returned_req, req);
    assert_eq!(returned_body, body);

    assert_eq!(rig.io.pending(), 0);
    drop(rig.client);
    rig.io.complete_gracefully();
    rig.lattice.close().wait();
}

#[test]
fn client_resolves_hostname_via_owned_async_dns_resolver_and_shuts_down_cleanly() {
    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let mut dns_cfg = DnsResolverConfig::default();
    dns_cfg.static_hosts.insert(
        "service.internal".to_owned(),
        vec![IpAddr::V4(Ipv4Addr::LOCALHOST)],
    );
    let cli_cfg = ClientConfig {
        dns_config: Some(dns_cfg),
        ..ClientConfig::default()
    };

    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        cli_cfg,
        Clock::wall(),
    );
    let port = rig.servers[0].tcp_addr().unwrap().port();

    let (h, rx) = CollectHandler::pair();
    let authority_str = format!("service.internal:{port}");
    let req = RequestHead::new(Method::Post, Piece::from_static(b"/echo"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse(Piece::from(authority_str.into_bytes())).unwrap());
    let _c = rig
        .client
        .unary(
            req,
            PieceChain::single(Piece::from_static(b"via-dns")),
            CallOptions::default().with_alpn(AlpnPreference::Http1Only),
            h,
        )
        .unwrap();

    let resp = recv_patience(&rx, "dns-resolved response").expect("dns call ok");
    assert_eq!(resp.status, 200);
    assert_eq!(resp.body, b"via-dns");

    rig.shutdown_and_verify();
}

struct TestDownstreamReceiver {
    tx: mpsc::Sender<FrameBox>,
    done_tx: mpsc::Sender<()>,
    completed: AtomicUsize,
}

impl TestDownstreamReceiver {
    fn pair() -> (Arc<Self>, mpsc::Receiver<FrameBox>, mpsc::Receiver<()>) {
        let (tx, rx) = mpsc::channel();
        let (done_tx, done_rx) = mpsc::channel();
        (
            Arc::new(Self {
                tx,
                done_tx,
                completed: AtomicUsize::new(0),
            }),
            rx,
            done_rx,
        )
    }
}

impl LatticeTerminal for TestDownstreamReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for TestDownstreamReceiver {
    fn push(&self, frame: FrameBox) {
        let _ = self.tx.send(frame);
    }

    fn on_complete(&self) {
        self.completed.fetch_add(1, Ordering::AcqRel);
        let _ = self.done_tx.send(());
    }

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn client_response_source_delivers_all_events_via_lattice_downstream_after_completion() {
    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, ClientTestService::default())],
        ClientConfig::default(),
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    let req = RequestHead::new(Method::Post, Piece::from_static(b"/bidi"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let (stream, source) = rig
        .client
        .bidi_stream_source(
            req,
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
        )
        .expect("bidi_stream_source accepted");

    stream
        .send_pieces(PieceChain::single(Piece::from_static(
            b"drain-after-finish",
        )))
        .unwrap();
    stream.complete().unwrap();

    // Wait deterministically until the HTTP exchange itself has completed on the client side
    // BEFORE attaching a downstream `LatticeReceiver` or issuing `request(demand)`.
    let deadline = std::time::Instant::now() + PATIENCE;
    while rig.client.counters().calls_completed() < 1 {
        assert!(
            std::time::Instant::now() < deadline,
            "timed out waiting for server response before downstream attach"
        );
        thread::yield_now();
    }
    assert!(
        !source.is_complete(),
        "source must not mark downstream complete while queued response frames remain"
    );

    let (receiver, frame_rx, done_rx) = TestDownstreamReceiver::pair();
    source.clone().add_downstream(receiver.clone());
    assert_eq!(receiver.completed.load(Ordering::Acquire), 0);

    // Issue incremental demand via `LatticeSource::request` and verify every event arrives in
    // order, followed by exactly one `on_complete` once drained.
    let mut got_head = false;
    let mut body = Vec::new();
    let mut got_complete = false;
    while !got_complete {
        source.request(1);
        let frame = recv_patience(&frame_rx, "downstream ClientResponseFrame");
        let mut typed = frame
            .downcast::<ClientResponseFrame>()
            .expect("ClientResponseFrame");
        match typed.take_event().expect("event present") {
            ClientResponseEvent::Head { head, .. } => {
                assert_eq!(head.status, 200);
                got_head = true;
            }
            ClientResponseEvent::Pieces(pieces) => {
                body.extend_from_slice(&chain_to_vec(&pieces));
            }
            ClientResponseEvent::Complete { .. } => {
                got_complete = true;
            }
            ClientResponseEvent::Error(err) => panic!("unexpected error: {err}"),
            ClientResponseEvent::InterimHead(_) => {}
        }
    }
    recv_patience(&done_rx, "downstream on_complete after drain");
    assert!(got_head);
    assert_eq!(body, b"DRAIN-AFTER-FINISH");
    assert!(source.is_complete());
    assert_eq!(receiver.completed.load(Ordering::Acquire), 1);

    rig.shutdown_and_verify();
}

#[test]
fn client_response_source_small_queue_capacity_backpressures_without_dropping_frames() {
    // Raw loopback HTTP/1.1 chunked server emitting 10 distinct chunks -> 12 events
    // (`Head` + 10 `Pieces` + `Complete`), well above `source_queue_capacity = 2`.
    let listener = TcpListener::bind(loopback_ephemeral()).expect("bind chunked server");
    let addr = listener.local_addr().unwrap();
    let mut expected_body = Vec::new();
    for idx in 0..10u8 {
        expected_body.extend_from_slice(format!("chunk-{idx:02}-payload;").as_bytes());
    }
    let server_thread = thread::spawn(move || {
        let (mut sock, _) = listener.accept().expect("accept");
        let mut req_buf = [0u8; 1024];
        let mut filled = 0usize;
        while filled < req_buf.len() {
            let n = sock.read(&mut req_buf[filled..]).unwrap_or(0);
            if n == 0 {
                break;
            }
            filled += n;
            if req_buf[..filled].windows(4).any(|w| w == b"\r\n\r\n") {
                break;
            }
        }
        sock.write_all(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
            .unwrap();
        for idx in 0..10u8 {
            let payload = format!("chunk-{idx:02}-payload;");
            let chunk = format!("{:x}\r\n{}\r\n", payload.len(), payload);
            sock.write_all(chunk.as_bytes()).unwrap();
            sock.flush().unwrap();
        }
        sock.write_all(b"0\r\n\r\n").unwrap();
        sock.flush().unwrap();
        let _ = sock.shutdown(Shutdown::Write);
    });

    let cli_cfg = ClientConfig {
        source_queue_capacity: 2,
        ..ClientConfig::default()
    };
    let rig = Rig::start(vec![], cli_cfg, Clock::wall());

    let req = RequestHead::new(Method::Post, Piece::from_static(b"/chunks"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let (stream, source) = rig
        .client
        .bidi_stream_source(
            req,
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
        )
        .expect("bidi_stream_source accepted");
    stream.complete().unwrap();

    let (receiver, frame_rx, done_rx) = TestDownstreamReceiver::pair();
    source.clone().add_downstream(receiver.clone());

    let mut got_head = false;
    let mut body = Vec::new();
    let mut got_complete = false;
    while !got_complete {
        source.request(1);
        let frame = recv_patience(&frame_rx, "small-cap ClientResponseFrame");
        let mut typed = frame
            .downcast::<ClientResponseFrame>()
            .expect("ClientResponseFrame");
        match typed.take_event().expect("event present") {
            ClientResponseEvent::Head { head, .. } => {
                assert_eq!(head.status, 200);
                got_head = true;
            }
            ClientResponseEvent::Pieces(pieces) => {
                body.extend_from_slice(&chain_to_vec(&pieces));
            }
            ClientResponseEvent::Complete { .. } => {
                got_complete = true;
            }
            ClientResponseEvent::Error(err) => panic!("unexpected error: {err}"),
            ClientResponseEvent::InterimHead(_) => {}
        }
    }
    recv_patience(&done_rx, "small-cap downstream on_complete");
    assert!(got_head);
    assert_eq!(body, expected_body);
    assert!(source.is_complete());
    assert_eq!(receiver.completed.load(Ordering::Acquire), 1);

    server_thread.join().unwrap();
    rig.shutdown_and_verify();
}

#[test]
fn client_stop_then_drop_with_in_flight_call_delivers_error_and_stop_waiter() {
    let svc = ClientTestService::default();
    let (opened_tx, opened_rx) = mpsc::channel();
    *svc.inner.parked_opened.lock().unwrap() = Some(opened_tx);

    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, svc.clone())],
        ClientConfig::default(),
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    let (handler, first_rx, done_rx) = CollectHandler::with_piece_channel();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/parked-stream"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _cancel = rig
        .client
        .server_stream(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            handler,
        )
        .unwrap();

    recv_patience(&opened_rx, "parked stream opened");
    let first = recv_patience(&first_rx, "parked stream first piece");
    assert_eq!(first, b"held:");

    // Pattern shown in README: `client.stop(done); drop(client);` while a call is in flight.
    let (stopped_frame, stopped_rx) = SignalFrame::pair();
    rig.client.stop(stopped_frame);
    drop(rig.client);

    let err = recv_patience(&done_rx, "in-flight call stopped error").expect_err("must stop");
    assert!(
        matches!(err, NetError::ClientStopped),
        "expected NetError::ClientStopped, got {err:?}"
    );
    recv_patience(&stopped_rx, "client stop waiter after drop");

    // Shut down server and lattice cleanly.
    svc.inner.parked_senders.lock().unwrap().clear();
    for server in &rig.servers {
        let (srv_done, srv_rx) = SignalFrame::pair();
        server.stop_now(srv_done);
        recv_patience(&srv_rx, "server stopped");
    }
    assert_eq!(rig.io.pending(), 0);
    rig.io.complete_gracefully();
    rig.lattice.close().wait();
}

#[test]
fn client_repeated_stop_after_completion_delivers_second_waiter_immediately() {
    let rig = Rig::start(vec![], ClientConfig::default(), Clock::wall());

    let (done1, rx1) = SignalFrame::pair();
    rig.client.stop(done1);
    recv_patience(&rx1, "first stop waiter");
    assert!(rig.client.is_stopped());

    // Calling `stop` a second time AFTER the client actor and station already completed must still
    // deliver the waiter frame immediately without hanging.
    let (done2, rx2) = SignalFrame::pair();
    rig.client.stop(done2);
    recv_patience(&rx2, "second stop waiter after completion");

    let (done3, rx3) = SignalFrame::pair();
    rig.client.stop(done3);
    recv_patience(&rx3, "third stop waiter after completion");

    assert_eq!(rig.io.pending(), 0);
    drop(rig.client);
    rig.io.complete_gracefully();
    rig.lattice.close().wait();
}

#[test]
fn parallel_h1_connections_progress_concurrently_on_separate_sources() {
    let svc = ClientTestService::default();
    let (opened_tx, opened_rx) = mpsc::channel();
    *svc.inner.parked_opened.lock().unwrap() = Some(opened_tx);

    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, svc.clone())],
        ClientConfig::default(),
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    // Hold connection #1 open on a parked server stream.
    let (parked_handler, first_rx, parked_done_rx) = CollectHandler::with_piece_channel();
    let parked_req = RequestHead::new(Method::Get, Piece::from_static(b"/parked-stream"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _parked_cancel = rig
        .client
        .server_stream(
            parked_req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            parked_handler,
        )
        .unwrap();
    recv_patience(&opened_rx, "parked stream opened");
    assert_eq!(recv_patience(&first_rx, "parked first chunk"), b"held:");

    // Launch 6 concurrent unary requests across independent per-connection `ClientConnSource`s
    // while connection #1 remains parked.
    let mut rxs = Vec::new();
    for i in 0..6u8 {
        let (h, rx) = CollectHandler::pair();
        let body = format!("parallel-{i}");
        let req = RequestHead::new(Method::Post, Piece::from_static(b"/echo"))
            .with_scheme(Scheme::Http)
            .with_authority(Authority::parse_static("localhost").unwrap());
        let _c = rig
            .client
            .unary(
                req,
                PieceChain::single(Piece::from(body.as_bytes().to_vec())),
                CallOptions::default()
                    .with_explicit_addr(addr)
                    .with_alpn(AlpnPreference::Http1Only),
                h,
            )
            .unwrap();
        rxs.push((body, rx));
    }
    for (expected, rx) in rxs {
        let resp = recv_patience(&rx, "parallel unary response").expect("ok");
        assert_eq!(resp.status, 200);
        assert_eq!(resp.body, expected.as_bytes());
    }
    assert!(
        rig.client.counters().connections_opened() >= 2,
        "parallel calls must open independent connections alongside parked stream"
    );

    // Release parked stream cleanly.
    let senders = std::mem::take(&mut *svc.inner.parked_senders.lock().unwrap());
    for sender in senders {
        let _ = sender.send_pieces(PieceChain::single(Piece::from_static(b"done")));
        let _ = sender.complete();
    }
    let parked = recv_patience(&parked_done_rx, "parked stream completed").expect("ok");
    assert_eq!(parked.body, b"held:done");

    rig.shutdown_and_verify();
}

#[test]
fn stale_idle_h1_connection_transparently_retries_non_idempotent_post() {
    let listener = TcpListener::bind(loopback_ephemeral()).expect("bind stale-idle server");
    let addr = listener.local_addr().unwrap();
    let (close_first_tx, close_first_rx) = mpsc::channel::<()>();
    let (first_closed_tx, first_closed_rx) = mpsc::channel::<()>();

    let server_thread = thread::spawn(move || {
        // Connection 1: serve GET /warm with keep-alive, then close the socket while idle.
        let (mut s1, _) = listener.accept().expect("accept conn 1");
        let mut buf = [0u8; 1024];
        let mut filled = 0usize;
        while filled < buf.len() {
            let n = s1.read(&mut buf[filled..]).unwrap_or(0);
            if n == 0 {
                break;
            }
            filled += n;
            if buf[..filled].windows(4).any(|w| w == b"\r\n\r\n") {
                break;
            }
        }
        s1.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\nConnection: keep-alive\r\n\r\nwarm")
            .unwrap();
        s1.flush().unwrap();

        recv_patience(&close_first_rx, "wait to close idle conn 1");
        drop(s1);
        let _ = first_closed_tx.send(());

        // Connection 2: receive the non-idempotent POST seamlessly on a fresh TCP connection.
        let (mut s2, _) = listener.accept().expect("accept conn 2");
        let mut req2 = Vec::new();
        let mut chunk = [0u8; 1024];
        loop {
            let n = s2.read(&mut chunk).unwrap_or(0);
            if n == 0 {
                break;
            }
            req2.extend_from_slice(&chunk[..n]);
            if req2.windows(7).any(|w| w == b"payload") {
                break;
            }
        }
        assert!(req2.starts_with(b"POST /write HTTP/1.1\r\n"));
        s2.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 7\r\nConnection: close\r\n\r\nwritten")
            .unwrap();
        s2.flush().unwrap();
    });

    // NoRetryPolicy: verifies stale idle handling works transparently even for POST with no retry policy.
    let rig = Rig::start(vec![], ClientConfig::default(), Clock::wall());

    let (h1, rx1) = CollectHandler::pair();
    let warm_req = RequestHead::new(Method::Get, Piece::from_static(b"/warm"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c1 = rig
        .client
        .unary(
            warm_req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h1,
        )
        .unwrap();
    let r1 = recv_patience(&rx1, "warm GET response").expect("warm ok");
    assert_eq!(r1.body, b"warm");

    // Signal server to close the idle keep-alive socket and wait until AsyncIo observes EOF on
    // the idle watch recv (zero in-flight ops), then issue a non-idempotent POST with NoRetryPolicy.
    let _ = close_first_tx.send(());
    recv_patience(&first_closed_rx, "idle conn 1 closed");
    let wait_deadline = Instant::now() + PATIENCE;
    while rig.io.pending() > 0 {
        assert!(
            Instant::now() < wait_deadline,
            "idle watch recv never observed peer EOF"
        );
        thread::yield_now();
    }

    let (h2, rx2) = CollectHandler::pair();
    let post_req = RequestHead::new(Method::Post, Piece::from_static(b"/write"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c2 = rig
        .client
        .unary(
            post_req,
            PieceChain::single(Piece::from_static(b"payload")),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h2,
        )
        .unwrap();
    let r2 = recv_patience(&rx2, "POST response on fresh conn").expect("POST must succeed");
    assert_eq!(r2.status, 200);
    assert_eq!(r2.body, b"written");
    assert_eq!(rig.client.counters().connections_opened(), 2);
    assert_eq!(rig.client.counters().retries_attempted(), 0);

    server_thread.join().unwrap();
    rig.shutdown_and_verify();
}

#[test]
fn cancel_handle_on_cancel_waiter_fires_through_client_stop_source() {
    let svc = ClientTestService::default();
    let (opened_tx, opened_rx) = mpsc::channel();
    *svc.inner.parked_opened.lock().unwrap() = Some(opened_tx);

    let srv_cfg = HttpServerConfig {
        tcp_bind: Some(loopback_ephemeral()),
        ..HttpServerConfig::default()
    };
    let rig = Rig::start(
        vec![(srv_cfg, svc.clone())],
        ClientConfig::default(),
        Clock::wall(),
    );
    let addr = rig.servers[0].tcp_addr().unwrap();

    let (handler, first_rx, done_rx) = CollectHandler::with_piece_channel();
    let req = RequestHead::new(Method::Get, Piece::from_static(b"/parked-stream"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let cancel = rig
        .client
        .server_stream(
            req,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            handler,
        )
        .unwrap();
    recv_patience(&opened_rx, "parked stream opened");
    assert_eq!(recv_patience(&first_rx, "parked first chunk"), b"held:");

    let (cancel_frame, cancel_rx) = SignalFrame::pair();
    assert!(cancel.on_cancel(cancel_frame).is_ok());
    cancel.cancel();

    recv_patience(&cancel_rx, "CancelHandle::on_cancel frame fired");
    let err = recv_patience(&done_rx, "canceled error").expect_err("must cancel");
    assert!(matches!(err, NetError::Canceled), "got {err:?}");

    svc.inner.parked_senders.lock().unwrap().clear();
    rig.shutdown_and_verify();
}

#[test]
fn client_response_source_drains_pending_frames_after_h1_connection_close() {
    let listener = TcpListener::bind(loopback_ephemeral()).expect("bind close-after-send server");
    let addr = listener.local_addr().unwrap();
    let (server_closed_tx, server_closed_rx) = mpsc::channel::<()>();

    let server_thread = thread::spawn(move || {
        let (mut sock, _) = listener.accept().expect("accept");
        let mut req_buf = [0u8; 1024];
        let mut filled = 0usize;
        while filled < req_buf.len() {
            let n = sock.read(&mut req_buf[filled..]).unwrap_or(0);
            if n == 0 {
                break;
            }
            filled += n;
            if req_buf[..filled].windows(4).any(|w| w == b"\r\n\r\n") {
                break;
            }
        }
        // Single response with Connection: close and small chunks; server immediately closes socket
        // while ClientResponseSource (capacity = 1) still holds buffered frames in `pending`.
        sock.write_all(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n\
              3\r\naaa\r\n3\r\nbbb\r\n3\r\nccc\r\n0\r\n\r\n",
        )
        .unwrap();
        sock.flush().unwrap();
        drop(sock);
        let _ = server_closed_tx.send(());
    });

    let cli_cfg = ClientConfig {
        source_queue_capacity: 1,
        ..ClientConfig::default()
    };
    let rig = Rig::start(vec![], cli_cfg, Clock::wall());

    let req = RequestHead::new(Method::Post, Piece::from_static(b"/close-drain"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let (stream, source) = rig
        .client
        .bidi_stream_source(
            req,
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
        )
        .expect("bidi_stream_source accepted");
    assert!(stream.complete().is_ok());

    // Wait until the server has completely closed the TCP socket before attaching downstream.
    recv_patience(&server_closed_rx, "server closed TCP socket");

    let (receiver, frame_rx, complete_rx) = TestDownstreamReceiver::pair();
    Arc::clone(&source).add_downstream(receiver);

    let mut body = Vec::new();
    let mut saw_head = false;
    let mut saw_complete = false;
    for _ in 0..64 {
        source.request(1);
        let mut frame = recv_patience(&frame_rx, "post-close ClientResponseFrame");
        let resp = frame
            .downcast_mut::<ClientResponseFrame>()
            .expect("ClientResponseFrame");
        match resp.take_event().expect("event") {
            ClientResponseEvent::Head { head, .. } => {
                assert_eq!(head.status, 200);
                saw_head = true;
            }
            ClientResponseEvent::Pieces(pieces) => {
                body.extend_from_slice(&chain_to_vec(&pieces));
            }
            ClientResponseEvent::Complete { .. } => {
                saw_complete = true;
                break;
            }
            other => panic!("unexpected event: {other:?}"),
        }
    }
    assert!(saw_head);
    assert!(saw_complete);
    assert_eq!(body, b"aaabbbccc");
    recv_patience(&complete_rx, "ClientResponseSource completed after handoff");
    assert!(source.is_complete());

    server_thread.join().unwrap();
    rig.shutdown_and_verify();
}

#[test]
fn reused_h1_connection_enforces_read_timeout_with_step_clock() {
    let listener = TcpListener::bind(loopback_ephemeral()).expect("bind hang-on-second server");
    let addr = listener.local_addr().unwrap();
    let (second_req_tx, second_req_rx) = mpsc::channel::<()>();
    let (release_server_tx, release_server_rx) = mpsc::channel::<()>();

    let server_thread = thread::spawn(move || {
        let (mut sock, _) = listener.accept().expect("accept keep-alive conn");
        let _ = sock.set_read_timeout(Some(PATIENCE));
        let mut buf = [0u8; 1024];

        // Request 1: read headers and reply with keep-alive 200 OK.
        let mut filled = 0usize;
        while filled < buf.len() {
            let n = sock.read(&mut buf[filled..]).unwrap_or(0);
            if n == 0 {
                break;
            }
            filled += n;
            if buf[..filled].windows(4).any(|w| w == b"\r\n\r\n") {
                break;
            }
        }
        assert!(buf[..filled].starts_with(b"GET /first HTTP/1.1\r\n"));
        sock.write_all(
            b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nConnection: keep-alive\r\n\r\nfirst",
        )
        .unwrap();
        sock.flush().unwrap();

        // Request 2 on the SAME reused TCP socket: read headers, notify test, then hang without
        // writing any response until the test finishes.
        let mut req2 = Vec::new();
        loop {
            let n = sock.read(&mut buf).unwrap_or(0);
            if n == 0 {
                break;
            }
            req2.extend_from_slice(&buf[..n]);
            if req2.windows(4).any(|w| w == b"\r\n\r\n") {
                break;
            }
        }
        assert!(req2.starts_with(b"GET /second HTTP/1.1\r\n"));
        let _ = second_req_tx.send(());
        let _ = release_server_rx.recv_timeout(PATIENCE);
    });

    const READ_TIMEOUT: Duration = Duration::from_secs(5);
    let clock = StepClock::new();
    let cli_cfg = ClientConfig {
        read_timeout: Some(READ_TIMEOUT),
        ..ClientConfig::default()
    };
    let rig = Rig::start(vec![], cli_cfg, Clock::stepped(Arc::clone(&clock)));

    // 1. Warm the keep-alive H1 connection.
    let (h1, rx1) = CollectHandler::pair();
    let req1 = RequestHead::new(Method::Get, Piece::from_static(b"/first"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c1 = rig
        .client
        .unary(
            req1,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h1,
        )
        .unwrap();
    let r1 = recv_patience(&rx1, "first GET response").expect("first ok");
    assert_eq!(r1.body, b"first");

    // Advance the stepped clock past READ_TIMEOUT while idle to prove the idle connection has
    // no stale read_timeout armed.
    clock.advance_by(READ_TIMEOUT + Duration::from_secs(1));

    // 2. Dispatch a second request on the SAME reused connection; server reads it and hangs.
    let (h2, rx2) = CollectHandler::pair();
    let req2 = RequestHead::new(Method::Get, Piece::from_static(b"/second"))
        .with_scheme(Scheme::Http)
        .with_authority(Authority::parse_static("localhost").unwrap());
    let _c2 = rig
        .client
        .unary(
            req2,
            PieceChain::empty(),
            CallOptions::default()
                .with_explicit_addr(addr)
                .with_alpn(AlpnPreference::Http1Only),
            h2,
        )
        .unwrap();
    recv_patience(
        &second_req_rx,
        "server received second request on reused conn",
    );
    assert_eq!(rig.client.counters().connections_opened(), 1);
    assert_eq!(rig.client.counters().connections_reused(), 1);

    // Advance just short of READ_TIMEOUT -> must not fire early.
    clock.advance_by(READ_TIMEOUT - Duration::from_millis(1));
    assert!(rx2.try_recv().is_err(), "read_timeout fired early");

    // Cross READ_TIMEOUT -> reused H1 connection must deterministically time out.
    clock.advance_by(Duration::from_millis(1));
    let err = recv_patience(&rx2, "second request read_timeout").expect_err("must time out");
    assert!(
        matches!(err, NetError::TimedOut(CallStage::ReceiveHead)),
        "expected TimedOut(ReceiveHead), got {err:?}"
    );

    let _ = release_server_tx.send(());
    server_thread.join().unwrap();
    rig.shutdown_and_verify();
}

#[test]
fn stop_with_queued_pool_waiters_fails_waiters_without_opening_extra_conns() {
    let listener = TcpListener::bind(loopback_ephemeral()).expect("bind single-slot server");
    let addr = listener.local_addr().unwrap();
    listener.set_nonblocking(false).unwrap();
    let accepts = Arc::new(AtomicUsize::new(0));
    let accepts_srv = Arc::clone(&accepts);
    let (first_req_tx, first_req_rx) = mpsc::channel::<()>();
    let (release_tx, release_rx) = mpsc::channel::<()>();

    let server_thread = thread::spawn(move || {
        let (mut sock, _) = listener.accept().expect("accept single conn");
        accepts_srv.fetch_add(1, Ordering::AcqRel);
        let _ = sock.set_read_timeout(Some(PATIENCE));
        let mut buf = [0u8; 1024];
        let mut filled = 0usize;
        while filled < buf.len() {
            let n = sock.read(&mut buf[filled..]).unwrap_or(0);
            if n == 0 {
                break;
            }
            filled += n;
            if buf[..filled].windows(4).any(|w| w == b"\r\n\r\n") {
                break;
            }
        }
        let _ = first_req_tx.send(());
        let _ = release_rx.recv_timeout(PATIENCE);
    });

    let cli_cfg = ClientConfig {
        pool: PoolConfig {
            max_connections_per_origin: 1,
            max_idle_per_origin: 1,
            max_total_connections: 1,
            max_total_idle: 1,
            ..PoolConfig::default()
        },
        ..ClientConfig::default()
    };
    let rig = Rig::start(vec![], cli_cfg, Clock::wall());

    // 1. Occupy the single connection slot and wait until request #1 is in flight on the wire.
    let (h1, rx1) = CollectHandler::pair();
    let make_req = |path: &'static [u8]| {
        RequestHead::new(Method::Get, Piece::from_static(path))
            .with_scheme(Scheme::Http)
            .with_authority(Authority::parse_static("localhost").unwrap())
    };
    let opts = CallOptions::default()
        .with_explicit_addr(addr)
        .with_alpn(AlpnPreference::Http1Only);
    let _c1 = rig
        .client
        .unary(make_req(b"/slot1"), PieceChain::empty(), opts.clone(), h1)
        .unwrap();
    recv_patience(&first_req_rx, "first request occupying single pool slot");

    // 2. Enqueue two waiters behind the occupied slot.
    let (h2, rx2) = CollectHandler::pair();
    let (h3, rx3) = CollectHandler::pair();
    let _c2 = rig
        .client
        .unary(make_req(b"/wait1"), PieceChain::empty(), opts.clone(), h2)
        .unwrap();
    let _c3 = rig
        .client
        .unary(make_req(b"/wait2"), PieceChain::empty(), opts, h3)
        .unwrap();

    // 3. Stop the client; all three calls must fail with ClientStopped without opening extra conns.
    let (stop_frame, stop_rx) = SignalFrame::pair();
    rig.client.stop(stop_frame);

    for (label, rx) in [("active call", rx1), ("waiter 1", rx2), ("waiter 2", rx3)] {
        let err = recv_patience(&rx, label).expect_err("must fail with ClientStopped");
        assert!(
            matches!(err, NetError::ClientStopped),
            "{label}: expected ClientStopped, got {err:?}"
        );
    }
    recv_patience(&stop_rx, "client stop completed");
    assert_eq!(accepts.load(Ordering::Acquire), 1);
    assert_eq!(rig.client.counters().connections_opened(), 1);

    let _ = release_tx.send(());
    server_thread.join().unwrap();
    rig.shutdown_and_verify();
}

// ---------------------------------------------------------------------------
// HTTP/2 GOAWAY: a covered stream still receives its response
// ---------------------------------------------------------------------------

#[cfg(feature = "http2")]
mod h2_goaway {
    use super::*;

    /// Opaque payload of the PING the peer sends to learn the client has read what came before.
    const MARK_PING: [u8; 8] = [7; 8];

    /// A scripted HTTP/2 server peer over one accepted socket.
    struct Peer {
        sock: std::net::TcpStream,
        h2: H2Conn,
        seen: Vec<H2Event>,
    }

    impl Peer {
        fn accept(listener: &TcpListener) -> Self {
            let (sock, _) = listener.accept().expect("accept client connection");
            sock.set_read_timeout(Some(PATIENCE)).unwrap();
            let mut peer = Self {
                sock,
                h2: H2Conn::new(H2Role::Server, H2Config::default()).expect("server H2Conn"),
                seen: Vec::new(),
            };
            peer.flush();
            peer
        }

        /// Accepts on a thread so a client that never connects fails the test by name.
        fn accept_within_patience(listener: &TcpListener, what: &str) -> Self {
            let listener = listener.try_clone().unwrap();
            let (tx, rx) = mpsc::channel();
            thread::spawn(move || {
                let _ = tx.send(Self::accept(&listener));
            });
            recv_patience(&rx, what)
        }

        fn flush(&mut self) {
            let mut chain = PieceChain::empty();
            while self.h2.has_pending_write() && self.h2.poll_write(&mut chain, 64 * 1024) > 0 {}
            if !chain.is_empty() {
                self.sock
                    .write_all(&chain_to_vec(&chain))
                    .expect("peer write");
            }
        }

        fn wait_for(&mut self, what: &str, want: impl Fn(&H2Event) -> bool) {
            while !self.seen.iter().any(&want) {
                let mut chunk = [0u8; 4096];
                let n = self
                    .sock
                    .read(&mut chunk)
                    .unwrap_or_else(|e| panic!("peer never saw {what}: {e}"));
                assert_ne!(n, 0, "client closed before the peer saw {what}");
                self.h2
                    .feed(Piece::from(chunk[..n].to_vec()), &mut self.seen)
                    .expect("peer feed");
                self.flush();
            }
        }

        fn read_request(&mut self) {
            self.read_request_on(1);
        }

        fn read_request_on(&mut self, expected_stream_id: u32) {
            self.wait_for("the request HEADERS", |ev| {
                matches!(ev, H2Event::RequestHeaders { stream_id, .. } if *stream_id == expected_stream_id)
            });
        }

        /// Pings and waits for the answer: the client has handled everything sent before it.
        fn sync_with_client(&mut self, opaque: [u8; 8]) {
            self.h2.send_ping(opaque).unwrap();
            self.flush();
            self.wait_for(
                "a PING ack",
                |ev| matches!(ev, H2Event::PingAck { opaque: got } if *got == opaque),
            );
        }

        fn respond(&mut self, body: &[u8]) {
            self.h2
                .send_response(1, &ResponseHead::new(200), false)
                .unwrap();
            self.h2
                .send_data(1, PieceChain::single(Piece::from(body.to_vec())), true)
                .unwrap();
            self.flush();
        }

        /// True when the client closes the socket.
        fn client_closes(&mut self) -> bool {
            let mut chunk = [0u8; 4096];
            loop {
                match self.sock.read(&mut chunk) {
                    Ok(0) => return true,
                    Ok(_) => {}
                    Err(_) => return false,
                }
            }
        }
    }

    fn client_rig() -> Rig {
        Rig::start(vec![], ClientConfig::default(), Clock::wall())
    }

    fn start_call(
        rig: &Rig,
        addr: SocketAddr,
        path: &'static [u8],
    ) -> mpsc::Receiver<Result<CollectedResponse, NetError>> {
        let (handler, rx) = CollectHandler::pair();
        let head = RequestHead::new(Method::Get, Piece::from_static(path))
            .with_scheme(Scheme::Http)
            .with_authority(Authority::parse_static("localhost").unwrap());
        let opts = CallOptions::default()
            .with_explicit_addr(addr)
            .with_alpn(AlpnPreference::Http2Only);
        rig.client
            .unary(head, PieceChain::empty(), opts, handler)
            .unwrap();
        rx
    }

    /// The peer starts a graceful stop (GOAWAY with the maximum id, then a PING), waits until the
    /// client has answered a later PING, and only then sends the response in its own write.
    /// With `final_goaway` it first sends the final GOAWAY covering stream 1 and syncs again.
    /// Returns whether the client closed the connection after the response.
    fn serve_goaway_before_head(listener: TcpListener, final_goaway: bool) -> bool {
        let mut peer = Peer::accept(&listener);
        peer.read_request();
        peer.h2.start_graceful_shutdown();
        peer.flush();
        // The connection sends the final GOAWAY itself once the sentinel PING is answered.
        peer.sync_with_client(MARK_PING);
        if final_goaway {
            peer.h2.finalize_graceful_shutdown();
            peer.sync_with_client([8; 8]);
        }
        peer.respond(b"covered body");
        peer.client_closes()
    }

    fn run_goaway_before_head(final_goaway: bool) {
        let listener = TcpListener::bind(loopback_ephemeral()).unwrap();
        let addr = listener.local_addr().unwrap();
        let peer = thread::spawn(move || serve_goaway_before_head(listener, final_goaway));
        let rig = client_rig();

        let rx = start_call(&rig, addr, b"/covered");
        let resp = recv_patience(&rx, "response of the stream kept alive by GOAWAY")
            .expect("covered stream receives its response");
        assert_eq!(resp.status, 200);
        assert_eq!(resp.body, b"covered body");
        assert!(
            peer.join().unwrap(),
            "client must close the connection once its last covered stream ended"
        );
        assert_eq!(rig.client.counters().connections_opened(), 1);
        rig.shutdown_and_verify();
    }

    #[test]
    fn stream_gets_its_response_when_the_head_follows_a_phase_one_goaway() {
        run_goaway_before_head(false);
    }

    #[test]
    fn stream_gets_its_response_when_the_head_follows_the_final_goaway() {
        run_goaway_before_head(true);
    }

    #[test]
    fn call_started_after_goaway_opens_a_new_connection_and_the_old_stream_still_completes() {
        let listener = TcpListener::bind(loopback_ephemeral()).unwrap();
        let addr = listener.local_addr().unwrap();
        let rig = client_rig();
        let (acked_tx, acked_rx) = mpsc::channel::<()>();
        let (release_tx, release_rx) = mpsc::channel::<()>();

        let rx_first = start_call(&rig, addr, b"/first");
        let mut old_peer = Peer::accept_within_patience(&listener, "the first connection");
        let old_conn = thread::spawn(move || {
            old_peer.read_request();
            old_peer.h2.start_graceful_shutdown();
            old_peer.h2.finalize_graceful_shutdown();
            old_peer.flush();
            old_peer.sync_with_client(MARK_PING);
            acked_tx.send(()).unwrap();
            recv_patience(&release_rx, "release of the first response");
            old_peer.respond(b"first");
        });
        recv_patience(&acked_rx, "the client to answer the PING after GOAWAY");

        let rx_second = start_call(&rig, addr, b"/second");
        let mut new_peer = Peer::accept_within_patience(&listener, "the second connection");
        new_peer.read_request();
        new_peer.respond(b"second");
        let second = recv_patience(&rx_second, "response on the new connection")
            .expect("call started after GOAWAY completes");
        assert_eq!(second.body, b"second");
        assert_eq!(rig.client.counters().connections_opened(), 2);

        release_tx.send(()).unwrap();
        let first = recv_patience(&rx_first, "response of the stream kept alive by GOAWAY")
            .expect("covered stream receives its response");
        assert_eq!(first.body, b"first");
        old_conn.join().unwrap();
        rig.shutdown_and_verify();
    }

    #[test]
    fn eof_before_headers_reports_peer_closed_receive_head() {
        #[derive(Clone)]
        struct CaptureRetry {
            stages: Arc<Mutex<Vec<CallStage>>>,
        }

        impl RetryPolicy for CaptureRetry {
            fn decide(&self, ctx: &RetryContext<'_>) -> RetryDecision {
                if let RetryTrigger::Transport { stage, .. } = ctx.trigger {
                    self.stages.lock().unwrap().push(stage);
                }
                RetryDecision::DoNotRetry
            }
        }

        let listener = TcpListener::bind(loopback_ephemeral()).unwrap();
        let addr = listener.local_addr().unwrap();
        let peer = thread::spawn(move || {
            let mut peer = Peer::accept(&listener);
            peer.read_request();
            peer.h2.start_graceful_shutdown();
            peer.h2.finalize_graceful_shutdown();
            peer.flush();
            peer.sync_with_client(MARK_PING);
            // Close TCP socket without sending response HEADERS for stream 1.
            drop(peer);
        });

        let stages = Arc::new(Mutex::new(Vec::new()));
        let cfg = ClientConfig::with_retry_policy(CaptureRetry {
            stages: Arc::clone(&stages),
        });
        let rig = Rig::start(vec![], cfg, Clock::wall());
        let (handler, rx) = CollectHandler::pair();
        let head = RequestHead::new(Method::Get, Piece::from_static(b"/eof-before-head"))
            .with_scheme(Scheme::Http)
            .with_authority(Authority::parse_static("localhost").unwrap());
        let opts = CallOptions::default()
            .with_explicit_addr(addr)
            .with_alpn(AlpnPreference::Http2Only);
        rig.client
            .unary(head, PieceChain::empty(), opts, handler)
            .unwrap();

        let err = recv_patience(&rx, "EOF before HEADERS result")
            .expect_err("EOF before HEADERS must fail");
        assert!(
            matches!(err, NetError::PeerClosed(CallStage::ReceiveHead)),
            "expected NetError::PeerClosed(CallStage::ReceiveHead), got {err:?}"
        );
        assert_eq!(
            *stages.lock().unwrap(),
            vec![CallStage::ReceiveHead],
            "retry policy must observe CallStage::ReceiveHead on EOF before HEADERS"
        );
        peer.join().unwrap();
        rig.shutdown_and_verify();
    }

    #[test]
    fn eof_after_headers_reports_peer_closed_receive_body() {
        let listener = TcpListener::bind(loopback_ephemeral()).unwrap();
        let addr = listener.local_addr().unwrap();
        let peer = thread::spawn(move || {
            let mut peer = Peer::accept(&listener);
            peer.read_request();
            peer.h2
                .send_response(1, &ResponseHead::new(200), false)
                .unwrap();
            peer.flush();
            peer.sync_with_client(MARK_PING);
            // Close TCP socket after HEADERS (end_stream = false) without finishing body.
            drop(peer);
        });

        let rig = client_rig();
        let rx = start_call(&rig, addr, b"/eof-after-head");
        let err = recv_patience(&rx, "EOF after HEADERS result")
            .expect_err("EOF after HEADERS without END_STREAM must fail");
        assert!(
            matches!(err, NetError::PeerClosed(CallStage::ReceiveBody)),
            "expected NetError::PeerClosed(CallStage::ReceiveBody), got {err:?}"
        );
        peer.join().unwrap();
        rig.shutdown_and_verify();
    }

    #[test]
    fn eof_mixed_streams_reports_receive_body_and_receive_head() {
        let listener = TcpListener::bind(loopback_ephemeral()).unwrap();
        let addr = listener.local_addr().unwrap();
        let rig = client_rig();
        let (head1_delivered_tx, head1_delivered_rx) = mpsc::channel::<()>();

        let rx1 = start_call(&rig, addr, b"/stream-1");
        let mut peer = Peer::accept_within_patience(&listener, "H2 connection for mixed streams");
        let peer_thread = thread::spawn(move || {
            peer.read_request_on(1);
            peer.h2
                .send_response(1, &ResponseHead::new(200), false)
                .unwrap();
            peer.flush();
            peer.sync_with_client(MARK_PING);
            head1_delivered_tx.send(()).unwrap();
            peer.read_request_on(3);
            peer.sync_with_client([9; 8]);
            // Close socket while stream 1 has received HEADERS and stream 3 has not.
            drop(peer);
        });

        recv_patience(&head1_delivered_rx, "stream 1 HEADERS processed by client");
        let rx3 = start_call(&rig, addr, b"/stream-3");

        let err1 = recv_patience(&rx1, "stream 1 EOF error")
            .expect_err("stream 1 must fail on EOF mid-body");
        let err3 = recv_patience(&rx3, "stream 3 EOF error")
            .expect_err("stream 3 must fail on EOF before HEADERS");
        assert_eq!(
            rig.client.counters().connections_opened(),
            1,
            "both streams must share one H2 connection"
        );
        assert!(
            matches!(err1, NetError::PeerClosed(CallStage::ReceiveBody)),
            "stream 1 received HEADERS: expected PeerClosed(ReceiveBody), got {err1:?}"
        );
        assert!(
            matches!(err3, NetError::PeerClosed(CallStage::ReceiveHead)),
            "stream 3 never received HEADERS: expected PeerClosed(ReceiveHead), got {err3:?}"
        );
        peer_thread.join().unwrap();
        rig.shutdown_and_verify();
    }
}

#[test]
fn a_read_timeout_outside_the_startup_clock_range_refuses_client_startup() {
    use euhedral_net::client::ClientConfigError;

    let lattice = start_lattice();
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let config = ClientConfig {
        read_timeout: Some(Duration::MAX),
        ..ClientConfig::default()
    };
    let result = EuhedralHttpClient::<NoRetryPolicy>::start(
        config,
        &lattice,
        &io,
        Clock::stepped(StepClock::new()),
    );
    let Err(err) = result else {
        panic!("out-of-range timeout must refuse startup");
    };
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidInput);
    assert_eq!(
        err.get_ref()
            .and_then(|err| err.downcast_ref::<ClientConfigError>()),
        Some(&ClientConfigError::ReadTimeoutOutOfRange),
    );
    assert_eq!(io.pending(), 0);
    lattice.close().wait();
}

#[cfg(feature = "http3")]
#[test]
fn zero_tracked_h3_streams_refuse_client_startup() {
    use euhedral_net::client::ClientConfigError;
    use euhedral_net::proto::h3::H3ConfigError;

    let lattice = start_lattice();
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let mut config = ClientConfig::default();
    config.h3.max_tracked_streams = Some(0);
    let result = EuhedralHttpClient::<NoRetryPolicy>::start(
        config,
        &lattice,
        &io,
        Clock::stepped(StepClock::new()),
    );
    let Err(err) = result else {
        panic!("zero tracked streams must refuse startup");
    };
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidInput);
    assert_eq!(
        err.get_ref()
            .and_then(|err| err.downcast_ref::<ClientConfigError>()),
        Some(&ClientConfigError::InvalidH3Config(
            H3ConfigError::ZeroMaxTrackedStreams
        )),
    );
    assert_eq!(io.pending(), 0);
    lattice.close().wait();
}
