use std::io;
use std::net::UdpSocket;
use std::sync::OnceLock;
use std::sync::atomic::AtomicU32;

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::QueueIngestSink;
use euhedral_graph::testing::StepClock;
use euhedral_io::UdpRecvMeta;
use quinn_proto::crypto::rustls::QuicClientConfig;
use quinn_proto::{ClientConfig as QuinnClientConfig, EndpointConfig};
use rustls::RootCertStore;
use rustls_pki_types::CertificateDer;

use crate::frame::StreamToken;
use crate::message::{HeaderName, HeaderValue, Method, Scheme};
use crate::piece::Piece;
use crate::proto::h3::H3Config;
use crate::station::timeout_tests::Capture;
use crate::tls::{
    AlpnProtocol, ServerCertSource, TlsOffloadMode, TlsProtocolVersion, TlsServerOptions, provider,
};

use super::super::QueueFrameSink;
use super::super::conn::tests::FailReposter;
use super::*;

#[path = "../support/test_certs.rs"]
mod test_certs;

/// How long the client waits for the server before the test fails; the wait ends at the first datagram.
const PATIENCE: Duration = Duration::from_secs(20);

/// What a classified request posts: the next client datagram, as a stream of clients that never stops would.
struct Repost {
    source: Weak<QuicEndpointSource<Svc>>,
    peer: SocketAddr,
    datagrams: Vec<Vec<u8>>,
}

#[derive(Clone)]
struct Svc {
    repost: Arc<OnceLock<Repost>>,
    classified: Arc<AtomicU32>,
}

impl Svc {
    fn new() -> Self {
        Self {
            repost: Arc::new(OnceLock::new()),
            classified: Arc::new(AtomicU32::new(0)),
        }
    }
}

impl HttpService for Svc {
    fn classify(&self, _head: &RequestHead) -> RouteDecision {
        let seen = self.classified.fetch_add(1, Ordering::Relaxed) as usize;
        if let Some(repost) = self.repost.get()
            && let Some(next) = repost.datagrams.get(seen + 1)
        {
            let source = repost.source.upgrade().expect("source");
            source.post_control(datagram(repost.peer, next));
        }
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
        _responder: &mut ServerResponder,
    ) -> Result<(), FrameError> {
        Ok(())
    }
}

fn datagram(peer: SocketAddr, bytes: &[u8]) -> QuicControl {
    QuicControl::UdpRecvDone(UdpRecvDone {
        buf: IoBuf {
            bytes: bytes.to_vec(),
            filled: bytes.len(),
        },
        result: Ok(UdpRecvMeta {
            peer,
            local_ip: None,
            ecn: None,
            gro_stride: u16::try_from(bytes.len()).expect("one datagram"),
            bytes_received: bytes.len(),
        }),
    })
}

/// A QUIC endpoint source and an HTTP/3 client core. The client's datagrams are posted to the source as
/// received ones; the source's replies come back over a loopback socket.
struct Rig {
    source: Arc<QuicEndpointSource<Svc>>,
    frames: Consumer<FrameBox, Single>,
    clock: Arc<StepClock>,
    service: Svc,
    sock: UdpSocket,
    client: H3EndpointCore,
    handle: ConnectionHandle,
    connected: bool,
    outbox: Vec<Vec<u8>>,
    held: Vec<FrameBox>,
    _io: Arc<AsyncIo>,
}

impl Rig {
    fn connect(config: HttpServerConfig) -> Self {
        let (ca, leaf, key) =
            test_certs::make_test_ca_and_leaf_cert([0x61; 32], [0x62; 32], b"QuicStarveCA");
        let mut tls = TlsServerOptions::new(ServerCertSource::Single {
            certs: vec![leaf, ca.clone()],
            key,
        });
        tls.alpn_protocols = vec![AlpnProtocol::Http3];
        tls.tls_versions = vec![TlsProtocolVersion::Tls13];
        tls.offload = TlsOffloadMode::UserspaceOnly;
        let config = HttpServerConfig {
            quic_tls: Some(Arc::new(
                TlsServerConfig::new_for_quic(tls).expect("build QUIC TlsServerConfig"),
            )),
            ..config
        };

        let io = AsyncIo::open().expect("open AsyncIo");
        let clock = StepClock::new();
        let sink = Arc::new(QueueIngestSink::new());
        let barrier = StopBarrier::new(1, sink.clone());
        let service = Svc::new();
        let (source, server_addr) = QuicEndpointSource::bind_and_start(
            "127.0.0.1:0".parse().expect("loopback"),
            Arc::new(config),
            service.clone(),
            &io,
            Clock::stepped(Arc::clone(&clock)),
            Arc::new(QueueFrameSink(sink)),
            Arc::new(HttpServerCounters::new()),
            barrier,
        )
        .expect("bind the QUIC endpoint");
        // No receive is armed: the rig posts the datagrams itself.
        source.state.enter().closing_udp = true;
        let queue = MpscQueue::<FrameBox>::with_pool(16, 2);
        let frames = queue.consumer();
        source.clone().add_downstream(Arc::new(Capture {
            producer: queue.producer(),
        }));

        let sock = UdpSocket::bind("127.0.0.1:0").expect("bind client udp");
        sock.set_read_timeout(Some(Duration::from_millis(50)))
            .expect("udp read timeout");
        let mut client = H3EndpointCore::new(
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
        let handle = client
            .connect(
                Instant::now(),
                client_config(ca),
                server_addr,
                "localhost",
                &mut events,
                &mut transmits,
            )
            .expect("client connect");
        let mut rig = Self {
            source,
            frames,
            clock,
            service,
            sock,
            client,
            handle,
            connected: false,
            outbox: Vec::new(),
            held: Vec::new(),
            _io: io,
        };
        rig.take(&mut events, &mut transmits);
        rig.handshake();
        rig
    }

    fn peer(&self) -> SocketAddr {
        self.sock.local_addr().expect("client address")
    }

    /// Keeps the client's datagrams for posting and notes whether it connected.
    fn take(&mut self, events: &mut Vec<H3EndpointEvent>, transmits: &mut Vec<H3Transmit>) {
        for event in events.drain(..) {
            if matches!(event, H3EndpointEvent::Connected { .. }) {
                self.connected = true;
            }
        }
        for tx in transmits.drain(..) {
            let stride = tx
                .segment_size
                .filter(|&s| s > 0)
                .unwrap_or(tx.payload.len());
            self.outbox
                .extend(tx.payload.chunks(stride.max(1)).map(<[u8]>::to_vec));
        }
    }

    /// One visit of the source: the key it pushes runs once, and the frames the visit produced are kept.
    fn visit(&mut self) {
        self.source.request(1);
        let key = self.frames.poll().expect("the visit pushed no key");
        DefaultExecutor::new().run(key);
        while let Some(frame) = self.frames.poll() {
            self.held.push(frame);
        }
    }

    fn post_outbox(&mut self) -> usize {
        let peer = self.peer();
        let posted = self.outbox.len();
        for bytes in self.outbox.drain(..) {
            self.source.post_control(datagram(peer, &bytes));
        }
        posted
    }

    fn recv_one(&mut self) {
        let deadline = Instant::now() + PATIENCE;
        let mut buf = vec![0u8; 64 * 1024];
        let (n, peer) = loop {
            match self.sock.recv_from(&mut buf) {
                Ok(got) => break got,
                Err(err)
                    if matches!(
                        err.kind(),
                        io::ErrorKind::WouldBlock
                            | io::ErrorKind::TimedOut
                            | io::ErrorKind::Interrupted
                    ) =>
                {
                    assert!(Instant::now() < deadline, "the server never answered");
                }
                Err(err) => panic!("client udp recv failed: {err}"),
            }
        };
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.client.handle_datagram(
            Instant::now(),
            peer,
            None,
            None,
            BytesMut::from(&buf[..n]),
            &mut events,
            &mut transmits,
        );
        self.take(&mut events, &mut transmits);
    }

    fn handshake(&mut self) {
        for _ in 0..64 {
            if self.post_outbox() > 0 {
                self.visit();
            }
            if self.connected {
                return;
            }
            self.recv_one();
        }
        panic!("the client never connected");
    }

    /// Opens a request on the client and returns the one datagram that carries it.
    fn request(&mut self, path: &str) -> Vec<u8> {
        let mut head = RequestHead::new(
            Method::Get,
            Piece::from_bytes(Bytes::copy_from_slice(path.as_bytes())),
        )
        .with_version(Version::Http3)
        .with_scheme(Scheme::Https);
        head.headers.push(
            HeaderName::Known(KnownHeader::Host),
            HeaderValue::from_bytes(b"localhost").expect("host"),
        );
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        self.client
            .open_request(
                self.handle,
                Instant::now(),
                &head,
                true,
                &mut events,
                &mut transmits,
            )
            .expect("open a request");
        self.take(&mut events, &mut transmits);
        assert_eq!(self.outbox.len(), 1, "a request is not one datagram");
        self.outbox.pop().expect("the request datagram")
    }

    fn arm_drain_limit(&self) {
        let mut state = self.source.state.enter();
        let at = state.now() + Duration::from_secs(10);
        state.drain_limit = Some(state.timeouts.arm(at, QuicTimer::DrainLimit).generation);
    }
}

fn client_config(ca: CertificateDer<'static>) -> QuinnClientConfig {
    let mut roots = RootCertStore::empty();
    roots.add(ca).expect("add test CA");
    let mut tls = rustls::ClientConfig::builder_with_provider(Arc::clone(provider()))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("tls 1.3")
        .with_root_certificates(roots)
        .with_no_client_auth();
    tls.alpn_protocols = vec![b"h3".to_vec()];
    QuinnClientConfig::new(Arc::new(
        QuicClientConfig::try_from(Arc::new(tls)).expect("QuicClientConfig"),
    ))
}

#[test]
fn a_stream_of_control_posts_does_not_hold_a_due_drain_limit_back() {
    let mut rig = Rig::connect(HttpServerConfig::default());
    let requests: Vec<Vec<u8>> = (0..3).map(|n| rig.request(&format!("/{n}"))).collect();
    rig.service
        .repost
        .set(Repost {
            source: Arc::downgrade(&rig.source),
            peer: rig.peer(),
            datagrams: requests.clone(),
        })
        .map_err(drop)
        .expect("set repost once");
    rig.arm_drain_limit();
    rig.source.post_control(datagram(rig.peer(), &requests[0]));
    rig.clock.advance_by(Duration::from_secs(10));

    rig.visit();

    assert!(
        rig.source.state.enter().escalated,
        "the due drain limit waited for the stream of posts"
    );
    assert_eq!(
        rig.service.classified.load(Ordering::Relaxed),
        1,
        "the visit took events posted after it began"
    );
}

#[test]
fn a_stream_of_frame_control_posts_does_not_hold_a_due_drain_limit_back() {
    let reposter = FailReposter::new();
    let config = HttpServerConfig {
        error_formatter: Arc::new(Arc::clone(&reposter)),
        ..HttpServerConfig::default()
    };
    let mut rig = Rig::connect(config);
    reposter
        .frame_control
        .set(rig.source.frame_control_tx.clone())
        .map_err(drop)
        .expect("set frame control once");
    // One visit classifies three requests, which opens a stream for each.
    for n in 0..3 {
        let request = rig.request(&format!("/{n}"));
        rig.source.post_control(datagram(rig.peer(), &request));
    }
    rig.visit();
    let tokens: Vec<StreamToken> = rig
        .source
        .state
        .enter()
        .streams
        .values()
        .map(|stream| stream.token)
        .collect();
    assert_eq!(tokens.len(), 3, "a request did not open a stream");
    reposter
        .tokens
        .set(tokens.clone())
        .expect("set tokens once");
    rig.arm_drain_limit();
    let first = ControlEvent::FailFromFrame {
        token: tokens[0],
        origin: ServerErrorOrigin::HandlerFailed,
    };
    assert!(
        rig.source.frame_control_tx.offer(first).is_ok(),
        "the frame control queue refused the first failure"
    );
    rig.clock.advance_by(Duration::from_secs(10));

    rig.visit();

    assert!(
        rig.source.state.enter().escalated,
        "the due drain limit waited for the stream of frame control posts"
    );
    assert_eq!(
        reposter.formatted.load(Ordering::Relaxed),
        1,
        "the visit took frame control events posted after it began"
    );
}
