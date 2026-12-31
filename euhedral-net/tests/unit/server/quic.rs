use crate::error::ServerErrorOrigin;
use crate::frame::RouteDecision;
use crate::frame::ServerInbound;
use crate::frame::ServerResponder;
use crate::message::KnownHeader;
use crate::message::Version;
use crate::proto::h3::{H3Event, H3Role};
use bytes::Bytes;
use bytes::BytesMut;
use euhedral_core::frames::FrameBox;
use euhedral_data_structures::queues::MpscQueue;
use euhedral_io::IoBuf;
use std::io;
use std::net::SocketAddr;
use std::net::UdpSocket;
use std::sync::OnceLock;
use std::sync::atomic::AtomicU32;
use std::time::Duration;

use euhedral_core::generics::{AbstractExecutor, LatticeSource};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::testing::StepClock;
use euhedral_io::{AsyncIoOptions, UdpRecvMeta};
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

use super::super::test_support::FailReposter;
use super::*;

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
    fn classify(&self, head: &RequestHead) -> RouteDecision {
        let seen = self.classified.fetch_add(1, Ordering::Relaxed) as usize;
        if let Some(repost) = self.repost.get()
            && let Some(next) = repost.datagrams.get(seen + 1)
        {
            let source = repost.source.upgrade().expect("source");
            source.post_control(datagram(repost.peer, next));
        }
        let ordered = !head.target.as_slice().starts_with(b"/unordered");
        RouteDecision::Handle {
            method: CommunicationMethod::SingleResponse,
            ordered,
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
            crate::test_certs::make_test_ca_and_leaf_cert([0x61; 32], [0x62; 32], b"QuicStarveCA");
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

        let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
        let clock = StepClock::new();
        let barrier = StopBarrier::new(1);
        let service = Svc::new();
        let (source, server_addr) = QuicEndpointSource::bind_and_start(
            "127.0.0.1:0".parse().expect("loopback"),
            Arc::new(config),
            service.clone(),
            &io,
            Clock::stepped(Arc::clone(&clock)),
            Arc::new(HttpServerCounters::new()),
            barrier,
        )
        .expect("bind the QUIC endpoint");
        let (_, queue_producer, frames) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
        source.clone().add_downstream(Arc::new(Capture {
            producer: queue_producer,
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

    /// One visit of the source: drains any previously ready frames into `held`, runs the key
    /// once, and keeps the new frames produced into `ready`.
    fn visit(&mut self) {
        self.source.request(16);
        let mut queued = Vec::new();
        while let Some(frame) = self.frames.poll() {
            queued.push(frame);
        }
        let key = queued.pop().expect("the visit pushed no key");
        self.held.extend(queued);
        DefaultExecutor::new().run(key);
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
        state.drain_limit = Some(
            state
                .timeouts
                .arm(at, QuicTimer::DrainLimit)
                .ok()
                .unwrap()
                .generation,
        );
        self.source.timer_armed.store(true, Ordering::Release);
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
fn a_visit_takes_only_the_control_events_queued_when_it_began() {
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
fn a_visit_takes_only_the_frame_control_events_queued_when_it_began() {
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

#[test]
fn quic_pull_hands_out_unordered_frames_stops_on_ordered_and_request_drains_both() {
    let mut rig = Rig::connect(HttpServerConfig::default());
    let req_unordered_1 = rig.request("/unordered/1");
    let req_ordered = rig.request("/ordered/2");
    let req_unordered_2 = rig.request("/unordered/3");

    rig.source
        .post_control(datagram(rig.peer(), &req_unordered_1));
    rig.source.post_control(datagram(rig.peer(), &req_ordered));
    rig.source
        .post_control(datagram(rig.peer(), &req_unordered_2));

    // Run one key visit: pump() must NOT push frames directly to downstream!
    rig.visit();
    assert!(
        rig.frames.poll().is_none(),
        "KeyFrame::execute() must not push ready frames directly to downstream"
    );

    // pull() directly drains the first unordered frame and stops at the ordered frame, keeping it
    // peeked (leaving the third unordered frame behind it).
    let mut pulled = Vec::new();
    let count = rig
        .source
        .pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8);
    assert_eq!(count, 1);
    assert_eq!(pulled.len(), 1);
    assert!(!pulled[0].header().is_ordered());

    // A second pull() with the same stop predicate returns 0 because the peeked head is ordered.
    let again = rig
        .source
        .pull(&mut |f| pulled.push(f), &mut |f| f.header().is_ordered(), 8);
    assert_eq!(again, 0);

    // request() drains BOTH the peeked ordered frame and the trailing unordered frame via
    // fast_receiver() in FIFO order.
    rig.source.request(2);
    let f2 = rig.frames.poll().expect("ordered frame drained by request");
    let f3 = rig
        .frames
        .poll()
        .expect("trailing unordered frame drained by request");
    assert!(f2.header().is_ordered());
    assert!(!f3.header().is_ordered());
    assert!(rig.frames.poll().is_none());
}

#[test]
fn quic_intake_closes_after_goaway_phase2_while_stream_drains_and_refuses_new_streams() {
    let mut rig = Rig::connect(HttpServerConfig::default());
    let req1 = rig.request("/active-1");
    rig.source.post_control(datagram(rig.peer(), &req1));
    rig.visit();
    assert_eq!(rig.service.classified.load(Ordering::Relaxed), 1);
    assert_eq!(rig.source.state.enter().streams.len(), 1);

    // Release StopBarrier sentinel and initiate graceful stop with non-zero goaway_rtt_grace.
    assert!(rig.source.barrier.begin_stop());
    rig.source.barrier.intake_done();
    rig.source.barrier.component_done();
    let grace = Duration::from_millis(250);
    let policy = StopPolicy {
        drain_limit: Some(Duration::from_secs(10)),
        goaway_rtt_grace: grace,
        stop_linger_limit: Duration::ZERO,
        signal_active_streams: true,
    };
    rig.source.post_control(QuicControl::DrainOrStop(policy));
    rig.visit();

    assert!(
        !rig.source.barrier.is_intake_closed(),
        "QUIC intake must stay open during Phase 1 GOAWAY grace with an active connection"
    );
    assert!(!rig.source.is_complete());

    // Just before grace expires: visiting may fire QUIC endpoint timers, but not GoAwayGrace.
    rig.clock.advance_by(grace - Duration::from_millis(1));
    rig.source.request(16);
    while let Some(frame) = rig.frames.poll() {
        DefaultExecutor::new().run(frame);
    }
    assert!(
        !rig.source.barrier.is_intake_closed(),
        "QUIC intake must remain open before goaway_rtt_grace deadline"
    );
    assert!(
        !rig.source.state.enter().goaway_phase2_sent,
        "Phase 2 GOAWAY must not be sent before goaway_rtt_grace deadline"
    );

    // At the exact grace deadline: Phase 2 GOAWAY is sent and intake closes while stream drains.
    rig.clock.advance_by(Duration::from_millis(1));
    rig.visit();
    assert!(
        rig.source.barrier.is_intake_closed(),
        "QUIC intake must close once Phase 2 GOAWAY is sent"
    );
    assert!(
        !rig.source.is_complete(),
        "QUIC source must stay open while the active H3 stream is still draining"
    );
    assert_eq!(rig.source.state.enter().streams.len(), 1);

    // A new H3 request stream opened after Phase 2 GOAWAY is refused without reaching HttpService.
    let req2 = rig.request("/after-phase2");
    {
        let mut st = rig.source.state.enter();
        let now = st.now();
        let mut events = Vec::new();
        let mut transmits = Vec::new();
        st.core.handle_datagram(
            now,
            rig.peer(),
            None,
            None,
            BytesMut::from(req2.as_slice()),
            &mut events,
            &mut transmits,
        );
        rig.source.process_endpoint_events(&mut st, &mut events);
    }
    assert_eq!(
        rig.service.classified.load(Ordering::Relaxed),
        1,
        "requests opened after Phase 2 GOAWAY must be refused before reaching HttpService"
    );
}

#[test]
fn quic_intake_closes_immediately_when_grace_is_zero_or_no_connections() {
    // Case 1: active connection with goaway_rtt_grace == 0 closes intake immediately while stream drains.
    {
        let mut rig = Rig::connect(HttpServerConfig::default());
        let req1 = rig.request("/active-zero-grace");
        rig.source.post_control(datagram(rig.peer(), &req1));
        rig.visit();

        assert!(rig.source.barrier.begin_stop());
        rig.source.barrier.intake_done();
        rig.source.barrier.component_done();
        let policy = StopPolicy {
            drain_limit: Some(Duration::from_secs(10)),
            goaway_rtt_grace: Duration::ZERO,
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        rig.source.post_control(QuicControl::DrainOrStop(policy));
        rig.visit();

        assert!(
            rig.source.barrier.is_intake_closed(),
            "QUIC intake must close immediately when goaway_rtt_grace is zero"
        );
        assert!(
            !rig.source.is_complete(),
            "QUIC source must keep draining the active H3 stream"
        );
    }

    // Case 2: idle endpoint (zero active connections) with non-zero grace closes intake immediately.
    {
        let (ca, leaf, key) =
            crate::test_certs::make_test_ca_and_leaf_cert([0x63; 32], [0x64; 32], b"QuicIdleCA");
        let mut tls = TlsServerOptions::new(ServerCertSource::Single {
            certs: vec![leaf, ca],
            key,
        });
        tls.alpn_protocols = vec![AlpnProtocol::Http3];
        tls.tls_versions = vec![TlsProtocolVersion::Tls13];
        tls.offload = TlsOffloadMode::UserspaceOnly;
        let config = HttpServerConfig {
            quic_tls: Some(Arc::new(
                TlsServerConfig::new_for_quic(tls).expect("build QUIC TlsServerConfig"),
            )),
            ..HttpServerConfig::default()
        };
        let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
        let clock = StepClock::new();
        let barrier = StopBarrier::new(1);
        let (source, _) = QuicEndpointSource::bind_and_start(
            "127.0.0.1:0".parse().expect("loopback"),
            Arc::new(config),
            Svc::new(),
            &io,
            Clock::stepped(Arc::clone(&clock)),
            Arc::new(HttpServerCounters::new()),
            Arc::clone(&barrier),
        )
        .expect("bind idle QUIC endpoint");
        let (_, queue_producer, mut frames) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
        source.clone().add_downstream(Arc::new(Capture {
            producer: queue_producer,
        }));

        assert!(barrier.begin_stop());
        barrier.intake_done();
        barrier.component_done();
        let policy = StopPolicy {
            drain_limit: Some(Duration::from_secs(10)),
            goaway_rtt_grace: Duration::from_secs(2),
            stop_linger_limit: Duration::ZERO,
            signal_active_streams: true,
        };
        source.post_control(QuicControl::DrainOrStop(policy));
        source.request(16);
        let key = frames.poll().expect("key frame");
        DefaultExecutor::new().run(key);

        assert!(
            barrier.is_intake_closed(),
            "idle QUIC endpoint must close intake immediately without waiting for goaway_rtt_grace"
        );
    }
}

#[test]
fn quic_escalate_now_before_drain_or_stop_closes_intake_and_ignores_racing_initial_datagram() {
    let (ca, leaf, key) =
        crate::test_certs::make_test_ca_and_leaf_cert([0x65; 32], [0x66; 32], b"QuicEscalateCA");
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
        ..HttpServerConfig::default()
    };
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let clock = StepClock::new();
    let barrier = StopBarrier::new(1);
    let (source, server_addr) = QuicEndpointSource::bind_and_start(
        "127.0.0.1:0".parse().expect("loopback"),
        Arc::new(config),
        Svc::new(),
        &io,
        Clock::stepped(Arc::clone(&clock)),
        Arc::new(HttpServerCounters::new()),
        Arc::clone(&barrier),
    )
    .expect("bind QUIC endpoint");
    let (_, queue_producer, mut frames) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    source.clone().add_downstream(Arc::new(Capture {
        producer: queue_producer,
    }));

    // Build a valid client QUIC Initial datagram targeting `server_addr`.
    let client_sock = UdpSocket::bind("127.0.0.1:0").expect("bind client udp");
    let client_peer = client_sock.local_addr().expect("client addr");
    let mut client = H3EndpointCore::new(
        H3Role::Client,
        Arc::new(EndpointConfig::default()),
        None,
        H3Config::default(),
        false,
        None,
    )
    .expect("client H3EndpointCore");
    let mut c_events = Vec::new();
    let mut c_transmits = Vec::new();
    let _ = client
        .connect(
            Instant::now(),
            client_config(ca),
            server_addr,
            "localhost",
            &mut c_events,
            &mut c_transmits,
        )
        .expect("client connect");
    assert!(!c_transmits.is_empty(), "client must emit Initial datagram");
    let initial_bytes = c_transmits[0].payload.to_vec();

    // Release sentinel and deliver EscalateNow BEFORE any DrainOrStop, followed by a racing
    // UdpRecvDone carrying the client's QUIC Initial datagram.
    assert!(barrier.begin_stop());
    barrier.intake_done();
    barrier.component_done();
    source.post_control(QuicControl::EscalateNow);
    source.post_control(datagram(client_peer, &initial_bytes));

    source.request(16);
    let key = frames.poll().expect("key frame");
    DefaultExecutor::new().run(key);

    assert!(
        barrier.is_intake_closed(),
        "EscalateNow must close intake immediately"
    );
    let st = source.state.enter();
    assert!(st.escalated);
    assert!(st.closing_udp);
    assert!(st.recv_op.is_none());
    assert_eq!(
        st.core.active_connections(),
        0,
        "racing Initial datagram after EscalateNow must not accept a QUIC connection"
    );
    assert!(
        st.pending_sends.is_empty(),
        "racing Initial datagram after EscalateNow must not queue UDP transmits"
    );
}

#[test]
fn early_quic_headers_and_connected_share_one_reservation_until_drain() {
    let rig = Rig::connect(HttpServerConfig::default());
    let mut state = rig.source.state.enter();
    let mut drained = state
        .live_conns
        .keys()
        .map(|&id| H3EndpointEvent::ConnectionDrained {
            handle: ConnectionHandle(id),
        })
        .collect();
    rig.source.process_endpoint_events(&mut state, &mut drained);
    let handle = ConnectionHandle(1);
    let early_request = || {
        let mut head = RequestHead::new(Method::Get, Piece::from_static(b"/early"))
            .with_version(Version::Http3)
            .with_scheme(Scheme::Https);
        head.early_data = true;
        H3EndpointEvent::H3 {
            handle,
            event: H3Event::RequestHeaders { stream_id: 0, head },
        }
    };
    rig.source
        .process_endpoint_events(&mut state, &mut vec![early_request()]);
    assert_eq!(
        state.counters.close_idle_admissions().unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    rig.source
        .process_endpoint_events(&mut state, &mut vec![H3EndpointEvent::Connected { handle }]);
    assert_eq!(state.counters.active_quic_connections(), 1);
    rig.source.process_endpoint_events(
        &mut state,
        &mut vec![H3EndpointEvent::ConnectionDrained { handle }],
    );
    state.counters.close_idle_admissions().unwrap();
    rig.source.process_endpoint_events(
        &mut state,
        &mut vec![early_request(), H3EndpointEvent::Connected { handle }],
    );
    assert_eq!(state.counters.active_quic_connections(), 0);
    assert_eq!(rig.service.classified.load(Ordering::Relaxed), 1);
}

#[test]
fn quic_drains_release_only_connections_that_were_counted() {
    let rig = Rig::connect(HttpServerConfig::default());
    let mut state = rig.source.state.enter();
    let baseline = state.counters.active_quic_connections();
    let tracked = ConnectionHandle(usize::MAX - 1);
    let untracked = ConnectionHandle(usize::MAX);
    rig.source.process_endpoint_events(
        &mut state,
        &mut vec![H3EndpointEvent::Connected { handle: tracked }],
    );
    assert_eq!(state.counters.active_quic_connections(), baseline + 1);
    rig.source.process_endpoint_events(
        &mut state,
        &mut vec![H3EndpointEvent::ConnectionDrained { handle: untracked }],
    );
    assert_eq!(state.counters.active_quic_connections(), baseline + 1);
    rig.source.process_endpoint_events(
        &mut state,
        &mut vec![
            H3EndpointEvent::ConnectionDrained { handle: tracked },
            H3EndpointEvent::ConnectionDrained { handle: tracked },
        ],
    );
    assert_eq!(state.counters.active_quic_connections(), baseline);
}
