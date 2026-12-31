use super::h1_wire::{h1_read_exact_body, h1_read_head, h1_read_next_chunk};
#[cfg(feature = "http2")]
use super::h2_wire::{H2DrainOutcome, H2LoopbackClient};
#[cfg(feature = "http3")]
use super::h3_wire::H3LoopbackClient;
use super::rig::ServerRig;
#[cfg(feature = "http2")]
use super::rig::connect_h2c;
use super::service::TestService;
#[cfg(feature = "http2")]
use super::support::read_until_peer_closed;
#[cfg(feature = "http3")]
use super::support::udp_config;
use super::support::{
    PATIENCE, SignalFrame, loopback_ephemeral, read_eintr, recv_patience, tcp_config,
    write_all_eintr,
};
#[cfg(feature = "http3")]
use super::test_certs::make_test_ca_and_leaf_cert;
#[cfg(feature = "http3")]
use super::tls::make_quic_tls_server_config;
#[cfg(feature = "http2")]
use bytes::Bytes;
#[cfg(feature = "http2")]
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader};
use euhedral_graph::testing::StepClock;
#[cfg(feature = "http2")]
use euhedral_net::error::RefuseReason;
#[cfg(any(feature = "http2", feature = "http3"))]
use euhedral_net::message::Method;
use euhedral_net::piece::{Piece, PieceChain};
#[cfg(feature = "http2")]
use euhedral_net::proto::h2::frame::CLIENT_PREFACE;
use euhedral_net::server::StopPolicy;
use std::io;
#[cfg(feature = "http2")]
use std::io::Read;
use std::net::TcpStream;
use std::sync::Arc;
#[cfg(feature = "http2")]
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
#[cfg(feature = "http2")]
use std::sync::mpsc;
use std::time::Duration;
#[cfg(feature = "http2")]
use std::time::Instant;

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
