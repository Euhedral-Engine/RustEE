//! Loopback integration tests for `euhedral_net::dns::AsyncDnsResolver` on a real
//! `ControlPlaneLattice` and `AsyncIo`.
//!
//! All upstream DNS behavior is driven by an in-process loopback UDP + TCP mock nameserver bound
//! to `127.0.0.1:0` with zero external network access and zero `thread::sleep` synchronization.
#![cfg(any(target_os = "linux", target_os = "android", windows))]
#![forbid(unsafe_code)]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "test fixtures: the mock DNS server and test thread are not lattice workers; they use sockets and channels"
)]

use std::io::{Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor};
use euhedral_graph::clock::Clock;
use euhedral_hardware_utils::affinity;
use euhedral_io::{AsyncIo, AsyncIoOptions};
use euhedral_net::dns::{
    AsyncDnsResolver, DEFAULT_NDOTS, DnsConfigError, DnsConfigSnapshot, DnsError, DnsResolver,
    DnsResolverConfig, IpFamilyPreference, MAX_DNS_NAME_TEXT_LEN, MAX_NDOTS, RecordType,
    ResolvConf, decode_name, expand_search_candidates, normalize_search_domain, parse_resolv_conf,
    read_bounded_text,
};
use euhedral_net::error::RefuseReason;

const PATIENCE: Duration = Duration::from_secs(20);

fn start_lattice() -> Arc<ControlPlaneLattice> {
    let allowed = affinity::base_mask();
    let cpus: Vec<usize> = allowed.iter().take(4).collect();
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
    config.name = "net-dns-test".into();
    config.shard_name = "net-dns-test".into();
    config.allowed_cpus = cpus.into_iter().collect();
    config.shutdown_timeout = Duration::from_secs(5);
    config.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(config).unwrap();
    lattice.start().unwrap();
    lattice
}

struct NotifyFrame {
    tx: Option<Sender<()>>,
}

impl Frame for NotifyFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(tx) = self.tx.take() {
            let _ = tx.send(());
        }
        Ok(())
    }
}

fn signal_frame() -> (FrameBox, Receiver<()>) {
    let (tx, rx) = channel();
    (
        FrameBox::new(FrameHeader::new(7), NotifyFrame { tx: Some(tx) }),
        rx,
    )
}

struct Fixture {
    lattice: Arc<ControlPlaneLattice>,
    io: Arc<AsyncIo>,
}

impl Fixture {
    fn new() -> Self {
        let lattice = start_lattice();
        let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).unwrap();
        Self { lattice, io }
    }

    fn start_resolver(&self, config: DnsResolverConfig) -> AsyncDnsResolver {
        AsyncDnsResolver::start(&self.lattice, &self.io, Clock::wall(), config)
            .expect("start AsyncDnsResolver")
    }

    fn resolve(
        &self,
        resolver: &AsyncDnsResolver,
        host: &str,
        port: u16,
        cancel: &Arc<AtomicBool>,
        deadline: Option<Instant>,
    ) -> (
        euhedral_net::dns::DnsCancelHandle,
        Receiver<Result<Vec<SocketAddr>, DnsError>>,
    ) {
        let (tx, rx) = channel();
        let handle = resolver
            .resolve(
                host,
                port,
                cancel,
                deadline,
                Box::new(move |outcome| {
                    let (frame_tx, _) = (tx, ());
                    FrameBox::new(
                        FrameHeader::new(13),
                        DeliverOutcome {
                            tx: Some(frame_tx),
                            outcome: Some(outcome),
                        },
                    )
                }),
            )
            .unwrap_or_else(|r| panic!("resolve refused unexpectedly: {}", r.reason));
        (handle, rx)
    }

    fn finish(self, resolver: AsyncDnsResolver) {
        let (stop_frame, stopped_rx) = signal_frame();
        resolver.stop(stop_frame);
        stopped_rx
            .recv_timeout(PATIENCE)
            .expect("DNS resolver stopped within patience");
        drop(resolver);
        assert_eq!(
            self.io.pending(),
            0,
            "no AsyncIo operations left pending after resolver stop"
        );
        self.io.complete_gracefully();
        self.lattice.close().wait();
    }
}

struct DeliverOutcome {
    tx: Option<Sender<Result<Vec<SocketAddr>, DnsError>>>,
    outcome: Option<Result<Vec<SocketAddr>, DnsError>>,
}

impl Frame for DeliverOutcome {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let (Some(tx), Some(outcome)) = (self.tx.take(), self.outcome.take()) {
            let _ = tx.send(outcome);
        }
        Ok(())
    }
}

/// Wire helpers for the mock DNS server.
fn encode_labels(host: &str, out: &mut Vec<u8>) {
    for label in host.split('.') {
        out.push(label.len() as u8);
        out.extend_from_slice(label.as_bytes());
    }
    out.push(0);
}

fn parse_query_packet(pkt: &[u8]) -> Option<(u16, String, u16)> {
    if pkt.len() < 12 {
        return None;
    }
    let txid = u16::from_be_bytes([pkt[0], pkt[1]]);
    let (qname, after) = decode_name(pkt, 12).ok()?;
    if after + 4 > pkt.len() {
        return None;
    }
    let qtype = u16::from_be_bytes([pkt[after], pkt[after + 1]]);
    Some((txid, qname.to_ascii_lowercase(), qtype))
}

fn build_dns_reply(
    txid: u16,
    qname: &str,
    qtype: u16,
    rcode: u8,
    truncated: bool,
    cnames: &[(&str, &str, u32)],
    ips: &[(&str, IpAddr, u32)],
) -> Vec<u8> {
    let mut flags: u16 = 0x8180 | u16::from(rcode & 0x0F);
    if truncated {
        flags |= 0x0200;
    }
    let ancount = (cnames.len() + ips.len()) as u16;
    let mut out = Vec::new();
    out.extend_from_slice(&txid.to_be_bytes());
    out.extend_from_slice(&flags.to_be_bytes());
    out.extend_from_slice(&1u16.to_be_bytes()); // QDCOUNT
    out.extend_from_slice(&ancount.to_be_bytes()); // ANCOUNT
    out.extend_from_slice(&0u16.to_be_bytes()); // NSCOUNT
    out.extend_from_slice(&0u16.to_be_bytes()); // ARCOUNT
    encode_labels(qname, &mut out);
    out.extend_from_slice(&qtype.to_be_bytes());
    out.extend_from_slice(&1u16.to_be_bytes()); // QCLASS = IN

    for &(owner, target, ttl) in cnames {
        let mut rdata = Vec::new();
        encode_labels(target, &mut rdata);
        encode_labels(owner, &mut out);
        out.extend_from_slice(&RecordType::Cname.as_u16().to_be_bytes());
        out.extend_from_slice(&1u16.to_be_bytes());
        out.extend_from_slice(&ttl.to_be_bytes());
        out.extend_from_slice(&(rdata.len() as u16).to_be_bytes());
        out.extend_from_slice(&rdata);
    }

    for &(owner, ip, ttl) in ips {
        encode_labels(owner, &mut out);
        match ip {
            IpAddr::V4(v4) => {
                out.extend_from_slice(&RecordType::A.as_u16().to_be_bytes());
                out.extend_from_slice(&1u16.to_be_bytes());
                out.extend_from_slice(&ttl.to_be_bytes());
                out.extend_from_slice(&4u16.to_be_bytes());
                out.extend_from_slice(&v4.octets());
            }
            IpAddr::V6(v6) => {
                out.extend_from_slice(&RecordType::Aaaa.as_u16().to_be_bytes());
                out.extend_from_slice(&1u16.to_be_bytes());
                out.extend_from_slice(&ttl.to_be_bytes());
                out.extend_from_slice(&16u16.to_be_bytes());
                out.extend_from_slice(&v6.octets());
            }
        }
    }
    out
}

enum UdpBehavior {
    Reply(Vec<u8>),
    SpoofThenReply { spoofed: Vec<u8>, real: Vec<u8> },
    SilentDrop,
}

type UdpHandler = Box<dyn Fn(u16, &str, u16) -> UdpBehavior + Send + Sync>;
type TcpHandler = Box<dyn Fn(u16, &str, u16) -> Vec<u8> + Send + Sync>;

/// In-process loopback UDP + TCP mock DNS server bound to the exact same `127.0.0.1:port`.
struct MockDnsServer {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    udp_queries: Arc<AtomicUsize>,
    tcp_queries: Arc<AtomicUsize>,
    udp_thread: Option<JoinHandle<()>>,
    tcp_thread: Option<JoinHandle<()>>,
}

impl MockDnsServer {
    fn start(udp_handler: UdpHandler, tcp_handler: Option<TcpHandler>) -> Self {
        let mut bound = None;
        for _ in 0..64 {
            let tcp = TcpListener::bind("127.0.0.1:0").expect("bind mock TCP listener");
            let addr = tcp.local_addr().unwrap();
            if let Ok(udp) = UdpSocket::bind(addr) {
                bound = Some((addr, udp, tcp));
                break;
            }
        }
        let (addr, udp, tcp) = bound.expect("bind matching loopback UDP+TCP port");
        udp.set_read_timeout(Some(Duration::from_secs(2))).unwrap();

        let stop = Arc::new(AtomicBool::new(false));
        let udp_queries = Arc::new(AtomicUsize::new(0));
        let tcp_queries = Arc::new(AtomicUsize::new(0));

        let udp_stop = stop.clone();
        let udp_count = udp_queries.clone();
        let spoof_sock = UdpSocket::bind("127.0.0.1:0").expect("bind spoof UDP socket");
        let udp_thread = thread::spawn(move || {
            let mut buf = [0u8; 4096];
            while !udp_stop.load(Ordering::Acquire) {
                let Ok((n, peer)) = udp.recv_from(&mut buf) else {
                    continue;
                };
                if udp_stop.load(Ordering::Acquire) || n == 0 {
                    break;
                }
                let Some((txid, qname, qtype)) = parse_query_packet(&buf[..n]) else {
                    continue;
                };
                udp_count.fetch_add(1, Ordering::AcqRel);
                match udp_handler(txid, &qname, qtype) {
                    UdpBehavior::Reply(pkt) => {
                        let _ = udp.send_to(&pkt, peer);
                    }
                    UdpBehavior::SpoofThenReply { spoofed, real } => {
                        // Send poisoned packet from an unrelated ephemeral port FIRST, then
                        // the real server's reply from `udp` (`addr`).
                        let _ = spoof_sock.send_to(&spoofed, peer);
                        let _ = udp.send_to(&real, peer);
                    }
                    UdpBehavior::SilentDrop => {}
                }
            }
        });

        let tcp_thread = if let Some(handler) = tcp_handler {
            let tcp_stop = stop.clone();
            let tcp_count = tcp_queries.clone();
            Some(thread::spawn(move || {
                while !tcp_stop.load(Ordering::Acquire) {
                    let Ok((mut stream, _)) = tcp.accept() else {
                        break;
                    };
                    if tcp_stop.load(Ordering::Acquire) {
                        break;
                    }
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                    let mut len_buf = [0u8; 2];
                    if stream.read_exact(&mut len_buf).is_err() {
                        continue;
                    }
                    let msg_len = usize::from(u16::from_be_bytes(len_buf));
                    let mut query_buf = vec![0u8; msg_len];
                    if stream.read_exact(&mut query_buf).is_err() {
                        continue;
                    }
                    let Some((txid, qname, qtype)) = parse_query_packet(&query_buf) else {
                        continue;
                    };
                    tcp_count.fetch_add(1, Ordering::AcqRel);
                    let reply = handler(txid, &qname, qtype);
                    let reply_len = u16::try_from(reply.len()).expect("reply fits u16");
                    let mut framed = Vec::with_capacity(2 + reply.len());
                    framed.extend_from_slice(&reply_len.to_be_bytes());
                    framed.extend_from_slice(&reply);
                    // Deliver in two writes to exercise incremental TCP reassembly.
                    let split = framed.len().min(5);
                    let _ = stream.write_all(&framed[..split]);
                    let _ = stream.write_all(&framed[split..]);
                }
            }))
        } else {
            drop(tcp);
            None
        };

        Self {
            addr,
            stop,
            udp_queries,
            tcp_queries,
            udp_thread: Some(udp_thread),
            tcp_thread,
        }
    }

    fn udp_count(&self) -> usize {
        self.udp_queries.load(Ordering::Acquire)
    }

    fn tcp_count(&self) -> usize {
        self.tcp_queries.load(Ordering::Acquire)
    }
}

impl Drop for MockDnsServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        let wake_bind = if self.addr.is_ipv4() {
            "127.0.0.1:0"
        } else {
            "[::1]:0"
        };
        if let Ok(wake_udp) = UdpSocket::bind(wake_bind) {
            let _ = wake_udp.send_to(b"!", self.addr);
        }
        if self.tcp_thread.is_some() {
            let _ = TcpStream::connect(self.addr);
        }
        if let Some(h) = self.udp_thread.take() {
            let _ = h.join();
        }
        if let Some(h) = self.tcp_thread.take() {
            let _ = h.join();
        }
    }
}

#[test]
fn resolves_ip_literals_and_static_hosts_without_network_io() {
    let mock = MockDnsServer::start(Box::new(|_, _, _| UdpBehavior::SilentDrop), None);
    let fixture = Fixture::new();

    let mut config = DnsResolverConfig {
        servers: vec![mock.addr],
        family_preference: IpFamilyPreference::DualStackPreferV6,
        ..DnsResolverConfig::default()
    };
    config.static_hosts.insert(
        "MyHost.LOCAL.".to_owned(),
        vec![
            IpAddr::V4(Ipv4Addr::new(10, 1, 2, 3)),
            IpAddr::V6(Ipv6Addr::LOCALHOST),
        ],
    );
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    // IPv4 literal.
    let (_, rx) = fixture.resolve(&resolver, "127.0.0.1", 8080, &cancel, None);
    assert_eq!(
        rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 8080)]
    );

    // Plain IPv6 literal.
    let (_, rx) = fixture.resolve(&resolver, "::1", 443, &cancel, None);
    assert_eq!(
        rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(IpAddr::V6(Ipv6Addr::LOCALHOST), 443)]
    );

    // Bracketed IPv6 literal.
    let (_, rx) = fixture.resolve(&resolver, "[2001:db8::9]", 8443, &cancel, None);
    assert_eq!(
        rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(
            IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 9)),
            8443
        )]
    );

    // Static host: DualStackPreferV6 orders IPv6 ahead of IPv4, case-insensitive.
    let (_, rx) = fixture.resolve(&resolver, "myhost.local", 9000, &cancel, None);
    assert_eq!(
        rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![
            SocketAddr::new(IpAddr::V6(Ipv6Addr::LOCALHOST), 9000),
            SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 1, 2, 3)), 9000),
        ]
    );

    // Zero network packets sent to mock server.
    assert_eq!(mock.udp_count(), 0);
    fixture.finish(resolver);
}

#[test]
fn resolves_a_and_aaaa_and_serves_second_query_from_ttl_cache() {
    let v4 = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 10));
    let v6 = IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 10));
    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            let ips = match RecordType::from_u16(qtype) {
                Some(RecordType::A) => vec![(qname, v4, 120)],
                Some(RecordType::Aaaa) => vec![(qname, v6, 120)],
                _ => vec![],
            };
            UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 0, false, &[], &ips))
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        family_preference: IpFamilyPreference::DualStackPreferV6,
        cache_capacity: 64,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    // First lookup sends A + AAAA queries (2 UDP packets).
    let (_, rx1) = fixture.resolve(&resolver, "dual.example.test", 443, &cancel, None);
    let addrs1 = rx1.recv_timeout(PATIENCE).unwrap().unwrap();
    assert_eq!(
        addrs1,
        vec![SocketAddr::new(v6, 443), SocketAddr::new(v4, 443)]
    );
    assert_eq!(mock.udp_count(), 2);

    // Second lookup hits TTL cache and sends 0 additional UDP packets!
    let (_, rx2) = fixture.resolve(&resolver, "DUAL.example.test.", 8443, &cancel, None);
    let addrs2 = rx2.recv_timeout(PATIENCE).unwrap().unwrap();
    assert_eq!(
        addrs2,
        vec![SocketAddr::new(v6, 8443), SocketAddr::new(v4, 8443)]
    );
    assert_eq!(mock.udp_count(), 2);

    fixture.finish(resolver);
}

#[test]
fn discards_spoofed_peer_datagram_and_accepts_real_server_reply() {
    let poisoned_ip = IpAddr::V4(Ipv4Addr::new(6, 6, 6, 6));
    let real_ip = IpAddr::V4(Ipv4Addr::new(10, 20, 30, 40));
    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            // Matching txid + matching question from an attacker's unrelated UDP port!
            let spoofed = build_dns_reply(
                txid,
                qname,
                qtype,
                0,
                false,
                &[],
                &[(qname, poisoned_ip, 300)],
            );
            let real = build_dns_reply(txid, qname, qtype, 0, false, &[], &[(qname, real_ip, 300)]);
            UdpBehavior::SpoofThenReply { spoofed, real }
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        family_preference: IpFamilyPreference::V4Only,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx) = fixture.resolve(&resolver, "spoof.test", 80, &cancel, None);
    let addrs = rx.recv_timeout(PATIENCE).unwrap().unwrap();
    assert_eq!(addrs, vec![SocketAddr::new(real_ip, 80)]);

    fixture.finish(resolver);
}

#[test]
fn falls_back_to_tcp_when_udp_response_sets_tc_bit() {
    let real_ip = IpAddr::V4(Ipv4Addr::new(203, 0, 113, 55));
    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            // Truncated UDP response with TC = 1.
            UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 0, true, &[], &[]))
        }),
        Some(Box::new(move |txid, qname, qtype| {
            // Full TCP response with CNAME chain -> A record.
            build_dns_reply(
                txid,
                qname,
                qtype,
                0,
                false,
                &[(qname, "target.tcp.test", 60)],
                &[("target.tcp.test", real_ip, 120)],
            )
        })),
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        family_preference: IpFamilyPreference::V4Only,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx) = fixture.resolve(&resolver, "large.tcp.test", 443, &cancel, None);
    let addrs = rx.recv_timeout(PATIENCE).unwrap().unwrap();
    assert_eq!(addrs, vec![SocketAddr::new(real_ip, 443)]);
    assert_eq!(mock.udp_count(), 1);
    assert_eq!(mock.tcp_count(), 1);

    fixture.finish(resolver);
}

#[test]
fn returns_nxdomain_without_retrying_fallback_server() {
    let primary = MockDnsServer::start(
        Box::new(|txid, qname, qtype| {
            // RCODE 3 = NXDOMAIN.
            UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 3, false, &[], &[]))
        }),
        None,
    );
    let fallback = MockDnsServer::start(
        Box::new(|txid, qname, qtype| {
            UdpBehavior::Reply(build_dns_reply(
                txid,
                qname,
                qtype,
                0,
                false,
                &[],
                &[(qname, IpAddr::V4(Ipv4Addr::new(1, 2, 3, 4)), 60)],
            ))
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![primary.addr, fallback.addr],
        family_preference: IpFamilyPreference::V4Only,
        max_attempts_per_server: 3,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx) = fixture.resolve(&resolver, "does-not-exist.test", 80, &cancel, None);
    let err = rx.recv_timeout(PATIENCE).unwrap().unwrap_err();
    assert!(
        matches!(err, DnsError::NxDomain),
        "expected NxDomain, got {err:?}"
    );
    assert_eq!(primary.udp_count(), 1);
    assert_eq!(fallback.udp_count(), 0);

    fixture.finish(resolver);
}

#[test]
fn cancels_in_flight_query_immediately_against_silent_drop_server() {
    let (seen_tx, seen_rx) = channel::<()>();
    let seen_tx = Mutex::new(Some(seen_tx));
    let silent = MockDnsServer::start(
        Box::new(move |_, _, _| {
            if let Some(tx) = seen_tx.lock().unwrap().take() {
                let _ = tx.send(());
            }
            UdpBehavior::SilentDrop
        }),
        None,
    );

    let fixture = Fixture::new();
    // Deliberately very long timeout (60s) so only immediate cancel can complete promptly.
    let config = DnsResolverConfig {
        servers: vec![silent.addr],
        family_preference: IpFamilyPreference::DualStackPreferV6,
        query_timeout: Duration::from_secs(60),
        max_attempts_per_server: 3,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (handle, outcome_rx) = fixture.resolve(&resolver, "silent.drop.test", 443, &cancel, None);

    // Wait deterministically until the mock server has received a UDP datagram (proving the
    // lookup is genuinely in flight on AsyncIo).
    seen_rx
        .recv_timeout(PATIENCE)
        .expect("mock server received in-flight DNS UDP query");

    handle.cancel();
    assert!(handle.is_canceled());
    assert!(cancel.load(Ordering::Acquire));

    let err = outcome_rx
        .recv_timeout(PATIENCE)
        .expect("canceled query delivered promptly")
        .unwrap_err();
    assert!(
        matches!(err, DnsError::Canceled),
        "expected Canceled, got {err:?}"
    );

    fixture.finish(resolver);
}

#[test]
fn retries_across_attempts_and_falls_back_to_second_server() {
    let failing = MockDnsServer::start(
        Box::new(|txid, qname, qtype| {
            // RCODE 2 = SERVFAIL.
            UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 2, false, &[], &[]))
        }),
        None,
    );
    let healthy_ip = IpAddr::V4(Ipv4Addr::new(198, 51, 100, 7));
    let healthy = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            UdpBehavior::Reply(build_dns_reply(
                txid,
                qname,
                qtype,
                0,
                false,
                &[],
                &[(qname, healthy_ip, 60)],
            ))
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![failing.addr, healthy.addr],
        family_preference: IpFamilyPreference::V4Only,
        max_attempts_per_server: 2,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx) = fixture.resolve(&resolver, "fallback.test", 8080, &cancel, None);
    let addrs = rx.recv_timeout(PATIENCE).unwrap().unwrap();
    assert_eq!(addrs, vec![SocketAddr::new(healthy_ip, 8080)]);
    assert_eq!(failing.udp_count(), 2);
    assert_eq!(healthy.udp_count(), 1);

    fixture.finish(resolver);
}

#[test]
fn live_reload_config_switches_static_hosts_and_upstream_server() {
    let ip_a = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1));
    let ip_b = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 2));
    let server_a = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            UdpBehavior::Reply(build_dns_reply(
                txid,
                qname,
                qtype,
                0,
                false,
                &[],
                &[(qname, ip_a, 300)],
            ))
        }),
        None,
    );
    let server_b = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            UdpBehavior::Reply(build_dns_reply(
                txid,
                qname,
                qtype,
                0,
                false,
                &[],
                &[(qname, ip_b, 300)],
            ))
        }),
        None,
    );

    let fixture = Fixture::new();
    let mut cfg1 = DnsResolverConfig {
        servers: vec![server_a.addr],
        family_preference: IpFamilyPreference::V4Only,
        ..DnsResolverConfig::default()
    };
    cfg1.static_hosts.insert(
        "static.reload.test".to_owned(),
        vec![IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1))],
    );
    let resolver = fixture.start_resolver(cfg1);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx) = fixture.resolve(&resolver, "static.reload.test", 80, &cancel, None);
    assert_eq!(
        rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 80)]
    );

    let (_, rx) = fixture.resolve(&resolver, "upstream.reload.test", 80, &cancel, None);
    assert_eq!(
        rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(ip_a, 80)]
    );
    assert_eq!(server_a.udp_count(), 1);
    assert_eq!(server_b.udp_count(), 0);

    // Live reload via non-refusable ControlInbox: switch static host and upstream server, and
    // clear cache so subsequent query hits server_b.
    let mut cfg2 = DnsResolverConfig {
        servers: vec![server_b.addr],
        family_preference: IpFamilyPreference::V4Only,
        clear_cache_on_reload: true,
        ..DnsResolverConfig::default()
    };
    cfg2.static_hosts.insert(
        "static.reload.test".to_owned(),
        vec![IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2))],
    );
    let snapshot = DnsConfigSnapshot::new(cfg2).expect("valid reload snapshot");
    resolver.reload_config(snapshot);

    let (_, rx) = fixture.resolve(&resolver, "static.reload.test", 80, &cancel, None);
    assert_eq!(
        rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2)), 80)]
    );

    let (_, rx) = fixture.resolve(&resolver, "upstream.reload.test", 80, &cancel, None);
    assert_eq!(
        rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(ip_b, 80)]
    );
    assert_eq!(server_b.udp_count(), 1);

    fixture.finish(resolver);
}

#[test]
fn refuses_new_queries_after_stop_returning_continuation_untouched_and_reports_no_servers() {
    let fixture = Fixture::new();
    let config = DnsResolverConfig::default(); // empty servers
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    // Uncached hostname with empty server list returns NoServers.
    let (_, rx) = fixture.resolve(&resolver, "uncached.test", 443, &cancel, None);
    let err = rx.recv_timeout(PATIENCE).unwrap().unwrap_err();
    assert!(
        matches!(err, DnsError::NoServers),
        "expected NoServers, got {err:?}"
    );

    // Stop resolver and verify refusal contract returns continuation untouched.
    let (stop_frame, stopped_rx) = signal_frame();
    resolver.stop(stop_frame);
    stopped_rx.recv_timeout(PATIENCE).expect("resolver stopped");
    assert!(resolver.is_stopped());

    let invoked = Arc::new(AtomicBool::new(false));
    let invoked_clone = invoked.clone();
    let refused = resolver
        .resolve(
            "after-stop.test",
            443,
            &cancel,
            None,
            Box::new(move |_| {
                invoked_clone.store(true, Ordering::Release);
                FrameBox::new(FrameHeader::new(1), NotifyFrame { tx: None })
            }),
        )
        .unwrap_err();
    assert_eq!(refused.reason, RefuseReason::Closed);
    assert!(
        !invoked.load(Ordering::Acquire),
        "refused continuation must never be invoked"
    );
    drop(refused.into_payload());

    fixture.finish(resolver);
}

#[test]
fn cancels_in_flight_tcp_fallback_immediately() {
    let (tcp_seen_tx, tcp_seen_rx) = channel::<()>();
    let (release_tx, release_rx) = channel::<()>();
    let tcp_seen_tx = Mutex::new(Some(tcp_seen_tx));
    let release_rx = Mutex::new(release_rx);

    let mock = MockDnsServer::start(
        Box::new(|txid, qname, qtype| {
            // Force TCP fallback via TC = 1.
            UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 0, true, &[], &[]))
        }),
        Some(Box::new(move |txid, qname, qtype| {
            if let Some(tx) = tcp_seen_tx.lock().unwrap().take() {
                let _ = tx.send(());
            }
            // Hold the TCP connection open until the test signals teardown.
            let _ = release_rx.lock().unwrap().recv_timeout(PATIENCE);
            build_dns_reply(txid, qname, qtype, 0, false, &[], &[])
        })),
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(60),
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (handle, outcome_rx) = fixture.resolve(&resolver, "tcp-cancel.test", 443, &cancel, None);

    tcp_seen_rx
        .recv_timeout(PATIENCE)
        .expect("mock TCP server received fallback DNS query");

    handle.cancel();
    let err = outcome_rx
        .recv_timeout(PATIENCE)
        .expect("canceled TCP fallback delivered promptly")
        .unwrap_err();
    assert!(
        matches!(err, DnsError::Canceled),
        "expected Canceled, got {err:?}"
    );

    let _ = release_tx.send(());
    fixture.finish(resolver);
}

#[test]
fn resolves_over_ipv6_loopback_upstream_when_available() {
    let Ok(udp) = UdpSocket::bind("[::1]:0") else {
        // Container/host without IPv6 loopback.
        return;
    };
    let server_addr = udp.local_addr().unwrap();
    udp.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let server_stop = stop.clone();
    let expected_v6 = IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 0x77));
    let server_thread = thread::spawn(move || {
        let mut buf = [0u8; 4096];
        while !server_stop.load(Ordering::Acquire) {
            let Ok((n, peer)) = udp.recv_from(&mut buf) else {
                continue;
            };
            if server_stop.load(Ordering::Acquire) || n == 0 {
                break;
            }
            if let Some((txid, qname, qtype)) = parse_query_packet(&buf[..n]) {
                let ips = if qtype == RecordType::Aaaa.as_u16() {
                    vec![(qname.as_str(), expected_v6, 60)]
                } else {
                    vec![]
                };
                let reply = build_dns_reply(txid, &qname, qtype, 0, false, &[], &ips);
                let _ = udp.send_to(&reply, peer);
            }
        }
    });

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![server_addr],
        family_preference: IpFamilyPreference::V6Only,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx) = fixture.resolve(&resolver, "ipv6-upstream.test", 443, &cancel, None);
    let addrs = rx.recv_timeout(PATIENCE).unwrap().unwrap();
    assert_eq!(addrs, vec![SocketAddr::new(expected_v6, 443)]);

    stop.store(true, Ordering::Release);
    if let Ok(wake) = UdpSocket::bind("[::1]:0") {
        let _ = wake.send_to(b"!", server_addr);
    }
    let _ = server_thread.join();
    fixture.finish(resolver);
}

#[test]
fn dual_stack_empty_noerror_plus_family_error_returns_error_not_no_records() {
    let mock = MockDnsServer::start(
        Box::new(|txid, qname, qtype| {
            if qtype == RecordType::A.as_u16() {
                // Empty NOERROR for A.
                UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 0, false, &[], &[]))
            } else {
                // SERVFAIL (RCODE = 2) for AAAA.
                UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 2, false, &[], &[]))
            }
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        family_preference: IpFamilyPreference::DualStackPreferV6,
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx) = fixture.resolve(&resolver, "empty-plus-err.test", 443, &cancel, None);
    let err = rx
        .recv_timeout(PATIENCE)
        .expect("lookup completes within patience")
        .unwrap_err();
    assert!(
        matches!(err, DnsError::ServerFailure),
        "empty NOERROR on A plus SERVFAIL on AAAA must return ServerFailure, got {err:?}"
    );

    fixture.finish(resolver);
}

#[test]
fn dual_stack_partial_success_with_family_error_is_returned_but_not_cached() {
    let v4 = IpAddr::V4(Ipv4Addr::new(198, 51, 100, 10));
    let v6 = IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 0x10));
    let aaaa_fails = Arc::new(AtomicBool::new(true));
    let aaaa_fails_srv = aaaa_fails.clone();

    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            if qtype == RecordType::A.as_u16() {
                UdpBehavior::Reply(build_dns_reply(
                    txid,
                    qname,
                    qtype,
                    0,
                    false,
                    &[],
                    &[(qname, v4, 60)],
                ))
            } else if aaaa_fails_srv.load(Ordering::Acquire) {
                UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 2, false, &[], &[]))
            } else {
                UdpBehavior::Reply(build_dns_reply(
                    txid,
                    qname,
                    qtype,
                    0,
                    false,
                    &[],
                    &[(qname, v6, 60)],
                ))
            }
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        family_preference: IpFamilyPreference::DualStackPreferV6,
        max_attempts_per_server: 1,
        cache_capacity: 64,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    // First lookup: A succeeds, AAAA returns SERVFAIL. Caller gets partial v4, NOT cached.
    let (_, rx1) = fixture.resolve(&resolver, "partial-cache.test", 443, &cancel, None);
    let addrs1 = rx1
        .recv_timeout(PATIENCE)
        .expect("first lookup completes")
        .expect("partial dual-stack result succeeds for caller");
    assert_eq!(addrs1, vec![SocketAddr::new(v4, 443)]);
    let queries_after_first = mock.udp_queries.load(Ordering::Acquire);
    assert!(queries_after_first >= 2);

    // Recover AAAA; second lookup must NOT hit a poisoned single-family cache entry.
    aaaa_fails.store(false, Ordering::Release);
    let (_, rx2) = fixture.resolve(&resolver, "partial-cache.test", 443, &cancel, None);
    let addrs2 = rx2
        .recv_timeout(PATIENCE)
        .expect("second lookup completes")
        .expect("recovered dual-stack result succeeds");
    assert_eq!(
        addrs2,
        vec![SocketAddr::new(v6, 443), SocketAddr::new(v4, 443)]
    );
    let queries_after_second = mock.udp_queries.load(Ordering::Acquire);
    assert!(
        queries_after_second > queries_after_first,
        "partial single-family result must not have been cached"
    );

    // Third lookup after clean dual-stack response MUST be served from cache.
    let (_, rx3) = fixture.resolve(&resolver, "partial-cache.test", 443, &cancel, None);
    let addrs3 = rx3
        .recv_timeout(PATIENCE)
        .expect("third lookup completes")
        .expect("cached dual-stack result succeeds");
    assert_eq!(addrs3, addrs2);
    assert_eq!(
        mock.udp_queries.load(Ordering::Acquire),
        queries_after_second,
        "healthy dual-stack lookup should be cached"
    );

    fixture.finish(resolver);
}

#[test]
fn delivers_ordered_and_unordered_outcomes_and_stop_after_immediate_drop_without_ingest_sink() {
    let ip = IpAddr::V4(Ipv4Addr::new(198, 51, 100, 42));
    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            UdpBehavior::Reply(build_dns_reply(
                txid,
                qname,
                qtype,
                0,
                false,
                &[],
                &[(qname, ip, 60)],
            ))
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        family_preference: IpFamilyPreference::V4Only,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    // Unordered continuation frame (pullable by workers directly).
    let (unordered_tx, unordered_rx) = channel();
    let _ = resolver
        .resolve(
            "unordered.native.test",
            443,
            &cancel,
            None,
            Box::new(move |outcome| {
                let mut header = FrameHeader::new(21);
                header.randomize_hash(99);
                FrameBox::new(
                    header,
                    DeliverOutcome {
                        tx: Some(unordered_tx),
                        outcome: Some(outcome),
                    },
                )
            }),
        )
        .unwrap_or_else(|r| panic!("resolve refused: {}", r.reason));
    assert_eq!(
        unordered_rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(ip, 443)]
    );

    // Ordered continuation frame (routed through request()).
    let (_, ordered_rx) = fixture.resolve(&resolver, "ordered.native.test", 8443, &cancel, None);
    assert_eq!(
        ordered_rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(ip, 8443)]
    );

    // Call stop() and immediately drop(resolver) before awaiting the stop waiter: the resolver's
    // Station must drain the emitted stop frame before detaching from the lattice.
    let (stop_tx, stop_rx) = channel();
    let mut stop_header = FrameHeader::new(22);
    stop_header.randomize_hash(77);
    let stop_frame = FrameBox::new(stop_header, NotifyFrame { tx: Some(stop_tx) });
    resolver.stop(stop_frame);
    drop(resolver);

    stop_rx
        .recv_timeout(PATIENCE)
        .expect("stop waiter drained before resolver source completed");
    assert_eq!(fixture.io.pending(), 0);
    fixture.io.complete_gracefully();
    fixture.lattice.close().wait();
}

#[test]
fn parse_resolv_conf_handles_nameservers_comments_search_domain_and_ndots() {
    let sample = "\
# Leading hash comment\r\n\
; Leading semicolon comment\n\
nameserver 10.96.0.10 # inline hash\r\n\
nameserver 10.96.0.10 ; duplicate ignored\n\
nameserver 2001:4860:4860::8888\n\
nameserver 2001:4860:4860::8888 ; duplicate v6 ignored\n\
nameserver fe80::1%eth0 ; zone-scoped IPv6 ignored\n\
nameserver not-an-ip\n\
nameserver [::1]\n\
domain first.example ignored.second\n\
search .Default.Svc.Cluster.Local. svc.cluster.local. CLUSTER.LOCAL svc.cluster.local ..bad.dot bad.dot.. a..b . ..\n\
options timeout:2 ndots:5 attempts:3\n\
options ndots:+2 ndots:-1 ndots:abc ndots:\n\
";
    let parsed = parse_resolv_conf(sample);
    assert_eq!(
        parsed,
        ResolvConf {
            nameservers: vec![
                SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 96, 0, 10)), 53),
                SocketAddr::new(
                    IpAddr::V6(Ipv6Addr::new(0x2001, 0x4860, 0x4860, 0, 0, 0, 0, 0x8888)),
                    53,
                ),
            ],
            search_domains: vec![
                "default.svc.cluster.local".to_owned(),
                "svc.cluster.local".to_owned(),
                "cluster.local".to_owned(),
            ],
            ndots: 5,
        }
    );

    // Last-wins: domain overrides prior search, and empty search clears previous domain/search.
    let domain_wins = parse_resolv_conf("search a.local b.local\ndomain Only.One. extra.ignored\n");
    assert_eq!(domain_wins.search_domains, vec!["only.one".to_owned()]);
    assert_eq!(domain_wins.ndots, DEFAULT_NDOTS);

    let cleared = parse_resolv_conf("domain kept.local\nsearch   # cleared\n");
    assert!(cleared.search_domains.is_empty());

    // ndots edge cases: 0, >15, >u32::MAX, and invalid tokens leave previous valid ndots intact.
    assert_eq!(parse_resolv_conf("options ndots:0\n").ndots, 0);
    assert_eq!(parse_resolv_conf("options ndots:15\n").ndots, MAX_NDOTS);
    assert_eq!(parse_resolv_conf("options ndots:16\n").ndots, MAX_NDOTS);
    assert_eq!(
        parse_resolv_conf("options ndots:9999999999999999999999999\n").ndots,
        MAX_NDOTS
    );
    assert_eq!(parse_resolv_conf("options ndots:+5\n").ndots, DEFAULT_NDOTS);
    assert_eq!(parse_resolv_conf("options ndots:-1\n").ndots, DEFAULT_NDOTS);
    assert_eq!(
        parse_resolv_conf("options ndots:5\noptions ndots:2\n").ndots,
        2
    );

    // Search domain normalization rejects repeated leading/trailing/internal dots.
    assert_eq!(
        normalize_search_domain(".Example.COM.").unwrap(),
        "example.com"
    );
    for bad in [
        "", ".", "..", "...", "..a.com", "a.com..", "a..com", "-a.com", "a-.com",
    ] {
        assert!(
            matches!(normalize_search_domain(bad), Err(DnsError::InvalidHost)),
            "expected InvalidHost for {bad:?}"
        );
    }
}

#[test]
fn read_bounded_text_and_from_system_constructors_behave_deterministically() {
    // Under bound and exact bound keep complete input even without trailing newline.
    let short = b"nameserver 1.1.1.1";
    assert_eq!(
        read_bounded_text(&short[..], 64).as_deref(),
        Some("nameserver 1.1.1.1")
    );
    assert_eq!(
        read_bounded_text(&short[..], short.len()).as_deref(),
        Some("nameserver 1.1.1.1")
    );

    // Oversized input truncates cleanly at the last newline within the bound.
    let multi = b"nameserver 1.1.1.1\nnameserver 8.8.8.8\nnameserver 9.9.9.9\n";
    let truncated = read_bounded_text(&multi[..], 28).expect("keeps first full line");
    assert_eq!(truncated, "nameserver 1.1.1.1\n");

    // Oversized input without any newline inside the bound drops partial data cleanly.
    let no_newline = b"nameserver 1.1.1.1 without newline";
    assert_eq!(read_bounded_text(&no_newline[..], 10), None);

    // Pure constructor combines resolv.conf and hosts texts while keeping defaults intact.
    let cfg = DnsResolverConfig::from_system_texts(
        Some("nameserver 127.0.0.53\nsearch svc.local\noptions ndots:5\n"),
        Some("127.0.0.1 localhost db\n"),
    );
    assert_eq!(
        cfg.servers,
        vec![SocketAddr::new(
            IpAddr::V4(Ipv4Addr::new(127, 0, 0, 53)),
            53
        )]
    );
    assert_eq!(cfg.search_domains, vec!["svc.local".to_owned()]);
    assert_eq!(cfg.ndots, 5);
    assert_eq!(
        cfg.static_hosts.get("db"),
        Some(&vec![IpAddr::V4(Ipv4Addr::LOCALHOST)])
    );
    assert!(cfg.validate().is_ok());

    // Cold-startup loader never panics and always yields a valid config.
    let sys_cfg = DnsResolverConfig::from_system();
    assert!(sys_cfg.validate().is_ok());
}

#[test]
fn config_and_snapshot_validate_search_domains_ndots_and_expand_candidates() {
    let mut cfg = DnsResolverConfig::default();
    assert_eq!(cfg.ndots, DEFAULT_NDOTS);
    assert!(cfg.search_domains.is_empty());

    // Out-of-range ndots rejected with rejected value in error.
    let mut bad_ndots = cfg.clone();
    bad_ndots.ndots = MAX_NDOTS + 1;
    let err = bad_ndots.validate().unwrap_err();
    assert_eq!(err, DnsConfigError::InvalidNdots(16));
    assert!(err.to_string().contains("16"));
    assert_eq!(
        DnsConfigSnapshot::new(bad_ndots),
        Err(DnsConfigError::InvalidNdots(16))
    );

    // Invalid search domain rejected by both validate() and DnsConfigSnapshot::new().
    for bad_domain in [
        "",
        ".",
        "..corp.local",
        "corp.local..",
        "corp..local",
        "bad host",
    ] {
        let mut bad_cfg = cfg.clone();
        bad_cfg.search_domains.push(bad_domain.to_owned());
        assert_eq!(
            bad_cfg.validate(),
            Err(DnsConfigError::InvalidSearchDomain(bad_domain.to_owned()))
        );
        assert_eq!(
            DnsConfigSnapshot::new(bad_cfg),
            Err(DnsConfigError::InvalidSearchDomain(bad_domain.to_owned()))
        );
    }

    // Valid snapshot normalizes and deduplicates search domains.
    cfg.ndots = 5;
    cfg.search_domains = vec![
        "Default.Svc.Cluster.Local.".to_owned(),
        ".svc.cluster.local".to_owned(),
        "SVC.CLUSTER.LOCAL.".to_owned(),
        "cluster.local".to_owned(),
    ];
    cfg.static_hosts.insert(
        "LocalDb".to_owned(),
        vec![IpAddr::V4(Ipv4Addr::new(10, 0, 0, 9))],
    );
    let snap = DnsConfigSnapshot::new(cfg).expect("valid snapshot");
    assert_eq!(snap.ndots(), 5);
    assert_eq!(
        snap.search_domains(),
        &[
            "default.svc.cluster.local".to_owned(),
            "svc.cluster.local".to_owned(),
            "cluster.local".to_owned(),
        ]
    );

    // Short service name with dot_count (0) < ndots (5): search suffixes first, bare last.
    assert_eq!(
        snap.resolve_candidates("api").unwrap(),
        vec![
            "api.default.svc.cluster.local",
            "api.svc.cluster.local",
            "api.cluster.local",
            "api",
        ]
    );

    // Host with dot_count (5) >= ndots (5): bare first, then search suffixes.
    assert_eq!(
        snap.resolve_candidates("a.b.c.d.e.f").unwrap(),
        vec![
            "a.b.c.d.e.f",
            "a.b.c.d.e.f.default.svc.cluster.local",
            "a.b.c.d.e.f.svc.cluster.local",
            "a.b.c.d.e.f.cluster.local",
        ]
    );

    // Trailing-dot FQDN bypasses search domains even when dot_count < ndots.
    assert_eq!(
        snap.resolve_candidates("api.internal.").unwrap(),
        vec!["api.internal"]
    );

    // `files dns` static host precedence: bare placed FIRST even when dot_count < ndots.
    assert_eq!(
        snap.resolve_candidates("LOCALDB").unwrap(),
        vec![
            "localdb",
            "localdb.default.svc.cluster.local",
            "localdb.svc.cluster.local",
            "localdb.cluster.local",
        ]
    );

    // Overlong (> 253 bytes) candidates are filtered out while exact 253-byte candidates stay,
    // and standalone expand_search_candidates deduplicates case-insensitively.
    let long_label = "a".repeat(60);
    let long_host = format!("{long_label}.{long_label}.{long_label}.{long_label}");
    assert_eq!(long_host.len(), 243);
    // 243 + 1 + 9 = 253 (fits), 243 + 1 + 10 = 254 (filtered).
    let domains = vec![
        "1234567890".to_owned(),
        "Fit9Chars".to_owned(),
        "fit9chars.".to_owned(),
    ];
    let expanded = expand_search_candidates(&long_host, &domains, 5, |_| false).unwrap();
    assert_eq!(expanded.len(), 2);
    assert_eq!(expanded[0].len(), MAX_DNS_NAME_TEXT_LEN);
    assert_eq!(expanded[0], format!("{long_host}.fit9chars"));
    assert_eq!(expanded[1], long_host);
}

#[test]
fn search_ndots_expands_on_nxdomain_and_caches_resolved_candidate() {
    let seen_queries = Arc::new(Mutex::new(Vec::<String>::new()));
    let seen_srv = seen_queries.clone();
    let expected_ip = IpAddr::V4(Ipv4Addr::new(10, 42, 0, 7));

    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            seen_srv.lock().unwrap().push(qname.to_owned());
            if qname == "payments.svc.cluster.local" {
                UdpBehavior::Reply(build_dns_reply(
                    txid,
                    qname,
                    qtype,
                    0,
                    false,
                    &[],
                    &[(qname, expected_ip, 120)],
                ))
            } else {
                // NXDOMAIN (RCODE = 3) for earlier candidates.
                UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 3, false, &[], &[]))
            }
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        search_domains: vec![
            "default.svc.cluster.local".to_owned(),
            "svc.cluster.local".to_owned(),
            "cluster.local".to_owned(),
        ],
        ndots: 5,
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(30),
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx) = fixture.resolve(&resolver, "payments", 8080, &cancel, None);
    let addrs = rx
        .recv_timeout(PATIENCE)
        .expect("search lookup completes")
        .expect("resolved via second search suffix");
    assert_eq!(addrs, vec![SocketAddr::new(expected_ip, 8080)]);
    assert_eq!(
        *seen_queries.lock().unwrap(),
        vec![
            "payments.default.svc.cluster.local".to_owned(),
            "payments.svc.cluster.local".to_owned(),
        ]
    );

    // Concrete candidate name is cached: resolving the concrete FQDN hits cache with zero UDP.
    let before_concrete = mock.udp_count();
    let (_, rx_concrete) = fixture.resolve(
        &resolver,
        "payments.svc.cluster.local.",
        8080,
        &cancel,
        None,
    );
    assert_eq!(
        rx_concrete.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(expected_ip, 8080)]
    );
    assert_eq!(mock.udp_count(), before_concrete);

    // Re-resolving "payments" probes candidate 0 (uncached NXDOMAIN), then hits cache on
    // candidate 1 without sending a second UDP query for candidate 1.
    let (_, rx_again) = fixture.resolve(&resolver, "payments", 8080, &cancel, None);
    assert_eq!(
        rx_again.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(expected_ip, 8080)]
    );
    assert_eq!(
        *seen_queries.lock().unwrap(),
        vec![
            "payments.default.svc.cluster.local".to_owned(),
            "payments.svc.cluster.local".to_owned(),
            "payments.default.svc.cluster.local".to_owned(),
        ]
    );

    fixture.finish(resolver);
}

#[test]
fn search_advances_on_no_records_and_exhausted_candidates_returns_nxdomain() {
    let seen_queries = Arc::new(Mutex::new(Vec::<String>::new()));
    let seen_srv = seen_queries.clone();
    let expected_ip = IpAddr::V4(Ipv4Addr::new(10, 42, 0, 8));

    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            seen_srv.lock().unwrap().push(qname.to_owned());
            match qname {
                // NOERROR with 0 answers -> NoRecords -> advance to next candidate.
                "worker.ns1.local" => {
                    UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 0, false, &[], &[]))
                }
                "worker.ns2.local" => UdpBehavior::Reply(build_dns_reply(
                    txid,
                    qname,
                    qtype,
                    0,
                    false,
                    &[],
                    &[(qname, expected_ip, 60)],
                )),
                _ => UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 3, false, &[], &[])),
            }
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        search_domains: vec!["ns1.local".to_owned(), "ns2.local".to_owned()],
        ndots: 5,
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(30),
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    // NoRecords on candidate 0 advances cleanly to candidate 1.
    let (_, rx) = fixture.resolve(&resolver, "worker", 9000, &cancel, None);
    assert_eq!(
        rx.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(expected_ip, 9000)]
    );
    assert_eq!(
        *seen_queries.lock().unwrap(),
        vec!["worker.ns1.local".to_owned(), "worker.ns2.local".to_owned()]
    );

    // Exhausted candidates: tries ns1, ns2, then bare, and returns NxDomain.
    seen_queries.lock().unwrap().clear();
    let (_, rx_miss) = fixture.resolve(&resolver, "missing", 9000, &cancel, None);
    let err = rx_miss.recv_timeout(PATIENCE).unwrap().unwrap_err();
    assert!(
        matches!(err, DnsError::NxDomain),
        "expected NxDomain after exhausting candidates, got {err:?}"
    );
    assert_eq!(
        *seen_queries.lock().unwrap(),
        vec![
            "missing.ns1.local".to_owned(),
            "missing.ns2.local".to_owned(),
            "missing".to_owned(),
        ]
    );

    fixture.finish(resolver);
}

#[test]
fn search_respects_static_hosts_precedence_and_trailing_dot_fqdn_bypass() {
    let seen_queries = Arc::new(Mutex::new(Vec::<String>::new()));
    let seen_srv = seen_queries.clone();
    let fqdn_ip = IpAddr::V4(Ipv4Addr::new(198, 51, 100, 99));

    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            seen_srv.lock().unwrap().push(qname.to_owned());
            if qname == "db" {
                UdpBehavior::Reply(build_dns_reply(
                    txid,
                    qname,
                    qtype,
                    0,
                    false,
                    &[],
                    &[(qname, fqdn_ip, 60)],
                ))
            } else {
                UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 3, false, &[], &[]))
            }
        }),
        None,
    );

    let fixture = Fixture::new();
    let mut config = DnsResolverConfig {
        servers: vec![mock.addr],
        search_domains: vec!["svc.cluster.local".to_owned()],
        ndots: 5,
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(30),
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let static_ip = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 55));
    config
        .static_hosts
        .insert("cache".to_owned(), vec![static_ip]);
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    // `files dns` precedence: "cache" hits static_hosts immediately with zero UDP traffic.
    let (_, rx_static) = fixture.resolve(&resolver, "cache", 6379, &cancel, None);
    assert_eq!(
        rx_static.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(static_ip, 6379)]
    );
    assert_eq!(mock.udp_count(), 0);

    // Trailing-dot FQDN "db." bypasses search_domains even with ndots:5.
    let (_, rx_fqdn) = fixture.resolve(&resolver, "db.", 5432, &cancel, None);
    assert_eq!(
        rx_fqdn.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(fqdn_ip, 5432)]
    );
    assert_eq!(*seen_queries.lock().unwrap(), vec!["db".to_owned()]);

    fixture.finish(resolver);
}

#[test]
fn search_stops_immediately_on_non_retryable_errors() {
    let seen_queries = Arc::new(Mutex::new(Vec::<String>::new()));
    let seen_srv = seen_queries.clone();
    let mock = MockDnsServer::start(
        Box::new(move |_, qname, _| {
            seen_srv.lock().unwrap().push(qname.to_owned());
            // Truncated/corrupt 4-byte packet -> MalformedPacket.
            UdpBehavior::Reply(vec![0x00, 0x01, 0x80, 0x00])
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        search_domains: vec!["first.local".to_owned(), "second.local".to_owned()],
        ndots: 5,
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(30),
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx) = fixture.resolve(&resolver, "broken", 443, &cancel, None);
    let err = rx.recv_timeout(PATIENCE).unwrap().unwrap_err();
    assert!(
        matches!(err, DnsError::MalformedPacket),
        "expected MalformedPacket, got {err:?}"
    );
    assert_eq!(
        *seen_queries.lock().unwrap(),
        vec!["broken.first.local".to_owned()],
        "non-retryable error must not probe subsequent candidates"
    );

    // NoServers also fails immediately without falling through to later candidates.
    let mut no_srv_cfg = DnsResolverConfig {
        servers: Vec::new(),
        search_domains: vec!["first.local".to_owned(), "second.local".to_owned()],
        ndots: 5,
        ..DnsResolverConfig::default()
    };
    no_srv_cfg.static_hosts.insert(
        "nosrv.second.local".to_owned(),
        vec![IpAddr::V4(Ipv4Addr::LOCALHOST)],
    );
    resolver.reload_config(DnsConfigSnapshot::new(no_srv_cfg).expect("valid snapshot"));

    let (_, rx_no_srv) = fixture.resolve(&resolver, "nosrv", 443, &cancel, None);
    let err = rx_no_srv.recv_timeout(PATIENCE).unwrap().unwrap_err();
    assert!(
        matches!(err, DnsError::NoServers),
        "expected NoServers, got {err:?}"
    );

    fixture.finish(resolver);
}

#[test]
fn search_cancels_mid_expansion_without_probing_remaining_candidates() {
    let seen_queries = Arc::new(Mutex::new(Vec::<String>::new()));
    let seen_srv = seen_queries.clone();
    let (second_seen_tx, second_seen_rx) = channel::<()>();
    let second_seen_tx = Mutex::new(Some(second_seen_tx));

    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            seen_srv.lock().unwrap().push(qname.to_owned());
            if qname == "svc.first.local" {
                UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 3, false, &[], &[]))
            } else {
                if let Some(tx) = second_seen_tx.lock().unwrap().take() {
                    let _ = tx.send(());
                }
                UdpBehavior::SilentDrop
            }
        }),
        None,
    );

    let fixture = Fixture::new();
    let config = DnsResolverConfig {
        servers: vec![mock.addr],
        search_domains: vec![
            "first.local".to_owned(),
            "second.local".to_owned(),
            "third.local".to_owned(),
        ],
        ndots: 5,
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(60),
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(config);
    let cancel = Arc::new(AtomicBool::new(false));

    let (handle, rx) = fixture.resolve(&resolver, "svc", 443, &cancel, None);
    second_seen_rx
        .recv_timeout(PATIENCE)
        .expect("resolver advanced to second candidate");

    handle.cancel();
    let err = rx
        .recv_timeout(PATIENCE)
        .expect("canceled search completed promptly")
        .unwrap_err();
    assert!(
        matches!(err, DnsError::Canceled),
        "expected Canceled, got {err:?}"
    );
    assert_eq!(
        *seen_queries.lock().unwrap(),
        vec!["svc.first.local".to_owned(), "svc.second.local".to_owned(),]
    );

    fixture.finish(resolver);
}

#[test]
fn reload_config_updates_search_domains_and_ndots() {
    let seen_queries = Arc::new(Mutex::new(Vec::<String>::new()));
    let seen_srv = seen_queries.clone();
    let ip_v1 = IpAddr::V4(Ipv4Addr::new(10, 10, 1, 1));
    let ip_v2 = IpAddr::V4(Ipv4Addr::new(10, 10, 2, 2));
    let ip_bare = IpAddr::V4(Ipv4Addr::new(10, 10, 3, 3));

    let mock = MockDnsServer::start(
        Box::new(move |txid, qname, qtype| {
            seen_srv.lock().unwrap().push(qname.to_owned());
            let ip = match qname {
                "app.v1.local" => Some(ip_v1),
                "app.v2.local" => Some(ip_v2),
                "app" => Some(ip_bare),
                _ => None,
            };
            if let Some(ip) = ip {
                UdpBehavior::Reply(build_dns_reply(
                    txid,
                    qname,
                    qtype,
                    0,
                    false,
                    &[],
                    &[(qname, ip, 60)],
                ))
            } else {
                UdpBehavior::Reply(build_dns_reply(txid, qname, qtype, 3, false, &[], &[]))
            }
        }),
        None,
    );

    let fixture = Fixture::new();
    let cfg1 = DnsResolverConfig {
        servers: vec![mock.addr],
        search_domains: vec!["v1.local".to_owned()],
        ndots: 5,
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(30),
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let resolver = fixture.start_resolver(cfg1);
    let cancel = Arc::new(AtomicBool::new(false));

    let (_, rx1) = fixture.resolve(&resolver, "app", 80, &cancel, None);
    assert_eq!(
        rx1.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(ip_v1, 80)]
    );

    // Reload to search v2.local.
    let cfg2 = DnsResolverConfig {
        servers: vec![mock.addr],
        search_domains: vec!["v2.local".to_owned()],
        ndots: 5,
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(30),
        max_attempts_per_server: 1,
        clear_cache_on_reload: true,
        ..DnsResolverConfig::default()
    };
    resolver.reload_config(DnsConfigSnapshot::new(cfg2).expect("valid cfg2"));

    let (_, rx2) = fixture.resolve(&resolver, "app", 80, &cancel, None);
    assert_eq!(
        rx2.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(ip_v2, 80)]
    );

    // Reload ndots to 0 so bare "app" is tried first ahead of search_domains.
    let cfg3 = DnsResolverConfig {
        servers: vec![mock.addr],
        search_domains: vec!["v2.local".to_owned()],
        ndots: 0,
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(30),
        max_attempts_per_server: 1,
        clear_cache_on_reload: true,
        ..DnsResolverConfig::default()
    };
    resolver.reload_config(DnsConfigSnapshot::new(cfg3).expect("valid cfg3"));

    let (_, rx3) = fixture.resolve(&resolver, "app", 80, &cancel, None);
    assert_eq!(
        rx3.recv_timeout(PATIENCE).unwrap().unwrap(),
        vec![SocketAddr::new(ip_bare, 80)]
    );
    assert_eq!(
        *seen_queries.lock().unwrap(),
        vec![
            "app.v1.local".to_owned(),
            "app.v2.local".to_owned(),
            "app".to_owned(),
        ]
    );

    fixture.finish(resolver);
}
