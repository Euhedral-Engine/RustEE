use euhedral_data_structures::sync::Callback;
use std::collections::BTreeMap;
use std::fmt;
use std::io;
use std::mem::take;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, SourceCell};
use euhedral_graph::clock::Clock;
use euhedral_hashing::hasher_api::{hash_str, mix, mix_with_zero_check};
use euhedral_io::{
    AsyncIo, Cancelled, IoBuf, IoDone, IoFrame, LimitPassed, OpId, OpOptions, OwnedSock, RawSock,
    UdpRecvDone, UdpSendDone, UdpSendMeta, UdpSocketOptions,
};

use super::{
    DNS_HEADER_LEN, DnsCache, DnsCancelHandle, DnsConfigError, DnsConfigSnapshot, DnsContinuation,
    DnsError, DnsIpRecord, DnsResolver, DnsResolverConfig, IpFamilyPreference,
    MIN_EDNS_UDP_PAYLOAD_SIZE, RecordType, decode_response, encode_query, filter_and_order_ips,
    normalize_host, parse_ip_literal,
};
use crate::error::{RefuseReason, Refused};
use crate::station::{Drive, Station};
use crate::timeouts::{Timeouts, Timer};

const FAMILY_A_IDX: usize = 0;
const FAMILY_AAAA_IDX: usize = 1;
const TCP_READ_CHUNK_BYTES: usize = 4096;

#[cfg(unix)]
#[inline]
fn raw_sock(socket: &OwnedSock) -> RawSock {
    socket.as_raw_fd()
}

#[cfg(windows)]
#[inline]
fn raw_sock(socket: &OwnedSock) -> RawSock {
    socket.as_raw_socket()
}

#[inline]
fn normalize_ip(ip: IpAddr) -> IpAddr {
    match ip {
        IpAddr::V6(v6) => v6.to_ipv4_mapped().map_or(IpAddr::V6(v6), IpAddr::V4),
        IpAddr::V4(v4) => IpAddr::V4(v4),
    }
}

#[inline]
fn peers_match(actual: SocketAddr, expected: SocketAddr) -> bool {
    actual.port() == expected.port() && normalize_ip(actual.ip()) == normalize_ip(expected.ip())
}

/// Reusable `IoFrame` delivering an `AsyncIo` completion directly into `DnsActor`'s station
/// without allocating a boxed closure.
struct DnsIoFrame<O: IntoDnsEvent + Send + 'static> {
    owner: Arc<DnsActor>,
    query_id: u64,
    family_idx: usize,
    kind: IoEventKind,
    outcome: Option<O>,
    delivered: bool,
}

#[derive(Clone, Copy)]
enum IoEventKind {
    UdpSend,
    UdpRecv,
    TcpConnect,
    TcpSend,
    TcpRecv,
}

impl<O: IntoDnsEvent + Send + 'static> DnsIoFrame<O> {
    fn new(
        owner: &Arc<DnsActor>,
        query_id: u64,
        family_idx: usize,
        kind: IoEventKind,
    ) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(0x444E_5349_4F46_524D);
        let seed = owner.frame_seed.fetch_add(1, Ordering::Relaxed);
        header.randomize_hash(seed.wrapping_add(1));
        TypedFrame::new(
            header,
            Self {
                owner: owner.clone(),
                query_id,
                family_idx,
                kind,
                outcome: None,
                delivered: false,
            },
        )
    }

    fn disarm(&mut self) {
        self.delivered = true;
        self.outcome = None;
    }
}

trait IntoDnsEvent: Sized {
    fn into_event(self, query_id: u64, family_idx: usize, kind: IoEventKind) -> DnsEvent;
}

impl IntoDnsEvent for UdpSendDone {
    fn into_event(self, query_id: u64, family_idx: usize, _kind: IoEventKind) -> DnsEvent {
        DnsEvent::UdpSent {
            query_id,
            family_idx,
            done: self,
        }
    }
}

impl IntoDnsEvent for UdpRecvDone {
    fn into_event(self, query_id: u64, family_idx: usize, _kind: IoEventKind) -> DnsEvent {
        DnsEvent::UdpReceived {
            query_id,
            family_idx,
            done: self,
        }
    }
}

impl IntoDnsEvent for io::Result<()> {
    fn into_event(self, query_id: u64, family_idx: usize, _kind: IoEventKind) -> DnsEvent {
        DnsEvent::TcpConnected {
            query_id,
            family_idx,
            result: self,
        }
    }
}

impl IntoDnsEvent for IoDone {
    fn into_event(self, query_id: u64, family_idx: usize, kind: IoEventKind) -> DnsEvent {
        match kind {
            IoEventKind::TcpSend => DnsEvent::TcpSent {
                query_id,
                family_idx,
                done: self,
            },
            IoEventKind::TcpRecv => DnsEvent::TcpReceived {
                query_id,
                family_idx,
                done: self,
            },
            _ => unreachable!("IoDone only used for TcpSend/TcpRecv"),
        }
    }
}

impl<O: IntoDnsEvent + Send + 'static> IoFrame<O> for DnsIoFrame<O> {
    fn complete_io(&mut self, _header: &mut FrameHeader, outcome: O) {
        self.outcome = Some(outcome);
    }
}

impl<O: IntoDnsEvent + Send + 'static> Frame for DnsIoFrame<O> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.deliver();
        Ok(())
    }
}

impl<O: IntoDnsEvent + Send + 'static> DnsIoFrame<O> {
    fn deliver(&mut self) {
        if self.delivered {
            return;
        }
        self.delivered = true;
        if let Some(outcome) = self.outcome.take() {
            self.owner
                .station
                .post(outcome.into_event(self.query_id, self.family_idx, self.kind));
        } else {
            self.owner.station.post(DnsEvent::IoAbandoned {
                query_id: self.query_id,
                family_idx: self.family_idx,
            });
        }
    }
}

impl<O: IntoDnsEvent + Send + 'static> Drop for DnsIoFrame<O> {
    fn drop(&mut self) {
        self.deliver();
    }
}

struct PendingResolve {
    query_id: u64,
    host: String,
    is_fqdn: bool,
    port: u16,
    cancel: Arc<AtomicBool>,
    deadline: Option<Instant>,
    actor: Weak<DnsActor>,
    then: Option<DnsContinuation>,
}

impl Drop for PendingResolve {
    fn drop(&mut self) {
        if let Some(then) = self.then.take()
            && let Some(actor) = self.actor.upgrade()
        {
            let _ = actor.station.emit(then(Err(DnsError::Canceled)));
        }
    }
}

enum DnsEvent {
    Resolve(PendingResolve),
    ReloadConfig(Arc<DnsConfigSnapshot>),
    CancelQuery(u64),
    AttemptTimeout {
        query_id: u64,
        family_idx: usize,
        attempt_gen: u64,
    },
    UdpSent {
        query_id: u64,
        family_idx: usize,
        done: UdpSendDone,
    },
    UdpReceived {
        query_id: u64,
        family_idx: usize,
        done: UdpRecvDone,
    },
    TcpConnected {
        query_id: u64,
        family_idx: usize,
        result: io::Result<()>,
    },
    TcpSent {
        query_id: u64,
        family_idx: usize,
        done: IoDone,
    },
    TcpReceived {
        query_id: u64,
        family_idx: usize,
        done: IoDone,
    },
    IoAbandoned {
        query_id: u64,
        family_idx: usize,
    },
    Stop(FrameBox),
    Released,
}

enum SubQueryOutcome {
    Records(Vec<DnsIpRecord>),
    NxDomain,
    Error(DnsError),
}

enum CandidateProbe {
    Resolved(Vec<SocketAddr>),
    Network(usize),
    Exhausted,
}

fn probe_sync_candidates(
    candidates: &[String],
    start_idx: usize,
    port: u16,
    config: &DnsConfigSnapshot,
    mut cache: Option<&mut DnsCache>,
    now: Instant,
) -> CandidateProbe {
    let pref = config.config().family_preference;
    for (idx, candidate) in candidates.iter().enumerate().skip(start_idx) {
        if let Some(static_ips) = config.lookup_static(candidate) {
            let ordered = filter_and_order_ips(static_ips, pref);
            if !ordered.is_empty() {
                let addrs = ordered
                    .into_iter()
                    .map(|ip| SocketAddr::new(ip, port))
                    .collect();
                return CandidateProbe::Resolved(addrs);
            }
            continue;
        }
        if let Some(cache) = cache.as_deref_mut()
            && let Some(cached_ips) = cache.get(candidate, pref, now)
        {
            let addrs = cached_ips
                .into_iter()
                .map(|ip| SocketAddr::new(ip, port))
                .collect();
            return CandidateProbe::Resolved(addrs);
        }
        return CandidateProbe::Network(idx);
    }
    CandidateProbe::Exhausted
}

struct SubQuery {
    qtype: RecordType,
    server_idx: usize,
    attempt: u32,
    attempt_gen: u64,
    timer: Option<Timer>,
    txid: u16,
    wire_query: Vec<u8>,
    attempt_deadline: Instant,
    timed_out_by_timer: bool,
    socket: Option<OwnedSock>,
    active_op: Option<OpId>,
    tcp_read_buf: Vec<u8>,
    tcp_expected_len: Option<usize>,
    last_error: Option<DnsError>,
}

impl SubQuery {
    fn new(qtype: RecordType, now: Instant) -> Self {
        Self {
            qtype,
            server_idx: 0,
            attempt: 0,
            attempt_gen: 0,
            timer: None,
            txid: 0,
            wire_query: Vec::new(),
            attempt_deadline: now,
            timed_out_by_timer: false,
            socket: None,
            active_op: None,
            tcp_read_buf: Vec::new(),
            tcp_expected_len: None,
            last_error: None,
        }
    }

    /// Generation 0 is never armed, so a pending attempt timeout becomes stale.
    fn cancel_timer(&mut self, station: &Station<DnsActor>) {
        if let Some(timer) = self.timer.take() {
            station.cancel(timer);
        }
        self.attempt_gen = 0;
    }

    fn close_socket(&mut self, io: Option<&AsyncIo>) {
        if let Some(sock) = self.socket.take() {
            if let Some(io) = io {
                io.forget_socket(raw_sock(&sock));
            }
            drop(sock);
        }
    }
}

struct InFlightQuery {
    candidates: Vec<String>,
    candidate_idx: usize,
    port: u16,
    cancel: Arc<AtomicBool>,
    canceled: bool,
    deadline: Option<Instant>,
    config: Arc<DnsConfigSnapshot>,
    config_gen: u64,
    actor: Weak<DnsActor>,
    then: Option<DnsContinuation>,
    subqueries: [Option<SubQuery>; 2],
    timer_slots: usize,
    outcomes: [Option<SubQueryOutcome>; 2],
}

impl InFlightQuery {
    #[inline]
    fn current_host(&self) -> &str {
        &self.candidates[self.candidate_idx]
    }

    #[inline]
    fn is_canceled(&self) -> bool {
        self.canceled || self.cancel.load(Ordering::Acquire)
    }

    #[inline]
    fn has_active_subqueries(&self) -> bool {
        self.subqueries[FAMILY_A_IDX].is_some() || self.subqueries[FAMILY_AAAA_IDX].is_some()
    }

    fn deliver(&mut self, station: &Station<DnsActor>, result: Result<Vec<SocketAddr>, DnsError>) {
        if let Some(then) = self.then.take() {
            let _ = station.emit(then(result));
        }
    }
}

impl Drop for InFlightQuery {
    fn drop(&mut self) {
        for sub in self.subqueries.iter_mut().flatten() {
            sub.close_socket(None);
        }
        if let Some(then) = self.then.take()
            && let Some(actor) = self.actor.upgrade()
        {
            let _ = actor.station.emit(then(Err(DnsError::Canceled)));
        }
    }
}

struct DnsState {
    io: Weak<AsyncIo>,
    config: Arc<DnsConfigSnapshot>,
    config_gen: u64,
    cache: DnsCache,
    active_queries: BTreeMap<u64, InFlightQuery>,
    reserved_timer_slots: usize,
    txid_seed: u64,
    txid_counter: u64,
    attempt_gen_counter: u64,
    stopping: bool,
    finished: bool,
    released: bool,
    completed: bool,
    stops: Vec<FrameBox>,
}

impl DnsState {
    fn next_txid(&mut self, host: &str, qtype: RecordType) -> u16 {
        self.txid_counter = self.txid_counter.wrapping_add(1);
        let h = mix(self.txid_seed
            ^ self.txid_counter.wrapping_mul(0x9E37_79B9_7F4A_7C15)
            ^ hash_str(host)
            ^ u64::from(qtype.as_u16()));
        ((h >> 32) ^ h) as u16
    }

    fn next_attempt_gen(&mut self) -> u64 {
        self.attempt_gen_counter = self.attempt_gen_counter.wrapping_add(1);
        self.attempt_gen_counter
    }
}

struct DnsActor {
    stopped: AtomicBool,
    next_query_id: AtomicU64,
    frame_seed: AtomicU64,
    state: SourceCell<DnsState>,
    station: Station<DnsActor>,
}

impl LatticeSource for DnsActor {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.station.add_downstream(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.station.pull(consumer, stop, demand)
    }

    fn request(&self, demand: u64) {
        self.station.request(demand);
    }

    fn complete(&self) {
        self.station.complete();
    }

    fn is_complete(&self) -> bool {
        self.station.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.station.on_complete(callback)
    }
}

impl Drive for DnsActor {
    type Event = DnsEvent;

    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, event: Self::Event) {
        let mut state = self.state.enter();
        match event {
            DnsEvent::Resolve(req) => self.on_resolve(&mut state, req),
            DnsEvent::ReloadConfig(snapshot) => self.on_reload_config(&mut state, snapshot),
            DnsEvent::CancelQuery(query_id) => self.on_cancel_query(&mut state, query_id),
            DnsEvent::AttemptTimeout {
                query_id,
                family_idx,
                attempt_gen,
            } => self.on_attempt_timeout(&mut state, query_id, family_idx, attempt_gen),
            DnsEvent::UdpSent {
                query_id,
                family_idx,
                done,
            } => self.on_udp_sent(&mut state, query_id, family_idx, done),
            DnsEvent::UdpReceived {
                query_id,
                family_idx,
                done,
            } => self.on_udp_received(&mut state, query_id, family_idx, done),
            DnsEvent::TcpConnected {
                query_id,
                family_idx,
                result,
            } => self.on_tcp_connected(&mut state, query_id, family_idx, result),
            DnsEvent::TcpSent {
                query_id,
                family_idx,
                done,
            } => self.on_tcp_sent(&mut state, query_id, family_idx, done),
            DnsEvent::TcpReceived {
                query_id,
                family_idx,
                done,
            } => self.on_tcp_received(&mut state, query_id, family_idx, done),
            DnsEvent::IoAbandoned {
                query_id,
                family_idx,
            } => self.on_io_abandoned(&mut state, query_id, family_idx),
            DnsEvent::Stop(frame) => self.on_stop(&mut state, frame),
            DnsEvent::Released => self.on_released(&mut state),
        }
    }
}

impl DnsActor {
    fn on_resolve(self: &Arc<Self>, state: &mut DnsState, mut req: PendingResolve) {
        let Some(then) = req.then.take() else {
            return;
        };
        if state.stopping || state.finished || req.cancel.load(Ordering::Acquire) {
            let _ = self.station.emit(then(Err(DnsError::Canceled)));
            return;
        }
        let now = self.station.now();
        if req.deadline.is_some_and(|d| now >= d) {
            let _ = self.station.emit(then(Err(DnsError::Timeout)));
            return;
        }

        let pref = state.config.config().family_preference;

        // Fast path 1: raw normalized host in static hosts (`files dns` precedence).
        if let Some(static_ips) = state.config.lookup_static(&req.host) {
            let ordered = filter_and_order_ips(static_ips, pref);
            let result = if ordered.is_empty() {
                Err(DnsError::NoRecords)
            } else {
                Ok(ordered
                    .into_iter()
                    .map(|ip| SocketAddr::new(ip, req.port))
                    .collect())
            };
            let _ = self.station.emit(then(result));
            return;
        }

        let candidates = state
            .config
            .candidates_for_normalized(take(&mut req.host), req.is_fqdn);

        // Fast path 2: advance through any leading static-hosts or cache hits in candidate order.
        let candidate_idx = match probe_sync_candidates(
            &candidates,
            0,
            req.port,
            &state.config,
            Some(&mut state.cache),
            now,
        ) {
            CandidateProbe::Resolved(addrs) => {
                let _ = self.station.emit(then(Ok(addrs)));
                return;
            }
            CandidateProbe::Exhausted => {
                let _ = self.station.emit(then(Err(DnsError::NoRecords)));
                return;
            }
            CandidateProbe::Network(idx) => idx,
        };

        // Network resolution requires at least one configured upstream server.
        if state.config.config().servers.is_empty() {
            let _ = self.station.emit(then(Err(DnsError::NoServers)));
            return;
        }

        let cfg = state.config.config();
        let timer_slots = usize::from(pref.wants_v4()) + usize::from(pref.wants_v6());
        let needed = state.reserved_timer_slots.checked_add(timer_slots);
        let Some(total) = needed.filter(|&total| {
            cfg.max_attempt_timers.is_none_or(|limit| total <= limit)
                && self.station.reserve_timer_slots(total)
        }) else {
            let _ = self.station.emit(then(Err(DnsError::Io(io::Error::other(
                "DNS timer capacity exhausted",
            )))));
            return;
        };
        let subqueries = [
            pref.wants_v4().then(|| SubQuery::new(RecordType::A, now)),
            pref.wants_v6()
                .then(|| SubQuery::new(RecordType::Aaaa, now)),
        ];
        let query = InFlightQuery {
            candidates,
            candidate_idx,
            port: req.port,
            cancel: req.cancel.clone(),
            canceled: false,
            deadline: req.deadline,
            config: state.config.clone(),
            config_gen: state.config_gen,
            actor: Arc::downgrade(self),
            then: Some(then),
            subqueries,
            timer_slots,
            outcomes: [None, None],
        };
        let query_id = req.query_id;
        state.active_queries.insert(query_id, query);
        state.reserved_timer_slots = total;

        if pref.wants_v4() {
            self.start_udp_attempt(state, query_id, FAMILY_A_IDX);
        }
        if pref.wants_v6() {
            self.start_udp_attempt(state, query_id, FAMILY_AAAA_IDX);
        }
    }

    fn on_reload_config(&self, state: &mut DnsState, snapshot: Arc<DnsConfigSnapshot>) {
        let cfg = snapshot.config();
        state.cache.reconfigure(
            cfg.cache_capacity,
            cfg.min_ttl,
            cfg.max_ttl,
            cfg.clear_cache_on_reload,
        );
        state.config = snapshot;
        state.config_gen = state.config_gen.wrapping_add(1);
    }

    fn on_cancel_query(self: &Arc<Self>, state: &mut DnsState, query_id: u64) {
        let io = state.io.upgrade();
        let Some(query) = state.active_queries.get_mut(&query_id) else {
            return;
        };
        query.canceled = true;
        let mut canceled_any_op = false;
        for family_idx in [FAMILY_A_IDX, FAMILY_AAAA_IDX] {
            if let Some(sub) = query.subqueries[family_idx].as_mut() {
                sub.cancel_timer(&self.station);
                if let Some(op_id) = sub.active_op {
                    canceled_any_op = true;
                    if let Some(io) = io.as_deref() {
                        io.cancel(op_id);
                    }
                } else {
                    sub.close_socket(io.as_deref());
                    query.subqueries[family_idx] = None;
                    query.outcomes[family_idx] = Some(SubQueryOutcome::Error(DnsError::Canceled));
                }
            }
        }
        if !canceled_any_op || !query.has_active_subqueries() {
            self.maybe_finish_query(state, query_id);
        }
    }

    fn on_attempt_timeout(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        attempt_gen: u64,
    ) {
        let io = state.io.upgrade();
        let Some(query) = state.active_queries.get_mut(&query_id) else {
            return;
        };
        let Some(sub) = query.subqueries[family_idx].as_mut() else {
            return;
        };
        if sub.attempt_gen != attempt_gen {
            return;
        }
        sub.timer = None;
        sub.timed_out_by_timer = true;
        if let Some(op_id) = sub.active_op
            && let Some(io) = io.as_deref()
        {
            io.cancel(op_id);
        }
    }

    fn start_udp_attempt(self: &Arc<Self>, state: &mut DnsState, query_id: u64, family_idx: usize) {
        let now = self.station.now();
        let io_arc = state.io.upgrade();

        let (host, qtype, server, edns_size, query_timeout, deadline, is_canceled) = {
            let Some(query) = state.active_queries.get(&query_id) else {
                return;
            };
            let Some(sub) = query.subqueries[family_idx].as_ref() else {
                return;
            };
            let cfg = query.config.config();
            (
                query.current_host().to_owned(),
                sub.qtype,
                cfg.servers[sub.server_idx],
                cfg.edns_udp_payload_size,
                cfg.query_timeout,
                query.deadline,
                query.is_canceled(),
            )
        };

        if is_canceled {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        }

        let per_attempt = now.checked_add(query_timeout).unwrap_or(now);
        let attempt_deadline = match deadline {
            Some(overall) => overall.min(per_attempt),
            None => per_attempt,
        };
        let remaining = attempt_deadline.saturating_duration_since(now);
        if remaining.is_zero() {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Timeout),
            );
            return;
        }

        let Some(io) = io_arc else {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        };

        let txid = state.next_txid(&host, qtype);
        let attempt_gen = state.next_attempt_gen();
        let wire_query = match encode_query(txid, &host, qtype, edns_size) {
            Ok(wire) => wire,
            Err(err) => {
                self.finish_subquery(state, query_id, family_idx, SubQueryOutcome::Error(err));
                return;
            }
        };

        let bind_addr = if server.is_ipv4() {
            SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))
        } else {
            SocketAddr::V6(SocketAddrV6::new(Ipv6Addr::UNSPECIFIED, 0, 0, 0))
        };
        let udp_opts = UdpSocketOptions {
            dual_stack: false,
            broadcast: false,
            reuse_addr: false,
            recv_buf_bytes: None,
            send_buf_bytes: None,
            dont_fragment: false,
            enable_pktinfo: false,
            enable_ecn: false,
            enable_gro: false,
        };

        let sock = match io.udp_socket_bind(bind_addr, udp_opts) {
            Ok((sock, _caps)) => sock,
            Err(err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                return;
            }
        };
        let raw = raw_sock(&sock);

        {
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                io.forget_socket(raw);
                return;
            };
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                io.forget_socket(raw);
                return;
            };
            sub.cancel_timer(&self.station);
            sub.close_socket(Some(&io));
            sub.txid = txid;
            sub.attempt_gen = attempt_gen;
            sub.attempt_deadline = attempt_deadline;
            let Ok(timer) =
                self.station
                    .arm_reserved(attempt_deadline, |_| DnsEvent::AttemptTimeout {
                        query_id,
                        family_idx,
                        attempt_gen,
                    })
            else {
                io.forget_socket(raw);
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Io(io::Error::other(
                        "DNS timer capacity exhausted",
                    ))),
                );
                return;
            };
            sub.timer = Some(timer);
            sub.timed_out_by_timer = false;
            sub.wire_query = wire_query.clone();
            sub.socket = Some(sock);
        }

        let filled = wire_query.len();
        let frame =
            DnsIoFrame::<UdpSendDone>::new(self, query_id, family_idx, IoEventKind::UdpSend);
        let meta = UdpSendMeta {
            peer: server,
            local_ip: None,
            ecn: None,
            gso_stride: None,
        };
        match io.send_udp_frame_with(
            raw,
            IoBuf {
                bytes: wire_query,
                filled,
            },
            meta,
            OpOptions {
                limit: Some(remaining),
            },
            frame,
        ) {
            Ok(op_id) => {
                if let Some(sub) = state
                    .active_queries
                    .get_mut(&query_id)
                    .and_then(|q| q.subqueries[family_idx].as_mut())
                {
                    sub.active_op = Some(op_id);
                }
            }
            Err(mut refused) => {
                refused.then.disarm();
                self.record_error_and_retry(
                    state,
                    query_id,
                    family_idx,
                    DnsError::Io(refused.error),
                );
            }
        }
    }

    fn on_udp_sent(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        done: UdpSendDone,
    ) {
        let (canceled, timed_out_by_timer, recv_cap) = {
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                return;
            };
            let canceled = query.is_canceled();
            let cap = usize::from(query.config.config().edns_udp_payload_size)
                .max(usize::from(MIN_EDNS_UDP_PAYLOAD_SIZE));
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                return;
            };
            sub.active_op = None;
            (canceled, sub.timed_out_by_timer, cap)
        };

        if canceled {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        }

        match done.result {
            Ok(_) => {
                let mut buf = done.buf.bytes;
                buf.resize(recv_cap, 0);
                self.arm_udp_recv(state, query_id, family_idx, buf);
            }
            Err(err) if Cancelled::is(&err) => {
                if timed_out_by_timer {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                } else {
                    self.finish_subquery(
                        state,
                        query_id,
                        family_idx,
                        SubQueryOutcome::Error(DnsError::Canceled),
                    );
                }
            }
            Err(err) if LimitPassed::is(&err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
            }
            Err(err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
            }
        }
    }

    fn arm_udp_recv(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        buf: Vec<u8>,
    ) {
        let now = self.station.now();
        let io_arc = state.io.upgrade();
        let (raw, attempt_deadline, canceled) = {
            let Some(query) = state.active_queries.get(&query_id) else {
                return;
            };
            let Some(sub) = query.subqueries[family_idx].as_ref() else {
                return;
            };
            let Some(sock) = sub.socket.as_ref() else {
                return;
            };
            (raw_sock(sock), sub.attempt_deadline, query.is_canceled())
        };

        if canceled {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        }
        let remaining = attempt_deadline.saturating_duration_since(now);
        if remaining.is_zero() {
            self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
            return;
        }
        let Some(io) = io_arc else {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        };

        let frame =
            DnsIoFrame::<UdpRecvDone>::new(self, query_id, family_idx, IoEventKind::UdpRecv);
        match io.recv_udp_frame_with(
            raw,
            IoBuf {
                bytes: buf,
                filled: 0,
            },
            OpOptions {
                limit: Some(remaining),
            },
            frame,
        ) {
            Ok(op_id) => {
                if let Some(sub) = state
                    .active_queries
                    .get_mut(&query_id)
                    .and_then(|q| q.subqueries[family_idx].as_mut())
                {
                    sub.active_op = Some(op_id);
                }
            }
            Err(mut refused) => {
                refused.then.disarm();
                self.record_error_and_retry(
                    state,
                    query_id,
                    family_idx,
                    DnsError::Io(refused.error),
                );
            }
        }
    }

    fn on_udp_received(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        done: UdpRecvDone,
    ) {
        let (
            canceled,
            timed_out_by_timer,
            expected_server,
            expected_txid,
            host,
            qtype,
            max_cname_hops,
        ) = {
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                return;
            };
            let canceled = query.is_canceled();
            let host = query.current_host().to_owned();
            let cfg = query.config.config();
            let max_cname_hops = cfg.max_cname_hops;
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                return;
            };
            sub.active_op = None;
            let expected_server = cfg.servers[sub.server_idx];
            (
                canceled,
                sub.timed_out_by_timer,
                expected_server,
                sub.txid,
                host,
                sub.qtype,
                max_cname_hops,
            )
        };

        if canceled {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        }

        let meta = match done.result {
            Ok(meta) => meta,
            Err(err) if Cancelled::is(&err) => {
                if timed_out_by_timer {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                } else {
                    self.finish_subquery(
                        state,
                        query_id,
                        family_idx,
                        SubQueryOutcome::Error(DnsError::Canceled),
                    );
                }
                return;
            }
            Err(err) if LimitPassed::is(&err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                return;
            }
            Err(err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                return;
            }
        };

        // Off-path UDP spoofing defense: discard any datagram whose source peer does not
        // match the expected upstream server and re-arm receive until `attempt_deadline`.
        if !peers_match(meta.peer, expected_server) {
            if timed_out_by_timer {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
            } else {
                self.arm_udp_recv(state, query_id, family_idx, done.buf.bytes);
            }
            return;
        }

        let packet_len = meta.bytes_received.min(done.buf.bytes.len());
        let packet = &done.buf.bytes[..packet_len];
        match decode_response(packet, expected_txid, &host, qtype, max_cname_hops) {
            Ok(decoded) if decoded.truncated => {
                self.start_tcp_fallback(state, query_id, family_idx);
            }
            Ok(decoded) => {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Records(decoded.records),
                );
            }
            Err(DnsError::NxDomain) => {
                self.finish_subquery(state, query_id, family_idx, SubQueryOutcome::NxDomain);
            }
            Err(DnsError::TooManyCnameHops) => {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::TooManyCnameHops),
                );
            }
            Err(err) => {
                self.record_error_and_retry(state, query_id, family_idx, err);
            }
        }
    }

    fn start_tcp_fallback(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
    ) {
        let now = self.station.now();
        let io_arc = state.io.upgrade();
        let (server, query_timeout, deadline, canceled) = {
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                return;
            };
            let canceled = query.is_canceled();
            let deadline = query.deadline;
            let cfg = query.config.config();
            let query_timeout = cfg.query_timeout;
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                return;
            };
            sub.cancel_timer(&self.station);
            sub.close_socket(io_arc.as_deref());
            (
                cfg.servers[sub.server_idx],
                query_timeout,
                deadline,
                canceled,
            )
        };

        if canceled {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        }

        let per_attempt = now.checked_add(query_timeout).unwrap_or(now);
        let attempt_deadline = match deadline {
            Some(overall) => overall.min(per_attempt),
            None => per_attempt,
        };
        let remaining = attempt_deadline.saturating_duration_since(now);
        if remaining.is_zero() {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Timeout),
            );
            return;
        }

        let Some(io) = io_arc else {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        };

        let sock = match io.socket_for(server) {
            Ok(sock) => sock,
            Err(err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                return;
            }
        };
        let raw = raw_sock(&sock);
        let attempt_gen = state.next_attempt_gen();

        {
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                io.forget_socket(raw);
                return;
            };
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                io.forget_socket(raw);
                return;
            };
            sub.attempt_gen = attempt_gen;
            sub.attempt_deadline = attempt_deadline;
            let Ok(timer) =
                self.station
                    .arm_reserved(attempt_deadline, |_| DnsEvent::AttemptTimeout {
                        query_id,
                        family_idx,
                        attempt_gen,
                    })
            else {
                io.forget_socket(raw);
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(DnsError::Io(io::Error::other(
                        "DNS timer capacity exhausted",
                    ))),
                );
                return;
            };
            sub.timer = Some(timer);
            sub.timed_out_by_timer = false;
            sub.socket = Some(sock);
            sub.tcp_read_buf.clear();
            sub.tcp_expected_len = None;
        }

        let frame =
            DnsIoFrame::<io::Result<()>>::new(self, query_id, family_idx, IoEventKind::TcpConnect);
        match io.connect_frame_with(
            raw,
            server,
            OpOptions {
                limit: Some(remaining),
            },
            frame,
        ) {
            Ok(op_id) => {
                if let Some(sub) = state
                    .active_queries
                    .get_mut(&query_id)
                    .and_then(|q| q.subqueries[family_idx].as_mut())
                {
                    sub.active_op = Some(op_id);
                }
            }
            Err(mut refused) => {
                refused.then.disarm();
                self.record_error_and_retry(
                    state,
                    query_id,
                    family_idx,
                    DnsError::Io(refused.error),
                );
            }
        }
    }

    fn on_tcp_connected(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        result: io::Result<()>,
    ) {
        let now = self.station.now();
        let io_arc = state.io.upgrade();
        let (canceled, timed_out_by_timer, attempt_deadline, raw, wire_query) = {
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                return;
            };
            let canceled = query.is_canceled();
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                return;
            };
            sub.active_op = None;
            let Some(sock) = sub.socket.as_ref() else {
                return;
            };
            (
                canceled,
                sub.timed_out_by_timer,
                sub.attempt_deadline,
                raw_sock(sock),
                sub.wire_query.clone(),
            )
        };

        if canceled {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        }

        match result {
            Ok(()) => {}
            Err(err) if Cancelled::is(&err) => {
                if timed_out_by_timer {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                } else {
                    self.finish_subquery(
                        state,
                        query_id,
                        family_idx,
                        SubQueryOutcome::Error(DnsError::Canceled),
                    );
                }
                return;
            }
            Err(err) if LimitPassed::is(&err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                return;
            }
            Err(err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                return;
            }
        }

        let remaining = attempt_deadline.saturating_duration_since(now);
        if remaining.is_zero() {
            self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
            return;
        }
        let Some(io) = io_arc else {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        };

        let Ok(wire_len) = u16::try_from(wire_query.len()) else {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::MalformedPacket),
            );
            return;
        };
        let mut framed = Vec::with_capacity(2 + wire_query.len());
        framed.extend_from_slice(&wire_len.to_be_bytes());
        framed.extend_from_slice(&wire_query);
        let filled = framed.len();

        let frame = DnsIoFrame::<IoDone>::new(self, query_id, family_idx, IoEventKind::TcpSend);
        match io.send_frame_with(
            raw,
            IoBuf {
                bytes: framed,
                filled,
            },
            OpOptions {
                limit: Some(remaining),
            },
            frame,
        ) {
            Ok(op_id) => {
                if let Some(sub) = state
                    .active_queries
                    .get_mut(&query_id)
                    .and_then(|q| q.subqueries[family_idx].as_mut())
                {
                    sub.active_op = Some(op_id);
                }
            }
            Err(mut refused) => {
                refused.then.disarm();
                self.record_error_and_retry(
                    state,
                    query_id,
                    family_idx,
                    DnsError::Io(refused.error),
                );
            }
        }
    }

    fn on_tcp_sent(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        done: IoDone,
    ) {
        let (canceled, timed_out_by_timer) = {
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                return;
            };
            let canceled = query.is_canceled();
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                return;
            };
            sub.active_op = None;
            (canceled, sub.timed_out_by_timer)
        };

        if canceled {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        }

        match done.result {
            Ok(_) => {
                let mut buf = done.buf.bytes;
                buf.resize(TCP_READ_CHUNK_BYTES, 0);
                self.arm_tcp_recv(state, query_id, family_idx, buf);
            }
            Err(err) if Cancelled::is(&err) => {
                if timed_out_by_timer {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                } else {
                    self.finish_subquery(
                        state,
                        query_id,
                        family_idx,
                        SubQueryOutcome::Error(DnsError::Canceled),
                    );
                }
            }
            Err(err) if LimitPassed::is(&err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
            }
            Err(err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
            }
        }
    }

    fn arm_tcp_recv(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        buf: Vec<u8>,
    ) {
        let now = self.station.now();
        let io_arc = state.io.upgrade();
        let (raw, attempt_deadline, canceled) = {
            let Some(query) = state.active_queries.get(&query_id) else {
                return;
            };
            let Some(sub) = query.subqueries[family_idx].as_ref() else {
                return;
            };
            let Some(sock) = sub.socket.as_ref() else {
                return;
            };
            (raw_sock(sock), sub.attempt_deadline, query.is_canceled())
        };

        if canceled {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        }
        let remaining = attempt_deadline.saturating_duration_since(now);
        if remaining.is_zero() {
            self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
            return;
        }
        let Some(io) = io_arc else {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        };

        let frame = DnsIoFrame::<IoDone>::new(self, query_id, family_idx, IoEventKind::TcpRecv);
        match io.recv_frame_with(
            raw,
            IoBuf {
                bytes: buf,
                filled: 0,
            },
            OpOptions {
                limit: Some(remaining),
            },
            frame,
        ) {
            Ok(op_id) => {
                if let Some(sub) = state
                    .active_queries
                    .get_mut(&query_id)
                    .and_then(|q| q.subqueries[family_idx].as_mut())
                {
                    sub.active_op = Some(op_id);
                }
            }
            Err(mut refused) => {
                refused.then.disarm();
                self.record_error_and_retry(
                    state,
                    query_id,
                    family_idx,
                    DnsError::Io(refused.error),
                );
            }
        }
    }

    fn on_tcp_received(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        done: IoDone,
    ) {
        let (canceled, timed_out_by_timer, expected_txid, host, qtype, max_cname_hops) = {
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                return;
            };
            let canceled = query.is_canceled();
            let host = query.current_host().to_owned();
            let max_cname_hops = query.config.config().max_cname_hops;
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                return;
            };
            sub.active_op = None;
            (
                canceled,
                sub.timed_out_by_timer,
                sub.txid,
                host,
                sub.qtype,
                max_cname_hops,
            )
        };

        if canceled {
            self.finish_subquery(
                state,
                query_id,
                family_idx,
                SubQueryOutcome::Error(DnsError::Canceled),
            );
            return;
        }

        let n = match done.result {
            Ok(0) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::MalformedPacket);
                return;
            }
            Ok(n) => n,
            Err(err) if Cancelled::is(&err) => {
                if timed_out_by_timer {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                } else {
                    self.finish_subquery(
                        state,
                        query_id,
                        family_idx,
                        SubQueryOutcome::Error(DnsError::Canceled),
                    );
                }
                return;
            }
            Err(err) if LimitPassed::is(&err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                return;
            }
            Err(err) => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::Io(err));
                return;
            }
        };

        enum TcpProgress {
            NeedMore,
            Malformed,
            Complete(Vec<u8>),
        }

        let progress = {
            let Some(sub) = state
                .active_queries
                .get_mut(&query_id)
                .and_then(|q| q.subqueries[family_idx].as_mut())
            else {
                return;
            };
            let received = n.min(done.buf.bytes.len());
            sub.tcp_read_buf
                .extend_from_slice(&done.buf.bytes[..received]);

            if sub.tcp_expected_len.is_none() && sub.tcp_read_buf.len() >= 2 {
                let expected = usize::from(u16::from_be_bytes([
                    sub.tcp_read_buf[0],
                    sub.tcp_read_buf[1],
                ]));
                if expected < DNS_HEADER_LEN {
                    TcpProgress::Malformed
                } else {
                    sub.tcp_expected_len = Some(expected);
                    if sub.tcp_read_buf.len() >= 2 + expected {
                        TcpProgress::Complete(sub.tcp_read_buf[2..2 + expected].to_vec())
                    } else {
                        TcpProgress::NeedMore
                    }
                }
            } else if let Some(expected) = sub.tcp_expected_len {
                if sub.tcp_read_buf.len() >= 2 + expected {
                    TcpProgress::Complete(sub.tcp_read_buf[2..2 + expected].to_vec())
                } else {
                    TcpProgress::NeedMore
                }
            } else {
                TcpProgress::NeedMore
            }
        };

        match progress {
            TcpProgress::NeedMore => {
                if timed_out_by_timer {
                    self.record_error_and_retry(state, query_id, family_idx, DnsError::Timeout);
                } else {
                    self.arm_tcp_recv(state, query_id, family_idx, done.buf.bytes);
                }
            }
            TcpProgress::Malformed => {
                self.record_error_and_retry(state, query_id, family_idx, DnsError::MalformedPacket);
            }
            TcpProgress::Complete(wire_packet) => {
                match decode_response(&wire_packet, expected_txid, &host, qtype, max_cname_hops) {
                    Ok(decoded) if decoded.truncated => {
                        self.record_error_and_retry(
                            state,
                            query_id,
                            family_idx,
                            DnsError::MalformedPacket,
                        );
                    }
                    Ok(decoded) => {
                        self.finish_subquery(
                            state,
                            query_id,
                            family_idx,
                            SubQueryOutcome::Records(decoded.records),
                        );
                    }
                    Err(DnsError::NxDomain) => {
                        self.finish_subquery(
                            state,
                            query_id,
                            family_idx,
                            SubQueryOutcome::NxDomain,
                        );
                    }
                    Err(DnsError::TooManyCnameHops) => {
                        self.finish_subquery(
                            state,
                            query_id,
                            family_idx,
                            SubQueryOutcome::Error(DnsError::TooManyCnameHops),
                        );
                    }
                    Err(err) => {
                        self.record_error_and_retry(state, query_id, family_idx, err);
                    }
                }
            }
        }
    }

    fn on_io_abandoned(self: &Arc<Self>, state: &mut DnsState, query_id: u64, family_idx: usize) {
        if let Some(sub) = state
            .active_queries
            .get_mut(&query_id)
            .and_then(|q| q.subqueries[family_idx].as_mut())
        {
            sub.active_op = None;
        }
        self.finish_subquery(
            state,
            query_id,
            family_idx,
            SubQueryOutcome::Error(DnsError::Canceled),
        );
    }

    fn record_error_and_retry(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        err: DnsError,
    ) {
        let now = self.station.now();
        let io_arc = state.io.upgrade();

        enum NextAction {
            Retry,
            Finish(DnsError),
        }

        let action = {
            let Some(query) = state.active_queries.get_mut(&query_id) else {
                return;
            };
            let canceled = query.is_canceled();
            let deadline = query.deadline;
            let cfg = query.config.config();
            let max_attempts = cfg.max_attempts_per_server;
            let server_count = cfg.servers.len();
            let Some(sub) = query.subqueries[family_idx].as_mut() else {
                return;
            };
            sub.cancel_timer(&self.station);
            sub.close_socket(io_arc.as_deref());
            sub.last_error = Some(err);

            if canceled {
                NextAction::Finish(DnsError::Canceled)
            } else if deadline.is_some_and(|d| now >= d) {
                NextAction::Finish(DnsError::Timeout)
            } else {
                sub.attempt += 1;
                if sub.attempt < max_attempts {
                    NextAction::Retry
                } else {
                    sub.attempt = 0;
                    sub.server_idx += 1;
                    if sub.server_idx < server_count {
                        NextAction::Retry
                    } else {
                        let final_err = sub.last_error.take().unwrap_or(DnsError::Timeout);
                        NextAction::Finish(final_err)
                    }
                }
            }
        };

        match action {
            NextAction::Retry => self.start_udp_attempt(state, query_id, family_idx),
            NextAction::Finish(final_err) => {
                self.finish_subquery(
                    state,
                    query_id,
                    family_idx,
                    SubQueryOutcome::Error(final_err),
                );
            }
        }
    }

    fn finish_subquery(
        self: &Arc<Self>,
        state: &mut DnsState,
        query_id: u64,
        family_idx: usize,
        outcome: SubQueryOutcome,
    ) {
        let io_arc = state.io.upgrade();
        if let Some(query) = state.active_queries.get_mut(&query_id) {
            if let Some(mut sub) = query.subqueries[family_idx].take() {
                sub.cancel_timer(&self.station);
                sub.close_socket(io_arc.as_deref());
            }
            query.outcomes[family_idx] = Some(outcome);
        }
        self.maybe_finish_query(state, query_id);
    }

    fn maybe_finish_query(self: &Arc<Self>, state: &mut DnsState, query_id: u64) {
        let ready = state
            .active_queries
            .get(&query_id)
            .is_some_and(|q| !q.has_active_subqueries());
        if !ready {
            return;
        }
        let Some(mut query) = state.active_queries.remove(&query_id) else {
            return;
        };

        let mut result = if query.is_canceled() {
            Err(DnsError::Canceled)
        } else {
            let pref = query.config.config().family_preference;
            let a_out = query.outcomes[FAMILY_A_IDX].take();
            let aaaa_out = query.outcomes[FAMILY_AAAA_IDX].take();

            let mut raw_ips: Vec<IpAddr> = Vec::new();
            let mut min_ttl_secs: Option<u32> = None;
            let mut saw_nxdomain = false;
            let mut first_error: Option<DnsError> = None;

            let ordered_outcomes = match pref {
                IpFamilyPreference::DualStackPreferV6 | IpFamilyPreference::V6Only => {
                    [aaaa_out, a_out]
                }
                IpFamilyPreference::DualStackPreferV4 | IpFamilyPreference::V4Only => {
                    [a_out, aaaa_out]
                }
            };

            for outcome in ordered_outcomes.into_iter().flatten() {
                match outcome {
                    SubQueryOutcome::Records(recs) => {
                        for rec in recs {
                            min_ttl_secs = Some(min_ttl_secs.map_or(rec.ttl, |m| m.min(rec.ttl)));
                            if !raw_ips.contains(&rec.ip) {
                                raw_ips.push(rec.ip);
                            }
                        }
                    }
                    SubQueryOutcome::NxDomain => {
                        saw_nxdomain = true;
                    }
                    SubQueryOutcome::Error(err) => {
                        if first_error.is_none() {
                            first_error = Some(err);
                        }
                    }
                }
            }

            if !raw_ips.is_empty() {
                let ordered = filter_and_order_ips(&raw_ips, pref);
                // Only cache when config generation matches and no family failed (prevents
                // stale-server answers or degraded single-family results from poisoning the
                // dual-stack cache for max_ttl).
                if !state.stopping && query.config_gen == state.config_gen && first_error.is_none()
                {
                    let ttl = Duration::from_secs(u64::from(min_ttl_secs.unwrap_or(0)));
                    let now = self.station.now();
                    state
                        .cache
                        .insert(query.current_host(), pref, ordered.clone(), ttl, now);
                }
                Ok(ordered
                    .into_iter()
                    .map(|ip| SocketAddr::new(ip, query.port))
                    .collect())
            } else if saw_nxdomain {
                Err(DnsError::NxDomain)
            } else if let Some(err) = first_error {
                Err(err)
            } else {
                Err(DnsError::NoRecords)
            }
        };

        // Only NXDOMAIN and NoRecords advance to subsequent search candidates; other errors fail
        // immediately without probing further suffixes.
        if matches!(result, Err(DnsError::NxDomain | DnsError::NoRecords))
            && query.candidate_idx + 1 < query.candidates.len()
        {
            if state.stopping || state.finished || query.is_canceled() {
                result = Err(DnsError::Canceled);
            } else {
                let now = self.station.now();
                if query.deadline.is_some_and(|d| now >= d) {
                    result = Err(DnsError::Timeout);
                } else {
                    let cache = (query.config_gen == state.config_gen).then_some(&mut state.cache);
                    match probe_sync_candidates(
                        &query.candidates,
                        query.candidate_idx + 1,
                        query.port,
                        &query.config,
                        cache,
                        now,
                    ) {
                        CandidateProbe::Resolved(addrs) => {
                            result = Ok(addrs);
                        }
                        CandidateProbe::Exhausted => {
                            result = Err(DnsError::NoRecords);
                        }
                        CandidateProbe::Network(next_idx) => {
                            if query.config.config().servers.is_empty() {
                                result = Err(DnsError::NoServers);
                            } else {
                                let pref = query.config.config().family_preference;
                                query.candidate_idx = next_idx;
                                query.subqueries = [
                                    pref.wants_v4().then(|| SubQuery::new(RecordType::A, now)),
                                    pref.wants_v6()
                                        .then(|| SubQuery::new(RecordType::Aaaa, now)),
                                ];
                                query.outcomes = [None, None];
                                state.active_queries.insert(query_id, query);
                                if pref.wants_v4() {
                                    self.start_udp_attempt(state, query_id, FAMILY_A_IDX);
                                }
                                if pref.wants_v6() {
                                    self.start_udp_attempt(state, query_id, FAMILY_AAAA_IDX);
                                }
                                return;
                            }
                        }
                    }
                }
            }
        }

        state.reserved_timer_slots -= query.timer_slots;
        query.deliver(&self.station, result);
        self.maybe_finish_stop(state);
    }

    fn on_stop(self: &Arc<Self>, state: &mut DnsState, frame: FrameBox) {
        if state.finished {
            let _ = self.station.emit(frame);
            return;
        }
        state.stops.push(frame);
        if !state.stopping {
            state.stopping = true;
            self.cancel_all_in_flight(state);
        }
        self.maybe_finish_stop(state);
    }

    fn on_released(self: &Arc<Self>, state: &mut DnsState) {
        state.released = true;
        if !state.stopping && !state.finished {
            state.stopping = true;
            self.cancel_all_in_flight(state);
        }
        self.maybe_finish_stop(state);
    }

    fn cancel_all_in_flight(self: &Arc<Self>, state: &mut DnsState) {
        let ids: Vec<u64> = state.active_queries.keys().copied().collect();
        for query_id in ids {
            self.on_cancel_query(state, query_id);
        }
    }

    fn maybe_finish_stop(&self, state: &mut DnsState) {
        if state.stopping && !state.finished && state.active_queries.is_empty() {
            state.finished = true;
            state.cache.clear();
            state.io = Weak::new();
            for stop_frame in take(&mut state.stops) {
                let _ = self.station.emit(stop_frame);
            }
        }
        if state.finished && state.released && !state.completed {
            state.completed = true;
            self.station.finish();
        }
    }
}

struct ResolverHandleInner {
    actor: Arc<DnsActor>,
}

impl Drop for ResolverHandleInner {
    fn drop(&mut self) {
        self.actor.stopped.store(true, Ordering::Release);
        self.actor.station.post(DnsEvent::Released);
    }
}

/// Lattice-native, non-blocking, immediately cancellable RFC 1035 / EDNS0 DNS resolver.
///
/// Thread safe (`Send + Sync`, cheap to clone). Dropping the last clone cancels any in-flight
/// lookups, drains emitted result and stop frames, and detaches the resolver from the lattice.
#[derive(Clone)]
pub struct AsyncDnsResolver {
    inner: Arc<ResolverHandleInner>,
}

impl AsyncDnsResolver {
    /// Validates `config`, creates the resolver source, and attaches it to `lattice`.
    ///
    /// `io` must be attached to `lattice` by the caller.
    pub fn start(
        lattice: &Arc<ControlPlaneLattice>,
        io: &Arc<AsyncIo>,
        clock: Clock,
        config: DnsResolverConfig,
    ) -> Result<Self, DnsConfigError> {
        let actor = Self::new_actor(io, clock, config)?;

        if lattice.add_upstream(actor.clone()).is_err() {
            return Err(DnsConfigError::LatticeAttachFailed);
        }

        Ok(Self {
            inner: Arc::new(ResolverHandleInner { actor }),
        })
    }

    /// The resolver's source, not yet attached to a lattice.
    fn new_actor(
        io: &Arc<AsyncIo>,
        clock: Clock,
        config: DnsResolverConfig,
    ) -> Result<Arc<DnsActor>, DnsConfigError> {
        let snapshot = DnsConfigSnapshot::new(config)?;
        let cfg = snapshot.config();
        let mut timeouts = Timeouts::new();
        if let Some(limit) = cfg.max_attempt_timers {
            timeouts
                .reserve_slots(limit)
                .map_err(|_| DnsConfigError::TimerCapacity(limit))?;
        }
        let cache = DnsCache::new(cfg.cache_capacity, cfg.min_ttl, cfg.max_ttl);

        let actor = Arc::new_cyclic(|me: &Weak<DnsActor>| {
            let addr_seed = mix_with_zero_check(me.as_ptr().cast::<()>().addr() as u64);
            DnsActor {
                stopped: AtomicBool::new(false),
                next_query_id: AtomicU64::new(1),
                frame_seed: AtomicU64::new(addr_seed),
                state: SourceCell::new(DnsState {
                    io: Arc::downgrade(io),
                    config: snapshot,
                    config_gen: 1,
                    cache,
                    active_queries: BTreeMap::new(),
                    reserved_timer_slots: 0,
                    txid_seed: mix(addr_seed ^ 0x517C_C1B7_2722_0A95),
                    txid_counter: 0,
                    attempt_gen_counter: 0,
                    stopping: false,
                    finished: false,
                    released: false,
                    completed: false,
                    stops: Vec::new(),
                }),
                station: Station::with_timeouts(me.clone(), clock, timeouts),
            }
        });
        Ok(actor)
    }

    /// Publishes a new validated immutable [`DnsConfigSnapshot`] (`ES-7`).
    ///
    /// Already in-flight queries finish against their pinned previous snapshot; subsequent
    /// lookups observe the new static hosts, upstream servers, and cache settings without
    /// locks.
    pub fn reload_config(&self, snapshot: Arc<DnsConfigSnapshot>) {
        self.inner
            .actor
            .station
            .post(DnsEvent::ReloadConfig(snapshot));
    }

    /// Stops intake, cancels all in-flight DNS operations, closes ephemeral sockets as they
    /// reap, and delivers `stopped` once drained (`ES-6`).
    ///
    /// Idempotent: calling `stop` more than once delivers each `stopped` frame cleanly.
    pub fn stop(&self, stopped: FrameBox) {
        self.inner.actor.stopped.store(true, Ordering::Release);
        self.inner.actor.station.post(DnsEvent::Stop(stopped));
    }

    /// Returns `true` once [`stop`](Self::stop) has been requested.
    #[inline]
    pub fn is_stopped(&self) -> bool {
        self.inner.actor.stopped.load(Ordering::Acquire)
    }
}

impl DnsResolver for AsyncDnsResolver {
    fn resolve(
        &self,
        host: &str,
        port: u16,
        cancel: &Arc<AtomicBool>,
        deadline: Option<Instant>,
        then: DnsContinuation,
    ) -> Result<DnsCancelHandle, Refused<DnsContinuation>> {
        let actor = &self.inner.actor;
        if actor.stopped.load(Ordering::Acquire) {
            return Err(Refused::new(RefuseReason::Closed, then));
        }
        if cancel.load(Ordering::Acquire) {
            let _ = actor.station.emit(then(Err(DnsError::Canceled)));
            return Ok(DnsCancelHandle::completed(cancel.clone()));
        }

        // O(1) synchronous IP literal fast path (IPv4, plain IPv6, bracketed IPv6).
        if let Some(ip) = parse_ip_literal(host) {
            let _ = actor
                .station
                .emit(then(Ok(vec![SocketAddr::new(ip, port)])));
            return Ok(DnsCancelHandle::completed(cancel.clone()));
        }

        // Validate hostname at entry (`ES-11`).
        let is_fqdn = host.ends_with('.');
        let normalized = match normalize_host(host) {
            Ok(name) => name,
            Err(err) => {
                let _ = actor.station.emit(then(Err(err)));
                return Ok(DnsCancelHandle::completed(cancel.clone()));
            }
        };

        let query_id = actor.next_query_id.fetch_add(1, Ordering::Relaxed);
        let weak_actor = Arc::downgrade(actor);
        let cancel_actor = weak_actor.clone();
        let cancel_handle = DnsCancelHandle::with_hook(
            cancel.clone(),
            Arc::new(move || {
                if let Some(actor) = cancel_actor.upgrade() {
                    actor.station.post(DnsEvent::CancelQuery(query_id));
                }
            }),
        );

        actor.station.post(DnsEvent::Resolve(PendingResolve {
            query_id,
            host: normalized,
            is_fqdn,
            port,
            cancel: cancel.clone(),
            deadline,
            actor: weak_actor,
            then: Some(then),
        }));

        Ok(cancel_handle)
    }
}

impl fmt::Debug for AsyncDnsResolver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AsyncDnsResolver")
            .field("stopped", &self.is_stopped())
            .finish()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/dns_timeouts.rs"]
mod timeout_tests;
