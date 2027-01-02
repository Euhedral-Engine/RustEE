use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::atomic::AtomicUsize;

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::queues::MpscQueue;
use euhedral_graph::testing::StepClock;
use euhedral_io::AsyncIoOptions;

use crate::station::timeout_tests::{Capture, CountingCapture};

use super::*;

struct Delivered;

impl Frame for Delivered {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        Ok(())
    }
}

struct CountFrame {
    hits: Arc<AtomicUsize>,
}

impl Frame for CountFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.hits.fetch_add(1, Ordering::AcqRel);
        Ok(())
    }
}

fn unordered_count_frame(id: u64, seed: u64, hits: Arc<AtomicUsize>) -> FrameBox {
    let mut header = FrameHeader::new(id);
    header.randomize_hash(seed);
    FrameBox::new(header, CountFrame { hits })
}

fn ordered_count_frame(id: u64, hits: Arc<AtomicUsize>) -> FrameBox {
    FrameBox::new(FrameHeader::new(id), CountFrame { hits })
}

#[test]
fn dns_reload_preserves_family_timer_reservations_until_the_query_finishes() {
    let clock = StepClock::new();
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let mut config = DnsResolverConfig {
        servers: vec![SocketAddr::from((Ipv4Addr::LOCALHOST, 9))],
        max_attempt_timers: Some(2),
        ..DnsResolverConfig::default()
    };
    let actor = AsyncDnsResolver::new_actor(&io, Clock::stepped(clock), config.clone()).unwrap();
    let resolver = AsyncDnsResolver {
        inner: Arc::new(ResolverHandleInner {
            actor: Arc::clone(&actor),
        }),
    };
    let (_, queue_producer, mut frames) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    Arc::clone(&actor).add_downstream(Arc::new(Capture {
        producer: queue_producer,
    }));
    let mut visit = || {
        actor.request(16);
        let exec = DefaultExecutor::new();
        while let Some(frame) = frames.poll() {
            exec.run(frame);
        }
    };
    let cancel = Arc::new(AtomicBool::new(false));
    let _first = resolver
        .resolve(
            "first.test",
            80,
            &cancel,
            None,
            Box::new(|_| FrameBox::new(FrameHeader::new(1), Delivered)),
        )
        .ok()
        .unwrap();
    visit();
    let first = {
        let state = actor.state.enter();
        assert_eq!(state.reserved_timer_slots, 2);
        *state.active_queries.keys().next().unwrap()
    };

    config.family_preference = IpFamilyPreference::V4Only;
    config.max_attempt_timers = Some(1);
    resolver.reload_config(DnsConfigSnapshot::new(config).unwrap());
    let refused = Arc::new(AtomicUsize::new(0));
    let seen = Arc::clone(&refused);
    let _second = resolver
        .resolve(
            "second.test",
            80,
            &cancel,
            None,
            Box::new(move |result| {
                assert!(matches!(result, Err(DnsError::Io(_))));
                FrameBox::new(FrameHeader::new(2), CountFrame { hits: seen })
            }),
        )
        .ok()
        .unwrap();
    visit();
    visit();
    assert_eq!(refused.load(Ordering::Acquire), 1);
    {
        let mut state = actor.state.enter();
        assert_eq!(state.active_queries.len(), 1);
        assert_eq!(state.reserved_timer_slots, 2);
        actor.finish_subquery(
            &mut state,
            first,
            FAMILY_A_IDX,
            SubQueryOutcome::Error(DnsError::Canceled),
        );
        actor.finish_subquery(
            &mut state,
            first,
            FAMILY_AAAA_IDX,
            SubQueryOutcome::Error(DnsError::Canceled),
        );
        assert_eq!(state.reserved_timer_slots, 0);
    }
    let _third = resolver
        .resolve(
            "third.test",
            80,
            &cancel,
            None,
            Box::new(|_| FrameBox::new(FrameHeader::new(3), Delivered)),
        )
        .ok()
        .unwrap();
    visit();
    let state = actor.state.enter();
    assert_eq!(state.active_queries.len(), 1);
    assert_eq!(state.reserved_timer_slots, 1);
}

#[test]
fn an_attempt_timeout_fires_at_its_deadline_and_not_before() {
    const TIMEOUT: Duration = Duration::from_secs(5);
    let clock = StepClock::new();
    // Nothing polls this `AsyncIo`, so no completion or I/O limit can end the attempt: only the
    // source's own timeout can.
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let config = DnsResolverConfig {
        servers: vec![SocketAddr::from((Ipv4Addr::LOCALHOST, 9))],
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: TIMEOUT,
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let actor = AsyncDnsResolver::new_actor(&io, Clock::stepped(Arc::clone(&clock)), config)
        .expect("build the resolver's source");
    let resolver = AsyncDnsResolver {
        inner: Arc::new(ResolverHandleInner {
            actor: actor.clone(),
        }),
    };
    let (_, queue_producer, mut frames) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    actor.clone().add_downstream(Arc::new(Capture {
        producer: queue_producer,
    }));
    let mut visit = || {
        actor.request(1);
        if let Some(key) = frames.poll() {
            DefaultExecutor::new().run(key);
        }
    };

    let _cancel = resolver
        .resolve(
            "silent.test",
            80,
            &Arc::new(AtomicBool::new(false)),
            None,
            Box::new(|_| FrameBox::new(FrameHeader::new(1), Delivered)),
        )
        .unwrap_or_else(|_| panic!("the resolver refused the query"));
    // The attempt's timeout asks its I/O operation to end; the query's first and only attempt is
    // marked as timed out when the timeout fires.
    let timed_out = || {
        let state = actor.state.enter();
        state
            .active_queries
            .values()
            .filter_map(|query| query.subqueries[FAMILY_A_IDX].as_ref())
            .any(|attempt| attempt.timed_out_by_timer)
    };

    visit();
    clock.advance_by(TIMEOUT - Duration::from_millis(1));
    visit();
    assert!(!timed_out(), "the attempt timed out before its deadline");
    clock.advance_by(Duration::from_millis(1));
    visit();
    assert!(timed_out(), "the attempt never timed out at its deadline");
}

#[test]
fn dns_actor_delivers_unordered_results_and_stop_waiters_via_pull_without_ingest_sink() {
    let clock = StepClock::new();
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let mut config = DnsResolverConfig::default();
    config.static_hosts.insert(
        "pull.local".to_owned(),
        vec![IpAddr::V4(Ipv4Addr::new(10, 2, 3, 4))],
    );
    let actor = AsyncDnsResolver::new_actor(&io, Clock::stepped(clock), config)
        .expect("build the resolver's source");
    let resolver = AsyncDnsResolver {
        inner: Arc::new(ResolverHandleInner {
            actor: actor.clone(),
        }),
    };

    let (_, queue_producer, mut pushed) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    let completes = Arc::new(AtomicUsize::new(0));
    actor.clone().add_downstream(Arc::new(CountingCapture {
        producer: queue_producer,
        completes: completes.clone(),
    }));
    let exec = DefaultExecutor::new();
    let cancel = Arc::new(AtomicBool::new(false));

    // 1. Synchronous IP literal fast path emits an unordered frame pullable directly.
    let literal_hits = Arc::new(AtomicUsize::new(0));
    let literal_hits_cb = literal_hits.clone();
    let _ = resolver
        .resolve(
            "127.0.0.1",
            8080,
            &cancel,
            None,
            Box::new(move |res| {
                assert_eq!(
                    res.expect("ip literal succeeds"),
                    vec![SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 8080)]
                );
                unordered_count_frame(11, 3, literal_hits_cb)
            }),
        )
        .unwrap_or_else(|r| panic!("resolve refused: {}", r.reason));

    let mut pulled = Vec::new();
    let n = actor.pull(
        &mut |f| pulled.push(f),
        &mut |f| f.header().is_ordered(),
        10,
    );
    assert_eq!(n, 1, "unordered IP literal result must drain via pull()");
    assert!(pushed.poll().is_none(), "pull() must not push downstream");
    assert_eq!(pulled[0].header().id_hash(), 11);
    assert!(!pulled[0].header().is_ordered());
    exec.run(pulled.pop().unwrap());
    assert_eq!(literal_hits.load(Ordering::Acquire), 1);

    // 2. Actor-driven static host hit emits an unordered result frame pullable via pull().
    let static_hits = Arc::new(AtomicUsize::new(0));
    let static_hits_cb = static_hits.clone();
    let _ = resolver
        .resolve(
            "pull.local",
            443,
            &cancel,
            None,
            Box::new(move |res| {
                assert_eq!(
                    res.expect("static host succeeds"),
                    vec![SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 2, 3, 4)), 443)]
                );
                unordered_count_frame(12, 7, static_hits_cb)
            }),
        )
        .unwrap_or_else(|r| panic!("resolve refused: {}", r.reason));

    actor.request(1);
    let key = pushed
        .poll()
        .expect("request(1) pushes Key to process Resolve");
    exec.run(key);

    let n = actor.pull(
        &mut |f| pulled.push(f),
        &mut |f| f.header().is_ordered(),
        10,
    );
    assert_eq!(n, 1, "unordered static-host result must drain via pull()");
    assert!(pushed.poll().is_none());
    assert_eq!(pulled[0].header().id_hash(), 12);
    exec.run(pulled.pop().unwrap());
    assert_eq!(static_hits.load(Ordering::Acquire), 1);

    // 3. First and second idempotent stop() calls emit unordered stop waiters via pull().
    let stop_hits = Arc::new(AtomicUsize::new(0));
    resolver.stop(unordered_count_frame(13, 11, stop_hits.clone()));
    actor.request(1);
    exec.run(pushed.poll().expect("Key processes first Stop"));

    let n = actor.pull(
        &mut |f| pulled.push(f),
        &mut |f| f.header().is_ordered(),
        10,
    );
    assert_eq!(n, 1, "first unordered stop waiter must drain via pull()");
    exec.run(pulled.pop().unwrap());
    assert_eq!(stop_hits.load(Ordering::Acquire), 1);
    assert!(
        !actor.is_complete(),
        "source stays live while handle exists so second stop() still works"
    );

    resolver.stop(unordered_count_frame(14, 17, stop_hits.clone()));
    actor.request(1);
    exec.run(pushed.poll().expect("Key processes second Stop"));
    let n = actor.pull(
        &mut |f| pulled.push(f),
        &mut |f| f.header().is_ordered(),
        10,
    );
    assert_eq!(n, 1, "second unordered stop waiter must drain via pull()");
    exec.run(pulled.pop().unwrap());
    assert_eq!(stop_hits.load(Ordering::Acquire), 2);
    assert!(!actor.is_complete());

    // 4. Dropping the last resolver handle posts Released and completes the source once drained.
    drop(resolver);
    actor.request(1);
    exec.run(pushed.poll().expect("Key processes Released"));
    assert!(actor.is_complete());
    assert_eq!(completes.load(Ordering::Acquire), 1);
}

#[test]
fn dns_actor_delivers_ordered_and_unordered_frames_via_request_and_drains_stop_before_complete() {
    let clock = StepClock::new();
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let actor =
        AsyncDnsResolver::new_actor(&io, Clock::stepped(clock), DnsResolverConfig::default())
            .expect("build the resolver's source");
    let resolver = AsyncDnsResolver {
        inner: Arc::new(ResolverHandleInner {
            actor: actor.clone(),
        }),
    };

    let (_, queue_producer, mut pushed) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    let completes = Arc::new(AtomicUsize::new(0));
    actor.clone().add_downstream(Arc::new(CountingCapture {
        producer: queue_producer,
        completes: completes.clone(),
    }));
    let exec = DefaultExecutor::new();
    let cancel = Arc::new(AtomicBool::new(false));

    // Queue an ordered result followed by an unordered result.
    let hits = Arc::new(AtomicUsize::new(0));
    let hits1 = hits.clone();
    let _ = resolver
        .resolve(
            "127.0.0.1",
            80,
            &cancel,
            None,
            Box::new(move |res| {
                assert!(res.is_ok());
                ordered_count_frame(101, hits1)
            }),
        )
        .unwrap_or_else(|r| panic!("resolve refused: {}", r.reason));
    let hits2 = hits.clone();
    let _ = resolver
        .resolve(
            "127.0.0.1",
            81,
            &cancel,
            None,
            Box::new(move |res| {
                assert!(res.is_ok());
                unordered_count_frame(102, 5, hits2)
            }),
        )
        .unwrap_or_else(|r| panic!("resolve refused: {}", r.reason));

    // pull() stops at the head ordered frame (101), keeping it peeked.
    let mut pulled = Vec::new();
    assert_eq!(
        actor.pull(
            &mut |f| pulled.push(f),
            &mut |f| f.header().is_ordered(),
            10,
        ),
        0
    );

    // request(2) delivers both the peeked ordered frame (101) and queued unordered frame (102).
    actor.request(2);
    let f101 = pushed.poll().expect("request(2) pushed ordered 101");
    let f102 = pushed.poll().expect("request(2) pushed unordered 102");
    assert!(pushed.poll().is_none());
    assert_eq!(f101.header().id_hash(), 101);
    assert!(f101.header().is_ordered());
    assert_eq!(f102.header().id_hash(), 102);
    assert!(!f102.header().is_ordered());
    exec.run(f101);
    exec.run(f102);
    assert_eq!(hits.load(Ordering::Acquire), 2);

    // Call stop(ordered_frame) and immediately drop(resolver) before running Key:
    // the single Key visit runs Stop (emitting the stop waiter) and Released (calling finish()).
    // The station must stay live until request() drains the ordered stop waiter.
    let stop_hits = Arc::new(AtomicUsize::new(0));
    resolver.stop(ordered_count_frame(103, stop_hits.clone()));
    drop(resolver);

    actor.request(1);
    exec.run(pushed.poll().expect("Key processes Stop and Released"));
    assert!(
        !actor.is_complete(),
        "DnsActor must not complete before emitted stop waiter is drained"
    );
    assert_eq!(completes.load(Ordering::Acquire), 0);

    // pull() refuses the ordered stop waiter; source stays live.
    assert_eq!(
        actor.pull(
            &mut |f| pulled.push(f),
            &mut |f| f.header().is_ordered(),
            10,
        ),
        0
    );
    assert!(!actor.is_complete());

    // request(1) pushes the ordered stop waiter and then completes downstream.
    actor.request(1);
    let stop_frame = pushed
        .poll()
        .expect("request(1) pushed ordered stop waiter 103");
    assert_eq!(stop_frame.header().id_hash(), 103);
    assert!(stop_frame.header().is_ordered());
    assert!(pushed.poll().is_none());
    assert!(
        actor.is_complete(),
        "DnsActor must complete once stop waiter drains"
    );
    assert_eq!(completes.load(Ordering::Acquire), 1);

    exec.run(stop_frame);
    assert_eq!(stop_hits.load(Ordering::Acquire), 1);
}

#[test]
fn search_candidates_share_single_caller_deadline() {
    let step = StepClock::new();
    let clock = Clock::stepped(Arc::clone(&step));
    let t0 = clock.now();
    let deadline = t0 + Duration::from_secs(10);
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open AsyncIo");
    let config = DnsResolverConfig {
        servers: vec![SocketAddr::from((Ipv4Addr::LOCALHOST, 9))],
        search_domains: vec!["a.local".to_owned(), "b.local".to_owned()],
        ndots: 5,
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: Duration::from_secs(30),
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let actor =
        AsyncDnsResolver::new_actor(&io, clock, config).expect("build the resolver's source");
    let resolver = AsyncDnsResolver {
        inner: Arc::new(ResolverHandleInner {
            actor: actor.clone(),
        }),
    };
    let (_, queue_producer, mut frames) = MpscQueue::<FrameBox>::with_pool_and_handles(16, 2);
    actor.clone().add_downstream(Arc::new(Capture {
        producer: queue_producer,
    }));
    let exec = DefaultExecutor::new();
    let mut visit = || {
        actor.request(16);
        while let Some(frame) = frames.poll() {
            exec.run(frame);
        }
    };

    let timed_out = Arc::new(AtomicUsize::new(0));
    let timed_out_cb = timed_out.clone();
    let cancel = Arc::new(AtomicBool::new(false));
    let _handle = resolver
        .resolve(
            "db",
            5432,
            &cancel,
            Some(deadline),
            Box::new(move |res| {
                assert!(
                    matches!(res, Err(DnsError::Timeout)),
                    "expected Timeout when shared deadline expires mid-search, got {res:?}"
                );
                unordered_count_frame(201, 13, timed_out_cb)
            }),
        )
        .unwrap_or_else(|r| panic!("resolve refused: {}", r.reason));

    visit();
    let query_id = {
        let state = actor.state.enter();
        assert_eq!(state.reserved_timer_slots, 1);
        let (&id, q) = state.active_queries.iter().next().unwrap();
        assert_eq!(q.current_host(), "db.a.local");
        assert_eq!(
            q.subqueries[FAMILY_A_IDX]
                .as_ref()
                .unwrap()
                .attempt_deadline,
            deadline
        );
        id
    };

    // Advance 4 s (6 s remain) and fail candidate 0 with NXDOMAIN -> candidate 1 must reuse the
    // same timer reservation and clamp its attempt deadline to the original shared deadline.
    step.advance_by(Duration::from_secs(4));
    {
        let mut state = actor.state.enter();
        actor.finish_subquery(
            &mut state,
            query_id,
            FAMILY_A_IDX,
            SubQueryOutcome::NxDomain,
        );
        assert_eq!(state.reserved_timer_slots, 1);
        let q = state.active_queries.get(&query_id).unwrap();
        assert_eq!(q.current_host(), "db.b.local");
        assert_eq!(
            q.subqueries[FAMILY_A_IDX]
                .as_ref()
                .unwrap()
                .attempt_deadline,
            deadline
        );
    }

    // Advance the remaining 6 s so `now == deadline`, then fail candidate 1 with NXDOMAIN.
    // Candidate 2 ("db") must not start; the query must finish immediately with Timeout.
    step.advance_by(Duration::from_secs(6));
    {
        let mut state = actor.state.enter();
        actor.finish_subquery(
            &mut state,
            query_id,
            FAMILY_A_IDX,
            SubQueryOutcome::NxDomain,
        );
        assert!(state.active_queries.is_empty());
        assert_eq!(state.reserved_timer_slots, 0);
    }

    visit();
    assert_eq!(timed_out.load(Ordering::Acquire), 1);
}
