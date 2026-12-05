use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::queues::MpscQueue;
use euhedral_graph::testing::StepClock;
use std::net::{Ipv4Addr, SocketAddr};

use crate::station::timeout_tests::Capture;

use super::*;

struct Delivered;

impl Frame for Delivered {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        Ok(())
    }
}

#[allow(
    clippy::disallowed_methods,
    reason = "test driver: runs the frame a worker would, to check its lifecycle"
)]
#[test]
fn an_attempt_timeout_fires_at_its_deadline_and_not_before() {
    const TIMEOUT: Duration = Duration::from_secs(5);
    let clock = StepClock::new();
    // Nothing polls this `AsyncIo`, so no completion or I/O limit can end the attempt: only the
    // source's own timeout can.
    let io = AsyncIo::open().expect("open AsyncIo");
    let sink = Arc::new(QueueIngestSink::new());
    let config = DnsResolverConfig {
        servers: vec![SocketAddr::from((Ipv4Addr::LOCALHOST, 9))],
        family_preference: IpFamilyPreference::V4Only,
        query_timeout: TIMEOUT,
        max_attempts_per_server: 1,
        ..DnsResolverConfig::default()
    };
    let actor = AsyncDnsResolver::new_actor(&io, &sink, Clock::stepped(Arc::clone(&clock)), config)
        .expect("build the resolver's source");
    let resolver = AsyncDnsResolver {
        inner: Arc::new(ResolverHandleInner {
            actor: actor.clone(),
        }),
    };
    let queue = MpscQueue::<FrameBox>::with_pool(16, 2);
    let mut frames = queue.consumer();
    actor.clone().add_downstream(Arc::new(Capture {
        producer: queue.producer(),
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
