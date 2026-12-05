//! Lane pools: markers, idleness, a failure domain's dead flag and the builder.

use super::*;
use std::sync::atomic::Ordering;

#[derive(Debug)]
struct Idle(QueueId);

impl DeviceQueue for Idle {
    fn id(&self) -> QueueId {
        self.0
    }

    fn completed(&self) -> u64 {
        0
    }

    fn name(&self) -> &str {
        "idle"
    }
}

/// A queue with a settable issued and completed value.
#[derive(Debug)]
struct Counting {
    id: QueueId,
    issued: std::sync::atomic::AtomicU64,
    completed: std::sync::atomic::AtomicU64,
}

impl DeviceQueue for Counting {
    fn id(&self) -> QueueId {
        self.id
    }

    fn completed(&self) -> u64 {
        self.completed.load(Ordering::Acquire)
    }

    fn issued(&self) -> u64 {
        self.issued.load(Ordering::Acquire)
    }

    fn name(&self) -> &str {
        "counting"
    }
}

/// A queue of the failure domain `domain`.
#[derive(Debug)]
struct OfDomain(QueueId, Arc<FailureDomain>);

impl OfDomain {
    fn on(domain: &Arc<FailureDomain>) -> Arc<dyn DeviceQueue> {
        Arc::new(Self(QueueId::next(), domain.clone()))
    }
}

impl DeviceQueue for OfDomain {
    fn id(&self) -> QueueId {
        self.0
    }

    fn completed(&self) -> u64 {
        0
    }

    fn name(&self) -> &str {
        "of-domain"
    }

    fn failure_domain(&self) -> Option<Arc<FailureDomain>> {
        Some(self.1.clone())
    }
}

#[test]
fn a_view_made_by_as_queues_shares_the_dead_flag() {
    let typed = LanePool::<Idle>::typed(vec![Arc::new(Idle(QueueId::next()))]);
    let view = typed.as_queues();
    assert!(!typed.is_dead() && !view.is_dead());
    view.declare_dead();
    assert!(typed.is_dead(), "the view's declaration reaches its pool");
    let other = LanePool::<Idle>::typed(vec![Arc::new(Idle(QueueId::next()))]);
    let other_view = other.as_queues();
    other.declare_dead();
    assert!(other_view.is_dead(), "and the pool's reaches its view");
}

#[test]
fn pools_over_one_failure_domain_share_its_dead_flag() {
    let domain = FailureDomain::new();
    let first = LanePool::new(vec![OfDomain::on(&domain)]);
    let second = LanePool::new(vec![OfDomain::on(&domain), OfDomain::on(&domain)]);
    let elsewhere = LanePool::new(vec![OfDomain::on(&FailureDomain::new())]);
    first.declare_dead();
    assert!(second.is_dead());
    assert!(!elsewhere.is_dead());
}

#[test]
fn a_pool_wide_declaration_marks_every_failure_domain_of_a_mixed_pool() {
    let (one, two) = (FailureDomain::new(), FailureDomain::new());
    let mixed = LanePool::new(vec![
        OfDomain::on(&one),
        OfDomain::on(&two),
        Arc::new(Idle(QueueId::next())),
    ]);
    mixed.declare_dead();
    assert!(one.is_dead() && two.is_dead() && mixed.is_dead());
}

#[test]
fn a_pool_is_idle_when_every_lane_reached_what_it_issued() {
    let make = || {
        Arc::new(Counting {
            id: QueueId::next(),
            issued: 0.into(),
            completed: 0.into(),
        })
    };
    let (a, b) = (make(), make());
    let pool = LanePool::new(vec![a.clone(), b.clone()]);
    assert!(pool.idle(), "nothing issued");
    a.issued.store(3, Ordering::Release);
    assert!(!pool.idle(), "lane a has marked work in flight");
    a.completed.store(2, Ordering::Release);
    assert!(!pool.idle());
    a.completed.store(3, Ordering::Release);
    assert!(pool.idle());
    b.issued.store(1, Ordering::Release);
    assert!(!pool.idle(), "lane b has");
    assert!(
        LanePool::new(vec![Arc::new(Idle(QueueId::next()))]).idle(),
        "the default issued is completed"
    );
}

fn pool(lanes: usize) -> LanePool {
    LanePool::new(
        (0..lanes)
            .map(|_| Arc::new(Idle(QueueId::next())) as Arc<dyn DeviceQueue>)
            .collect(),
    )
}

#[test]
fn a_marker_is_reached_once_its_lane_completed_it() {
    let pool = pool(1);
    let queue = pool.lane(LaneId(0)).id();
    assert!(pool.reached(Marker::new(queue, LaneId(0), 0)));
    assert!(!pool.reached(Marker::new(queue, LaneId(0), 1)));
}

#[test]
fn a_marker_of_another_queue_or_lane_is_never_reached() {
    let (ours, theirs) = (pool(2), pool(2));
    let foreign = theirs.lane(LaneId(0)).id();
    assert_ne!(foreign, ours.lane(LaneId(0)).id());
    // The lane exists here and the value is long done, but the queue is another's.
    assert!(!ours.reached(Marker::new(foreign, LaneId(0), 0)));
    // A lane this pool does not have.
    let own = ours.lane(LaneId(0)).id();
    assert!(!ours.reached(Marker::new(own, LaneId(9), 0)));
    // A queue's own lane in the wrong place.
    assert!(!ours.reached(Marker::new(own, LaneId(1), 0)));
}

#[test]
fn queue_ids_are_unique_and_non_zero() {
    let ids: Vec<QueueId> = (0..100).map(|_| QueueId::next()).collect();
    for (i, a) in ids.iter().enumerate() {
        assert!(a.get() > 0);
        assert!(ids[i + 1..].iter().all(|b| a != b));
    }
}

#[test]
fn a_built_pool_holds_each_reserved_lane_at_its_id() {
    let mut builder = LanePoolBuilder::new();
    let a = builder.reserve(2);
    let b = builder.reserve(3);
    assert_eq!((a, b), (LaneId(0), LaneId(2)));
    let queues: Vec<Arc<dyn DeviceQueue>> = (0..5)
        .map(|_| Arc::new(Idle(QueueId::next())) as Arc<dyn DeviceQueue>)
        .collect();
    // Set out of order: ids, not call order, place a queue.
    for i in [3usize, 0, 4, 1, 2] {
        builder.set(LaneId(i as u16), queues[i].clone());
    }
    let pool = builder.build();
    assert_eq!(pool.len(), 5);
    for (i, queue) in queues.iter().enumerate() {
        assert_eq!(pool.lane(LaneId(i as u16)).id(), queue.id());
    }
}

#[test]
fn a_pool_of_two_backends_reaches_markers_of_both() {
    let mut builder = LanePoolBuilder::new();
    let first = builder.reserve(1);
    let second = builder.reserve(1);
    let (x, y) = (
        Arc::new(Idle(QueueId::next())),
        Arc::new(Idle(QueueId::next())),
    );
    builder.set(first, x.clone());
    builder.set(second, y.clone());
    let pool = builder.build();
    assert!(pool.reached(Marker::new(x.id(), first, 0)));
    assert!(pool.reached(Marker::new(y.id(), second, 0)));
    assert!(
        !pool.reached(Marker::new(x.id(), second, 0)),
        "a queue at another lane"
    );
}

#[test]
#[should_panic(expected = "never set")]
fn building_with_an_unset_lane_panics() {
    let mut builder = LanePoolBuilder::new();
    builder.reserve(2);
    builder.set(LaneId(0), Arc::new(Idle(QueueId::next())));
    let _ = builder.build();
}

#[test]
#[should_panic(expected = "already set")]
fn setting_a_lane_twice_panics() {
    let mut builder = LanePoolBuilder::new();
    let lane = builder.reserve(1);
    builder.set(lane, Arc::new(Idle(QueueId::next())));
    builder.set(lane, Arc::new(Idle(QueueId::next())));
}

#[test]
#[should_panic(expected = "at most 64")]
fn reserving_past_64_lanes_panics() {
    let mut builder = LanePoolBuilder::new();
    builder.reserve(60);
    builder.reserve(5);
}
