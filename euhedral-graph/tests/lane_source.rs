//! Lane sources on stepped fake lanes: delivery, `pull`, completion, and every rule of `request`.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "test threads stand in for workers; a long item holds one on a barrier"
)]

mod common;

use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use common::{Job, Rendezvous, Rig, lock};
use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use euhedral_graph::testing::{FakeLanes, FakeOp};
use euhedral_graph::{
    Deliver, DeliveryRefusal, GroupId, LaneGroupsError, LaneId, LaneIntakes, LanePool,
    LanePoolBuilder, LaneSourceRefusal, UnknownGroup, UnknownLane,
};

fn marks(rig: &Rig, lane: u16) -> usize {
    rig.fake
        .log(LaneId(lane))
        .iter()
        .filter(|op| matches!(op, FakeOp::Mark(_)))
        .count()
}

fn awaits(rig: &Rig, lane: u16) -> usize {
    rig.fake
        .log(LaneId(lane))
        .iter()
        .filter(|op| matches!(op, FakeOp::Await(_)))
        .count()
}

// ---- intakes and the fake ----------------------------------------------------------------

#[test]
fn deliver_to_a_lane_lands_in_that_lanes_own_intake_only() {
    let rig = Rig::new(2, &[]);
    rig.deliver(rig.job(1).frame(), rig.lane(1));
    rig.request(0, 10);
    assert!(
        rig.probe.ran().is_empty(),
        "lane 0 does not see lane 1's work"
    );
    rig.request(1, 10);
    assert_eq!(rig.probe.ran(), vec![1]);
    assert_eq!(rig.received(1), vec![1]);
}

#[test]
fn deliver_to_a_group_lands_in_its_shared_intake() {
    let rig = Rig::new(3, &[&[0, 1]]);
    rig.deliver(rig.job(1), Deliver::Group(GroupId(0)));
    rig.deliver(rig.job(2), Deliver::Group(GroupId(0)));
    assert_eq!(rig.intakes.shared_len(GroupId(0)), Ok(2));
    assert_eq!(rig.intakes.group_of(LaneId(1)), Some(GroupId(0)));
    assert_eq!(rig.intakes.group_of(LaneId(2)), None);
    rig.request(2, 10);
    assert!(
        rig.probe.ran().is_empty(),
        "a lane outside the group does not take it"
    );
    rig.request(1, 10);
    assert_eq!(rig.probe.ran(), vec![1, 2], "in delivery order");
}

/// A pool of `count` fake lanes, for the constructors the refusals test.
fn pool_of(
    count: usize,
) -> (
    FakeLanes,
    Vec<euhedral_graph::testing::FakeLane>,
    Arc<LanePool>,
) {
    let mut builder = LanePoolBuilder::new();
    let first = builder.reserve(count);
    let (fake, lanes, queues) = FakeLanes::open(first, count);
    for (i, queue) in queues.into_iter().enumerate() {
        builder.set(LaneId(first.0 + i as u16), queue);
    }
    (fake, lanes, builder.build())
}

#[test]
fn a_lane_in_two_groups_is_refused() {
    let (_fake, _lanes, pool) = pool_of(2);
    let refused = LaneIntakes::<Job>::new(pool.clone(), &[&[LaneId(0), LaneId(1)], &[LaneId(1)]])
        .unwrap_err();
    assert_eq!(refused.reason, LaneGroupsError::InTwoGroups(LaneId(1)));
    assert!(
        Arc::ptr_eq(&refused.pool, &pool),
        "the pool comes back to the caller"
    );

    let twice = LaneIntakes::<Job>::new(pool.clone(), &[&[LaneId(0), LaneId(0)]]).unwrap_err();
    assert_eq!(twice.reason, LaneGroupsError::InTwoGroups(LaneId(0)));
}

#[test]
fn groups_naming_a_lane_the_pool_lacks_or_too_many_groups_are_refused() {
    let (_fake, _lanes, pool) = pool_of(2);
    let refused = LaneIntakes::<Job>::new(pool.clone(), &[&[LaneId(0), LaneId(2)]]).unwrap_err();
    assert_eq!(refused.reason, LaneGroupsError::NotInPool(LaneId(2)));
    assert!(Arc::ptr_eq(&refused.pool, &pool));

    let empty: &[LaneId] = &[];
    let groups = vec![empty; usize::from(u16::MAX) + 2];
    let refused = LaneIntakes::<Job>::new(pool, &groups).unwrap_err();
    assert_eq!(
        refused.reason,
        LaneGroupsError::TooManyGroups(usize::from(u16::MAX) + 2)
    );
}

#[test]
fn a_delivery_to_an_unknown_lane_or_group_is_refused_untouched() {
    let rig = Rig::new(2, &[&[0, 1]]);
    let refused = rig
        .intakes
        .deliver(rig.job(7), Deliver::Lane(LaneId(9)))
        .unwrap_err();
    assert_eq!(refused.reason(), DeliveryRefusal::UnknownLane);
    assert_eq!(
        refused.into_inner().tag,
        7,
        "the work comes back as it went"
    );

    let refused = rig
        .intakes
        .deliver(rig.job(8), Deliver::Group(GroupId(4)))
        .unwrap_err();
    assert_eq!(refused.reason(), DeliveryRefusal::UnknownGroup);
    assert_eq!(refused.into_inner().tag, 8);

    // The refusals left the intakes empty and working.
    assert_eq!(rig.intakes.own_len(LaneId(0)), Ok(0));
    assert_eq!(rig.intakes.shared_len(GroupId(0)), Ok(0));
    rig.deliver(rig.job(1).frame(), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(rig.probe.ran(), vec![1]);
}

#[test]
fn a_closed_lane_and_a_closed_group_still_refuse_as_closed() {
    let rig = Rig::new(2, &[&[0, 1]]);
    rig.sources[0].complete();
    let refused = rig.intakes.deliver(rig.job(1), rig.lane(0)).unwrap_err();
    assert_eq!(refused.reason(), DeliveryRefusal::Closed);
    rig.intakes
        .deliver(rig.job(2), Deliver::Group(GroupId(0)))
        .unwrap();
    rig.sources[1].complete();
    let refused = rig
        .intakes
        .deliver(rig.job(3), Deliver::Group(GroupId(0)))
        .unwrap_err();
    assert_eq!(refused.reason(), DeliveryRefusal::Closed);
}

#[test]
fn is_closed_of_an_unknown_lane_is_an_error() {
    let rig = Rig::new(2, &[]);
    assert_eq!(rig.intakes.is_closed(LaneId(1)), Ok(false));
    rig.sources[1].complete();
    assert_eq!(rig.intakes.is_closed(LaneId(1)), Ok(true));
    assert_eq!(
        rig.intakes.is_closed(LaneId(2)),
        Err(UnknownLane(LaneId(2)))
    );
    assert_eq!(rig.intakes.own_len(LaneId(2)), Err(UnknownLane(LaneId(2))));
    assert_eq!(
        rig.intakes.shared_len(GroupId(3)),
        Err(UnknownGroup(GroupId(3)))
    );
    assert_eq!(
        rig.intakes.probe_shared(GroupId(3)).err(),
        Some(UnknownGroup(GroupId(3)))
    );
}

#[test]
fn fake_lane_marks_awaits_and_retires_in_order() {
    use euhedral_graph::LaneSubmit;
    let mut builder = LanePoolBuilder::new();
    let first = builder.reserve(2);
    let (fake, mut lanes, queues) = FakeLanes::open(first, 2);
    for (i, q) in queues.into_iter().enumerate() {
        builder.set(LaneId(i as u16), q);
    }
    let pool = builder.build();
    let a = lanes[0].mark().unwrap().unwrap();
    let b = lanes[1].mark().unwrap().unwrap();
    assert_eq!((a.value, b.value), (1, 1));
    lanes[0].await_marker(b).unwrap();
    lanes[0].arm_retirement().unwrap();
    lanes[0].arm_retirement().unwrap();
    assert!(lanes[0].poll_retired().is_none(), "nothing arrived yet");
    fake.retire_all();
    let seqs: Vec<u64> = std::iter::from_fn(|| lanes[0].poll_retired())
        .map(|r| r.seq)
        .collect();
    assert_eq!(seqs, vec![0, 1]);
    assert!(!pool.reached(a));
    fake.complete_through(LaneId(0), 1);
    assert!(pool.reached(a));
    assert_eq!(
        fake.log(LaneId(0)),
        vec![
            FakeOp::Mark(a),
            FakeOp::Await(b),
            FakeOp::Arm(0),
            FakeOp::Arm(1)
        ]
    );
}

// ---- pull, completion, drop --------------------------------------------------------------

#[test]
fn pull_hands_over_ready_frames_up_to_its_demand_and_leaves_the_bank_alone() {
    let rig = Rig::new(1, &[]);
    for tag in 0..5 {
        rig.deliver(rig.job(tag).frame(), rig.lane(0));
    }
    // One frame is pushed; the other four are ready and unclaimed.
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![0]);
    assert_eq!(rig.sources[0].banked(), 0);
    assert_eq!(rig.sources[0].ready_len(), 4);
    let mut got = Vec::new();
    let mut stop_at_2 = |frame: &FrameBox| frame.header().id_hash() == 2;
    let pulled = rig.sources[0].pull(
        &mut |frame| got.push(frame.header().id_hash()),
        &mut stop_at_2,
        3,
    );
    assert_eq!(
        (pulled, got.clone()),
        (1, vec![1]),
        "stops before the frame it refuses"
    );
    let pulled = rig.sources[0].pull(
        &mut |frame| got.push(frame.header().id_hash()),
        &mut |_| false,
        3,
    );
    assert_eq!((pulled, got), (3, vec![1, 2, 3, 4]));
    assert_eq!(rig.sources[0].banked(), 0, "pull never banks demand");
    assert_eq!(rig.sources[0].ready_len(), 0);
}

#[test]
fn pull_never_runs_items_or_drains_retirements() {
    let rig = Rig::new(1, &[]);
    rig.deliver(rig.job(1).submit(true), rig.lane(0));
    rig.request(0, 1);
    rig.fake.retire_all();
    for tag in 2..5 {
        rig.deliver(rig.job(tag).frame(), rig.lane(0));
    }
    let log = rig.fake.log(LaneId(0));
    for _ in 0..5 {
        let pulled = rig.sources[0].pull(&mut |_| {}, &mut |_| false, 10);
        assert_eq!(pulled, 0);
    }
    assert_eq!(rig.fake.log(LaneId(0)), log, "pull submitted nothing");
    assert_eq!(rig.probe.ran(), vec![1], "no queued item ran");
    assert!(
        lock(&rig.probe.retired).is_empty(),
        "no retirement was drained"
    );
}

#[test]
fn nothing_is_pulled_before_a_receiver_is_attached() {
    let mut builder = LanePoolBuilder::new();
    let first = builder.reserve(1);
    let (_fake, mut lanes, queues) = FakeLanes::open(first, 1);
    builder.set(first, queues.into_iter().next().unwrap());
    let (intakes, mut inputs) = LaneIntakes::<Job>::new(builder.build(), &[]).unwrap();
    let source = euhedral_graph::LaneSource::new(
        lanes.remove(0),
        common::Gate::default(),
        inputs.remove(0),
        intakes.clone(),
    )
    .unwrap();
    let probe = common::Probe::new();
    intakes
        .deliver(Job::new(&probe, 1).frame(), Deliver::Lane(first))
        .unwrap();
    source.request(10);
    assert!(probe.ran().is_empty(), "no receiver: request does nothing");
    assert_eq!(source.banked(), 0);
    assert_eq!(source.pull(&mut |_| {}, &mut |_| false, 10), 0);
}

#[test]
fn complete_tells_the_receiver_once_and_zeroes_the_bank() {
    let rig = Rig::new(1, &[]);
    rig.request(0, 5);
    assert_eq!(rig.sources[0].banked(), 5);
    assert!(!rig.sources[0].is_complete());
    rig.sources[0].complete();
    rig.sources[0].complete();
    assert!(rig.sources[0].is_complete());
    assert_eq!(rig.sources[0].banked(), 0);
    assert_eq!(rig.receivers[0].completes.load(Ordering::SeqCst), 1);
    rig.request(0, 5);
    assert_eq!(
        rig.sources[0].banked(),
        0,
        "a completed source banks nothing"
    );
}

#[test]
fn dropping_the_source_ends_every_item_it_still_holds() {
    let rig = Rig::new(1, &[]);
    let probe = rig.probe.clone();
    // Item 1 is armed (its retirement is pending) and item 2 waits on the gate.
    rig.deliver(rig.job(1).submit(true), rig.lane(0));
    rig.deliver(rig.job(2).need(9), rig.lane(0));
    rig.request(0, 1);
    // Items 10-12 make frames; the banked demand is 2 by now, so one frame stays ready. Item 3
    // cannot be marked (it is left unmarked), so item 4 stays in the intake.
    rig.fake.busy_marks(LaneId(0), 1);
    rig.deliver(rig.job(10).frame(), rig.lane(0));
    rig.deliver(rig.job(11).frame(), rig.lane(0));
    rig.deliver(rig.job(12).frame(), rig.lane(0));
    rig.deliver(rig.job(3).submit(false), rig.lane(0));
    rig.deliver(rig.job(4), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![10, 11]);
    assert_eq!(rig.sources[0].ready_len(), 1);
    assert_eq!(probe.ran(), vec![1, 10, 11, 12, 3], "item 4 never ran");
    let pushed = rig.received(0).len();
    drop(rig);
    assert_eq!(
        probe.dropped.load(Ordering::SeqCst),
        7,
        "every item was dropped"
    );
    assert_eq!(
        probe.ends.dropped.load(Ordering::SeqCst),
        pushed + 1,
        "the pushed frames went with their receiver, and the unpushed frame was dropped"
    );
    assert_eq!(
        probe.ends.lifecycle.load(Ordering::SeqCst),
        0,
        "no lifecycle method of the unpushed frame ran"
    );
}

/// Runs each frame pushed to it through the default executor on the calling thread.
struct RunInline;

impl LatticeTerminal for RunInline {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for RunInline {
    fn push(&self, frame: FrameBox) {
        DefaultExecutor::new().run(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn dropping_the_source_sends_the_frames_no_worker_took_to_the_dead_letters_unfinalized() {
    let sent = Arc::new(AtomicUsize::new(0));
    let handled = sent.clone();
    let queue = Arc::new(QueueIngestSink::new());
    let handle = DeadLetterHandle::new(queue.clone(), move |_frame, reason| {
        assert_eq!(reason, DeadLetterReason::SourceDropped);
        handled.fetch_add(1, Ordering::SeqCst);
    });
    queue.delegate().add_downstream(Arc::new(RunInline));
    let rig = Rig::with_dead_letters(1, &[], Some(handle));
    let probe = rig.probe.clone();
    rig.deliver(rig.job(10).frame(), rig.lane(0));
    rig.deliver(rig.job(11).frame(), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![10]);
    assert_eq!(rig.sources[0].ready_len(), 1);
    drop(rig);
    assert_eq!(
        probe.ends.lifecycle.load(Ordering::SeqCst),
        0,
        "the unpushed frame was not finalized by the drop"
    );
    queue.delegate().request(u64::MAX);
    assert_eq!(
        sent.load(Ordering::SeqCst),
        1,
        "the unpushed frame reached the queue's handler once"
    );
}

#[test]
fn metrics_record_service_items_and_intake_latency() {
    let rig = Rig::new(1, &[]);
    for tag in 0..4 {
        rig.deliver(rig.job(tag).frame(), rig.lane(0));
    }
    rig.request(0, 2);
    rig.sources[0].pull(&mut |_| {}, &mut |_| false, 1);
    let m = rig.sources[0].metrics();
    assert_eq!(m.service_ns.count(), 2, "one per request and per pull");
    assert_eq!(m.item_ns[0].count(), 4);
    assert_eq!(m.intake_to_run_ns.count(), 4);
    assert_eq!(m.ready_depth.count(), 1);
    assert_eq!(
        m.ready_depth.snapshot().max,
        4.0,
        "the depth at the end of the pass, before its frames go out"
    );
}

// ---- request -----------------------------------------------------------------------------

#[test]
fn a_source_driven_only_by_request_delivers_every_frame_within_demand() {
    let rig = Rig::new(1, &[]);
    let source = &rig.sources[0];
    let cycle = [1u64, 3, 0, 7, 2];
    let mut next_tag = 0u64;
    let mut asked = 0u64;
    let mut turn = 0;
    while rig.received(0).len() < 1000 {
        for _ in 0..37 {
            if next_tag < 1000 {
                rig.deliver(rig.job(next_tag).frame(), rig.lane(0));
                next_tag += 1;
            }
        }
        let d = cycle[turn % cycle.len()];
        turn += 1;
        if d == 0 {
            continue;
        }
        source.request(d);
        asked += d;
        let received = rig.received(0);
        assert!(
            received.len() as u64 <= asked,
            "never more than the cumulative demand"
        );
        assert!(
            received.iter().copied().eq(0..received.len() as u64),
            "in ready order"
        );
        assert!(turn < 100_000, "it finishes");
    }
    assert_eq!(rig.received(0).len(), 1000);
    assert_eq!(source.banked(), asked - 1000);
}

#[test]
fn demand_banked_before_the_work_is_ready_is_spent_when_it_becomes_ready() {
    let rig = Rig::new(1, &[]);
    rig.request(0, 5);
    assert!(rig.received(0).is_empty());
    for tag in 0..3 {
        rig.deliver(rig.job(tag).frame(), rig.lane(0));
    }
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![0, 1, 2]);
    assert_eq!(rig.sources[0].banked(), 3);
}

#[test]
fn nothing_ready_pushes_nothing() {
    let rig = Rig::new(1, &[]);
    rig.deliver(rig.job(1).need(1).frame(), rig.lane(0));
    rig.request(0, 10);
    assert!(rig.received(0).is_empty());
    assert_eq!(rig.sources[0].ready_len(), 0);
    assert_eq!(rig.sources[0].banked(), 10, "the demand waits");
}

#[test]
fn request_runs_every_ready_item_with_no_budget() {
    let rig = Rig::new(1, &[]);
    for tag in 0..500 {
        rig.deliver(rig.job(tag).submit(false), rig.lane(0));
    }
    rig.request(0, 1);
    assert_eq!(marks(&rig, 0), 500);
    assert_eq!(rig.probe.ran().len(), 500);
}

#[test]
fn delivery_is_not_a_push_and_spends_no_demand() {
    let rig = Rig::new(1, &[]);
    rig.request(0, 3);
    for tag in 0..10 {
        rig.deliver(rig.job(tag), rig.lane(0));
    }
    assert_eq!(rig.sources[0].banked(), 3, "delivery spends nothing");
    rig.request(0, 1);
    assert_eq!(
        rig.sources[0].banked(),
        4,
        "items that make no frames spend nothing"
    );
}

#[test]
fn input_markers_of_the_own_lane_are_not_awaited() {
    let rig = Rig::new(2, &[]);
    rig.deliver(
        rig.job(1).waits(&[rig.marker(0, 7)]).submit(false),
        rig.lane(0),
    );
    rig.request(0, 1);
    assert_eq!(rig.probe.ran(), vec![1]);
    assert_eq!(awaits(&rig, 0), 0);
}

#[test]
fn input_markers_of_another_lane_are_awaited_on_the_device() {
    let rig = Rig::new(2, &[]);
    let m = rig.marker(1, 3);
    rig.deliver(rig.job(1).waits(&[m]).submit(false), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(
        rig.fake.log(LaneId(0))[0],
        FakeOp::Await(m),
        "ordered before the work"
    );
    assert_eq!(rig.probe.ran(), vec![1]);
}

#[test]
fn a_foreign_marker_is_handed_to_the_item_not_awaited() {
    let mut builder = LanePoolBuilder::new();
    let (a, b) = (builder.reserve(1), builder.reserve(1));
    let (fake_a, mut lanes_a, queues_a) = FakeLanes::open(a, 1);
    let (_fake_b, _lanes_b, queues_b) = FakeLanes::open(b, 1);
    builder.set(a, queues_a.into_iter().next().unwrap());
    builder.set(b, queues_b.into_iter().next().unwrap());
    let pool = builder.build();
    let foreign = euhedral_graph::Marker::new(pool.lane(b).id(), b, 4);
    let (intakes, mut inputs) = LaneIntakes::<Job>::new(pool, &[]).unwrap();
    let source = euhedral_graph::LaneSource::new(
        lanes_a.remove(0),
        common::Gate::default(),
        inputs.remove(0),
        intakes.clone(),
    )
    .unwrap();
    source
        .clone()
        .add_downstream(common::Collect::for_key(source.key_id()));
    let probe = common::Probe::new();
    intakes
        .deliver(
            Job::new(&probe, 1).waits(&[foreign]).submit(false),
            Deliver::Lane(a),
        )
        .unwrap();
    source.request(1);
    assert_eq!(probe.ran(), vec![1]);
    assert_eq!(
        *lock(&probe.bridged),
        vec![(1, foreign)],
        "the item sees the marker to bridge"
    );
    assert!(
        !fake_a
            .log(a)
            .iter()
            .any(|op| matches!(op, FakeOp::Await(_))),
        "the lane did not await it"
    );
}

#[test]
fn a_waiting_item_holds_back_its_order_key_and_lets_others_through() {
    let rig = Rig::new(1, &[]);
    rig.deliver(rig.job(1).key(7).need(1), rig.lane(0));
    rig.deliver(rig.job(2).key(7), rig.lane(0));
    rig.deliver(rig.job(3).key(8), rig.lane(0));
    rig.deliver(rig.job(4), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(
        rig.probe.ran(),
        vec![3, 4],
        "key 7 holds back; key 8 and unkeyed go"
    );
    rig.gates[0].value.store(1, Ordering::SeqCst);
    rig.request(0, 1);
    assert_eq!(
        rig.probe.ran(),
        vec![3, 4, 1, 2],
        "key 7 runs in delivery order"
    );
}

#[test]
fn a_waiting_item_is_released_when_its_state_is_met() {
    let rig = Rig::new(1, &[]);
    rig.deliver(rig.job(1).need(5).frame(), rig.lane(0));
    rig.request(0, 1);
    assert!(rig.received(0).is_empty());
    rig.gates[0].value.store(4, Ordering::SeqCst);
    rig.request(0, 1);
    assert!(rig.received(0).is_empty(), "not yet");
    rig.gates[0].value.store(5, Ordering::SeqCst);
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![1], "released at the next request");
    assert_eq!(
        rig.gates[0].checks.load(Ordering::SeqCst),
        3,
        "check once per request"
    );
}

#[test]
fn a_retirement_runs_the_items_continuation_in_arm_order() {
    let rig = Rig::new(1, &[]);
    for tag in 0..3 {
        rig.deliver(rig.job(tag).submit(true), rig.lane(0));
    }
    rig.request(0, 1);
    assert!(lock(&rig.probe.retired).is_empty());
    rig.fake.retire_all();
    rig.request(0, 1);
    let tags: Vec<u64> = lock(&rig.probe.retired).iter().map(|(t, _)| *t).collect();
    assert_eq!(tags, vec![0, 1, 2]);
}

#[test]
fn a_successor_delivered_by_a_continuation_runs_in_the_same_request() {
    let rig = Rig::new(1, &[]);
    rig.deliver(
        rig.job(1)
            .submit(true)
            .retired_deliver(rig.job(2).frame(), rig.lane(0)),
        rig.lane(0),
    );
    rig.request(0, 1);
    rig.fake.retire_all();
    rig.request(0, 1);
    assert_eq!(
        rig.received(0),
        vec![2],
        "retired, delivered, run and pushed in one request"
    );
}

#[test]
fn a_busy_mark_stalls_the_lane_until_the_ring_frees() {
    let rig = Rig::new(1, &[]);
    rig.fake.busy_marks(LaneId(0), 2);
    for tag in 1..=3 {
        rig.deliver(rig.job(tag).submit(false), rig.lane(0));
    }
    rig.request(0, 1);
    assert_eq!(rig.probe.ran(), vec![1]);
    assert_eq!(marks(&rig, 0), 0);
    rig.request(0, 1);
    assert_eq!(rig.probe.ran(), vec![1], "still busy: nothing new runs");
    assert_eq!(marks(&rig, 0), 0);
    rig.request(0, 1);
    assert_eq!(rig.probe.ran(), vec![1, 2, 3]);
    let values: Vec<u64> = rig
        .fake
        .log(LaneId(0))
        .iter()
        .filter_map(|op| match op {
            FakeOp::Mark(m) => Some(m.value),
            _ => None,
        })
        .collect();
    assert_eq!(
        values,
        vec![1, 2, 3],
        "item 1 is marked first, then 2 and 3 in order"
    );
}

#[test]
fn a_failed_retirement_reaches_the_item_as_a_failure() {
    let rig = Rig::new(1, &[]);
    rig.deliver(rig.job(1).submit(true), rig.lane(0));
    rig.deliver(rig.job(2).submit(true), rig.lane(0));
    rig.request(0, 1);
    rig.fake.fail_retirements(LaneId(0));
    rig.fake.retire_all();
    rig.request(0, 1);
    let retired = lock(&rig.probe.retired).clone();
    assert_eq!(retired.len(), 2);
    assert!(retired.iter().all(|(_, failure)| failure.is_some()));
}

#[test]
fn a_failed_await_ends_the_item_with_failed() {
    let rig = Rig::new(2, &[]);
    rig.fake.fail_awaits(LaneId(0), 1);
    rig.deliver(
        rig.job(1).waits(&[rig.marker(1, 1)]).submit(false),
        rig.lane(0),
    );
    rig.deliver(rig.job(2).submit(false), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(*lock(&rig.probe.failed), vec![1]);
    assert_eq!(
        rig.probe.ran(),
        vec![2],
        "the failed item never ran; the next did"
    );
}

#[test]
fn an_item_that_fails_in_run_ends_with_failed_and_delivers_no_successor() {
    let rig = Rig::new(1, &[]);
    let successor = rig.job(2).frame();
    rig.deliver(
        rig.job(1)
            .fail()
            .frame()
            .then_deliver(successor, rig.lane(0)),
        rig.lane(0),
    );
    rig.deliver(rig.job(3).submit(false).frame(), rig.lane(0));
    rig.request(0, 10);
    assert_eq!(*lock(&rig.probe.failed), vec![1]);
    assert_eq!(
        rig.probe.ran(),
        vec![1, 3],
        "no successor of the failed item ran"
    );
    assert_eq!(
        marks(&rig, 0),
        1,
        "the failed item was not marked; the next was"
    );
    assert_eq!(
        rig.received(0),
        vec![3],
        "no frame of the failed item, and the lane went on"
    );
}

#[test]
fn an_item_that_requests_its_own_source_banks_the_demand_and_is_served_after_it() {
    // The nested request banks its demand and leaves a wakeup; the key is away, so it pushes nothing. The key's end
    // serves the wakeup, within the demand banked, and the lane's state is read once.
    let rig = Rig::new(1, &[]);
    let mut job = rig.job(1).frame();
    job.reenter = Some(rig.sources[0].clone());
    rig.deliver(job, rig.lane(0));
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![1]);
    assert_eq!(
        rig.sources[0].banked(),
        1,
        "the nested demand is banked, not lost"
    );
    assert_eq!(
        rig.gates[0].checks.load(Ordering::SeqCst),
        1,
        "the key's end served the wakeup: no second pass ran"
    );
}

#[test]
fn a_pull_and_a_request_hand_out_ready_frames_while_the_key_runs_a_long_item() {
    let rig = Rig::new(1, &[]);
    let (a, b) = (Arc::new(Rendezvous::new(2)), Arc::new(Rendezvous::new(2)));
    // Four frames are made at once; one is handed out, three stay ready.
    for tag in [1, 2, 4, 5] {
        rig.deliver(rig.job(tag).frame(), rig.lane(0));
    }
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![1]);
    // A long item is delivered and the key that will run it is kept, then run on a thread.
    rig.deliver(rig.job(3).frame().hold(&a, &b), rig.lane(0));
    rig.receivers[0].hold_keys();
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![1, 2]);
    assert_eq!(rig.receivers[0].held_keys(), 1);
    std::thread::scope(|scope| {
        let key = scope.spawn(|| rig.receivers[0].run_held());
        a.wait();
        // The key is inside the item: a request hands out a ready frame, a pull takes the other, and neither waits.
        rig.request(0, 1);
        assert_eq!(rig.received(0), vec![1, 2, 4]);
        let mut pulled = Vec::new();
        let n = rig.sources[0].pull(
            &mut |frame| pulled.push(frame.header().id_hash()),
            &mut |_| false,
            5,
        );
        assert_eq!((n, pulled.len()), (1, 1), "the pull took the other frame");
        assert_eq!(
            rig.probe.ran(),
            vec![1, 2, 4, 5],
            "the long item has not finished"
        );
        b.wait();
        key.join().unwrap();
    });
    assert_eq!(rig.probe.ran(), vec![1, 2, 4, 5, 3]);
    assert_eq!(
        rig.sources[0].banked(),
        0,
        "the demand was spent on the frames out"
    );
}

#[test]
fn requests_racing_the_holders_release_are_all_served_and_none_is_lost() {
    // Many callers bank demand and leave a wakeup while whoever holds the claim serves and lets go: the flag is a
    // release store and the claim attempt after it is the caller's barrier, so a wakeup is either seen by the
    // holder after its release or the caller takes the claim itself. Every delivered frame must come out.
    const ROUNDS: u64 = if cfg!(miri) { 2 } else { 40 };
    const THREADS: u64 = 4;
    const FRAMES: u64 = 64;
    for round in 0..ROUNDS {
        let rig = Rig::new(1, &[]);
        for frame in 0..FRAMES {
            rig.deliver(rig.job(round * 1000 + frame).frame(), rig.lane(0));
        }
        let barrier = Rendezvous::new(THREADS as usize);
        std::thread::scope(|scope| {
            for _ in 0..THREADS {
                scope.spawn(|| {
                    barrier.wait();
                    for _ in 0..FRAMES {
                        rig.request(0, 1);
                    }
                });
            }
        });
        assert_eq!(
            rig.received(0).len() as u64,
            FRAMES,
            "round {round}: a wakeup was lost, or a frame doubled"
        );
    }
}

#[test]
fn a_retirement_armed_from_inside_an_item_is_not_paired_with_a_continuation() {
    let rig = Rig::new(1, &[]);
    rig.deliver(rig.job(1).stray_arm().submit(true), rig.lane(0));
    rig.deliver(rig.job(2).submit(true), rig.lane(0));
    rig.request(0, 1);
    // Armed in order: 0 (item 1's stray call), 1 (item 1), 2 (item 2). The stray one arrives first.
    rig.fake.retire_next(LaneId(0), 1);
    rig.request(0, 1);
    assert!(
        lock(&rig.probe.retired).is_empty(),
        "the stray arrival is no item's"
    );
    rig.fake.retire_next(LaneId(0), 1);
    rig.request(0, 1);
    let tags: Vec<u64> = lock(&rig.probe.retired).iter().map(|(t, _)| *t).collect();
    assert_eq!(tags, vec![1], "seq 1 is item 1's");
    rig.fake.retire_all();
    rig.request(0, 1);
    let tags: Vec<u64> = lock(&rig.probe.retired).iter().map(|(t, _)| *t).collect();
    assert_eq!(tags, vec![1, 2]);
}

#[test]
fn a_retirement_taken_by_an_item_strands_only_that_continuation() {
    let rig = Rig::new(1, &[]);
    rig.deliver(rig.job(1).submit(true), rig.lane(0));
    rig.request(0, 1);
    // Item 2 makes item 1's retirement arrive and polls it away, then arms its own.
    rig.deliver(rig.job(2).steal().submit(true), rig.lane(0));
    rig.request(0, 1);
    rig.fake.retire_all();
    rig.deliver(rig.job(3).submit(true), rig.lane(0));
    rig.request(0, 1);
    rig.fake.retire_all();
    rig.request(0, 1);
    let tags: Vec<u64> = lock(&rig.probe.retired).iter().map(|(t, _)| *t).collect();
    assert_eq!(
        tags,
        vec![2, 3],
        "item 1's continuation is gone; the others are paired right"
    );
    assert_eq!(
        rig.probe.dropped.load(Ordering::SeqCst),
        3,
        "the stranded item was dropped, not kept"
    );
}

#[test]
fn a_request_made_by_the_consumer_of_a_pull_is_served_by_the_next_request_and_the_pull_pushes_nothing()
 {
    let rig = Rig::new(1, &[]);
    rig.deliver(rig.job(1).frame(), rig.lane(0));
    rig.deliver(rig.job(2).frame(), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![1]);
    rig.deliver(rig.job(3).frame(), rig.lane(0));
    let source = rig.sources[0].clone();
    let mut pulled = Vec::new();
    let n = rig.sources[0].pull(
        &mut |frame| {
            pulled.push(frame.header().id_hash());
            // The claim is held, as when a frame the pulling worker runs inline requests the lane: this banks its
            // demand and leaves a wakeup. It serves nothing.
            source.request(1);
        },
        &mut |_| false,
        1,
    );
    assert_eq!((n, pulled), (1, vec![2]));
    assert_eq!(
        rig.received(0),
        vec![1],
        "the pull pushed nothing as it let go, and the key's end found the hand-out side held"
    );
    assert_eq!(
        rig.probe.ran(),
        vec![1, 2, 3],
        "the consumer's request pushed the key, which ran item 3 and left its frame ready"
    );
    assert_eq!(
        rig.sources[0].banked(),
        1,
        "the demand the consumer banked is kept"
    );
    // The next request serves the wakeup: it pushes item 3's frame within the banked demand.
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![1, 3]);
}

#[test]
fn an_outside_delivery_while_a_pull_holds_the_lane_is_run_by_a_workers_next_request() {
    // An outside thread (a submitter) puts work in the lane's intake and returns: it never calls `request` or `pull`.
    // The workers take it on their own visits: a visit is a pull, and a request when the pull found nothing.
    let rig = Rig::new(1, &[]);
    rig.deliver(rig.job(1).frame(), rig.lane(0));
    rig.deliver(rig.job(2).frame(), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(rig.received(0), vec![1]);
    assert_eq!(rig.sources[0].banked(), 0);
    let mut pulled = Vec::new();
    // The outside delivery lands while a worker's pull holds the lane.
    let n = rig.sources[0].pull(
        &mut |frame| {
            pulled.push(frame.header().id_hash());
            std::thread::scope(|scope| {
                scope
                    .spawn(|| rig.deliver(rig.job(3).frame(), rig.lane(0)))
                    .join()
                    .unwrap();
            });
        },
        &mut |_| false,
        1,
    );
    assert_eq!((n, pulled), (1, vec![2]));
    assert_eq!(rig.probe.ran(), vec![1, 2], "the delivery only enqueued");
    // The pulls of later visits hand out nothing and serve nothing, however many there are.
    for _ in 0..1_000 {
        assert_eq!(rig.sources[0].pull(&mut |_| {}, &mut |_| false, 64), 0);
    }
    assert_eq!(rig.probe.ran(), vec![1, 2], "a pull never admits the item");
    // The worker's visit that found nothing in its pull requests the source: that serves the item.
    rig.request(0, 1);
    assert_eq!(rig.probe.ran(), vec![1, 2, 3]);
    assert_eq!(rig.received(0), vec![1, 3]);
    assert_eq!(
        rig.sources[0].banked(),
        0,
        "nobody outside the lattice banked demand: the only requests were the workers'"
    );
}

#[test]
fn a_failed_mark_ends_the_item_with_failed_and_the_lane_goes_on() {
    let rig = Rig::new(1, &[]);
    rig.fake.fail_marks(LaneId(0), 1);
    rig.deliver(rig.job(1).submit(false).frame(), rig.lane(0));
    rig.deliver(rig.job(2).submit(false).frame(), rig.lane(0));
    rig.request(0, 5);
    assert_eq!(*lock(&rig.probe.failed), vec![1]);
    assert_eq!(rig.probe.ran(), vec![1, 2]);
    assert_eq!(rig.received(0), vec![2], "the failed item made no frame");
}

#[test]
fn a_failed_retry_of_the_mark_ends_the_unmarked_item() {
    let rig = Rig::new(1, &[]);
    rig.fake.busy_marks(LaneId(0), 1);
    rig.deliver(rig.job(1).submit(false), rig.lane(0));
    rig.request(0, 1);
    assert!(lock(&rig.probe.failed).is_empty(), "stalled, not failed");
    rig.fake.fail_marks(LaneId(0), 1);
    rig.request(0, 1);
    assert_eq!(*lock(&rig.probe.failed), vec![1]);
}

#[test]
fn a_failed_arm_ends_the_item_with_failed_and_arms_nothing() {
    let rig = Rig::new(1, &[]);
    rig.fake.fail_arms(LaneId(0), 1);
    rig.deliver(rig.job(1).submit(true), rig.lane(0));
    rig.deliver(rig.job(2).submit(true), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(*lock(&rig.probe.failed), vec![1]);
    assert_eq!(rig.fake.armed(LaneId(0)), 1, "only item 2 armed");
    rig.fake.retire_all();
    rig.request(0, 1);
    let tags: Vec<u64> = lock(&rig.probe.retired).iter().map(|(t, _)| *t).collect();
    assert_eq!(tags, vec![2]);
}

#[test]
fn a_stall_in_the_waiting_pass_keeps_the_items_behind_it_in_order() {
    let rig = Rig::new(1, &[]);
    // All four wait for the gate; 3 and 4 share a key, and 4 has no wait of its own.
    rig.deliver(rig.job(1).need(1).submit(false), rig.lane(0));
    rig.deliver(rig.job(2).need(1).key(7).submit(false), rig.lane(0));
    rig.deliver(rig.job(3).key(7).submit(false), rig.lane(0));
    rig.deliver(rig.job(4).need(1).key(8).submit(false), rig.lane(0));
    rig.request(0, 1);
    assert!(rig.probe.ran().is_empty());
    rig.gates[0].value.store(1, Ordering::SeqCst);
    rig.fake.busy_marks(LaneId(0), 1);
    rig.request(0, 1);
    assert_eq!(
        rig.probe.ran(),
        vec![1],
        "item 1 ran and could not be marked: the lane stalls"
    );
    assert_eq!(marks(&rig, 0), 0);
    rig.request(0, 1);
    assert_eq!(
        rig.probe.ran(),
        vec![1, 2, 3, 4],
        "in delivery order, same keys behind their head"
    );
    assert_eq!(marks(&rig, 0), 4);
}

#[test]
fn a_group_item_that_waits_stays_bound_to_the_lane_that_took_it() {
    let rig = Rig::new(2, &[&[0, 1]]);
    rig.deliver(rig.job(1).need(1).submit(false), Deliver::Group(GroupId(0)));
    rig.request(0, 1);
    rig.gates[1].value.store(1, Ordering::SeqCst);
    rig.request(1, 1);
    assert!(
        rig.probe.ran().is_empty(),
        "lane 1's gate is no concern of the item lane 0 holds"
    );
    rig.gates[0].value.store(1, Ordering::SeqCst);
    rig.request(0, 1);
    assert_eq!(rig.probe.ran(), vec![1]);
    assert_eq!(marks(&rig, 0), 1);
    assert_eq!(marks(&rig, 1), 0);
}

#[test]
fn complete_while_a_request_is_inside_an_item_completes_once_and_pushes_nothing() {
    let rig = Rig::new(1, &[]);
    let (a, b) = (Arc::new(Rendezvous::new(2)), Arc::new(Rendezvous::new(2)));
    rig.deliver(rig.job(1).frame().hold(&a, &b), rig.lane(0));
    let source = rig.sources[0].clone();
    std::thread::scope(|scope| {
        let inside = scope.spawn(move || source.request(1));
        a.wait();
        rig.sources[0].complete();
        assert!(rig.sources[0].is_complete());
        b.wait();
        inside.join().unwrap();
    });
    assert_eq!(rig.receivers[0].completes.load(Ordering::SeqCst), 1);
    assert!(
        rig.received(0).is_empty(),
        "nothing is pushed to a receiver told the source is done"
    );
    assert_eq!(rig.sources[0].banked(), 0);
    let probe = rig.probe.clone();
    drop(rig);
    assert_eq!(
        probe.ends.dropped.load(Ordering::SeqCst),
        1,
        "the unpushed frame was dropped"
    );
    assert_eq!(
        probe.ends.lifecycle.load(Ordering::SeqCst),
        0,
        "no lifecycle method of the unpushed frame ran"
    );
}

#[test]
fn a_delivery_to_a_completed_or_dropped_lane_is_refused_and_handed_back() {
    let mut rig = Rig::new(2, &[]);
    rig.sources[0].complete();
    let refused = rig.intakes.deliver(rig.job(1), rig.lane(0));
    assert_eq!(refused.expect_err("lane 0 completed").refused.tag, 1);
    assert!(
        rig.intakes.deliver(rig.job(2), rig.lane(1)).is_ok(),
        "other lanes take work"
    );
    let dropped = rig.sources.remove(1);
    drop(dropped);
    let refused = rig.intakes.deliver(rig.job(3), rig.lane(1));
    assert_eq!(refused.expect_err("lane 1 was dropped").refused.tag, 3);
}

#[test]
fn a_group_whose_lanes_all_closed_refuses_work() {
    let rig = Rig::new(2, &[&[0, 1]]);
    let group = Deliver::Group(GroupId(0));
    rig.sources[0].complete();
    assert!(
        rig.intakes.deliver(rig.job(1), group).is_ok(),
        "one lane is still open"
    );
    rig.sources[1].complete();
    let refused = rig.intakes.deliver(rig.job(2), group);
    assert_eq!(
        refused
            .expect_err("every lane of the group is closed")
            .refused
            .tag,
        2
    );
}

#[test]
fn dropping_the_source_drops_the_submitter_before_the_items_it_holds() {
    let rig = Rig::new(1, &[]);
    let probe = rig.probe.clone();
    rig.deliver(rig.job(1).submit(true), rig.lane(0));
    rig.deliver(rig.job(2).need(9), rig.lane(0));
    rig.request(0, 1);
    rig.deliver(rig.job(3), rig.lane(0));
    // Item 1 is armed, item 2 waits and item 3 is queued in the intake. Item 4 is refused by the
    // completed lane and dropped at once, while the submitter is alive.
    rig.sources[0].complete();
    drop(
        rig.intakes
            .deliver(rig.job(4), rig.lane(0))
            .expect_err("the lane completed"),
    );
    drop(rig);
    assert_eq!(probe.dropped_before_submitter.load(Ordering::SeqCst), 1);
    assert_eq!(
        probe.dropped_after_submitter.load(Ordering::SeqCst),
        3,
        "the armed, the waiting and the queued item were dropped after the submitter"
    );
}

#[test]
fn a_panicking_submitter_shutdown_still_ends_the_items_and_ready_frames() {
    let rig = Rig::new(1, &[]);
    let probe = rig.probe.clone();
    rig.deliver(rig.job(1).frame(), rig.lane(0));
    rig.deliver(rig.job(2).frame(), rig.lane(0));
    rig.deliver(rig.job(3).need(9), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(rig.sources[0].ready_len(), 1);
    let pushed = rig.received(0).len();
    rig.fake.panic_on_drop(LaneId(0));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(rig)));
    assert!(result.is_err(), "the shutdown's panic still surfaces");
    assert_eq!(
        probe.ends.dropped.load(Ordering::SeqCst),
        pushed + 1,
        "the pushed frame went with its receiver, and the ready frame was dropped"
    );
    assert_eq!(
        probe.ends.lifecycle.load(Ordering::SeqCst),
        0,
        "no lifecycle method of the ready frame ran"
    );
    assert_eq!(
        probe.dropped.load(Ordering::SeqCst),
        3,
        "every item was dropped"
    );
}

#[test]
fn a_source_given_another_lanes_inputs_is_refused_with_its_parts() {
    let (_fake, mut lanes, pool) = pool_of(2);
    let (intakes, mut inputs) = LaneIntakes::<Job>::new(pool, &[]).unwrap();
    // Lane 1's inputs with lane 0's submitter.
    let wrong = inputs.remove(1);
    let lane0 = lanes.remove(0);
    let queue = euhedral_graph::LaneSubmit::id(&lane0);
    let refused =
        euhedral_graph::LaneSource::new(lane0, common::Gate::default(), wrong, intakes.clone())
            .unwrap_err();
    assert_eq!(refused.reason, LaneSourceRefusal::OtherLane);
    assert_eq!(
        euhedral_graph::LaneSubmit::id(&refused.submitter),
        queue,
        "the submitter comes back"
    );
    assert_eq!(refused.inputs.lane(), LaneId(1), "and so do the inputs");
    assert!(Arc::ptr_eq(&refused.intakes, &intakes));
    assert!(refused.dead_letters.is_none());

    // The parts are intact: lane 0's own inputs and submitter still make a source.
    let source = euhedral_graph::LaneSource::new(
        refused.submitter,
        refused.state,
        inputs.remove(0),
        refused.intakes,
    )
    .unwrap();
    assert_eq!(source.lane(), LaneId(0));
}

#[test]
fn a_source_given_other_intakes_or_another_queue_is_refused_with_its_parts() {
    let (_fake, mut lanes, pool) = pool_of(1);
    let (_intakes, mut inputs) = LaneIntakes::<Job>::new(pool, &[]).unwrap();
    let (_other_fake, _other_lanes, other_pool) = pool_of(1);
    let (other_intakes, _other_inputs) = LaneIntakes::<Job>::new(other_pool, &[]).unwrap();
    let refused = euhedral_graph::LaneSource::new(
        lanes.remove(0),
        common::Gate::default(),
        inputs.remove(0),
        other_intakes,
    )
    .unwrap_err();
    assert_eq!(refused.reason, LaneSourceRefusal::OtherIntakes);

    // The intakes are the inputs' own, but the pool's queue at the lane is not the submitter's.
    let (_fake, _lanes, pool) = pool_of(1);
    let (intakes, mut inputs) = LaneIntakes::<Job>::new(pool, &[]).unwrap();
    let (_foreign_fake, mut foreign, _foreign_pool) = pool_of(1);
    let refused = euhedral_graph::LaneSource::new(
        foreign.remove(0),
        common::Gate::default(),
        inputs.remove(0),
        intakes,
    )
    .unwrap_err();
    assert_eq!(refused.reason, LaneSourceRefusal::OtherQueue);
}

// ---- groups --------------------------------------------------------------------------------

#[test]
fn group_work_runs_on_the_first_source_entered() {
    let rig = Rig::new(3, &[&[0, 1, 2]]);
    for tag in 0..10 {
        rig.deliver(rig.job(tag).submit(false), Deliver::Group(GroupId(0)));
    }
    rig.request(1, 1);
    assert_eq!(marks(&rig, 1), 10);
    assert_eq!(marks(&rig, 0), 0);
    assert_eq!(marks(&rig, 2), 0);
}

#[test]
#[allow(
    clippy::disallowed_methods,
    reason = "test threads stand in for workers"
)]
fn a_source_inside_a_long_item_leaves_group_work_to_the_others() {
    let rig = Rig::new(2, &[&[0, 1]]);
    let (a, b) = (Arc::new(Rendezvous::new(2)), Arc::new(Rendezvous::new(2)));
    rig.deliver(
        rig.job(0).submit(false).hold(&a, &b),
        Deliver::Group(GroupId(0)),
    );
    for tag in 1..10 {
        rig.deliver(rig.job(tag).submit(false), Deliver::Group(GroupId(0)));
    }
    let (first, second) = (rig.sources[0].clone(), rig.sources[1].clone());
    std::thread::scope(|scope| {
        let long = scope.spawn(move || first.request(1));
        a.wait();
        // Source 0 is inside the long item: source 1 takes the rest of the group's work.
        second.request(1);
        assert_eq!(
            marks(&rig, 1),
            9,
            "the others ran while one source was inside an item"
        );
        assert_eq!(marks(&rig, 0), 0, "the long item is not marked yet");
        b.wait();
        long.join().unwrap();
    });
    assert_eq!(marks(&rig, 0), 1);
}

#[test]
#[allow(
    clippy::disallowed_methods,
    reason = "test threads stand in for workers"
)]
fn the_shared_intake_is_free_while_an_item_runs() {
    let rig = Rig::new(1, &[&[0]]);
    let (a, b) = (Arc::new(Rendezvous::new(2)), Arc::new(Rendezvous::new(2)));
    rig.deliver(rig.job(0).hold(&a, &b), Deliver::Group(GroupId(0)));
    rig.deliver(rig.job(1), Deliver::Group(GroupId(0)));
    let source = rig.sources[0].clone();
    std::thread::scope(|scope| {
        let long = scope.spawn(move || source.request(1));
        a.wait();
        // The source holds the item it took; the claim on the intake is not held across it.
        let taken = rig.intakes.probe_shared(GroupId(0)).unwrap();
        assert_eq!(taken.as_ref().map(|j| j.tag), Some(1));
        b.wait();
        long.join().unwrap();
    });
}

// ---- teardown ----------------------------------------------------------------------------

#[test]
fn dropping_a_lane_source_closes_its_state_against_the_raw_handle_before_the_submitter_goes() {
    let mut rig = Rig::new(1, &[]);
    let gate = rig.gates[0].clone();
    *lock(&gate.watch) = Some((rig.fake.clone(), LaneId(0)));
    rig.sources.clear();
    rig.receivers.clear();
    let closed = lock(&gate.closed).clone();
    assert_eq!(closed.len(), 1, "closed once");
    assert!(!closed[0].0, "the submitter was still alive");
    assert!(closed[0].1.is_some(), "the submitter's raw handle was lent");
    assert!(
        rig.fake.dropped(LaneId(0)),
        "the submitter was dropped after"
    );
}

#[test]
fn many_distinct_blocked_order_keys_preserve_per_key_fifo_order() {
    const KEYS: u64 = 256;
    let rig = Rig::new(1, &[]);
    // First wave: one blocked item (needs gate >= 1) per distinct order key.
    for k in 0..KEYS {
        rig.deliver(rig.job(k * 2).key(k + 1).need(1), rig.lane(0));
    }
    // Second wave: one ready item per blocked key (must stay parked behind its key) plus an
    // unblocked key that must pass immediately.
    for k in 0..KEYS {
        rig.deliver(rig.job(k * 2 + 1).key(k + 1), rig.lane(0));
    }
    rig.deliver(rig.job(10_000).key(KEYS + 10), rig.lane(0));

    rig.request(0, 1);
    assert_eq!(
        rig.probe.ran(),
        vec![10_000],
        "unblocked key runs while all 256 blocked keys hold their followers back"
    );

    // A second poll while still blocked keeps all followers parked.
    rig.request(0, 1);
    assert_eq!(rig.probe.ran(), vec![10_000]);

    // Release the gate: every key's first item runs before its follower.
    rig.gates[0].value.store(1, Ordering::SeqCst);
    rig.request(0, 1);
    let ran = rig.probe.ran();
    assert_eq!(ran.len(), (KEYS * 2 + 1) as usize);
    let mut pos = HashMap::with_capacity(ran.len());
    for (idx, &tag) in ran.iter().enumerate() {
        pos.insert(tag, idx);
    }
    for k in 0..KEYS {
        let first = pos[&(k * 2)];
        let second = pos[&(k * 2 + 1)];
        assert!(
            first < second,
            "key {} violated FIFO order: first at {first}, second at {second}",
            k + 1
        );
    }
}

#[test]
fn out_of_front_and_self_armed_retirements_pair_across_wrapped_armed_queue() {
    let rig = Rig::new(1, &[]);
    // Arm and retire an initial batch so `armed` wraps around its ring buffer on the next wave.
    for tag in 0..20 {
        rig.deliver(rig.job(tag).submit(true), rig.lane(0));
    }
    rig.request(0, 1);
    rig.fake.retire_all();
    rig.request(0, 1);
    lock(&rig.probe.retired).clear();

    // Arm 16 items with interleaved self-armed retirements (`stray_arm`), plus steal the front
    // retirement so the next arrival hits an out-of-front entry.
    rig.deliver(rig.job(100).submit(true), rig.lane(0));
    rig.request(0, 1);
    // Item 101 steals item 100's retirement, arms a stray retirement, and arms its own.
    rig.deliver(rig.job(101).steal().stray_arm().submit(true), rig.lane(0));
    for tag in 102..116 {
        let job = if tag % 3 == 0 {
            rig.job(tag).stray_arm().submit(true)
        } else {
            rig.job(tag).submit(true)
        };
        rig.deliver(job, rig.lane(0));
    }
    rig.request(0, 1);
    rig.fake.retire_all();
    rig.request(0, 1);

    let tags: Vec<u64> = lock(&rig.probe.retired).iter().map(|(t, _)| *t).collect();
    let expected: Vec<u64> = (101..116).collect();
    assert_eq!(
        tags, expected,
        "item 100 was stranded by the steal, stray retirements were skipped, and items 101..116 paired"
    );
    assert_eq!(
        rig.sources[0].metrics().stranded.load(Ordering::Relaxed),
        1,
        "exactly one stranded entry was counted"
    );
}

/// A second of the sources' time passes: the pacing windows that are open when a test starts are over.
fn an_hour_passes(rig: &Rig) {
    rig.clock.advance_by(Duration::from_secs(3600));
}

#[test]
fn a_request_runs_no_item_and_pushes_only_the_key() {
    let rig = Rig::new(1, &[]);
    rig.receivers[0].hold_keys();
    rig.deliver(rig.job(1).frame(), rig.lane(0));
    rig.request(0, 1);
    assert!(rig.probe.ran().is_empty(), "no item ran in the request");
    assert_eq!(rig.gates[0].checks.load(Ordering::SeqCst), 0);
    assert!(rig.received(0).is_empty(), "no frame was made to push");
    assert_eq!(rig.receivers[0].keys_pushed(), 1);
    assert_eq!(rig.receivers[0].held_keys(), 1);
}

#[test]
fn the_key_runs_the_pass_and_its_frames_go_out_within_the_banked_demand() {
    let rig = Rig::new(1, &[]);
    rig.receivers[0].hold_keys();
    for tag in 1..=3 {
        rig.deliver(rig.job(tag).frame(), rig.lane(0));
    }
    rig.request(0, 2);
    rig.receivers[0].run_held();
    assert_eq!(rig.probe.ran(), vec![1, 2, 3], "the pass ran every item");
    assert_eq!(
        rig.received(0),
        vec![1, 2],
        "two frames went out: the demand"
    );
    assert_eq!(rig.sources[0].banked(), 0);
    rig.request(0, 1);
    assert_eq!(
        rig.received(0),
        vec![1, 2, 3],
        "the third waited as a ready frame"
    );
}

#[test]
fn a_second_request_while_the_key_is_away_pushes_nothing() {
    let rig = Rig::new(1, &[]);
    rig.receivers[0].hold_keys();
    rig.deliver(rig.job(1).frame(), rig.lane(0));
    rig.deliver(rig.job(2).frame(), rig.lane(0));
    rig.request(0, 1);
    rig.request(0, 1);
    assert_eq!(rig.receivers[0].keys_pushed(), 1, "the key is away");
    assert_eq!(rig.sources[0].banked(), 2, "the demand is banked");
    rig.receivers[0].run_held();
    assert_eq!(rig.received(0), vec![1, 2], "the key's end served both");
    assert_eq!(rig.gates[0].checks.load(Ordering::SeqCst), 1);
}

#[test]
fn a_key_dropped_unrun_goes_home_and_its_work_runs_once() {
    let rig = Rig::new(1, &[]);
    rig.receivers[0].hold_keys();
    rig.deliver(rig.job(1).frame(), rig.lane(0));
    rig.request(0, 1);
    drop(rig.receivers[0].take_held());
    assert!(rig.probe.ran().is_empty());
    rig.request(0, 1);
    assert_eq!(
        rig.receivers[0].keys_pushed(),
        2,
        "the key went home and was pushed again"
    );
    rig.receivers[0].run_held();
    assert_eq!(rig.probe.ran(), vec![1], "the work ran once");
    assert_eq!(rig.received(0), vec![1]);
}

#[test]
fn an_empty_pass_with_retirements_outstanding_paces_the_key_and_a_delivery_does_not_wait() {
    let rig = Rig::new(1, &[]);
    an_hour_passes(&rig);
    let keys = || rig.receivers[0].keys_pushed();
    rig.deliver(rig.job(1).submit(true), rig.lane(0));
    rig.sources[0].request(1);
    assert_eq!(keys(), 1);
    // The pass found work, so the next poll is due at once; it finds nothing and opens the pacing window.
    rig.sources[0].request(1);
    assert_eq!(keys(), 2);
    rig.sources[0].request(1);
    assert_eq!(
        keys(),
        2,
        "the window of an empty pass is open: nothing is pushed"
    );
    // Work in the intake does not wait for the window.
    rig.deliver(rig.job(2), rig.lane(0));
    rig.sources[0].request(1);
    assert_eq!(keys(), 3, "a delivery is due at once");
    assert_eq!(rig.probe.ran(), vec![1, 2]);
    rig.sources[0].request(1);
    assert_eq!(
        keys(),
        4,
        "the pass that ran an item found something, so the poll is due"
    );
    rig.sources[0].request(1);
    assert_eq!(keys(), 4, "and the empty one that followed paces again");
    rig.clock.advance_by(Duration::from_millis(1));
    rig.sources[0].request(1);
    assert_eq!(keys(), 5, "the window is over");
}

#[test]
fn a_stalled_lane_with_work_in_its_intake_paces_the_key() {
    let rig = Rig::new(1, &[]);
    an_hour_passes(&rig);
    let keys = || rig.receivers[0].keys_pushed();
    rig.fake.busy_marks(LaneId(0), 2);
    rig.deliver(rig.job(1).submit(false), rig.lane(0));
    rig.sources[0].request(1);
    assert_eq!(
        rig.probe.ran(),
        vec![1],
        "item 1 ran and could not be marked: the lane stalls"
    );
    assert_eq!(keys(), 1);
    rig.deliver(rig.job(2), rig.lane(0));
    rig.sources[0].request(1);
    assert_eq!(
        keys(),
        2,
        "the pass that made progress left the next poll due"
    );
    assert_eq!(
        rig.probe.ran(),
        vec![1],
        "the retry of the mark failed again"
    );
    // The lane is stalled with work in its intake: the key waits out the window, as the intake is not looked at.
    rig.sources[0].request(1);
    assert_eq!(
        keys(),
        2,
        "a stalled lane does not spin on the work behind it"
    );
    rig.clock.advance_by(Duration::from_millis(1));
    rig.sources[0].request(1);
    assert_eq!(keys(), 3);
    assert_eq!(
        rig.probe.ran(),
        vec![1, 2],
        "the mark went through and the item behind it ran"
    );
}

#[test]
fn complete_while_the_key_is_out_runs_no_pass() {
    let rig = Rig::new(1, &[]);
    rig.receivers[0].hold_keys();
    rig.deliver(rig.job(1).frame(), rig.lane(0));
    rig.request(0, 1);
    assert_eq!(rig.receivers[0].held_keys(), 1);
    rig.sources[0].complete();
    rig.receivers[0].run_held();
    assert!(
        rig.probe.ran().is_empty(),
        "no item ran for a source that completed"
    );
    assert_eq!(rig.gates[0].checks.load(Ordering::SeqCst), 0);
    assert!(rig.received(0).is_empty());
    assert_eq!(rig.receivers[0].completes.load(Ordering::SeqCst), 1);
}

#[test]
fn a_pass_that_panics_still_publishes_the_items_the_lane_holds() {
    let rig = Rig::new(1, &[]);
    an_hour_passes(&rig);
    // Item 1 arms a retirement; item 2 panics in the same pass.
    rig.deliver(rig.job(1).submit(true), rig.lane(0));
    rig.deliver(rig.job(2).panics(), rig.lane(0));
    rig.sources[0].request(1);
    assert_eq!(rig.probe.ran(), vec![1]);
    rig.fake.retire_all();
    rig.request(0, 1);
    let tags: Vec<u64> = lock(&rig.probe.retired).iter().map(|(t, _)| *t).collect();
    assert_eq!(
        tags,
        vec![1],
        "the key was pushed for the retirement the panicked pass left armed"
    );
}

#[test]
fn a_retirement_that_arrives_after_an_empty_pass_is_polled_before_its_window_ends() {
    let rig = Rig::new(1, &[]);
    an_hour_passes(&rig);
    rig.deliver(rig.job(1).submit(true), rig.lane(0));
    rig.sources[0].request(1);
    rig.sources[0].request(1);
    assert_eq!(
        rig.receivers[0].keys_pushed(),
        2,
        "the second pass found nothing"
    );
    rig.sources[0].request(1);
    assert_eq!(rig.receivers[0].keys_pushed(), 2, "the window is open");
    // No time passes: the backend counts the arrival, and that is what makes the key due.
    rig.fake.retire_all();
    rig.sources[0].request(1);
    assert_eq!(rig.receivers[0].keys_pushed(), 3);
    let tags: Vec<u64> = lock(&rig.probe.retired).iter().map(|(t, _)| *t).collect();
    assert_eq!(tags, vec![1]);
}
