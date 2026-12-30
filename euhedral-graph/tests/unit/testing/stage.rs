use std::sync::atomic::AtomicU32;
use std::time::{Duration, Instant};

#[cfg(debug_assertions)]
use euhedral_data_structures::sync::LifecycleMutex;

use super::*;
use crate::testing::FakeTimeline;

/// Submits a 1 ms op on its lane after its waits, counts its hooks, fails on quantum 13, holds on quantum 7.
struct Probe {
    timelines: Vec<Arc<FakeTimeline>>,
    gate: Mutex<Option<Gate>>,
    abandoned: AtomicU32,
    /// The `cx.stage` of every run, and the `cx.waits` of the last.
    seen: Mutex<Vec<StageId>>,
    waits: Mutex<Vec<Marker>>,
}

impl Probe {
    fn new(timelines: Vec<Arc<FakeTimeline>>) -> Self {
        Self {
            timelines,
            gate: Mutex::new(None),
            abandoned: AtomicU32::new(0),
            seen: Mutex::new(Vec::new()),
            waits: Mutex::new(Vec::new()),
        }
    }
}

impl Stage<u64> for Probe {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        self.seen.lock().unwrap().push(cx.stage);
        *self.waits.lock().unwrap() = cx.waits.to_vec();
        match *q {
            13 => Err(StageError::Fatal("unlucky".into())),
            7 => {
                *self.gate.lock().unwrap() = Some(cx.hold());
                Err(StageError::Held)
            }
            _ => {
                let lane = cx.lane.unwrap();
                Ok(Submitted::marker(
                    self.timelines[usize::from(lane.0)].submit(Duration::from_millis(1), cx.waits),
                ))
            }
        }
    }

    fn pass_gate(&self, q: &u64, gate: GateRef<'_>) -> bool {
        if *q == 5 {
            *self.gate.lock().unwrap() = Some(gate.hold());
            false
        } else {
            true
        }
    }

    fn abandoned(&self, _: &u64, home: Option<&dyn Timeline>) {
        assert_eq!(
            home.expect("lane-naming default stage gets Some").name(),
            "b"
        );
        self.abandoned.fetch_add(1, Ordering::Relaxed);
    }
}

fn harness() -> (StageHarness, Probe, Vec<Arc<FakeTimeline>>) {
    let (lanes, timelines) = FakeTimeline::pool(&["a", "b"]);
    let probe = Probe::new(timelines.clone());
    (
        StageHarness::new(lanes).on_lane(LaneId(1)).unwrap(),
        probe,
        timelines,
    )
}

#[test]
fn run_shows_the_context_it_was_given_and_what_it_submitted() {
    let (harness, probe, timelines) = harness();
    let earlier = timelines[0].submit(Duration::from_millis(40), &[]);
    let harness = harness.waiting_for(&[earlier]);
    let ran = harness.run(&probe, &1);
    let marker = ran.result.unwrap().marker.unwrap();
    assert_eq!((marker.lane, marker.value), (LaneId(1), 1));
    // The stage waited behind `earlier`, so its work completes after it.
    assert!(timelines[1].done_at_ns(marker) > timelines[0].done_at_ns(earlier));
    assert!(!ran.held);
}

#[test]
fn a_failing_stage_is_seen_as_failed() {
    let (harness, probe, _) = harness();
    let ran = harness.run(&probe, &13);
    assert_eq!(ran.result.unwrap_err(), StageError::Fatal("unlucky".into()));
}

#[test]
fn a_held_run_shows_its_gate_and_how_it_is_spent() {
    let (harness, probe, _) = harness();
    let ran = harness.run(&probe, &7);
    assert!(ran.held);
    assert_eq!(ran.result.unwrap_err(), StageError::Held);
    assert!(harness.gate_events().is_empty(), "the gate is still out");
    probe.gate.lock().unwrap().take().unwrap().release();
    let again = harness.run(&probe, &7);
    assert!(again.held);
    probe
        .gate
        .lock()
        .unwrap()
        .take()
        .unwrap()
        .fail(StageError::Fatal("gate 2".into()));
    assert_eq!(
        harness.gate_events(),
        [
            GateEvent::Released,
            GateEvent::Failed(StageError::Fatal("gate 2".into()))
        ]
    );
}

#[test]
fn a_gate_dropped_unspent_arrives_as_fatal_and_held_given_to_fail_too() {
    let (harness, probe, _) = harness();
    harness.run(&probe, &7);
    drop(probe.gate.lock().unwrap().take());
    harness.run(&probe, &7);
    probe
        .gate
        .lock()
        .unwrap()
        .take()
        .unwrap()
        .fail(StageError::Held);
    let events = harness.gate_events();
    assert!(matches!(
        &events[0],
        GateEvent::Failed(StageError::Fatal(_))
    ));
    assert!(matches!(
        &events[1],
        GateEvent::Failed(StageError::Fatal(_))
    ));
}

#[test]
fn pass_gate_shows_whether_it_held() {
    let (harness, probe, _) = harness();
    let open = harness.pass_gate(&probe, &1);
    assert!(open.open && !open.held);
    let shut = harness.pass_gate(&probe, &5);
    assert!(!shut.open && shut.held);
    probe.gate.lock().unwrap().take().unwrap().release();
    assert_eq!(harness.gate_events(), [GateEvent::Released]);
}

#[test]
#[should_panic(expected = "one gate per run")]
fn a_second_hold_in_a_run_panics_as_in_a_graph() {
    struct Twice;
    impl Stage<u64> for Twice {
        fn run(&self, _: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            let first = cx.hold();
            let second = cx.hold();
            first.release();
            second.release();
            Err(StageError::Held)
        }
    }
    let (lanes, _) = FakeTimeline::pool(&["a"]);
    StageHarness::new(lanes).run(&Twice, &0);
}

#[test]
fn the_abandoned_hook_is_called_with_the_queue_of_the_lane_given() {
    let (harness, probe, _) = harness();
    harness.abandoned(&probe, &1, LaneId(1)).unwrap();
    assert_eq!(probe.abandoned.load(Ordering::Relaxed), 1);
}

#[test]
#[should_panic(expected = "assertion")]
fn the_abandoned_hook_gets_the_lane_it_is_given_not_another() {
    let (harness, probe, _) = harness();
    harness.abandoned(&probe, &1, LaneId(0)).unwrap();
}

#[test]
fn abandoned_passes_some_for_lane_default_and_none_for_host_only_or_optout() {
    struct RecordHome {
        may_enqueue: bool,
        seen: Mutex<Vec<Option<String>>>,
    }

    impl Stage<u64> for RecordHome {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }

        fn abandoned(&self, _: &u64, home: Option<&dyn Timeline>) {
            self.seen
                .lock()
                .unwrap()
                .push(home.map(|q| q.name().to_owned()));
        }

        fn abandoned_may_enqueue(&self) -> bool {
            self.may_enqueue
        }
    }

    let (lanes, _) = FakeTimeline::pool(&["a", "b"]);

    let default_stage = RecordHome {
        may_enqueue: true,
        seen: Mutex::new(Vec::new()),
    };
    // Lane configured + default `true` -> `Some(home)`.
    StageHarness::new(lanes.clone())
        .on_lane(LaneId(0))
        .unwrap()
        .abandoned(&default_stage, &1, LaneId(1))
        .unwrap();
    // Host-only (no lane configured) + `true` -> `None`.
    StageHarness::new(lanes.clone())
        .abandoned(&default_stage, &2, LaneId(1))
        .unwrap();
    assert_eq!(
        *default_stage.seen.lock().unwrap(),
        vec![Some("b".to_owned()), None]
    );

    let optout_stage = RecordHome {
        may_enqueue: false,
        seen: Mutex::new(Vec::new()),
    };
    // Lane configured + opted out `false` -> `None`.
    StageHarness::new(lanes)
        .on_lane(LaneId(0))
        .unwrap()
        .abandoned(&optout_stage, &3, LaneId(1))
        .unwrap();
    assert_eq!(*optout_stage.seen.lock().unwrap(), vec![None]);
}

#[test]
fn the_stage_sees_the_id_it_was_given() {
    let (lanes, timelines) = FakeTimeline::pool(&["a", "b"]);
    let probe = Probe::new(timelines);
    StageHarness::new(lanes.clone())
        .on_lane(LaneId(1))
        .unwrap()
        .with_stage_id(StageId(9))
        .run(&probe, &1);
    StageHarness::new(lanes)
        .on_lane(LaneId(1))
        .unwrap()
        .run(&probe, &1);
    assert_eq!(*probe.seen.lock().unwrap(), [StageId(9), StageId(0)]);
}

#[test]
fn a_gate_is_spent_for_the_stage_id_of_the_harness() {
    let (lanes, timelines) = FakeTimeline::pool(&["a", "b"]);
    let probe = Probe::new(timelines);
    let harness = StageHarness::new(lanes)
        .on_lane(LaneId(1))
        .unwrap()
        .with_stage_id(StageId(4));
    // A gate taken in `run`, and one taken in `pass_gate`.
    assert!(harness.run(&probe, &7).held);
    probe.gate.lock().unwrap().take().unwrap().release();
    assert!(harness.pass_gate(&probe, &5).held);
    probe.gate.lock().unwrap().take().unwrap().release();
    let stages = harness.log.stages.lock().unwrap().clone();
    assert_eq!(stages, [StageId(4), StageId(4)]);
}

#[test]
fn waits_are_normalised_as_the_graph_does() {
    let (harness, probe, timelines) = harness();
    let a1 = timelines[0].submit(Duration::from_millis(1), &[]);
    let a2 = timelines[0].submit(Duration::from_millis(1), &[]);
    let b1 = timelines[1].submit(Duration::from_millis(1), &[]);
    // Two markers of lane a (the later covers the earlier), one of the stage's own lane b (dropped), whichever
    // order the builder is called in.
    let harness = harness.waiting_for(&[a2, b1, a1]);
    harness.run(&probe, &1);
    assert_eq!(*probe.waits.lock().unwrap(), [a2]);
}

/// Takes a lifecycle lock in `run` and in `pass_gate`.
#[cfg(debug_assertions)]
struct Locker;

#[cfg(debug_assertions)]
impl Stage<u64> for Locker {
    fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
        let lock = LifecycleMutex::new(0);
        drop(lock.lock());
        Ok(Submitted::default())
    }

    fn pass_gate(&self, _: &u64, _: GateRef<'_>) -> bool {
        let lock = LifecycleMutex::new(0);
        drop(lock.lock());
        true
    }
}

#[cfg(debug_assertions)]
mod hot {
    use std::panic::Location;

    use euhedral_data_structures::sync::HotScope;

    use super::*;

    static PLACES: Mutex<Vec<String>> = Mutex::new(Vec::new());
    static TURN: Mutex<()> = Mutex::new(());

    fn record(at: &'static Location<'static>) {
        if at.file() == file!() {
            PLACES
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(at.to_string());
        } else {
            HotScope::report_default(at);
        }
    }

    fn violations(provoke: impl FnOnce()) -> usize {
        let _turn = TURN.lock().unwrap_or_else(PoisonError::into_inner);
        PLACES
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
        {
            let _hook = HotScope::install_violation_hook(record);
            provoke();
        }
        let places = PLACES.lock().unwrap_or_else(PoisonError::into_inner);
        places.len()
    }

    #[test]
    fn a_lifecycle_lock_in_run_is_a_violation_as_in_a_graph() {
        let (lanes, _) = FakeTimeline::pool(&["a"]);
        let harness = StageHarness::new(lanes);
        assert_eq!(
            violations(|| {
                harness.run(&Locker, &0);
            }),
            1
        );
    }

    #[test]
    fn a_lifecycle_lock_in_pass_gate_is_a_violation_as_in_a_graph() {
        let (lanes, _) = FakeTimeline::pool(&["a"]);
        let harness = StageHarness::new(lanes);
        assert_eq!(
            violations(|| {
                harness.pass_gate(&Locker, &0);
            }),
            1
        );
    }
}

/// Answers as its quantum says: 0 `Held` with no gate, 1 `Held` with a gate, 2 `Ok` with a gate, 3 `Retry` with a
/// gate, 4 `Retry` with none, 5 `Ok` with a marker of another pool, 6 `Ok` with a marker of the pool, 7 an error
/// with a gate taken, 8 `Ok` with a marker of another pool and a gate taken, 9 `Yield` with a gate, 10 `Yield` with
/// none, 11 `RetryAt` with a gate, 12 `RetryAt` with none.
struct Answers {
    own: Arc<FakeTimeline>,
    other: Arc<FakeTimeline>,
    gate: Mutex<Option<Gate>>,
}

impl Stage<u64> for Answers {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        if matches!(*q, 1..=3 | 7..=9 | 11) {
            *self.gate.lock().unwrap() = Some(cx.hold());
        }
        match *q {
            0 | 1 => Err(StageError::Held),
            2 | 6 => Ok(Submitted::marker(self.own.submit(Duration::ZERO, &[]))),
            3 | 4 => Err(StageError::Retry),
            5 | 8 => Ok(Submitted::marker(self.other.submit(Duration::ZERO, &[]))),
            9 | 10 => Err(StageError::Yield),
            11 | 12 => Err(StageError::RetryAt(Instant::now())),
            _ => Err(StageError::Corrupt("mine".into())),
        }
    }

    fn pass_gate(&self, q: &u64, gate: GateRef<'_>) -> bool {
        if *q == 1 {
            *self.gate.lock().unwrap() = Some(gate.hold());
        }
        *q == 2
    }
}

fn answers() -> (StageHarness, Answers) {
    let (lanes, timelines) = FakeTimeline::pool(&["a"]);
    let (_, other) = FakeTimeline::pool(&["z"]);
    let stage = Answers {
        own: timelines[0].clone(),
        other: other[0].clone(),
        gate: Mutex::new(None),
    };
    (StageHarness::new(lanes).on_lane(LaneId(0)).unwrap(), stage)
}

fn breach(q: u64) -> Option<StageError> {
    let (harness, stage) = answers();
    let ran = harness.run(&stage, &q);
    let breach = ran.contract_breach().cloned();
    drop(stage.gate.lock().unwrap().take());
    breach
}

#[test]
fn the_run_says_what_a_graph_makes_of_the_answer() {
    let fatal = |text: &str| Some(StageError::Fatal(text.into()));
    assert_eq!(
        breach(0),
        fatal("a stage answered Held without taking a gate")
    );
    assert_eq!(breach(1), None);
    assert_eq!(
        breach(2),
        fatal("a stage that took a gate in run did not answer Held")
    );
    assert_eq!(
        breach(3),
        fatal("a stage that took a gate in run did not answer Held")
    );
    assert_eq!(breach(4), None);
    assert!(
        matches!(breach(5), Some(StageError::Fatal(m)) if m.contains("is no lane 0 of the lane pool"))
    );
    assert_eq!(breach(6), None);
    assert_eq!(breach(7), None, "the stage's own error stands");
    // The graph checks the gate first: the foreign marker does not change the cause.
    assert_eq!(
        breach(8),
        fatal("a stage that took a gate in run did not answer Held")
    );
    assert_eq!(
        breach(9),
        fatal("a stage that took a gate in run did not answer Held")
    );
    assert_eq!(breach(10), None);
    assert_eq!(
        breach(11),
        fatal("a stage that took a gate in run did not answer Held")
    );
    assert_eq!(breach(12), None);
}

#[test]
fn pass_gate_says_what_a_graph_makes_of_the_answer() {
    let (harness, stage) = answers();
    // 0: false without a gate; 1: false with a gate; 2: true.
    assert_eq!(
        harness.pass_gate(&stage, &0).contract_breach(),
        Some(&StageError::Fatal(
            "a stage held itself at its gate without taking one".into()
        ))
    );
    assert_eq!(harness.pass_gate(&stage, &1).contract_breach(), None);
    assert_eq!(harness.pass_gate(&stage, &2).contract_breach(), None);
    drop(stage.gate.lock().unwrap().take());
}
