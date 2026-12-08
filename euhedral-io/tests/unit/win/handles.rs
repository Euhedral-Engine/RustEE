use super::*;

#[test]
fn route_state_discriminants_round_trip() {
    assert_eq!(RouteState::from_bits(0), None);
    for state in [RouteState::Joining, RouteState::Joined, RouteState::Ring] {
        assert_eq!(RouteState::from_bits(state as u64), Some(state));
    }
    assert_eq!(RouteState::from_bits(4), None);
}

#[test]
fn a_handle_has_the_state_that_claimed_it_until_it_is_cleared() {
    let set = HandleStates::default();
    assert_eq!(set.get(40), None);
    let Claim::Won(token) = set.claim(40, RouteState::Joining) else {
        panic!("first claim wins");
    };
    assert_eq!(
        set.claim(40, RouteState::Ring),
        Claim::Held(RouteState::Joining)
    );
    assert_eq!(set.get(40), Some(RouteState::Joining));
    assert_eq!(set.get(44), None);
    assert!(!set.advance(40, token, RouteState::Ring, RouteState::Joined));
    assert!(set.advance(40, token, RouteState::Joining, RouteState::Joined));
    assert!(!set.clear_token(40, token, RouteState::Joining));
    assert_eq!(set.get(40), Some(RouteState::Joined));
    set.clear(40);
    assert_eq!(set.get(40), None);
    assert!(
        matches!(set.claim(40, RouteState::Ring), Claim::Won(_)),
        "a reused handle value is claimed again"
    );
    assert!(set.clear_if(40, RouteState::Ring));
    assert_eq!(set.get(40), None);
}

#[test]
fn a_stale_token_never_advances_or_clears_a_later_claim_and_clear_leaves_joining_intact() {
    let set = HandleStates::default();
    let Claim::Won(first) = set.claim(40, RouteState::Joining) else {
        panic!("first claim wins");
    };
    // `clear` (forget) does not wipe an active `Joining` claim.
    set.clear(40);
    assert_eq!(set.get(40), Some(RouteState::Joining));
    // Only the claim's own token clears it.
    assert!(set.clear_token(40, first, RouteState::Joining));
    assert_eq!(set.get(40), None);
    // A second claim gets a distinct token.
    let Claim::Won(second) = set.claim(40, RouteState::Joining) else {
        panic!("second claim wins");
    };
    assert_ne!(first, second);
    // The first claim's stale token cannot advance or clear the second claim.
    assert!(!set.advance(40, first, RouteState::Joining, RouteState::Joined));
    assert!(!set.clear_token(40, first, RouteState::Joining));
    assert_eq!(set.get(40), Some(RouteState::Joining));
    // The second claim's own token advances cleanly, and `clear` then clears `Joined`.
    assert!(set.advance(40, second, RouteState::Joining, RouteState::Joined));
    assert_eq!(set.get(40), Some(RouteState::Joined));
    set.clear(40);
    assert_eq!(set.get(40), None);
}

#[test]
fn many_handles_spill_into_larger_levels_and_are_all_found() {
    let set = HandleStates::default();
    let count = if cfg!(miri) { 300 } else { 5000 };
    for handle in 0..count {
        assert!(matches!(
            set.claim(handle * 4, RouteState::Joined),
            Claim::Won(_)
        ));
    }
    for handle in 0..count {
        assert_eq!(set.get(handle * 4), Some(RouteState::Joined), "{handle}");
        assert_eq!(set.get(handle * 4 + 1), None);
    }
    for handle in (0..count).step_by(2) {
        set.clear(handle * 4);
    }
    for handle in 0..count {
        assert_eq!(set.get(handle * 4).is_some(), handle % 2 == 1, "{handle}");
    }
}

#[test]
fn a_value_that_does_not_fit_never_has_a_state() {
    let set = HandleStates::default();
    assert_eq!(set.claim(usize::MAX, RouteState::Joined), Claim::Full);
    assert_eq!(set.get(usize::MAX), None);
    set.clear(usize::MAX);
}

#[test]
fn threads_claiming_disjoint_handles_lose_none() {
    let set = HandleStates::default();
    let per = if cfg!(miri) { 40 } else { 2000 };
    std::thread::scope(|scope| {
        for thread in 0..4usize {
            let set = &set;
            scope.spawn(move || {
                for i in 0..per {
                    let handle = (i * 4 + thread) * 4;
                    assert!(matches!(
                        set.claim(handle, RouteState::Joined),
                        Claim::Won(_)
                    ));
                    assert_eq!(set.get(handle), Some(RouteState::Joined));
                    if i % 3 == 0 {
                        set.clear(handle);
                        assert_eq!(set.get(handle), None);
                    }
                }
            });
        }
    });
    for thread in 0..4usize {
        for i in 0..per {
            assert_eq!(
                set.get((i * 4 + thread) * 4).is_some(),
                i % 3 != 0,
                "{thread} {i}"
            );
        }
    }
}

#[test]
fn of_threads_claiming_one_handle_exactly_one_wins_each_round() {
    let rounds = if cfg!(miri) { 20 } else { 500 };
    for round in 0..rounds {
        let set = HandleStates::default();
        // Other handles around it, some cleared, so that its probe window is not clean.
        for other in 0..20 {
            set.claim(other * 4, RouteState::Joined);
            if other % 2 == 0 {
                set.clear(other * 4);
            }
        }
        let handle = 4 * (round % 20);
        let won: usize = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..4)
                .map(|thread| {
                    let set = &set;
                    scope.spawn(move || {
                        let state = if thread % 2 == 0 {
                            RouteState::Joining
                        } else {
                            RouteState::Ring
                        };
                        usize::from(matches!(set.claim(handle, state), Claim::Won(_)))
                    })
                })
                .collect();
            workers.into_iter().map(|w| w.join().unwrap()).sum()
        });
        let was_held = round % 20 % 2 == 1;
        assert_eq!(won, usize::from(!was_held), "round {round}");
    }
}

#[test]
fn park_join_waiter_wakes_on_advance_clear_and_drop() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, Weak};

    use euhedral_core::frames::FrameBox;
    use euhedral_core::generics::AbstractExecutor;
    use euhedral_core::impls::DefaultExecutor;
    use euhedral_graph::testing::StepClock;
    use euhedral_graph::{
        Clock, GraphRuntime, LanePool, RetryCounts, Stage, StageCx, StageError, StageGraph,
        StageGraphSpec, StageSpec, Submitted, Timeline,
    };

    struct HoldItem {
        held: AtomicBool,
        slot: Arc<StepResultCell>,
    }

    struct HoldStage {
        set: Weak<HandleStates>,
        handle: Handle,
        woken: Arc<AtomicUsize>,
    }

    impl Stage<HoldItem, dyn Timeline> for HoldStage {
        fn run(
            &self,
            item: &HoldItem,
            cx: &StageCx<'_, dyn Timeline>,
        ) -> Result<Submitted, StageError> {
            if !item.held.swap(true, Ordering::AcqRel) {
                let gate = cx.hold();
                self.set
                    .upgrade()
                    .expect("HandleStates alive while staging")
                    .park_join_waiter(self.handle, item.slot.clone(), gate);
                return Err(StageError::Held);
            }
            assert!(item.slot.take().is_some());
            self.woken.fetch_add(1, Ordering::AcqRel);
            Ok(Submitted::done())
        }
    }

    let make_graph = |set: Weak<HandleStates>, handle: Handle, woken: Arc<AtomicUsize>| {
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "hold",
            lanes: Vec::new(),
        });
        let timeline: Arc<dyn Timeline> = Arc::new(crate::transport::IoTimeline::new("handles"));
        let runtime = GraphRuntime {
            lanes: Arc::new(LanePool::new(vec![timeline]).unwrap()),
            clock: Clock::stepped(StepClock::new()),
            retries: Arc::new(RetryCounts::default()),
            retry_backstop: std::time::Duration::from_secs(1),
        };
        let stages: Vec<Arc<dyn Stage<HoldItem, dyn Timeline>>> =
            vec![Arc::new(HoldStage { set, handle, woken })];
        StageGraph::new_unattached(spec, stages, runtime, |_, _| {}).unwrap()
    };

    let step_graph = |graph: &StageGraph<HoldItem, dyn Timeline>| {
        let mut ready: Vec<FrameBox> = Vec::new();
        graph.source().expect("unattached graph has a source").pull(
            &mut |f| ready.push(f),
            &mut |_| false,
            64,
        );
        let exec = DefaultExecutor::new();
        for frame in ready {
            exec.run(frame);
        }
    };

    // 1. Two waiters parked on a Joining handle wake together on `advance`.
    let set = Arc::new(HandleStates::default());
    let handle = 40usize;
    let Claim::Won(token) = set.claim(handle, RouteState::Joining) else {
        panic!("claim must win");
    };
    let woken = Arc::new(AtomicUsize::new(0));
    let graph = make_graph(Arc::downgrade(&set), handle, woken.clone());
    graph
        .start(
            HoldItem {
                held: AtomicBool::new(false),
                slot: StepResultCell::new(),
            },
            [],
            None,
        )
        .unwrap();
    graph
        .start(
            HoldItem {
                held: AtomicBool::new(false),
                slot: StepResultCell::new(),
            },
            [],
            None,
        )
        .unwrap();
    step_graph(&graph);
    assert_eq!(woken.load(Ordering::Acquire), 0);

    assert!(set.advance(handle, token, RouteState::Joining, RouteState::Joined));
    step_graph(&graph);
    assert_eq!(woken.load(Ordering::Acquire), 2);

    // 2. Waiter parked when handle is not Joining wakes immediately.
    graph
        .start(
            HoldItem {
                held: AtomicBool::new(false),
                slot: StepResultCell::new(),
            },
            [],
            None,
        )
        .unwrap();
    step_graph(&graph);
    step_graph(&graph);
    assert_eq!(woken.load(Ordering::Acquire), 3);
    graph.complete();

    // 3. Waiter parked on a Joining handle wakes on `clear_token`.
    let handle2 = 44usize;
    let Claim::Won(token2) = set.claim(handle2, RouteState::Joining) else {
        panic!("claim must win");
    };
    let graph2 = make_graph(Arc::downgrade(&set), handle2, woken.clone());
    graph2
        .start(
            HoldItem {
                held: AtomicBool::new(false),
                slot: StepResultCell::new(),
            },
            [],
            None,
        )
        .unwrap();
    step_graph(&graph2);
    assert_eq!(woken.load(Ordering::Acquire), 3);
    assert!(set.clear_token(handle2, token2, RouteState::Joining));
    step_graph(&graph2);
    assert_eq!(woken.load(Ordering::Acquire), 4);
    graph2.complete();

    // 4. Dropping `HandleStates` with a parked waiter runs `Slot::drop` and frees it cleanly.
    let drop_set = Arc::new(HandleStates::default());
    let weak_set = Arc::downgrade(&drop_set);
    let Claim::Won(_) = drop_set.claim(48, RouteState::Joining) else {
        panic!("claim must win");
    };
    let graph3 = make_graph(weak_set.clone(), 48, woken);
    graph3
        .start(
            HoldItem {
                held: AtomicBool::new(false),
                slot: StepResultCell::new(),
            },
            [],
            None,
        )
        .unwrap();
    step_graph(&graph3);
    graph3.complete();
    drop(graph3);
    drop(drop_set);
    assert_eq!(Weak::strong_count(&weak_set), 0);
}
