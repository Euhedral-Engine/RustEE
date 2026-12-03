//! A graph's frame steps from stage to stage and parks for its waits in place.

use super::QuantumOutcome;
use super::tests::{Act, GateAct, Harness, alive, lock, run_frame};
use euhedral_core::generics::LatticeSource;
use std::sync::atomic::Ordering;

use super::EdgeKind::{Completion, Submission};

/// The work items the graphs' shards queue: the frames a request makes once a pull took the ready ones.
fn queued_items(h: &Harness) -> usize {
    let sources = lock(&h.graphs).clone();
    let mut ready = Vec::new();
    for source in &sources {
        source.pull(&mut |frame| ready.push(frame), &mut |_| false, u64::MAX);
    }
    lock(&h.delivered.0).extend(ready);
    let before = lock(&h.delivered.0).len();
    for source in &sources {
        source.request(u64::MAX);
    }
    lock(&h.delivered.0).len() - before
}

/// Takes the next frame and runs it.
fn run_next(h: &Harness) -> bool {
    let Some(frame) = h.next_frame() else {
        return false;
    };
    run_frame(frame);
    true
}

#[test]
fn a_chain_runs_on_one_frame_and_queues_no_work_item() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[
            (None, &[], Act::Cpu),
            (None, &[], Act::Cpu),
            (None, &[], Act::Cpu),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(1, alive(), Vec::new());
    let mut dispatches = 0;
    while run_next(&h) {
        dispatches += 1;
        assert_eq!(queued_items(&h), 0, "each stage advanced in place");
    }
    assert_eq!(h.ran(1), [0, 1, 2]);
    assert_eq!(dispatches, 3, "one dispatch per stage");
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_completion_wait_parks_the_frame_and_the_wake_advances_it() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(None, &[0], Act::Submit), (None, &[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let _ = graph.start(1, alive(), Vec::new());
    assert!(run_next(&h), "stage 0");
    assert!(
        h.next_frame().is_none(),
        "its frame parked for the completion"
    );
    assert_eq!(queued_items(&h), 0);
    assert_eq!(h.ran(1), [0]);

    h.finish_lanes();
    let mut dispatches = 0;
    while run_next(&h) {
        dispatches += 1;
        assert_eq!(queued_items(&h), 0, "the wake advanced the parked frame");
    }
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(
        dispatches, 3,
        "the completion, its successor and the boundary each took one dispatch"
    );
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_park_the_completions_refuse_fails_the_quantum_and_drops_its_count() {
    let h = Harness::new(1);
    let leaks = h.runtime.completions.leaked_unreached();
    let graph = h.graph(
        &[(None, &[0], Act::Submit), (None, &[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    h.runtime.completions.complete();
    h.hands[0].reach(u64::MAX);
    let _ = graph.start(1, alive(), Vec::new());
    assert_eq!(
        h.pump(),
        2,
        "the stage's frame, whose refused park ends it, then the quantum's end"
    );
    assert_eq!(h.ran(1), [0], "the successor never runs");
    assert!(matches!(
        h.retired(1)[..],
        [QuantumOutcome::DeviceFailed { .. }]
    ));
    assert_eq!(
        leaks.load(Ordering::Acquire),
        0,
        "a reached marker is no leak"
    );
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_completion_edge_is_armed_before_its_stages_submission_successors_are_released() {
    // The successor shares the producer's lane: armed later, the retirement would also wait for (and be charged with)
    // what the successor submits.
    let h = Harness::controlled(1, |_| 0);
    let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let graph = h.gated_graph(
        &[
            (None, &[0], Act::Submit),
            (None, &[0], Act::Cpu),
            (None, &[0], Act::Submit),
        ],
        &[(0, 1, Completion), (0, 2, Submission)],
        &[
            GateAct::Pass,
            GateAct::Pass,
            GateAct::SeesArmed(seen.clone()),
        ],
    );
    let _ = graph.start(1, alive(), Vec::new());
    h.pump();
    assert_eq!(
        *lock(&seen),
        [1],
        "the completion edge was armed when the successor passed its gate"
    );
    // The edge's retirement, then the quantum's.
    for _ in 0..2 {
        h.finish_lanes();
        h.pump();
    }
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}
