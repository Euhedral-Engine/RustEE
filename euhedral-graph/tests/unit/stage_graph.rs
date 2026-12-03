//! A graph's frame steps from stage to stage and parks for its waits in place.

use super::QuantumOutcome;
use super::tests::{Act, Harness, alive, lock, run_frame};
use euhedral_core::frames::FrameHeader;
use euhedral_core::generics::LatticeSource;
use std::sync::atomic::Ordering;

use super::EdgeKind::{Completion, Submission};

/// The work items the graphs' shards queue, without moving their ready frames.
fn queued_items(h: &Harness) -> u64 {
    lock(&h.graphs).iter().map(|(_, items)| items()).sum()
}

/// Takes the next frame, notes where it lives, and runs it.
fn run_noting(h: &Harness, frames: &mut Vec<usize>) -> bool {
    let Some(frame) = h.next_frame() else {
        return false;
    };
    frames.push(frame.header() as *const FrameHeader as usize);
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
    let mut frames = Vec::new();
    while run_noting(&h, &mut frames) {
        assert_eq!(queued_items(&h), 0, "each stage advanced in place");
    }
    assert_eq!(h.ran(1), [0, 1, 2]);
    assert_eq!(frames.len(), 3, "one dispatch per stage");
    assert!(
        frames.iter().all(|&frame| frame == frames[0]),
        "every stage ran on the root's frame"
    );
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
    let mut frames = Vec::new();
    assert!(run_noting(&h, &mut frames), "stage 0");
    assert!(
        h.next_frame().is_none(),
        "its frame parked for the completion"
    );
    assert_eq!(queued_items(&h), 0);
    assert_eq!(h.ran(1), [0]);

    h.finish_lanes();
    while run_noting(&h, &mut frames) {}
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(
        frames, [frames[0]; 4],
        "the stage, its completion, its successor and the boundary ran on one frame"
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
