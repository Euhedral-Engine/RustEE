//! A graph's frame steps from stage to stage and parks for its waits in place.

use super::tests::{Act, Event, GateAct, Harness, Token, hooks, lock, run_frame};
use super::{
    DEFAULT_RETRY_BACKSTOP, ExternalEdge, Gate, GraphError, GraphRuntime, QuantumOutcome, Stage,
    StageCx, StageError, StageGraph, StageGraphSpec, StageId, StageSpec, Submitted,
};
use crate::clock::Clock;
use crate::lanes::LaneId;
use crate::testing::StepClock;
use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, Weak};
use std::time::Duration;

use super::EdgeKind::{Completion, Submission};

/// The frames waiting to run in the graphs' sources, which this moves to the harness's own queue.
fn waiting_frames(h: &Harness) -> usize {
    waiting_frame_ids(h).len()
}

/// The identity of each frame waiting to run (its allocation, which a frame keeps for its life), moved as in
/// `waiting_frames`.
fn waiting_frame_ids(h: &Harness) -> Vec<usize> {
    let sources = lock(&h.graphs).clone();
    let mut ready = Vec::new();
    for source in &sources {
        source.pull(&mut |frame| ready.push(frame), &mut |_| false, u64::MAX);
    }
    let ids = ready.iter().map(frame_id).collect();
    lock(&h.delivered.0).extend(ready);
    ids
}

fn frame_id(frame: &FrameBox) -> usize {
    std::ptr::from_ref(frame.header()) as usize
}

/// Takes the next frame and runs it; the identity of the frame it ran.
fn run_next_id(h: &Harness) -> Option<usize> {
    let frame = h.next_frame()?;
    let id = frame_id(&frame);
    run_frame(frame);
    Some(id)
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
        &[(&[], Act::Cpu), (&[], Act::Cpu), (&[], Act::Cpu)],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    let mut dispatches = 0;
    let mut frame = None;
    while let Some(ran) = run_next_id(&h) {
        dispatches += 1;
        assert_eq!(*frame.get_or_insert(ran), ran, "one frame ran every stage");
        let waiting = waiting_frame_ids(&h);
        assert!(
            waiting.is_empty() || waiting == [ran],
            "the frame that ran is the one waiting"
        );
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
        &[(&[0], Act::Submit), (&[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    let parked = run_next_id(&h).expect("stage 0");
    assert!(
        h.next_frame().is_none(),
        "its frame parked for the completion"
    );
    assert_eq!(waiting_frames(&h), 0);
    assert_eq!(h.ran(1), [0]);

    h.finish_lanes();
    let mut dispatches = 0;
    while let Some(ran) = run_next_id(&h) {
        dispatches += 1;
        assert_eq!(ran, parked, "the wake ran the frame that parked");
        let waiting = waiting_frame_ids(&h);
        assert!(
            waiting.is_empty() || waiting == [parked],
            "the wake advanced the parked frame"
        );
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
fn a_completion_edge_is_armed_before_its_stages_submission_successors_are_released() {
    // The successor shares the producer's lane: armed later, the retirement would also wait for (and be charged with)
    // what the successor submits.
    let h = Harness::controlled(1, |_| 0);
    let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let graph = h.gated_graph(
        &[(&[0], Act::Submit), (&[0], Act::Cpu), (&[0], Act::Submit)],
        &[(0, 1, Completion), (0, 2, Submission)],
        &[
            GateAct::Pass,
            GateAct::Pass,
            GateAct::SeesArmed(seen.clone()),
        ],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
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

/// Records the quantum each run of it serves, and runs `after` (a graph's close) if it has one.
struct Recording {
    ran: Arc<Mutex<Vec<u64>>>,
    after: Option<Box<dyn Fn() + Send + Sync>>,
}

impl Stage<u64> for Recording {
    fn run(&self, quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        lock(&self.ran).push(*quantum);
        if let Some(after) = &self.after {
            after();
        }
        Ok(Submitted::done())
    }
}

fn stage_specs(count: usize) -> StageGraphSpec {
    let mut spec = StageGraphSpec::new();
    for _ in 0..count {
        spec.stage(StageSpec {
            name: "recording",
            lanes: Vec::new(),
        });
    }
    spec
}

/// Moves what the sources hold, in queue order, to the returned frames.
fn take_waiting<S: LatticeSource + ?Sized>(sources: &[Arc<S>]) -> Vec<Vec<FrameBox>> {
    sources
        .iter()
        .map(|source| {
            let mut frames = Vec::new();
            source.pull(&mut |frame| frames.push(frame), &mut |_| false, u64::MAX);
            frames
        })
        .collect()
}

#[test]
fn a_start_after_complete_hands_the_quantum_back_and_starts_nothing() {
    let h = Harness::new(1);
    let ran = Arc::new(Mutex::new(Vec::new()));
    let graph = StageGraph::new_unattached(
        stage_specs(2),
        vec![
            Arc::new(Recording {
                ran: ran.clone(),
                after: None,
            }) as Arc<dyn Stage<u64>>,
            Arc::new(Recording {
                ran: ran.clone(),
                after: None,
            }),
        ],
        h.runtime.clone(),
        |_, _| {},
    )
    .unwrap();
    let source = graph.source().unwrap();
    graph.complete();
    let refused = graph.start(9, Vec::new(), Some(0)).unwrap_err();
    assert_eq!((refused.quantum, refused.error), (9, GraphError::Closed));
    assert_eq!(graph.live(), 0);
    assert!(take_waiting(&[source])[0].is_empty());
    assert!(lock(&ran).is_empty());
}

/// A graph whose stage 0 forces `complete` and then runs on to stage 1 (and stage 2 when `fan`), started with quantum 4 and run to the
/// end of stage 0. Returns the graph, its source, the stages that ran and the quanta retired, with their threads.
type FanOut = (
    Arc<StageGraph<u64>>,
    Arc<dyn LatticeSource>,
    Arc<Mutex<Vec<u64>>>,
    Arc<Mutex<Vec<std::thread::ThreadId>>>,
);

fn fan_out_after_complete(h: &Harness, letters: Option<&Letters>, fan: bool) -> FanOut {
    let ran = Arc::new(Mutex::new(Vec::new()));
    let closer = Arc::new(OnceLock::<Weak<StageGraph<u64>>>::new());
    let close_it = closer.clone();
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let mut spec = stage_specs(if fan { 3 } else { 2 });
    spec.edge(StageId(0), StageId(1), Submission).unwrap();
    if fan {
        spec.edge(StageId(0), StageId(2), Submission).unwrap();
    }
    let graph = StageGraph::new_unattached(
        spec,
        vec![
            Arc::new(Recording {
                ran: ran.clone(),
                after: Some(Box::new(move || {
                    if let Some(graph) = close_it.get().and_then(Weak::upgrade) {
                        graph.complete();
                    }
                })),
            }) as Arc<dyn Stage<u64>>,
            Arc::new(Recording {
                ran: ran.clone(),
                after: None,
            }),
        ]
        .into_iter()
        .chain(fan.then(|| {
            Arc::new(Recording {
                ran: ran.clone(),
                after: None,
            }) as Arc<dyn Stage<u64>>
        }))
        .collect(),
        h.runtime.clone(),
        move |_, _| lock(&log).push(std::thread::current().id()),
    )
    .unwrap();
    let _ = closer.set(Arc::downgrade(&graph));
    if let Some(letters) = letters {
        assert!(graph.set_dead_letters(letters.handle()).is_ok());
    }
    let source = graph.source().unwrap();
    let _ = graph.start(4, Vec::new(), Some(0));
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    (graph, source, ran, retired)
}

/// Whether a graph with `fan` successors strands each: the held quantum, no retire, and the letters on a worker.
fn check_stranded_hand_offs(fan: bool, with_handle: bool) {
    let h = Harness::new(1);
    let letters = Letters::new();
    let (graph, source, ran, retired) =
        fan_out_after_complete(&h, with_handle.then_some(&letters), fan);
    let successors = if fan { 2 } else { 1 };
    assert_eq!(*lock(&ran), [4], "stage 0 ran and completed the graph");
    assert!(take_waiting(&[source])[0].is_empty());
    assert_eq!(letters.handled(), 0, "nothing ran on the queuing thread");
    assert_eq!(graph.live(), 1, "the quantum stays held");
    assert!(lock(&retired).is_empty(), "no retire ran on any thread");
    if !with_handle {
        return;
    }
    let worker = letters.work();
    let handled = lock(&letters.handled);
    assert_eq!(
        handled.len(),
        successors,
        "every successor reached the handler"
    );
    assert!(handled.iter().all(
        |(thread, reason, _)| *thread == worker && *reason == DeadLetterReason::SourceCompleted
    ));
    assert_eq!(*lock(&ran), [4], "no refused stage ran");
}

#[test]
fn a_linear_hand_off_after_complete_with_no_handle_is_stranded_and_ends_no_quantum() {
    check_stranded_hand_offs(false, false);
}

#[test]
fn a_linear_hand_off_after_complete_reaches_the_dead_letter_handler_on_a_worker() {
    check_stranded_hand_offs(false, true);
}

#[test]
fn a_fan_out_after_complete_with_no_handle_strands_every_successor_and_ends_no_quantum() {
    check_stranded_hand_offs(true, false);
}

#[test]
fn a_fan_out_after_complete_reaches_the_dead_letter_handler_on_a_worker() {
    check_stranded_hand_offs(true, true);
}

/// A stage whose gate completes the graph on the thread that called `start`.
struct CompletingGate(OnceLock<Weak<StageGraph<u64>>>);

impl Stage<u64> for CompletingGate {
    fn run(&self, _quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        Ok(Submitted::done())
    }

    fn pass_gate(&self, _quantum: &u64, _gate: super::GateRef<'_>) -> bool {
        if let Some(graph) = self.0.get().and_then(Weak::upgrade) {
            graph.complete();
        }
        true
    }
}

#[test]
fn a_start_whose_graph_completes_before_its_roots_publish_strands_and_retires_nothing_on_the_callers_thread()
 {
    let h = Harness::new(1);
    let stage = Arc::new(CompletingGate(OnceLock::new()));
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let graph = StageGraph::new_unattached(
        stage_specs(1),
        vec![stage.clone() as Arc<dyn Stage<u64>>],
        h.runtime.clone(),
        move |quantum, outcome| lock(&log).push((quantum, outcome)),
    )
    .unwrap();
    let _ = stage.0.set(Arc::downgrade(&graph));
    let reference = graph.start(5, Vec::new(), Some(0));
    assert!(
        reference.is_ok(),
        "the quantum was accepted before the close"
    );
    drop(reference);
    assert!(
        lock(&retired).is_empty(),
        "no retire ran on the caller's thread"
    );
    assert_eq!(graph.live(), 1, "the refused frame holds the quantum");
}

#[test]
fn the_unattached_graphs_one_source_yields_every_frame_of_a_quantum() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[], Act::Cpu), (&[], Act::Cpu), (&[], Act::Cpu)], &[]);
    let _ = graph.start(1, Vec::new(), Some(0));
    assert_eq!(waiting_frames(&h), 3, "one frame per root stage");
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

/// A graph, the quanta its stages served, and the quanta it retired.
type ChainGraph = (
    Arc<StageGraph<u64>>,
    Arc<Mutex<Vec<u64>>>,
    Arc<Mutex<Vec<u64>>>,
);

/// A two-stage chain on an unattached graph that records the quanta it retired.
fn chain_graph(h: &Harness) -> ChainGraph {
    let ran = Arc::new(Mutex::new(Vec::new()));
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let mut spec = stage_specs(2);
    spec.edge(StageId(0), StageId(1), Submission).unwrap();
    let stage = || {
        Arc::new(Recording {
            ran: ran.clone(),
            after: None,
        }) as Arc<dyn Stage<u64>>
    };
    let graph = StageGraph::new_unattached(
        spec,
        vec![stage(), stage()],
        h.runtime.clone(),
        move |quantum, outcome| {
            assert_eq!(outcome, QuantumOutcome::Completed);
            lock(&log).push(quantum);
        },
    )
    .unwrap();
    (graph, ran, retired)
}

#[test]
fn a_graceful_complete_refuses_starts_lets_the_running_quantum_retire_once_and_frees_the_graph() {
    let h = Harness::new(1);
    let (graph, ran, retired) = chain_graph(&h);
    let core = Arc::downgrade(&graph.core);
    let source = graph.source().unwrap();
    let _ = graph.start(4, Vec::new(), Some(0));
    // The first stage ran: the quantum is mid-flight.
    run_frame(
        take_waiting(std::slice::from_ref(&source))
            .remove(0)
            .remove(0),
    );
    assert_eq!(*lock(&ran), [4]);
    graph.complete_gracefully();
    assert_eq!(graph.live(), 1);
    let refused = graph.start(5, Vec::new(), Some(0)).unwrap_err();
    assert_eq!((refused.quantum, refused.error), (5, GraphError::Closed));
    assert!(
        !source.is_complete(),
        "the running quantum's frames are still accepted"
    );
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    assert_eq!(*lock(&ran), [4, 4], "the second stage ran");
    assert_eq!(*lock(&retired), [4], "the quantum retired once");
    assert_eq!(graph.live(), 0);
    assert!(
        take_waiting(std::slice::from_ref(&source))[0].is_empty(),
        "empty visit closes the gracefully draining source"
    );
    assert!(
        source.is_complete(),
        "the empty visit after the last retirement completed the sources"
    );
    drop(graph);
    assert_eq!(core.strong_count(), 0, "the graph is freed");
}

#[test]
fn a_forced_complete_with_queued_frames_frees_the_graph_and_runs_nothing() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[], Act::Cpu), (&[], Act::Cpu)], &[(0, 1, Submission)]);
    let core = Arc::downgrade(&graph.core);
    for quantum in 1..=3 {
        let _ = graph.start(quantum, Vec::new(), Some(0));
    }
    graph.complete();
    drop(graph);
    assert_eq!(
        core.strong_count(),
        0,
        "the stranded frames freed the graph"
    );
    assert_eq!(h.pump(), 0, "no frame is left to run");
    assert!(
        (1..=3).all(|q| h.ran(q).is_empty() && h.retired(q).is_empty()),
        "no stage ran and no quantum retired"
    );
}

#[test]
fn a_forced_complete_keeps_a_frame_deferred_behind_a_marker_not_reached() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    let core = Arc::downgrade(&graph.core);
    let _ = graph.start(1, Vec::new(), Some(0));
    run_frame(h.next_frame().expect("the stage's frame"));
    assert!(h.next_frame().is_none(), "the boundary frame is deferred");
    graph.complete();
    drop(graph);
    assert_eq!(
        core.strong_count(),
        1,
        "the timeline may still read what the frame holds"
    );
    assert!(h.retired(1).is_empty(), "the quantum never retired");
}

#[test]
fn a_forced_complete_frees_a_frame_deferred_behind_a_marker_that_was_reached() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    let core = Arc::downgrade(&graph.core);
    let _ = graph.start(1, Vec::new(), Some(0));
    run_frame(h.next_frame().expect("the stage's frame"));
    h.hands[0].reach(u64::MAX);
    graph.complete();
    drop(graph);
    assert_eq!(core.strong_count(), 0, "no device work was outstanding");
    assert!(h.retired(1).is_empty(), "the quantum never retired");
}

#[test]
fn a_dropped_graph_with_queued_frames_is_freed_when_its_source_completes() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[], Act::Cpu)], &[]);
    let core = Arc::downgrade(&graph.core);
    let source = graph.source().unwrap();
    let _ = graph.start(1, Vec::new(), Some(0));
    drop(graph);
    assert_eq!(core.strong_count(), 1, "the queued frame keeps the graph");
    source.complete();
    assert_eq!(core.strong_count(), 0, "the source let the frame go");
    assert_eq!(h.pump(), 0);
    assert!(
        (1..=3).all(|q| h.ran(q).is_empty() && h.retired(q).is_empty()),
        "no stage ran and no quantum retired"
    );
}

#[test]
fn a_graceful_complete_of_an_idle_graph_completes_on_first_empty_visit() {
    let h = Harness::new(1);
    let (graph, _, _) = chain_graph(&h);
    let source = graph.source().unwrap();
    graph.complete_gracefully();
    let refused = graph.start(1, Vec::new(), Some(0)).unwrap_err();
    assert_eq!(refused.error, GraphError::Closed);
    assert!(!source.is_complete());
    assert!(take_waiting(std::slice::from_ref(&source))[0].is_empty());
    assert!(source.is_complete());
}

#[test]
fn a_graceful_complete_waits_for_the_last_of_several_running_quanta() {
    let h = Harness::new(1);
    let (graph, _, retired) = chain_graph(&h);
    let source = graph.source().unwrap();
    for quantum in [1, 2] {
        let _ = graph.start(quantum, Vec::new(), Some(0));
    }
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    graph.complete_gracefully();
    assert_eq!(graph.live(), 2);
    let mut frames = take_waiting(std::slice::from_ref(&source)).remove(0);
    assert_eq!(frames.len(), 2, "each quantum's second stage is waiting");
    run_frame(frames.remove(0));
    assert_eq!(lock(&retired).len(), 1);
    assert_eq!(graph.live(), 1);
    assert!(!source.is_complete(), "one quantum is still running");
    run_frame(frames.remove(0));
    assert_eq!(lock(&retired).len(), 2);
    assert!(take_waiting(std::slice::from_ref(&source))[0].is_empty());
    assert!(
        source.is_complete(),
        "the empty visit after the last retirement completed the sources"
    );
}

#[test]
fn a_kill_mid_flight_stops_every_stage_ends_the_quantum_killed_and_completes_the_graph() {
    let h = Harness::new(1);
    // Stage 0 submits on lane 0; its completion edge waits in the heap, and its two ordered successors are queued.
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[], Act::Cpu),
            (&[], Act::Cpu),
            (&[], Act::Cpu),
        ],
        &[(0, 1, Completion), (0, 2, Submission), (0, 3, Submission)],
    );
    let core = Arc::downgrade(&graph.core);
    let source = graph.source().unwrap();
    let _ = graph.start(1, Vec::new(), Some(0));
    assert!(run_next(&h), "stage 0");
    assert_eq!(
        waiting_frames(&h),
        2,
        "both successors; the completion waits in the heap"
    );
    graph.kill_all_and_complete();
    assert_eq!(graph.live(), 1);
    assert!(!source.is_complete(), "the quantum is still running");
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0], "no stage ran after the kill");
    assert_eq!(h.retired(1), [QuantumOutcome::Killed], "retired once");
    assert_eq!(graph.live(), 0);
    assert!(source.is_complete(), "the last retirement completed it");
    drop(graph);
    assert_eq!(core.strong_count(), 0, "the graph is freed");
}

#[test]
fn a_kill_of_an_idle_graph_completes_on_first_empty_visit() {
    let h = Harness::new(1);
    let (graph, _, _) = chain_graph(&h);
    let source = graph.source().unwrap();
    graph.kill_all_and_complete();
    graph.kill_all_and_complete();
    assert!(!source.is_complete());
    assert!(take_waiting(std::slice::from_ref(&source))[0].is_empty());
    assert!(source.is_complete());
}

#[test]
fn a_start_after_kill_hands_the_quantum_back_and_starts_nothing() {
    let h = Harness::new(1);
    let (graph, ran, _) = chain_graph(&h);
    graph.kill_all_and_complete();
    let refused = graph.start(9, Vec::new(), Some(0)).unwrap_err();
    assert_eq!((refused.quantum, refused.error), (9, GraphError::Closed));
    assert_eq!(graph.live(), 0);
    assert!(lock(&ran).is_empty());
}

#[test]
fn a_stage_that_kills_the_graph_publishes_nothing_and_its_quantum_ends_killed() {
    let h = Harness::new(1);
    let ran = Arc::new(Mutex::new(Vec::new()));
    let killer = Arc::new(OnceLock::<Weak<StageGraph<u64>>>::new());
    let kill_it = killer.clone();
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let mut spec = stage_specs(2);
    spec.edge(StageId(0), StageId(1), Submission).unwrap();
    let graph = StageGraph::new_unattached(
        spec,
        vec![
            Arc::new(Recording {
                ran: ran.clone(),
                after: Some(Box::new(move || {
                    if let Some(graph) = kill_it.get().and_then(Weak::upgrade) {
                        graph.kill_all_and_complete();
                    }
                })),
            }) as Arc<dyn Stage<u64>>,
            Arc::new(Recording {
                ran: ran.clone(),
                after: None,
            }),
        ],
        h.runtime.clone(),
        move |quantum, outcome| lock(&log).push((quantum, outcome)),
    )
    .unwrap();
    let _ = killer.set(Arc::downgrade(&graph));
    let source = graph.source().unwrap();
    let _ = graph.start(4, Vec::new(), Some(0));
    let first = take_waiting(std::slice::from_ref(&source))
        .remove(0)
        .remove(0);
    run_frame(first);
    assert_eq!(*lock(&ran), [4], "the first stage ran and killed the graph");
    assert!(
        take_waiting(std::slice::from_ref(&source))[0].is_empty(),
        "no frame was published"
    );
    assert_eq!(*lock(&retired), [(4, QuantumOutcome::Killed)]);
    assert!(source.is_complete());
}

#[test]
fn a_queued_stage_the_kill_stops_ends_its_quantum_killed() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[], Act::Cpu), (&[], Act::Cpu)], &[(0, 1, Submission)]);
    let _ = graph.start(1, Vec::new(), Some(0));
    assert!(run_next(&h), "stage 0");
    assert_eq!(waiting_frames(&h), 1, "stage 1 is queued");
    graph.kill_all_and_complete();
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
}

#[test]
fn a_graph_kill_after_every_stage_submitted_leaves_the_quantum_completed_and_committed() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    graph.kill_all_and_complete();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(
        hooks(&h, 1),
        [(0, true), (1, true)],
        "the work was committed"
    );
}

#[test]
fn a_kill_while_a_retry_waits_retires_killed_and_abandons_the_stopped_stages() {
    // The backstop is an hour away: only lane progress wakes the retry.
    let h = Harness::with_backstop(1, Duration::from_secs(3600));
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[0], Act::Retry(Arc::new(AtomicU32::new(5)))),
            (&[0], Act::Submit),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    graph.kill_all_and_complete();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0, 1], "the retry does not run again");
    assert_eq!(h.abandoned(1), [1, 2], "the stages the kill stopped");
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

/// Kills the graph, then answers `Retry`.
struct KillThenRetry(Arc<OnceLock<Weak<StageGraph<u64>>>>);

impl Stage<u64> for KillThenRetry {
    fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
        if let Some(graph) = self.0.get().and_then(Weak::upgrade) {
            graph.kill_all_and_complete();
        }
        Err(StageError::Retry)
    }
}

#[test]
fn a_retry_answered_after_the_kill_is_not_queued_again() {
    let h = Harness::new(1);
    let killer = Arc::new(OnceLock::new());
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let graph = StageGraph::new_unattached(
        stage_specs(1),
        vec![Arc::new(KillThenRetry(killer.clone())) as Arc<dyn Stage<u64>>],
        h.runtime.clone(),
        move |quantum, outcome| lock(&log).push((quantum, outcome)),
    )
    .unwrap();
    let _ = killer.set(Arc::downgrade(&graph));
    let source = graph.source().unwrap();
    let _ = graph.start(1, Vec::new(), Some(0));
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    assert_eq!(*lock(&retired), [(1, QuantumOutcome::Killed)]);
    assert_eq!(h.runtime.retries.retries(), 0);
}

#[test]
fn a_completion_edge_successor_waits_in_the_heap_until_its_marker_is_reached() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(h.pump(), 0, "nothing is ready before the marker");
    assert_eq!(h.ran(1), [0]);
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn an_external_completion_edge_arrives_in_the_heap_once_every_marker_is_reached() {
    let h = Harness::new(2);
    let graph = h.graph(
        &[(&[1], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Submission)],
    );
    let a = graph.start(1, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: a,
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Completion,
    };
    let _ = graph.start(2, vec![edge], Some(0)).unwrap();
    h.pump();
    assert!(
        h.ran(2).is_empty(),
        "the earlier stage's work is not complete"
    );
    h.hands[0].finish();
    h.pump();
    assert_eq!(h.ran(2), [0, 1]);
    h.finish_lanes();
    h.pump();
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_boundary_over_query_only_lanes_retires_the_quantum_after_every_lane_marker() {
    let h = Harness::new(2);
    let graph = h.graph(&[(&[0], Act::Submit), (&[1], Act::Submit)], &[]);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert!(h.retired(1).is_empty());
    h.hands[0].finish();
    h.pump();
    assert!(h.retired(1).is_empty(), "lane 1's marker is not reached");
    h.hands[1].finish();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_retried_stage_runs_again_on_lane_progress_or_when_the_clock_passes_its_backstop() {
    let mut h = Harness::with_backstop(1, Duration::from_millis(100));
    let clock = StepClock::new();
    h.runtime.clock = Clock::stepped(clock.clone());
    let graph = h.graph(&[(&[], Act::Retry(Arc::new(AtomicU32::new(2))))], &[]);
    let counts = h.runtime.retries.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0]);

    // No progress and the backstop not due: it stays.
    clock.advance_by(Duration::from_millis(99));
    h.pump();
    assert_eq!(h.ran(1), [0]);

    // The lane moves with no time passing: it runs again, counted as progress.
    h.hands[0].submit();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0, 0]);
    assert_eq!((counts.progress(), counts.backstops()), (1, 0));

    // Then the clock passes the new backstop with the lane still: counted as the backstop.
    clock.advance_by(Duration::from_millis(100));
    h.pump();
    assert_eq!(h.ran(1), [0, 0, 0]);
    assert_eq!(
        (counts.retries(), counts.progress(), counts.backstops()),
        (2, 1, 1)
    );
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

#[test]
fn a_killed_completion_leaves_the_heap_before_its_marker_and_the_quantum_waits_for_it() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    graph.kill_all_and_complete();
    h.pump();
    assert_eq!(h.ran(1), [0], "the successor never runs");
    assert!(h.abandoned(1).is_empty(), "the marker is not reached");
    assert!(h.retired(1).is_empty());
    h.finish_lanes();
    h.pump();
    assert_eq!(h.abandoned(1), [1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

/// What each quantum's second step saw of the first step's work as it began: whether the host work had fired, and
/// whether the lane had reached the marker.
type Seen = Arc<Mutex<Vec<(u64, bool, bool)>>>;

/// Three quanta of a stage with a marker and host work, and a successor over a completion edge. The work of the later
/// quanta is done first, so a successor released ahead of its own quantum's work would show.
fn successors_seen_with_work_done(marker_first: bool) -> Seen {
    let h = Harness::new(1);
    let token = Token::default();
    let (fired, reached) = (
        Arc::new(Mutex::new([false; 4])),
        Arc::new(AtomicU64::new(0)),
    );
    let seen = Seen::default();
    let check = {
        let (fired, reached, seen) = (fired.clone(), reached.clone(), seen.clone());
        Act::Check(Arc::new(move |q| {
            let host = lock(&fired)[q as usize];
            let marker = reached.load(Ordering::Acquire) >= q;
            lock(&seen).push((q, host, marker));
        }))
    };
    let graph = h.graph(
        &[(&[0], Act::Host(token.clone())), (&[], check)],
        &[(0, 1, Completion)],
    );
    for q in 1..=3 {
        let _ = graph.start(q, Vec::new(), Some(0));
        h.pump();
    }
    let fire = |q: u64| {
        lock(&fired)[q as usize] = true;
        token.fire_run(q as usize - 1);
        h.pump();
    };
    let reach = |value: u64| {
        reached.store(value, Ordering::Release);
        h.hands[0].reach(value);
        h.pump();
    };
    if marker_first {
        reach(3);
        for q in [3, 1, 2] {
            fire(q);
        }
    } else {
        for q in [3, 2, 1] {
            fire(q);
        }
        reach(2);
        reach(3);
    }
    assert_eq!(graph.live(), 0, "every quantum ended");
    seen
}

#[test]
fn a_quantums_next_step_runs_only_after_the_marker_and_host_work_of_its_own_step() {
    for marker_first in [true, false] {
        let seen = lock(&successors_seen_with_work_done(marker_first)).clone();
        assert_eq!(seen.len(), 3, "marker_first {marker_first}: each ran once");
        for (q, host, marker) in seen {
            assert!(
                host && marker,
                "marker_first {marker_first}: quantum {q} stepped on with host fired {host}, marker reached {marker}"
            );
        }
    }
}

/// Starts a quantum whose stage frame has run into a pool that was forced complete before its boundary parked, with
/// `letters` as the graph's dead letters.
fn forced_complete_while_a_boundary_parks(
    reached: bool,
    letters: Option<&Letters>,
) -> (Harness, Arc<StageGraph<u64>>) {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    if let Some(letters) = letters {
        assert!(graph.set_dead_letters(letters.handle()).is_ok());
    }
    if reached {
        h.hands[0].reach(u64::MAX);
    }
    let _ = graph.start(1, Vec::new(), Some(0));
    let frame = h.next_frame().expect("the stage's frame");
    graph.complete();
    run_frame(frame);
    (h, graph)
}

#[test]
fn a_frame_a_forced_complete_refuses_keeps_its_quantum_whether_or_not_its_marker_is_reached() {
    for reached in [false, true] {
        let (h, graph) = forced_complete_while_a_boundary_parks(reached, None);
        assert!(
            h.retired(1).is_empty(),
            "{reached}: nothing ended the quantum on the refusing thread"
        );
        assert_eq!(graph.live(), 1, "{reached}");
    }
}

#[test]
fn a_frame_a_forced_complete_refuses_reaches_the_dead_letter_handler_and_fails_its_quantum_once_it_is_dropped_with_its_marker_reached()
 {
    let letters = Letters::new();
    let (h, graph) = forced_complete_while_a_boundary_parks(true, Some(&letters));
    assert_eq!(letters.handled(), 0, "nothing ran on the refusing thread");
    assert!(h.retired(1).is_empty());
    let worker = letters.work();
    assert_letter_on_worker(&letters, worker);
    lock(&letters.handled).clear();
    assert!(matches!(
        h.retired(1)[..],
        [QuantumOutcome::TimelineFailed { .. }]
    ));
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_frame_the_dead_letter_handler_drops_while_its_marker_is_unreached_is_let_go_and_keeps_its_quantum()
 {
    let letters = Letters::new();
    let (h, graph) = forced_complete_while_a_boundary_parks(false, Some(&letters));
    let worker = letters.work();
    assert_letter_on_worker(&letters, worker);
    lock(&letters.handled).clear();
    assert!(
        h.retired(1).is_empty(),
        "the timeline may still use what the quantum holds"
    );
    assert_eq!(graph.live(), 1);
}

#[test]
fn an_external_edge_does_not_wait_for_a_marker_of_another_pools_lane() {
    let other = Harness::new(1);
    let earlier = other.graph(&[(&[0], Act::Submit)], &[]);
    let from = earlier.start(1, Vec::new(), Some(0)).unwrap();
    other.pump();
    let h = Harness::new(1);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    let edge = ExternalEdge {
        from,
        from_stage: StageId(0),
        to_stage: StageId(0),
        kind: Completion,
    };
    let _ = graph.start(1, vec![edge], Some(0)).unwrap();
    h.pump();
    assert_eq!(h.ran(1), [0], "the other pool's marker is not waited for");
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

/// A host stage (on lane 0 when `marker`) whose completion edge releases a CPU successor.
fn host_graph(h: &Harness, act: Act, marker: bool) -> Arc<StageGraph<u64>> {
    let lanes: &[u16] = if marker { &[0] } else { &[] };
    h.graph(&[(lanes, act), (&[], Act::Cpu)], &[(0, 1, Completion)])
}

#[test]
fn host_work_fired_before_the_stage_returns_releases_its_successor_once() {
    let h = Harness::new(1);
    let token = Token::default();
    token.fire();
    let graph = host_graph(&h, Act::Host(token), false);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn host_work_fired_after_the_frame_waits_releases_its_successor_once_and_nothing_polls_it() {
    let h = Harness::new(1);
    let token = Token::default();
    let graph = host_graph(&h, Act::Host(token.clone()), false);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert!(h.retired(1).is_empty(), "the host work has not fired");
    token.fire();
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn host_work_fired_from_another_thread_releases_its_successor_once() {
    let h = Harness::new(1);
    let token = Token::default();
    let graph = host_graph(&h, Act::Host(token.clone()), false);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert!(h.retired(1).is_empty(), "the host work has not fired");
    std::thread::scope(|scope| {
        let fired = scope.spawn(|| token.fire());
        assert!(fired.join().is_ok(), "the firing thread panicked");
    });
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_stage_with_a_marker_and_host_work_releases_its_successor_only_when_both_are_done() {
    for host_first in [true, false] {
        let h = Harness::new(1);
        let token = Token::default();
        let graph = host_graph(&h, Act::Host(token.clone()), true);
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        if host_first {
            token.fire();
        } else {
            h.finish_lanes();
        }
        h.pump();
        assert_eq!(
            h.ran(1),
            [0],
            "host_first={host_first}: one of the two is not done"
        );
        if host_first {
            h.finish_lanes();
        } else {
            token.fire();
        }
        h.pump();
        assert_eq!(h.ran(1), [0, 1], "host_first={host_first}");
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        assert_eq!(graph.live(), 0);
    }
}

#[test]
fn a_dropped_host_handle_fails_its_quantum_whenever_it_is_dropped() {
    for before_park in [true, false] {
        let h = Harness::new(1);
        let token = Token::default();
        let act = if before_park {
            Act::HostLost
        } else {
            Act::Host(token.clone())
        };
        let graph = host_graph(&h, act, false);
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        if !before_park {
            assert!(h.retired(1).is_empty(), "nothing fired yet");
            token.drop_unfired();
            h.pump();
        }
        assert_eq!(h.ran(1), [0], "{before_park}: no successor");
        assert!(
            matches!(
                h.retired(1)[..],
                [QuantumOutcome::Failed {
                    stage: StageId(0),
                    error: StageError::Fatal(_)
                }]
            ),
            "{before_park}: {:?}",
            h.retired(1)
        );
        assert_eq!(graph.live(), 0, "{before_park}");
    }
}

#[test]
fn host_work_fired_after_a_forced_complete_strands_its_quantum_whether_or_not_its_marker_is_reached()
 {
    for marker in [false, true] {
        let h = Harness::new(1);
        let token = Token::default();
        let graph = host_graph(&h, Act::Host(token.clone()), marker);
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        if marker {
            h.finish_lanes();
        }
        graph.complete();
        token.fire();
        assert!(
            h.retired(1).is_empty(),
            "{marker}: the fire retired nothing on its own thread: {:?}",
            h.retired(1)
        );
        assert_eq!(graph.live(), 1, "{marker}: the quantum is stranded");
        assert_eq!(h.ran(1), [0], "{marker}: no successor");
    }
}

#[test]
fn a_dropped_host_handle_of_a_killed_quantum_leaves_it_killed() {
    let h = Harness::new(1);
    let token = Token::default();
    let graph = host_graph(&h, Act::Host(token.clone()), false);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    graph.kill_all_and_complete();
    token.drop_unfired();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn host_work_fired_after_a_forced_complete_keeps_its_quantum_while_its_marker_is_unreached() {
    let h = Harness::new(1);
    let token = Token::default();
    let graph = host_graph(&h, Act::Host(token.clone()), true);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    graph.complete();
    token.fire();
    assert!(
        h.retired(1).is_empty(),
        "the timeline may still use what the quantum holds"
    );
    assert_eq!(graph.live(), 1);
}

/// What a graph's dead-letter handle hands its handler: the frame, the reason and the thread it ran on.
type Letter = (std::thread::ThreadId, DeadLetterReason, FrameBox);

/// A dead-letter handle whose letters wait in a queue until a test runs them on a thread of its own, as a worker does.
struct Letters {
    queue: Arc<QueueIngestSink>,
    kept: Arc<Mutex<Vec<FrameBox>>>,
    handled: Arc<Mutex<Vec<Letter>>>,
}

impl Letters {
    fn new() -> Self {
        let queue = Arc::new(QueueIngestSink::new());
        let kept = Arc::new(Mutex::new(Vec::new()));
        queue
            .delegate()
            .add_downstream(Arc::new(Collect(kept.clone())));
        Self {
            queue,
            kept,
            handled: Arc::default(),
        }
    }

    fn handle(&self) -> DeadLetterHandle {
        let handled = self.handled.clone();
        DeadLetterHandle::new(self.queue.clone(), move |frame, reason| {
            lock(&handled).push((std::thread::current().id(), reason, frame));
        })
    }

    /// Runs the letters on a thread that is not the caller's; returns that thread.
    fn work(&self) -> std::thread::ThreadId {
        self.queue.delegate().request(u64::MAX);
        let frames = std::mem::take(&mut *lock(&self.kept));
        std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    frames.into_iter().for_each(run_frame);
                    std::thread::current().id()
                })
                .join()
                .unwrap_or_else(|_| panic!("the worker panicked"))
        })
    }

    fn handled(&self) -> usize {
        lock(&self.handled).len()
    }
}

struct Collect(Arc<Mutex<Vec<FrameBox>>>);

impl LatticeTerminal for Collect {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Collect {
    fn push(&self, frame: FrameBox) {
        lock(&self.0).push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// A retirement armed on lane 0, the graph forced complete, then the retirement delivered.
fn refused_retirement(h: &Harness, graph: &StageGraph<u64>) {
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.hands[0].armed(), 1, "the retirement was armed");
    graph.complete();
    h.hands[0].finish();
}

/// Checks a letter reached the handler on `worker`, not on this thread, and that dropping it ends the quantum.
fn assert_letter_on_worker(letters: &Letters, worker: std::thread::ThreadId) {
    let handled = lock(&letters.handled);
    let [(thread, reason, _)] = &handled[..] else {
        panic!("one letter is handled, not {}", handled.len());
    };
    assert_eq!(*reason, DeadLetterReason::SourceCompleted);
    assert_eq!(*thread, worker, "the handler ran on the worker");
    assert_ne!(*thread, std::thread::current().id());
}

#[test]
fn a_retirement_waiting_in_a_source_when_the_graph_is_forced_complete_is_stranded_with_the_pool() {
    let h = Harness::controlled(1, |_| 0);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    let letters = Letters::new();
    assert!(graph.set_dead_letters(letters.handle()).is_ok());
    refused_retirement(&h, &graph);
    let _ = letters.work();
    assert_eq!(
        letters.handled(),
        0,
        "no drain: the held frame reaches no handler"
    );
    assert!(h.retired(1).is_empty(), "the quantum is held");
    assert_eq!(graph.live(), 1, "the quantum stays held");
}

#[test]
fn host_work_fired_after_a_forced_complete_reaches_the_dead_letter_handler_on_a_worker() {
    let h = Harness::new(1);
    let token = Token::default();
    let graph = host_graph(&h, Act::Host(token.clone()), false);
    let letters = Letters::new();
    assert!(graph.set_dead_letters(letters.handle()).is_ok());
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    graph.complete();
    token.fire();
    assert_eq!(letters.handled(), 0, "nothing ran on the firing thread");
    assert_eq!(graph.live(), 1, "the quantum is held");
    let worker = letters.work();
    assert_letter_on_worker(&letters, worker);
    assert_eq!(h.ran(1), [0], "no successor");
}

#[test]
fn a_retirement_that_arrived_before_the_frame_was_offered_to_a_closed_graph_reaches_the_dead_letter_handler_on_a_worker()
 {
    let h = Harness::controlled(1, |_| 0);
    h.hands[0].retire_at_once();
    let cell = Arc::new(OnceLock::<Weak<StageGraph<u64>>>::new());
    let hook = cell.clone();
    let graph = h.graph(
        &[(
            &[0],
            Act::Hook(Arc::new(move || {
                if let Some(graph) = hook.get().and_then(Weak::upgrade) {
                    graph.complete();
                }
            })),
        )],
        &[],
    );
    assert!(cell.set(Arc::downgrade(&graph)).is_ok());
    let letters = Letters::new();
    assert!(graph.set_dead_letters(letters.handle()).is_ok());
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(letters.handled(), 0, "nothing ran on the parking thread");
    assert_eq!(graph.live(), 1, "the quantum is held");
    let worker = letters.work();
    assert_letter_on_worker(&letters, worker);
}

#[test]
fn a_dead_frame_the_closed_graph_refuses_is_stranded_not_dropped_on_the_refusing_thread() {
    let h = Harness::controlled(1, |_| 0);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let letters = Letters::new();
    assert!(graph.set_dead_letters(letters.handle()).is_ok());
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    graph.complete();
    graph.kill_all_and_complete();
    let held = graph.live();
    h.hands[0].finish();
    let _ = letters.work();
    assert_eq!(
        letters.handled(),
        0,
        "the dead letter handler handled nothing"
    );
    assert!(h.retired(1).is_empty(), "nothing ended the quantum here");
    assert_eq!(graph.live(), held, "the dead frame still holds the quantum");
}

#[test]
fn a_second_dead_letter_handle_is_refused() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[], Act::Cpu)], &[]);
    let letters = Letters::new();
    assert!(graph.set_dead_letters(letters.handle()).is_ok());
    assert!(graph.set_dead_letters(letters.handle()).is_err());
}

#[test]
fn a_kill_all_makes_queued_and_parked_frames_dead_to_the_lattice() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[], Act::Cpu),
            (&[], Act::Cpu),
            (&[], Act::Cpu),
        ],
        &[(0, 1, Completion), (0, 2, Submission), (0, 3, Submission)],
    );
    let source = graph.source().unwrap();
    let _ = graph.start(1, Vec::new(), Some(0));
    assert!(run_next(&h), "stage 0 of quantum 1");
    assert_eq!(
        waiting_frames(&h),
        2,
        "both successors; the completion edge waits in the heap for its marker"
    );
    let _ = graph.start(2, Vec::new(), Some(0));
    assert_eq!(waiting_frames(&h), 1, "quantum 2's root");

    graph.kill_all_and_complete();

    assert!(
        lock(&h.delivered.0).iter().all(|f| !f.is_alive()),
        "every queued frame is dead to the lattice"
    );
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0], "no stage ran after the kill");
    assert!(h.ran(2).is_empty());
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
    assert!(source.is_complete());
}

#[test]
fn killing_one_graph_leaves_the_quanta_of_another_graph_running() {
    let h = Harness::new(1);
    let spec = [(&[][..], Act::Cpu), (&[][..], Act::Cpu)];
    let edges = [(0, 1, Submission)];
    let doomed = h.graph(&spec, &edges);
    let spared = h.graph(&spec, &edges);
    let _ = doomed.start(1, Vec::new(), Some(0));
    let _ = spared.start(2, Vec::new(), Some(0));

    doomed.kill_all_and_complete();
    h.pump();
    h.finish_lanes();
    h.pump();

    assert!(h.ran(1).is_empty(), "the killed graph ran nothing");
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(h.ran(2), [0, 1], "the other graph ran every stage");
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(spared.live(), 0);
}

/// Pumps the frames, as the workers of a lattice do: the request that runs the health check releases its frames on the
/// next visit, so one pass is not enough.
fn pump_through_the_health_check(h: &Harness) {
    for _ in 0..4 {
        h.pump();
    }
}

/// Two lanes, one stage on each: the quantum's boundary waits for one retirement on the retire lane.
fn two_lane_graph(h: &Harness) -> Arc<StageGraph<u64>> {
    h.graph(
        &[(&[0], Act::Submit), (&[1], Act::Submit)],
        &[(0, 1, Submission)],
    )
}

#[test]
fn a_boundary_retirement_that_never_arrives_waits_until_the_health_check_declares_the_timeline_dead()
 {
    let h = Harness::controlled(2, |stage| stage);
    let graph = two_lane_graph(&h);
    let source = graph.source().unwrap();
    let _ = graph.start(1, Vec::new(), Some(0));
    graph.complete_gracefully();
    h.pump();
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(
        graph.live(),
        1,
        "the retirement is the only thing left, and it never arrives"
    );
    assert!(h.retired(1).is_empty());
    assert!(!source.is_complete());
    h.fail_timeline();
    pump_through_the_health_check(&h);
    assert!(
        matches!(h.retired(1)[..], [QuantumOutcome::TimelineFailed { .. }]),
        "ended failed: {:?}",
        h.retired(1)
    );
    assert_eq!(graph.live(), 0);
    assert!(source.is_complete(), "the graceful completion finished");
}

#[test]
fn a_completion_edge_that_never_arrives_waits_until_the_health_check_declares_the_timeline_dead() {
    let h = Harness::controlled(1, |_| 0);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Completion)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(graph.live(), 1);
    h.fail_timeline();
    pump_through_the_health_check(&h);
    assert_eq!(h.ran(1), [0], "the successor of a failed edge never ran");
    assert!(matches!(
        h.retired(1)[..],
        [QuantumOutcome::TimelineFailed { .. }]
    ));
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_kill_on_a_live_timeline_holds_the_waiting_frame_until_its_retirement_or_the_declaration() {
    for dead in [false, true] {
        let h = Harness::controlled(1, |_| 0);
        let graph = h.graph(
            &[(&[0], Act::Submit), (&[0], Act::Submit)],
            &[(0, 1, Completion)],
        );
        let source = graph.source().unwrap();
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        graph.kill_all_and_complete();
        h.pump();
        h.pump();
        assert_eq!(
            graph.live(),
            1,
            "dead {dead}: the timeline may still use what the quantum holds"
        );
        assert!(h.retired(1).is_empty(), "dead {dead}");
        if dead {
            h.fail_timeline();
            pump_through_the_health_check(&h);
        } else {
            h.finish_lanes();
            h.pump();
            h.finish_lanes();
            h.pump();
        }
        assert_eq!(h.retired(1).len(), 1, "dead {dead}");
        assert_eq!(graph.live(), 0, "dead {dead}");
        assert!(source.is_complete(), "dead {dead}");
    }
}

#[test]
fn a_run_released_by_the_declaration_is_not_rearmed_for_the_next_quantum() {
    let h = Harness::controlled(1, |_| 0);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let stale = h.hands[0].slots();
    assert_eq!(stale.len(), 1);
    h.fail_timeline();
    pump_through_the_health_check(&h);
    assert_eq!(graph.live(), 0);
    let _ = graph.start(2, Vec::new(), Some(0));
    pump_through_the_health_check(&h);
    let armed = h.hands[0].slots();
    assert_eq!(
        armed.len(),
        2,
        "the second quantum armed its own retirement"
    );
    assert!(!Arc::ptr_eq(&armed[0], &armed[1]), "on a fresh slot");
    h.finish_lanes();
    assert!(
        stale[0].arrived(),
        "the stale callback arrived late, in the slot it was armed with"
    );
    assert_eq!(h.retired(2).len(), 1);
}

#[test]
fn a_retirement_that_arrives_retires_each_quantum_once() {
    let h = Harness::controlled(1, |_| 0);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    let _ = graph.start(1, Vec::new(), Some(0));
    let _ = graph.start(2, Vec::new(), Some(0));
    pump_through_the_health_check(&h);
    assert_eq!(graph.live(), 2, "both wait for their retirement");
    h.finish_lanes();
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

/// Starts a one-stage quantum `q` with `hash` on `graph`, runs it out and says the lane its root ran on.
fn root_lane(h: &Harness, graph: &StageGraph<u64>, q: u64, hash: u64) -> u16 {
    let _ = graph.start(q, Vec::new(), Some(hash));
    h.pump();
    h.finish_lanes();
    h.pump();
    h.ran_with(q, 0).unwrap().0.unwrap()
}

/// The first hash the split puts on compute lane `index` of `count`.
fn first_hash_of(index: u128, count: u128) -> u64 {
    ((index << 64).div_ceil(count)) as u64
}

#[test]
fn quanta_started_with_one_hash_put_their_roots_on_one_lane() {
    let h = Harness::new(4);
    let graph = h.graph(&[(&[0, 1, 2, 3], Act::Submit)], &[]);
    let hash = 1 << 63;
    for q in 1..=8 {
        assert_eq!(root_lane(&h, &graph, q, hash), 2, "quantum {q}");
    }
    assert_ne!(root_lane(&h, &graph, 9, 0), 2, "another hash, another lane");
}

#[test]
fn the_hashes_at_each_compute_lane_boundary_root_on_that_lane() {
    let h = Harness::new(4).with_reserved(&[1]);
    let graph = h.graph(&[(&[0, 1, 2, 3], Act::Submit)], &[]);
    let compute = [0u16, 2, 3];
    let mut q = 0;
    for (index, &lane) in compute.iter().enumerate() {
        let first = first_hash_of(index as u128, 3);
        q += 1;
        assert_eq!(
            root_lane(&h, &graph, q, first),
            lane,
            "first hash of {index}"
        );
        if index > 0 {
            q += 1;
            assert_eq!(
                root_lane(&h, &graph, q, first - 1),
                compute[index - 1],
                "the hash before it"
            );
        }
    }
    assert_eq!(root_lane(&h, &graph, 100, u64::MAX), 3, "the last hash");
}

#[test]
fn a_reserved_lane_is_never_a_root_for_any_hash() {
    let h = Harness::new(4).with_reserved(&[1, 3]);
    let graph = h.graph(&[(&[0, 1, 2, 3], Act::Submit)], &[]);
    let mut hashes = vec![0, 1, u64::MAX - 1, u64::MAX];
    hashes.extend((0..32u128).map(|i| first_hash_of(i, 32)));
    hashes.extend((0..32u128).map(|i| first_hash_of(i, 32).wrapping_sub(1)));
    for (q, hash) in hashes.into_iter().enumerate() {
        let lane = root_lane(&h, &graph, q as u64, hash);
        assert!([0, 2].contains(&lane), "hash {hash} rooted on lane {lane}");
    }
}

fn refusal(h: &Harness, reserved: &[u16]) -> Option<GraphError> {
    let mut spec = stage_specs(1);
    spec.set_reserved_lanes(&reserved.iter().map(|&l| LaneId(l)).collect::<Vec<_>>());
    let stage = Recording {
        ran: Arc::default(),
        after: None,
    };
    let built = StageGraph::<u64>::new_unattached(
        spec,
        vec![Arc::new(stage)],
        h.runtime.clone(),
        |_, _| {},
    );
    built.err()
}

#[test]
fn a_reserved_list_naming_a_missing_lane_is_refused_at_build() {
    let h = Harness::new(2);
    assert!(matches!(refusal(&h, &[0, 2]), Some(GraphError::Lanes(_))));
}

#[test]
fn a_reserved_list_covering_every_lane_is_refused_at_build() {
    let h = Harness::new(2);
    assert!(matches!(refusal(&h, &[0, 1]), Some(GraphError::Lanes(_))));
    assert!(refusal(&h, &[1]).is_none(), "one compute lane is enough");
}

#[test]
fn a_stage_continues_its_predecessors_lane_when_it_may_run_there() {
    let h = Harness::new(4);
    let graph = h.graph(
        &[(&[2], Act::Submit), (&[1, 2], Act::Submit)],
        &[(0, 1, Submission)],
    );
    for q in 1..=10 {
        let _ = graph.start(q, Vec::new(), Some(0));
        h.pump();
        h.finish_lanes();
        h.pump();
        assert_eq!(h.ran_with(q, 1).unwrap().0, Some(2), "quantum {q}");
    }
}

#[test]
fn a_random_placement_picks_only_allowed_lanes() {
    let h = Harness::new(4);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[1, 2, 3], Act::Submit)],
        &[(0, 1, Submission)],
    );
    for q in 1..=if cfg!(miri) { 10 } else { 100 } {
        let _ = graph.start(q, Vec::new(), Some(0));
        h.pump();
        h.finish_lanes();
        h.pump();
        let lane = h.ran_with(q, 1).unwrap().0.unwrap();
        assert!([1, 2, 3].contains(&lane), "quantum {q} ran on lane {lane}");
    }
}

#[test]
fn a_fixed_placement_is_a_function_of_the_stage_and_overrides_the_continued_lane() {
    let h = Harness::fixed(4, |stage| stage);
    let graph = h.graph(
        &[
            (&[1, 2, 3], Act::Submit),
            (&[1, 2, 3], Act::Submit),
            (&[1, 2, 3], Act::Submit),
            (&[1, 2, 3], Act::Submit),
        ],
        &[(0, 1, Submission), (1, 2, Submission), (2, 3, Submission)],
    );
    for q in 1..=3 {
        let _ = graph.start(q, Vec::new(), Some(q * 977));
        h.pump();
        h.finish_lanes();
        h.pump();
        let lanes: Vec<_> = (0..4)
            .map(|s| h.ran_with(q, s).unwrap().0.unwrap())
            .collect();
        assert_eq!(lanes, [1, 2, 3, 1], "quantum {q}");
    }
}

#[test]
fn a_single_allowed_lane_is_taken_whatever_the_placement() {
    let h = Harness::fixed(4, |_| 7);
    let graph = h.graph(&[(&[3], Act::Submit)], &[]);
    assert_eq!(root_lane(&h, &graph, 1, 0), 3);
}

#[test]
fn a_successor_on_the_same_lane_stranded_by_a_forced_complete_keeps_the_run_while_lane_work_is_unreached()
 {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Submission)],
    );
    let core = Arc::downgrade(&graph.core);
    let _ = graph.start(1, Vec::new(), Some(0));
    run_frame(h.next_frame().expect("stage 0's frame"));
    assert_eq!(h.ran(1), [0]);
    graph.complete();
    drop(graph);
    assert_eq!(core.strong_count(), 1, "stage 0's lane work is not reached");
}

#[test]
fn a_cpu_successor_stranded_by_a_forced_complete_keeps_the_run_while_lane_work_is_unreached() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[], Act::Cpu)],
        &[(0, 1, Submission)],
    );
    let core = Arc::downgrade(&graph.core);
    let _ = graph.start(1, Vec::new(), Some(0));
    run_frame(h.next_frame().expect("stage 0's frame"));
    assert_eq!(h.ran(1), [0]);
    graph.complete();
    drop(graph);
    assert_eq!(core.strong_count(), 1, "stage 0's lane work is not reached");
}

#[test]
fn a_successor_stranded_once_the_lane_work_is_reached_frees_the_run() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[], Act::Cpu)],
        &[(0, 1, Submission)],
    );
    let core = Arc::downgrade(&graph.core);
    let _ = graph.start(1, Vec::new(), Some(0));
    run_frame(h.next_frame().expect("stage 0's frame"));
    h.hands[0].reach(u64::MAX);
    graph.complete();
    drop(graph);
    assert_eq!(core.strong_count(), 0, "no lane work is outstanding");
}

#[test]
fn a_successor_the_completed_graph_refuses_is_leaked_not_dropped() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[], Act::Cpu), (&[], Act::Cpu)], &[(0, 1, Submission)]);
    let core = Arc::downgrade(&graph.core);
    let _ = graph.start(1, Vec::new(), Some(0));
    let frame = h.next_frame().expect("stage 0's frame");
    graph.complete();
    run_frame(frame);
    drop(graph);
    assert_eq!(h.ran(1), [0], "only stage 0 ran");
    assert_eq!(
        core.strong_count(),
        1,
        "the refused frame was set aside, not dropped"
    );
}

#[test]
fn per_run_kill_stops_only_the_killed_quantum_and_leaves_siblings_and_graph_running() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[], Act::Cpu), (&[], Act::Cpu), (&[], Act::Cpu)],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let kill_q1 = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), kill_q1.clone())
        .unwrap();
    let _ = graph.start(2, Vec::new(), Some(0)).unwrap();

    // Run q1's first stage only, then flip q1's kill switch before stage 1 runs.
    assert!(run_next(&h));
    assert_eq!(h.ran(1), [0]);
    kill_q1.store(true, Ordering::Release);

    h.pump();
    assert_eq!(h.ran(1), [0], "stages 1 and 2 skipped for killed quantum");
    assert_eq!(h.abandoned(1), [1, 2]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(h.ran(2), [0, 1, 2], "sibling quantum runs every stage");
    assert!(h.abandoned(2).is_empty());
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert!(
        !graph.is_complete(),
        "graph remains open after per-run kill"
    );

    // The graph still accepts new starts after a per-run kill.
    let kill_q3 = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(3, Vec::new(), Some(0), kill_q3)
        .unwrap();
    h.pump();
    assert_eq!(h.ran(3), [0, 1, 2]);
    assert_eq!(h.retired(3), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

struct RetryStage {
    runs: Arc<Mutex<Vec<u64>>>,
    abandoned: Arc<Mutex<Vec<u64>>>,
}

impl Stage<u64> for RetryStage {
    fn run(&self, quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        lock(&self.runs).push(*quantum);
        Err(StageError::Retry)
    }

    fn abandoned(&self, quantum: &u64, _home: Option<&dyn crate::Timeline>) {
        lock(&self.abandoned).push(*quantum);
    }
}

#[test]
fn per_run_kill_while_parked_on_retry_does_not_rerun_stage_and_retires_killed() {
    let h = Harness::new(1);
    let clock = StepClock::new();
    let runtime = step_clock_runtime(&h, &clock);
    let retries = runtime.retries.clone();
    let runs = Arc::new(Mutex::new(Vec::new()));
    let abandoned = Arc::new(Mutex::new(Vec::new()));
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();

    let graph = StageGraph::new_unattached(
        stage_specs(1),
        vec![Arc::new(RetryStage {
            runs: runs.clone(),
            abandoned: abandoned.clone(),
        }) as Arc<dyn Stage<u64>>],
        runtime,
        move |q, outcome| lock(&log).push((q, outcome)),
    )
    .unwrap();
    let source = graph.source().unwrap();
    let kill = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), kill.clone())
        .unwrap();

    // First dispatch answers StageError::Retry and offers the retry frame back to the source.
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    // A second visit pulls the retry frame from incoming and parks it in Deferred (frozen clock).
    assert!(
        take_waiting(std::slice::from_ref(&source))[0].is_empty(),
        "retry frame must park in Deferred with frozen StepClock"
    );
    assert_eq!(*lock(&runs), [1]);
    assert_eq!(retries.retries(), 1);
    assert_eq!(retries.progress(), 0);
    assert_eq!(retries.backstops(), 0);
    assert_eq!(graph.live(), 1);

    // Per-run kill releases the parked retry frame without lane progress or backstop.
    kill.store(true, Ordering::Release);
    loop {
        let frames: Vec<_> = take_waiting(std::slice::from_ref(&source))
            .into_iter()
            .flatten()
            .collect();
        if frames.is_empty() {
            break;
        }
        for frame in frames {
            run_frame(frame);
        }
    }
    assert_eq!(
        *lock(&runs),
        [1],
        "stage must not run again after per-run kill"
    );
    assert_eq!(retries.progress(), 0);
    assert_eq!(retries.backstops(), 0);
    assert_eq!(*lock(&abandoned), [1]);
    assert_eq!(*lock(&retired), [(1, QuantumOutcome::Killed)]);
    assert_eq!(graph.live(), 0);
}

struct RetryAtStage {
    clock: Clock,
    delay: Duration,
    runs: Arc<AtomicUsize>,
    abandoned: Arc<AtomicUsize>,
}

impl Stage<u64> for RetryAtStage {
    fn run(&self, _quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        self.runs.fetch_add(1, Ordering::Relaxed);
        Err(StageError::RetryAt(self.clock.now() + self.delay))
    }

    fn abandoned(&self, _quantum: &u64, _home: Option<&dyn crate::Timeline>) {
        self.abandoned.fetch_add(1, Ordering::Relaxed);
    }
}

fn step_clock_runtime(h: &Harness, clock: &Arc<StepClock>) -> GraphRuntime {
    GraphRuntime {
        lanes: h.runtime.lanes.clone(),
        clock: Clock::stepped(clock.clone()),
        retries: Arc::default(),
        retry_backstop: DEFAULT_RETRY_BACKSTOP,
    }
}

#[test]
fn per_run_kill_while_parked_on_retry_at_does_not_rerun_stage_and_retires_killed() {
    let h = Harness::new(1);
    let clock = StepClock::new();
    let runtime = step_clock_runtime(&h, &clock);
    let runs = Arc::new(AtomicUsize::new(0));
    let abandoned = Arc::new(AtomicUsize::new(0));
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();

    let graph = StageGraph::new_unattached(
        stage_specs(1),
        vec![Arc::new(RetryAtStage {
            clock: runtime.clock.clone(),
            delay: Duration::from_secs(60),
            runs: runs.clone(),
            abandoned: abandoned.clone(),
        }) as Arc<dyn Stage<u64>>],
        runtime,
        move |q, outcome| lock(&log).push((q, outcome)),
    )
    .unwrap();
    let source = graph.source().unwrap();
    let kill = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), kill.clone())
        .unwrap();

    // First dispatch parks the stage on its 60s deadline.
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    assert_eq!(runs.load(Ordering::Relaxed), 1);
    assert!(take_waiting(std::slice::from_ref(&source))[0].is_empty());
    assert_eq!(graph.live(), 1);

    // Flipping the per-run switch releases the parked frame without advancing the clock.
    kill.store(true, Ordering::Release);
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    assert_eq!(runs.load(Ordering::Relaxed), 1, "stage must not re-run");
    assert_eq!(abandoned.load(Ordering::Relaxed), 1);
    assert_eq!(*lock(&retired), [(1, QuantumOutcome::Killed)]);
    assert_eq!(graph.live(), 0);
}

struct HoldInRunStage {
    gates: Arc<Mutex<Vec<Gate>>>,
    runs: Arc<AtomicUsize>,
    abandoned: Arc<AtomicUsize>,
}

impl Stage<u64> for HoldInRunStage {
    fn run(&self, _quantum: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        self.runs.fetch_add(1, Ordering::Relaxed);
        lock(&self.gates).push(cx.hold());
        Err(StageError::Held)
    }

    fn abandoned(&self, _quantum: &u64, _home: Option<&dyn crate::Timeline>) {
        self.abandoned.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn per_run_kill_while_parked_on_gate_retires_killed_without_running_stage() {
    // 1. Held in pass_gate, released after per-run kill, or failed after per-run kill.
    let h = Harness::new(1);
    let gates = Arc::new(Mutex::new(Vec::new()));
    let graph = h.gated_graph(&[(&[], Act::Cpu)], &[], &[GateAct::Hold(gates.clone())]);
    let kill_release = Arc::new(AtomicBool::new(false));
    let kill_fail = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), kill_release.clone())
        .unwrap();
    let _ = graph
        .start_with_kill_switch(2, Vec::new(), Some(0), kill_fail.clone())
        .unwrap();
    assert_eq!(lock(&gates).len(), 2);

    kill_release.store(true, Ordering::Release);
    kill_fail.store(true, Ordering::Release);
    let g2 = lock(&gates).pop().unwrap();
    let g1 = lock(&gates).pop().unwrap();
    g1.release();
    g2.fail(StageError::Corrupt("late failure".into()));

    h.pump();
    assert!(
        h.ran(1).is_empty(),
        "released gate must not run killed stage"
    );
    assert_eq!(h.abandoned(1), [0]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert!(h.ran(2).is_empty());
    assert_eq!(h.abandoned(2), [0]);
    assert_eq!(
        h.retired(2),
        [QuantumOutcome::Killed],
        "per-run kill takes precedence over gate fail after kill"
    );
    assert_eq!(graph.live(), 0);

    // 2. Held in Stage::run via StageCx::hold, released after per-run kill.
    let run_gates = Arc::new(Mutex::new(Vec::new()));
    let runs = Arc::new(AtomicUsize::new(0));
    let abandoned = Arc::new(AtomicUsize::new(0));
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let g = StageGraph::new_unattached(
        stage_specs(1),
        vec![Arc::new(HoldInRunStage {
            gates: run_gates.clone(),
            runs: runs.clone(),
            abandoned: abandoned.clone(),
        }) as Arc<dyn Stage<u64>>],
        h.runtime.clone(),
        move |q, outcome| lock(&log).push((q, outcome)),
    )
    .unwrap();
    let source = g.source().unwrap();
    let kill_run_gate = Arc::new(AtomicBool::new(false));
    let _ = g
        .start_with_kill_switch(3, Vec::new(), Some(0), kill_run_gate.clone())
        .unwrap();
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    assert_eq!(runs.load(Ordering::Relaxed), 1);
    assert_eq!(lock(&run_gates).len(), 1);
    assert_eq!(g.live(), 1);

    kill_run_gate.store(true, Ordering::Release);
    lock(&run_gates).pop().unwrap().release();
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    assert_eq!(
        runs.load(Ordering::Relaxed),
        1,
        "stage must not run a second time"
    );
    assert_eq!(abandoned.load(Ordering::Relaxed), 1);
    assert_eq!(*lock(&retired), [(3, QuantumOutcome::Killed)]);
    assert_eq!(g.live(), 0);
}

#[test]
fn per_run_kill_while_parked_on_completion_marker_holds_timeline_work_before_abandoned() {
    let h = Harness::controlled(1, |_| 0);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Completion)],
    );
    let kill = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), kill.clone())
        .unwrap();
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(graph.live(), 1);

    // Kill while parked on stage 0's completion marker: stage 1 must not run, and abandoned
    // must wait until lane 0 finishes stage 0's submitted work.
    kill.store(true, Ordering::Release);
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert!(
        h.abandoned(1).is_empty(),
        "abandoned must wait for stage 0's timeline work"
    );
    assert!(h.retired(1).is_empty());
    assert_eq!(graph.live(), 1);

    // Complete stage 0's work, then the quantum's retirement.
    h.finish_lanes();
    h.pump();
    assert_eq!(h.abandoned(1), [1]);
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn per_run_kill_while_parked_on_host_completion_holds_host_and_timeline_work_before_abandoned() {
    let h = Harness::new(1);
    let token = Token::default();
    let graph = h.graph(
        &[(&[0], Act::Host(token.clone())), (&[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let kill = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), kill.clone())
        .unwrap();
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(graph.live(), 1);

    // Kill while stage 0's completion is parked on both its marker and its host completion.
    kill.store(true, Ordering::Release);
    h.pump();
    assert!(h.abandoned(1).is_empty());
    assert!(h.retired(1).is_empty());
    assert_eq!(graph.live(), 1);

    // Firing the host work alone must still hold the quantum until lane 0's marker is reached.
    token.fire();
    h.pump();
    assert!(
        h.abandoned(1).is_empty(),
        "abandoned must still wait for lane 0's marker"
    );
    assert!(h.retired(1).is_empty());
    assert_eq!(graph.live(), 1);

    // Reaching lane 0's marker allows quiesce, abandoned, and retirement as Killed.
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0], "completion successor never ran");
    assert_eq!(h.abandoned(1), [1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn kill_all_and_complete_kills_queued_retry_and_retry_at_per_run_quanta_without_mutating_switch() {
    // 1. Queued stage and parked Retry (frozen StepClock).
    let h = Harness::new(1);
    let clock = StepClock::new();
    let runtime = step_clock_runtime(&h, &clock);
    let retries = runtime.retries.clone();
    let runs = Arc::new(Mutex::new(Vec::new()));
    let abandoned = Arc::new(Mutex::new(Vec::new()));
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let graph = StageGraph::new_unattached(
        stage_specs(1),
        vec![Arc::new(RetryStage {
            runs: runs.clone(),
            abandoned: abandoned.clone(),
        }) as Arc<dyn Stage<u64>>],
        runtime,
        move |q, outcome| lock(&log).push((q, outcome)),
    )
    .unwrap();
    let source = graph.source().unwrap();
    let sw_retry = Arc::new(AtomicBool::new(false));
    let sw_queued = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), sw_retry.clone())
        .unwrap();
    // Run q1 once so it answers StageError::Retry, then pull once so it parks in Deferred.
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    assert!(
        take_waiting(std::slice::from_ref(&source))[0].is_empty(),
        "q1 retry frame must park in Deferred with frozen StepClock"
    );
    assert_eq!(*lock(&runs), [1]);
    assert_eq!(retries.retries(), 1);
    // Start q2 so its root sits queued in incoming, never executed.
    let _ = graph
        .start_with_kill_switch(2, Vec::new(), Some(0), sw_queued.clone())
        .unwrap();

    graph.kill_all_and_complete();
    assert!(
        !sw_retry.load(Ordering::Acquire),
        "kill_all_and_complete must never mutate caller kill_switch"
    );
    assert!(
        !sw_queued.load(Ordering::Acquire),
        "kill_all_and_complete must never mutate caller kill_switch"
    );

    loop {
        let frames: Vec<_> = take_waiting(std::slice::from_ref(&source))
            .into_iter()
            .flatten()
            .collect();
        if frames.is_empty() {
            break;
        }
        for frame in frames {
            run_frame(frame);
        }
    }
    // One empty visit completes the gracefully-closing source.
    assert!(take_waiting(std::slice::from_ref(&source))[0].is_empty());
    assert_eq!(
        *lock(&runs),
        [1],
        "retried stage must not re-run and queued stage must not run"
    );
    assert_eq!(retries.progress(), 0);
    assert_eq!(retries.backstops(), 0);
    let mut abandoned_ids = lock(&abandoned).clone();
    abandoned_ids.sort_unstable();
    assert_eq!(abandoned_ids, [1, 2]);
    let mut retired_list = lock(&retired).clone();
    retired_list.sort_by_key(|(q, _)| *q);
    assert_eq!(
        retired_list,
        [(1, QuantumOutcome::Killed), (2, QuantumOutcome::Killed)]
    );
    assert_eq!(graph.live(), 0);
    assert!(graph.is_complete());
    assert!(!sw_retry.load(Ordering::Acquire));
    assert!(!sw_queued.load(Ordering::Acquire));

    // 2. Parked RetryAt (frozen StepClock).
    let clock = StepClock::new();
    let runtime = step_clock_runtime(&h, &clock);
    let runs = Arc::new(AtomicUsize::new(0));
    let abandoned = Arc::new(AtomicUsize::new(0));
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let g = StageGraph::new_unattached(
        stage_specs(1),
        vec![Arc::new(RetryAtStage {
            clock: runtime.clock.clone(),
            delay: Duration::from_secs(60),
            runs: runs.clone(),
            abandoned: abandoned.clone(),
        }) as Arc<dyn Stage<u64>>],
        runtime,
        move |q, outcome| lock(&log).push((q, outcome)),
    )
    .unwrap();
    let source = g.source().unwrap();
    let sw_retry_at = Arc::new(AtomicBool::new(false));
    let _ = g
        .start_with_kill_switch(3, Vec::new(), Some(0), sw_retry_at.clone())
        .unwrap();
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    assert!(
        take_waiting(std::slice::from_ref(&source))[0].is_empty(),
        "RetryAt frame must park in Deferred before kill_all_and_complete"
    );
    assert_eq!(runs.load(Ordering::Relaxed), 1);

    g.kill_all_and_complete();
    assert!(!sw_retry_at.load(Ordering::Acquire));
    loop {
        let frames: Vec<_> = take_waiting(std::slice::from_ref(&source))
            .into_iter()
            .flatten()
            .collect();
        if frames.is_empty() {
            break;
        }
        for frame in frames {
            run_frame(frame);
        }
    }
    assert!(take_waiting(std::slice::from_ref(&source))[0].is_empty());
    assert_eq!(
        runs.load(Ordering::Relaxed),
        1,
        "RetryAt stage must not re-run"
    );
    assert_eq!(abandoned.load(Ordering::Relaxed), 1);
    assert_eq!(*lock(&retired), [(3, QuantumOutcome::Killed)]);
    assert_eq!(g.live(), 0);
    assert!(g.is_complete());
    assert!(!sw_retry_at.load(Ordering::Acquire));
}

#[test]
fn kill_all_and_complete_kills_per_run_quanta_parked_on_marker_and_host_without_mutating_switch() {
    // Case A: Parked Completed marker, parked Completed host, and parked Completed marker+host.
    let h = Harness::new(1);
    let token_host_only = Token::default();
    let token_marker_and_host = Token::default();
    let g_marker = h.graph(
        &[(&[0], Act::Submit), (&[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let g_host = h.graph(
        &[(&[], Act::Host(token_host_only.clone())), (&[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let g_both = h.graph(
        &[
            (&[0], Act::Host(token_marker_and_host.clone())),
            (&[], Act::Cpu),
        ],
        &[(0, 1, Completion)],
    );

    let sw_marker = Arc::new(AtomicBool::new(false));
    let sw_host = Arc::new(AtomicBool::new(false));
    let sw_both = Arc::new(AtomicBool::new(false));
    let _ = g_marker
        .start_with_kill_switch(1, Vec::new(), Some(0), sw_marker.clone())
        .unwrap();
    let _ = g_host
        .start_with_kill_switch(2, Vec::new(), Some(0), sw_host.clone())
        .unwrap();
    let _ = g_both
        .start_with_kill_switch(3, Vec::new(), Some(0), sw_both.clone())
        .unwrap();
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(h.ran(2), [0]);
    assert_eq!(h.ran(3), [0]);

    // Kill all three graphs while every caller switch stays false.
    g_marker.kill_all_and_complete();
    g_host.kill_all_and_complete();
    g_both.kill_all_and_complete();
    h.pump();

    // Every quantum must stay live while its timeline or host work is still in flight.
    assert_eq!(g_marker.live(), 1);
    assert_eq!(g_host.live(), 1);
    assert_eq!(g_both.live(), 1);
    assert!(h.abandoned(1).is_empty());
    assert!(h.abandoned(2).is_empty());
    assert!(h.abandoned(3).is_empty());

    // Fire host completions: g_host can retire now; g_both still waits for lane 0.
    token_host_only.fire();
    token_marker_and_host.fire();
    h.pump();
    assert_eq!(h.ran(2), [0], "host completion successor skipped");
    assert_eq!(h.abandoned(2), [1]);
    assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
    assert_eq!(g_host.live(), 0);
    assert_eq!(g_both.live(), 1, "g_both still waits for lane 0 marker");
    assert_eq!(g_marker.live(), 1);

    // Finish lane 0: g_marker and g_both retire as Killed; every caller switch stays false.
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(h.abandoned(1), [1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(h.ran(3), [0]);
    assert_eq!(h.abandoned(3), [1]);
    assert_eq!(h.retired(3), [QuantumOutcome::Killed]);
    assert_eq!(g_marker.live(), 0);
    assert_eq!(g_both.live(), 0);
    assert!(!sw_marker.load(Ordering::Acquire));
    assert!(!sw_host.load(Ordering::Acquire));
    assert!(!sw_both.load(Ordering::Acquire));

    // Case B: stage.run submits a marker right before kill_all_and_complete fires (in-run race).
    let killer = Arc::new(OnceLock::<Weak<StageGraph<u64>>>::new());
    let killer_hook = killer.clone();
    let g_race = h.graph(
        &[
            (
                &[0],
                Act::Hook(Arc::new(move || {
                    if let Some(g) = killer_hook.get().and_then(Weak::upgrade) {
                        g.kill_all_and_complete();
                    }
                })),
            ),
            (&[], Act::Cpu),
        ],
        &[(0, 1, Completion)],
    );
    let _ = killer.set(Arc::downgrade(&g_race));
    let sw_race = Arc::new(AtomicBool::new(false));
    let _ = g_race
        .start_with_kill_switch(4, Vec::new(), Some(0), sw_race.clone())
        .unwrap();
    h.pump();
    assert_eq!(h.ran(4), [0]);
    assert_eq!(
        g_race.live(),
        1,
        "marker submitted before kill must still hold the quantum"
    );
    assert!(h.abandoned(4).is_empty());
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(4), [0]);
    assert_eq!(h.abandoned(4), [1]);
    assert_eq!(h.retired(4), [QuantumOutcome::Killed]);
    assert_eq!(g_race.live(), 0);
    assert!(!sw_race.load(Ordering::Acquire));
}

#[test]
fn kill_all_and_complete_kills_per_run_quantum_parked_on_external_marker_without_mutating_switch() {
    let h = Harness::new(1);
    let upstream = h.graph(&[(&[0], Act::Submit)], &[]);
    let downstream = h.graph(&[(&[], Act::Cpu)], &[]);

    let up_ref = upstream.start(1, Vec::new(), Some(0)).unwrap();
    let sw_down = Arc::new(AtomicBool::new(false));
    let _ = downstream
        .start_with_kill_switch(
            2,
            [ExternalEdge {
                from: up_ref.clone(),
                from_stage: StageId(0),
                to_stage: StageId(0),
                kind: Completion,
            }],
            Some(0),
            sw_down.clone(),
        )
        .unwrap();
    drop(up_ref);

    // Upstream stage 0 submits marker 1; downstream parks a Kind::External frame on marker 1.
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert!(h.ran(2).is_empty());
    assert_eq!(downstream.live(), 1);

    // Killing downstream's graph releases its parked External frame without waiting for marker 1
    // (so downstream quiesces and runs Stage::abandoned right away) and leaves sw_down untouched.
    downstream.kill_all_and_complete();
    assert!(!sw_down.load(Ordering::Acquire));
    h.pump();
    assert!(h.ran(2).is_empty(), "downstream stage never ran");
    assert_eq!(
        h.abandoned(2),
        [0],
        "External marker frame was released immediately so abandoned ran before lane 0 finished"
    );
    assert!(!sw_down.load(Ordering::Acquire));

    // Once lane 0 reaches marker 1, upstream completes and downstream's boundary (covering the
    // taken-over external wait) retires as Killed.
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
    assert_eq!(upstream.live(), 0);
    assert_eq!(downstream.live(), 0);
    assert!(downstream.is_complete());
    assert!(!sw_down.load(Ordering::Acquire));
}

#[test]
fn already_set_kill_switch_skips_pass_gate_and_run_and_retires_killed_after_ref_drop() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[], Act::Cpu), (&[], Act::Cpu), (&[], Act::Cpu)],
        &[(0, 2, Submission), (1, 2, Submission)],
    );
    let kill = Arc::new(AtomicBool::new(true));
    let qref = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), kill.clone())
        .unwrap();

    let gated: Vec<usize> = h
        .events()
        .into_iter()
        .filter_map(|e| match e {
            Event::Gated { q: 1, stage } => Some(stage),
            _ => None,
        })
        .collect();
    assert!(
        gated.is_empty(),
        "pass_gate must never run when already killed"
    );
    assert!(
        h.ran(1).is_empty(),
        "stage.run must never run when already killed"
    );
    assert_eq!(h.abandoned(1), [0, 1, 2]);
    assert!(
        h.retired(1).is_empty(),
        "held QuantumRef keeps retirement pending"
    );
    assert_eq!(graph.live(), 1);

    drop(qref);
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
    assert!(kill.load(Ordering::Acquire));

    // Zero-stage graph started with an already-set kill_switch also retires Killed.
    let retired_empty = Arc::new(Mutex::new(Vec::new()));
    let log_empty = retired_empty.clone();
    let empty_graph = StageGraph::new_unattached(
        StageGraphSpec::new(),
        Vec::new(),
        h.runtime.clone(),
        move |q, outcome| lock(&log_empty).push((q, outcome)),
    )
    .unwrap();
    let source = empty_graph.source().unwrap();
    let empty_kill = Arc::new(AtomicBool::new(true));
    let empty_ref = empty_graph
        .start_with_kill_switch(7, Vec::new(), Some(0), empty_kill)
        .unwrap();
    drop(empty_ref);
    for frame in take_waiting(std::slice::from_ref(&source))
        .into_iter()
        .flatten()
    {
        run_frame(frame);
    }
    assert_eq!(*lock(&retired_empty), [(7, QuantumOutcome::Killed)]);
    assert_eq!(empty_graph.live(), 0);

    // Edge-only start (every root has an incoming ExternalEdge, so roots == 0 and edges > 0)
    // with an already-set kill_switch skips pass_gate and stage.run, holds abandoned until the
    // external edge arrives, and retires Killed once its QuantumRef drops.
    let up = h.graph(&[(&[], Act::Cpu)], &[]);
    let down = h.graph(&[(&[], Act::Cpu)], &[]);
    let up_ref = up.start(10, Vec::new(), Some(0)).unwrap();
    let down_kill = Arc::new(AtomicBool::new(true));
    let down_ref = down
        .start_with_kill_switch(
            11,
            [ExternalEdge {
                from: up_ref.clone(),
                from_stage: StageId(0),
                to_stage: StageId(0),
                kind: Submission,
            }],
            Some(0),
            down_kill.clone(),
        )
        .unwrap();
    drop(up_ref);
    assert!(
        h.abandoned(11).is_empty(),
        "abandoned must wait for incoming external edge even when already killed at start"
    );
    assert_eq!(down.live(), 1);

    // Run upstream so the external edge arrives at q11.
    h.pump();
    let gated_down: Vec<usize> = h
        .events()
        .into_iter()
        .filter_map(|e| match e {
            Event::Gated { q: 11, stage } => Some(stage),
            _ => None,
        })
        .collect();
    assert!(
        gated_down.is_empty(),
        "pass_gate must never run on edge-only already-killed quantum"
    );
    assert!(
        h.ran(11).is_empty(),
        "stage.run must never run on edge-only already-killed quantum"
    );
    assert_eq!(h.abandoned(11), [0]);
    assert!(
        h.retired(11).is_empty(),
        "held QuantumRef delays retirement"
    );
    assert_eq!(down.live(), 1);

    drop(down_ref);
    h.pump();
    assert_eq!(h.retired(11), [QuantumOutcome::Killed]);
    assert_eq!(down.live(), 0);
    assert_eq!(h.retired(10), [QuantumOutcome::Completed]);
    assert_eq!(up.live(), 0);
    assert!(down_kill.load(Ordering::Acquire));
}

#[test]
fn start_with_kill_switch_refuses_unknown_stage_and_closed_graph_without_mutating_switch() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[], Act::Cpu)], &[]);
    let live_ref = graph.start(1, Vec::new(), Some(0)).unwrap();

    // Unknown to_stage returns StartError untouched and leaves kill_switch unchanged.
    for initial in [false, true] {
        let kill = Arc::new(AtomicBool::new(initial));
        let err = graph
            .start_with_kill_switch(
                10,
                [ExternalEdge {
                    from: live_ref.clone(),
                    from_stage: StageId(0),
                    to_stage: StageId(9),
                    kind: Submission,
                }],
                Some(0),
                kill.clone(),
            )
            .unwrap_err();
        assert_eq!(err.quantum, 10);
        assert_eq!(err.error, GraphError::UnknownStage(StageId(9)));
        assert_eq!(kill.load(Ordering::Acquire), initial);
        assert_eq!(Arc::strong_count(&kill), 1);
    }

    // Unknown from_stage returns StartError untouched and leaves kill_switch unchanged.
    let kill = Arc::new(AtomicBool::new(false));
    let err = graph
        .start_with_kill_switch(
            11,
            [ExternalEdge {
                from: live_ref.clone(),
                from_stage: StageId(5),
                to_stage: StageId(0),
                kind: Submission,
            }],
            Some(0),
            kill.clone(),
        )
        .unwrap_err();
    assert_eq!(err.quantum, 11);
    assert_eq!(err.error, GraphError::UnknownStage(StageId(5)));
    assert!(!kill.load(Ordering::Acquire));
    assert_eq!(Arc::strong_count(&kill), 1);

    // Closed graph (complete_gracefully) refuses without mutating kill_switch.
    drop(live_ref);
    h.pump();
    assert_eq!(graph.live(), 0);
    graph.complete_gracefully();
    let closed_kill = Arc::new(AtomicBool::new(false));
    let err = graph
        .start_with_kill_switch(12, Vec::new(), Some(0), closed_kill.clone())
        .unwrap_err();
    assert_eq!(err.quantum, 12);
    assert_eq!(err.error, GraphError::Closed);
    assert!(!closed_kill.load(Ordering::Acquire));
    assert_eq!(Arc::strong_count(&closed_kill), 1);
    assert_eq!(graph.live(), 0);
}

#[test]
fn per_run_kill_of_upstream_delivers_frontier_markers_to_live_downstream() {
    for kind in [Submission, Completion] {
        let h = Harness::fixed(2, |stage| stage);
        let up = h.graph(
            &[(&[0], Act::Submit), (&[0], Act::Submit)],
            &[(0, 1, Submission)],
        );
        let down = h.graph(&[(&[1], Act::Submit)], &[]);

        let kill_up = Arc::new(AtomicBool::new(false));
        let up_ref = up
            .start_with_kill_switch(1, Vec::new(), Some(0), kill_up.clone())
            .unwrap();
        let _ = down
            .start(
                2,
                [ExternalEdge {
                    from: up_ref.clone(),
                    from_stage: StageId(1),
                    to_stage: StageId(0),
                    kind,
                }],
                Some(0),
            )
            .unwrap();
        drop(up_ref);

        // Run upstream stage 0 (submits marker 1 on lane 0), then per-run kill upstream.
        assert!(run_next(&h));
        assert_eq!(h.ran(1), [0]);
        kill_up.store(true, Ordering::Release);

        // Upstream waits for lane 0's marker 1 before quiescing and sweeping its waiters.
        h.pump();
        assert_eq!(h.ran(1), [0]);
        assert!(h.ran(2).is_empty());

        // Reaching lane 0's marker 1 lets upstream quiesce and deliver frontier [lane 0: 1].
        h.hands[0].finish();
        h.pump();
        assert_eq!(h.abandoned(1), [1]);
        assert_eq!(
            h.ran(2),
            [0],
            "kind {kind:?}: downstream ran after frontier delivery"
        );
        if kind == Submission {
            assert_eq!(
                h.ran_with(2, 0).unwrap().1,
                [(0, 1)],
                "downstream submission edge sees upstream frontier marker"
            );
        }

        // Complete lane 1 so downstream (and upstream's covered boundary) finish.
        h.finish_lanes();
        h.pump();
        assert_eq!(h.retired(2), [QuantumOutcome::Completed], "kind {kind:?}");
        assert_eq!(h.retired(1), [QuantumOutcome::Killed], "kind {kind:?}");
        assert_eq!(up.live(), 0);
        assert_eq!(down.live(), 0);
    }
}

#[test]
fn per_run_kill_of_downstream_holds_abandoned_until_upstream_delivers_and_upstream_completes() {
    let h = Harness::new(1);
    let up = h.graph(&[(&[], Act::Cpu), (&[], Act::Cpu)], &[(0, 1, Submission)]);
    let down = h.graph(&[(&[], Act::Cpu)], &[]);

    let up_ref = up.start(1, Vec::new(), Some(0)).unwrap();
    let kill_down = Arc::new(AtomicBool::new(false));
    let _ = down
        .start_with_kill_switch(
            2,
            [ExternalEdge {
                from: up_ref.clone(),
                from_stage: StageId(1),
                to_stage: StageId(0),
                kind: Submission,
            }],
            Some(0),
            kill_down.clone(),
        )
        .unwrap();
    drop(up_ref);

    // Per-run kill downstream before upstream stage 1 submits.
    kill_down.store(true, Ordering::Release);

    // Step only upstream stage 0: upstream stage 1 has not submitted yet, so downstream's
    // abandoned hook must NOT run yet.
    assert!(run_next(&h));
    assert_eq!(h.ran(1), [0]);
    assert!(
        h.abandoned(2).is_empty(),
        "downstream abandoned must wait for outstanding external edge"
    );
    assert_eq!(down.live(), 1);

    // Pump the rest: upstream stage 1 delivers the edge, downstream abandons and retires Killed,
    // and upstream completes normally.
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert!(h.ran(2).is_empty());
    assert_eq!(h.abandoned(2), [0]);
    assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
    assert_eq!(up.live(), 0);
    assert_eq!(down.live(), 0);
}

#[test]
fn pooled_run_drops_per_run_kill_switch_on_unbind_and_reused_run_completes_normally() {
    let h = Harness::new(1);
    let mut spec = stage_specs(2);
    spec.set_pooled_runs(1);
    spec.edge(StageId(0), StageId(1), Submission).unwrap();
    let ran = Arc::new(Mutex::new(Vec::new()));
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let stage = || {
        Arc::new(Recording {
            ran: ran.clone(),
            after: None,
        }) as Arc<dyn Stage<u64>>
    };
    let graph = StageGraph::new_unattached(
        spec,
        vec![stage(), stage()],
        h.runtime.clone(),
        move |q, outcome| lock(&log).push((q, outcome)),
    )
    .unwrap();
    let source = graph.source().unwrap();
    let pump_source = || {
        loop {
            let frames = take_waiting(std::slice::from_ref(&source))
                .into_iter()
                .flatten()
                .collect::<Vec<_>>();
            if frames.is_empty() {
                break;
            }
            for frame in frames {
                run_frame(frame);
            }
        }
    };

    // 1. Completed quantum drops its per-run switch on unbind; mutating the old switch later
    // must not affect a subsequent quantum reusing the pooled Run.
    let sw1 = Arc::new(AtomicBool::new(false));
    let _ = graph
        .start_with_kill_switch(1, Vec::new(), Some(0), sw1.clone())
        .unwrap();
    pump_source();
    assert_eq!(*lock(&retired), [(1, QuantumOutcome::Completed)]);
    assert_eq!(
        Arc::strong_count(&sw1),
        1,
        "unbind must drop the per-run kill_switch Arc before pooling the Run"
    );

    let _ = graph.start(2, Vec::new(), Some(0)).unwrap();
    sw1.store(true, Ordering::Release);
    pump_source();
    assert_eq!(
        *lock(&retired),
        [
            (1, QuantumOutcome::Completed),
            (2, QuantumOutcome::Completed),
        ],
        "setting a prior run's switch must not kill a reused pooled Run"
    );

    // 2. Killed quantum also drops its per-run switch on unbind, and the reused Run completes.
    let sw3 = Arc::new(AtomicBool::new(true));
    let _ = graph
        .start_with_kill_switch(3, Vec::new(), Some(0), sw3.clone())
        .unwrap();
    pump_source();
    assert_eq!(
        *lock(&retired),
        [
            (1, QuantumOutcome::Completed),
            (2, QuantumOutcome::Completed),
            (3, QuantumOutcome::Killed),
        ]
    );
    assert_eq!(Arc::strong_count(&sw3), 1);

    let _ = graph.start(4, Vec::new(), Some(0)).unwrap();
    pump_source();
    assert_eq!(
        *lock(&retired),
        [
            (1, QuantumOutcome::Completed),
            (2, QuantumOutcome::Completed),
            (3, QuantumOutcome::Killed),
            (4, QuantumOutcome::Completed),
        ]
    );
    assert_eq!(graph.live(), 0);
}
