use super::*;
use crate::control_plane::testing::{PATIENCE, wait_until};
use crate::flow_control::testing::TestReceiver;
use crate::frames::{Failure, FrameError, Status};
use crate::generics::{AbstractExecutor, CloneableObject, LatticeReceiver, LatticeTerminal};
use crate::impls::DefaultExecutor;
use euhedral_data_structures::sync::Callback;
use std::sync::atomic::AtomicUsize;
use std::sync::{Barrier, Mutex};
use std::thread;
use std::time::{Duration, Instant};

fn values<T>() -> Arc<Mutex<Vec<T>>> {
    Arc::new(Mutex::new(Vec::new()))
}

fn collect<T: Send + 'static>(values: &Arc<Mutex<Vec<T>>>) -> impl Fn(T) + Send + Sync + 'static {
    let values = values.clone();
    move |value| values.lock().unwrap().push(value)
}

fn sorted<T: Ord + Clone>(values: &Arc<Mutex<Vec<T>>>) -> Vec<T> {
    let mut values = values.lock().unwrap().clone();
    values.sort_unstable();
    values
}

/// The runner's delegate, with an executor attached that asks for unbounded demand.
fn executed<I: Send + 'static, C: Chain<Input = I>>(
    runner: &PipelineRunner<I, C>,
) -> Arc<dyn LatticeSource> {
    let source = runner.delegate();
    Arc::new(DefaultExecutor::new()).input(source.clone());
    source
}

/// The runner's delegate, with a receiver attached that only records.
fn recorded<I: Send + 'static, C: Chain<Input = I>>(
    runner: &PipelineRunner<I, C>,
) -> Arc<dyn LatticeSource> {
    let source = runner.delegate();
    source.clone().add_downstream(TestReceiver::new());
    source
}

/// Requests until nothing is queued.
fn drive<I: Send + 'static, C: Chain<Input = I>>(
    runner: &PipelineRunner<I, C>,
    source: &Arc<dyn LatticeSource>,
) {
    for _ in 0..1_000 {
        if runner.size() == 0 {
            return;
        }
        source.request(1);
    }
    panic!("the runner never drained");
}

/// Pulls the next queued chain and keeps it.
fn hold(source: &Arc<dyn LatticeSource>) -> FrameBox {
    let mut held = None;
    assert_eq!(
        source.pull(&mut |frame| held = Some(frame), &mut |_| false, 1),
        1
    );
    held.unwrap()
}

/// Checks `outcome` until the chain has ended, or fails after [`PATIENCE`]: nothing waits on a slot.
fn outcome_of(outcome: Arc<OutcomeSlot>) -> Outcome {
    let deadline = Instant::now() + PATIENCE;
    loop {
        if let Some(outcome) = outcome.take() {
            return outcome;
        }
        assert!(
            Instant::now() < deadline,
            "timed out waiting for an outcome"
        );
        thread::sleep(Duration::from_millis(1));
    }
}

fn status(outcome: Arc<OutcomeSlot>) -> Status {
    outcome_of(outcome).status()
}

fn pending(outcome: &Arc<OutcomeSlot>) -> bool {
    !outcome.is_set()
}

fn refused<I, T>(result: Result<T, AdmissionClosed<I>>) -> I {
    match result {
        Ok(_) => panic!("admission should be closed"),
        Err(AdmissionClosed(input)) => input,
    }
}

/// Holds whoever enters until released, or until [`PATIENCE`] runs out so a failing test cannot
/// hang.
#[derive(Default)]
struct Gate {
    entered: AtomicBool,
    released: AtomicBool,
}

impl Gate {
    fn new() -> Arc<Self> {
        Arc::default()
    }

    fn pass(&self) {
        self.entered.store(true, Ordering::Release);
        let deadline = Instant::now() + PATIENCE;
        while !self.released.load(Ordering::Acquire) && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(1));
        }
    }

    fn await_entered(&self) {
        wait_until("a stage to enter the gate", || {
            self.entered.load(Ordering::Acquire)
        });
    }

    fn release(&self) {
        self.released.store(true, Ordering::Release);
    }
}

/// Sets its flag when dropped, so threads waiting on it stop even if the test panics.
struct SetOnDrop<'a>(&'a AtomicBool);

impl Drop for SetOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

#[test]
fn submissions_report_success_once_the_consumer_takes_the_output() {
    let output = values();
    let mut runner = PipelineRunner::new(
        &PipelineFrame::<i32>::builder()
            .fan_out(|value| value * 2)
            .fan_in(|value| value + 1),
        collect(&output),
        true,
    );
    let source = executed(&runner);
    let first = runner.submit(3).unwrap();
    runner.run(4).unwrap();
    assert!(pending(&first));
    drive(&runner, &source);
    assert_eq!(status(first), Status::Success);
    assert_eq!(sorted(&output), [7, 9]);
    assert_eq!(runner.manager.recycle_queue_size(), 2);

    let again = runner.submit(5).unwrap();
    drive(&runner, &source);
    assert_eq!(status(again), Status::Success);
    assert_eq!(sorted(&output), [7, 9, 11]);
    assert!(!runner.is_complete());
}

/// What a chain's end does with its handle: publishes, and returns the slot to the pool.
fn end_chain(slot: &Arc<OutcomeSlot>, outcome: Outcome) {
    slot.clone().finish(outcome);
}

#[test]
fn a_slot_is_reused_only_once_its_reader_let_go() {
    let mut slots = SinglePool::with_capacity(8).unwrap();

    let held = reusable_slot(&mut slots);
    end_chain(&held, Outcome::Success);
    let other = reusable_slot(&mut slots);
    assert!(
        !Arc::ptr_eq(&held, &other),
        "a held slot is never handed out again"
    );
    assert!(held.is_set(), "the held slot still carries its outcome");
    end_chain(&other, Outcome::Filtered);
    assert!(other.is_set());

    let address = Arc::as_ptr(&other);
    drop(other);
    let reused = reusable_slot(&mut slots);
    assert_eq!(Arc::as_ptr(&reused), address, "a released slot is reused");
    assert!(
        pending(&reused),
        "a reused slot starts empty, though its last outcome was never taken"
    );
    end_chain(&reused, Outcome::Cancelled);
    assert_eq!(status(reused), Status::Cancelled);
    assert_eq!(status(held), Status::Success);
}

#[test]
fn a_failure_outcome_is_freed_whether_taken_or_left_for_the_next_chain() {
    let mut slots = SinglePool::with_capacity(8).unwrap();

    let taken = reusable_slot(&mut slots);
    end_chain(&taken, Outcome::Failed("boom".into()));
    assert_eq!(status(taken.clone()), Status::Failed);
    drop(taken);

    let left = reusable_slot(&mut slots);
    end_chain(&left, Outcome::Failed("boom".into()));
    assert!(left.is_set());
    drop(left);
    let reused = reusable_slot(&mut slots);
    assert!(pending(&reused), "the failure left in the slot is gone");
    end_chain(&reused, Outcome::Failed("boom".into()));
    drop(reused);
    slots.clear();
}

#[test]
fn a_reader_on_another_thread_takes_a_published_failure_once() {
    let mut slots = SinglePool::with_capacity(8).unwrap();
    let slot = reusable_slot(&mut slots);
    let tried = AtomicBool::new(false);
    let taken = thread::scope(|scope| {
        scope.spawn(|| {
            wait_until("the reader to find the slot empty", || {
                tried.load(Ordering::Acquire)
            });
            end_chain(&slot, Outcome::Failed("boom".into()));
        });
        assert!(slot.take().is_none(), "nothing is published yet");
        tried.store(true, Ordering::Release);
        let mut taken = None;
        wait_until("the published outcome", || {
            taken = slot.take();
            taken.is_some()
        });
        taken
    });
    let outcome = taken.unwrap();
    assert_eq!(outcome.failure().unwrap().to_string(), "boom");
    assert!(slot.take().is_none(), "an outcome is taken once");
    assert!(pending(&slot));
}

#[test]
fn a_filtered_chain_never_reaches_the_consumer() {
    let output = values();
    let mut runner = PipelineRunner::new(
        &PipelineFrame::<i32>::builder()
            .fan_out(|value| value)
            .filter_output(|value| value % 2 == 0),
        collect(&output),
        true,
    );
    let source = executed(&runner);
    let odd = runner.submit(1).unwrap();
    let even = runner.submit(2).unwrap();
    drive(&runner, &source);
    assert_eq!(status(odd), Status::Filtered);
    assert_eq!(status(even), Status::Success);
    assert_eq!(*output.lock().unwrap(), [2]);
}

#[test]
fn a_cancelling_stage_cancels_its_chain() {
    let output = values();
    let mut runner = PipelineRunner::new(
        &PipelineFrame::<i32>::builder().try_fan_out(|value: i32| {
            if value == 0 {
                Err(FrameError::Cancelled)
            } else {
                Ok(value)
            }
        }),
        collect(&output),
        true,
    );
    let source = executed(&runner);
    let cancelled = runner.submit(0).unwrap();
    let kept = runner.submit(1).unwrap();
    drive(&runner, &source);
    assert_eq!(status(cancelled), Status::Cancelled);
    assert_eq!(status(kept), Status::Success);
    assert_eq!(*output.lock().unwrap(), [1]);
}

#[test]
fn a_failing_stage_or_consumer_reports_its_failure() {
    let mut runner = PipelineRunner::new(
        &PipelineFrame::<i32>::builder().try_fan_out(|value: i32| {
            if value == 0 {
                Err(FrameError::failed("stage failed"))
            } else {
                Ok(value)
            }
        }),
        |_| panic!("consumer failed"),
        true,
    );
    let source = executed(&runner);
    let stage = runner.submit(0).unwrap();
    let consumer = runner.submit(1).unwrap();
    drive(&runner, &source);
    let outcome = outcome_of(stage);
    assert_eq!(outcome.status(), Status::Failed);
    assert_eq!(outcome.failure().unwrap().to_string(), "stage failed");
    let outcome = outcome_of(consumer);
    assert_eq!(outcome.status(), Status::Failed);
    assert!(
        outcome
            .failure()
            .unwrap()
            .to_string()
            .contains("consumer failed")
    );
    runner.complete_gracefully();
    assert!(runner.is_complete());
}

#[test]
fn the_consumer_runs_in_order_unless_it_may_run_in_parallel() {
    for parallel in [false, true] {
        let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, parallel);
        let source = recorded(&runner);
        runner.run(1).unwrap();
        let root = hold(&source);
        assert_eq!(root.header().is_ordered(), !parallel);
        drop(root);
    }
}

#[test]
fn graceful_completion_waits_for_accepted_chains_and_refuses_new_ones() {
    let output = values();
    let mut runner = PipelineRunner::with_partitions(
        &PipelineFrame::<i32>::builder().fan_out(|value| value + 1),
        collect(&output),
        true,
        NonZeroUsize::new(2).unwrap(),
    );
    let source = executed(&runner);
    let accepted = runner.submit(1).unwrap();
    runner.complete_gracefully();
    assert!(!runner.is_complete());

    assert_eq!(refused(runner.run(2)), 2);
    assert_eq!(refused(runner.run_seeded(1, 3)), 3);
    assert!(matches!(
        runner.run_on(1, 4),
        Err(PartitionAdmissionError::AdmissionClosed(AdmissionClosed(4)))
    ));
    assert_eq!(refused(runner.submit(5)), 5);
    assert_eq!(refused(runner.submit_seeded(1, 6)), 6);
    assert!(matches!(
        runner.submit_on(1, 7),
        Err(PartitionAdmissionError::AdmissionClosed(AdmissionClosed(7)))
    ));
    assert_eq!(
        runner.run(8).unwrap_err().to_string(),
        "pipeline admission is closed"
    );

    drive(&runner, &source);
    assert_eq!(status(accepted), Status::Success);
    assert_eq!(*output.lock().unwrap(), [2]);
    assert!(runner.is_complete());
}

#[test]
fn graceful_completion_of_an_idle_runner_completes_at_once() {
    let runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
    let source = runner.delegate();
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    source.request(5);
    assert_eq!(runner.demand(), 5);
    runner.control().complete_gracefully();
    assert!(runner.is_complete());
    assert!(runner.control().is_complete());
    assert!(receiver.is_completed());
    assert_eq!(runner.demand(), 0);
}

#[test]
fn completing_cancels_queued_chains_and_held_ones_when_they_return() {
    // Completed by the runner, by its control, and by the lattice completing its delegate.
    for way in 0..3 {
        let output = values();
        let mut runner = PipelineRunner::new(
            &PipelineFrame::<i32>::builder().fan_out(|value| value + 1),
            collect(&output),
            true,
        );
        let source = recorded(&runner);
        let active = runner.submit(1).unwrap();
        let stage = hold(&source);
        let queued = runner.submit(2).unwrap();

        match way {
            0 => runner.complete(),
            1 => runner.control().complete(),
            _ => source.complete(),
        }
        assert!(runner.is_complete());
        assert!(!stage.is_alive());
        assert_eq!(status(queued), Status::Cancelled);
        assert!(pending(&active));
        assert_eq!(runner.size(), 0);

        DefaultExecutor::new().run(stage);
        assert_eq!(status(active), Status::Cancelled);
        assert!(output.lock().unwrap().is_empty());
        assert_eq!(refused(runner.submit(3)), 3);
        // Only the frame driven by DefaultExecutor recycled; the queued one dropped plainly.
        assert_eq!(runner.manager.recycle_queue_size(), 1);
    }
}

#[test]
fn cancellation_completes_and_propagates_a_queued_input_drop_panic() {
    struct Input(bool);

    impl Drop for Input {
        fn drop(&mut self) {
            assert!(!self.0, "queued input drop failed");
        }
    }

    let mut runner = PipelineRunner::new(&PipelineFrame::<Input>::builder(), drop, true);
    let source = runner.delegate();
    let first = runner.submit(Input(true)).ok().unwrap();
    let second = runner.submit(Input(false)).ok().unwrap();
    let seen = Arc::new(AtomicUsize::new(0));
    assert!(
        source
            .on_complete(seeing_outcomes(vec![first.clone(), second.clone()], &seen))
            .is_ok()
    );

    let failure =
        panic::catch_unwind(AssertUnwindSafe(|| runner.control().complete())).unwrap_err();
    assert_eq!(
        failure.downcast_ref::<&str>(),
        Some(&"queued input drop failed")
    );
    assert_eq!(seen.load(Ordering::SeqCst), 0b11 + 1);
    assert_eq!(first.take().unwrap().status(), Status::Cancelled);
    assert_eq!(second.take().unwrap().status(), Status::Cancelled);
    assert_eq!(runner.size(), 0);
}

#[test]
fn cancellation_returns_at_an_unpublished_front_and_discards_after_publication() {
    struct Input {
        id: usize,
        dropped: Arc<Mutex<Vec<usize>>>,
    }

    impl Drop for Input {
        fn drop(&mut self) {
            self.dropped.lock().unwrap().push(self.id);
        }
    }

    let dropped = values();
    let input = |id| Input {
        id,
        dropped: dropped.clone(),
    };
    let mut runner = PipelineRunner::new(
        &PipelineFrame::<Input>::builder(),
        |_| panic!("a cancelled chain ran"),
        true,
    );
    let control = runner.control();
    let queued = runner.submit(input(0)).ok().unwrap();
    let reserved = runner.submit(input(1)).ok().unwrap();
    let shared = runner.shared.clone();
    let cancelled = queued.clone();
    let untouched = reserved.clone();
    let observed_drops = dropped.clone();
    super::super::queue::tests::before_offer(move || {
        // Model a reservation by keeping its slot counted while hiding it from the drain.
        super::super::queue::tests::with_unpublished_front(1, || control.complete());
        assert_eq!(shared.source.size(), 1);
        assert_eq!(cancelled.take().unwrap().status(), Status::Cancelled);
        assert!(!untouched.is_set());
        assert_eq!(*observed_drops.lock().unwrap(), [0]);
    });

    // This producer entered before cancellation and completes the publication handoff.
    let late = runner.submit(input(2)).ok().unwrap();
    assert_eq!(reserved.take().unwrap().status(), Status::Cancelled);
    assert_eq!(late.take().unwrap().status(), Status::Cancelled);
    assert_eq!(*dropped.lock().unwrap(), [0, 1, 2]);
    assert_eq!(runner.size(), 0);
    assert!(runner.is_complete());
}

#[test]
fn a_plainly_dropped_chain_reports_cancelled_and_decrements_admission() {
    let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
    let source = recorded(&runner);
    let outcome = runner.submit(1).unwrap();
    let frame = hold(&source);
    runner.complete_gracefully();
    assert!(!runner.is_complete(), "in-flight chain still admitted");

    drop(frame);
    assert_eq!(status(outcome), Status::Cancelled);
    assert!(
        runner.is_complete(),
        "dropping the chain decremented admission and ended graceful completion"
    );
}

#[test]
fn completing_inside_a_pull_cancels_once_the_pull_lets_go() {
    let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
    let source = recorded(&runner);
    let outcome = runner.submit(1).unwrap();
    let control = runner.control();
    let mut cancelled_inside = None;
    let pulled = source.pull(
        &mut |_| panic!("the pull should stop"),
        &mut |_| {
            control.complete();
            cancelled_inside = Some(!pending(&outcome));
            true
        },
        1,
    );
    assert_eq!(pulled, 0);
    assert_eq!(cancelled_inside, Some(false));
    assert_eq!(status(outcome), Status::Cancelled);
    assert_eq!(runner.size(), 0);
}

#[test]
fn every_submission_mode_reaches_the_partitions() {
    let output = values();
    let mut runner = PipelineRunner::with_partitions(
        &PipelineFrame::<i32>::builder(),
        collect(&output),
        true,
        NonZeroUsize::new(3).unwrap(),
    );
    assert_eq!(runner.partitions(), 3);
    let source = executed(&runner);
    runner.run(0).unwrap();
    runner.run_seeded(9, 1).unwrap();
    runner.run_on(2, 2).unwrap();
    let outcomes = [
        runner.submit(3).unwrap(),
        runner.submit_seeded(9, 4).unwrap(),
        runner.submit_on(1, 5).unwrap(),
    ];
    assert_eq!(runner.size(), 6);
    drive(&runner, &source);
    for outcome in outcomes {
        assert_eq!(status(outcome), Status::Success);
    }
    assert_eq!(sorted(&output), [0, 1, 2, 3, 4, 5]);
    runner.complete_gracefully();
    assert!(runner.is_complete());
}

#[test]
fn an_out_of_range_partition_returns_the_input_without_admitting_a_chain() {
    let mut runner = PipelineRunner::with_partitions(
        &PipelineFrame::<Box<i32>>::builder(),
        drop,
        true,
        NonZeroUsize::new(3).unwrap(),
    );
    let input = Box::new(19);
    let ptr = std::ptr::from_ref(input.as_ref());
    let Err(PartitionAdmissionError::InvalidPartition {
        partition: 3,
        partitions: 3,
        input,
    }) = runner.run_on(3, input)
    else {
        panic!("run must refuse a missing partition");
    };
    let Err(PartitionAdmissionError::InvalidPartition {
        partition: usize::MAX,
        partitions: 3,
        input,
    }) = runner.submit_on(usize::MAX, input)
    else {
        panic!("submission must refuse a missing partition");
    };
    assert_eq!(std::ptr::from_ref(input.as_ref()), ptr);
    assert_eq!(*input, 19);
    runner.complete_gracefully();
    assert!(runner.is_complete());
}

#[test]
fn completion_during_a_request_leaves_no_demand() {
    let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
    let source = executed(&runner);
    let outcome = runner.submit(1).unwrap();
    runner.complete_gracefully();
    source.request(1);
    assert_eq!(status(outcome), Status::Success);
    assert!(runner.is_complete());
    assert_eq!(runner.demand(), 0);
}

/// Fails when told of completion.
struct FailingCompletion;

impl LatticeTerminal for FailingCompletion {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for FailingCompletion {
    fn push(&self, _frame: FrameBox) {}

    fn on_complete(&self) {
        panic!("receiver failed");
    }

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn a_failing_downstream_completion_still_cancels_queued_chains() {
    let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
    runner
        .delegate()
        .add_downstream(Arc::new(FailingCompletion));
    let outcome = runner.submit(1).unwrap();
    runner.complete();
    assert_eq!(status(outcome), Status::Cancelled);
    assert_eq!(runner.size(), 0);
    assert!(runner.is_complete());
}

#[test]
fn admission_racing_completion_never_strands_a_submission() {
    for iteration in 0..200 {
        let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
        let control = runner.control();
        let start = Barrier::new(2);
        let outcome = thread::scope(|scope| {
            scope.spawn(|| {
                start.wait();
                control.complete();
            });
            start.wait();
            runner.submit(iteration)
        });
        if let Ok(outcome) = outcome {
            assert_eq!(status(outcome), Status::Cancelled);
        }
        assert_eq!(runner.size(), 0);
        assert!(runner.is_complete());
    }
}

#[test]
fn completing_while_a_stage_runs_cancels_its_chain_when_it_returns() {
    let gate = Gate::new();
    let entering = gate.clone();
    let mut runner = PipelineRunner::new(
        &PipelineFrame::<i32>::builder().fan_out(move |value| {
            entering.pass();
            value
        }),
        |_| panic!("a cancelled chain reached the consumer"),
        true,
    );
    let source = executed(&runner);
    let active = runner.submit(1).unwrap();
    let queued = runner.submit(2).unwrap();
    thread::scope(|scope| {
        let source = source.clone();
        let requesting = scope.spawn(move || source.request(1));
        gate.await_entered();
        runner.complete();
        assert!(pending(&active));
        assert!(pending(&queued));
        gate.release();
        requesting.join().unwrap();
    });
    assert_eq!(status(active), Status::Cancelled);
    assert_eq!(status(queued), Status::Cancelled);
    assert_eq!(runner.size(), 0);
}

#[test]
fn graceful_completion_while_a_stage_runs_still_publishes_its_successor() {
    let gate = Gate::new();
    let entering = gate.clone();
    let output = values();
    let mut runner = PipelineRunner::new(
        &PipelineFrame::<i32>::builder()
            .fan_out(move |value| {
                entering.pass();
                value
            })
            .fan_out(|value| value * 10),
        collect(&output),
        true,
    );
    let source = executed(&runner);
    let accepted = runner.submit(4).unwrap();
    thread::scope(|scope| {
        let source = source.clone();
        let requesting = scope.spawn(move || source.request(1));
        gate.await_entered();
        runner.complete_gracefully();
        assert!(!runner.is_complete());
        gate.release();
        requesting.join().unwrap();
    });
    drive(&runner, &source);
    assert_eq!(status(accepted), Status::Success);
    assert_eq!(*output.lock().unwrap(), [40]);
    wait_until("the runner to complete", || runner.is_complete());
}

#[test]
fn chains_finish_on_many_threads_and_graceful_completion_waits_for_all() {
    const CHAINS: i32 = 2_000;
    let output = values();
    let mut runner = PipelineRunner::with_partitions(
        &PipelineFrame::<i32>::builder()
            .fan_out(|value| value + 1)
            .fan_in(|value| value * 2),
        collect(&output),
        true,
        NonZeroUsize::new(4).unwrap(),
    );
    let source = executed(&runner);
    let done = AtomicBool::new(false);
    thread::scope(|scope| {
        let _stop = SetOnDrop(&done);
        for _ in 0..3 {
            scope.spawn(|| {
                while !done.load(Ordering::Acquire) {
                    source.request(1);
                    thread::yield_now();
                }
            });
        }
        let outcomes: Vec<_> = (0..CHAINS)
            .map(|value| runner.submit(value).unwrap())
            .collect();
        runner.complete_gracefully();
        for outcome in outcomes {
            assert_eq!(status(outcome), Status::Success);
        }
        wait_until("the runner to complete", || runner.is_complete());
    });
    assert_eq!(
        sorted(&output),
        (0..CHAINS).map(|value| (value + 1) * 2).collect::<Vec<_>>()
    );
    assert_eq!(runner.size(), 0);
}

#[test]
fn outcomes_of_1000_chains_from_4_submitters_each_arrive_once() {
    const PER_SUBMITTER: i32 = 250;
    let output = values();
    let runner = Mutex::new(PipelineRunner::with_partitions(
        &PipelineFrame::<i32>::builder()
            .fan_out(|value| value + 1)
            .fan_in(|value| value * 2),
        collect(&output),
        true,
        NonZeroUsize::new(4).unwrap(),
    ));
    let source = executed(&runner.lock().unwrap());
    let done = AtomicBool::new(false);
    let arrived = thread::scope(|scope| {
        let _stop = SetOnDrop(&done);
        for _ in 0..2 {
            scope.spawn(|| {
                while !done.load(Ordering::Acquire) {
                    source.request(1);
                    thread::yield_now();
                }
            });
        }
        let submitters: Vec<_> = (0..4)
            .map(|submitter| {
                let runner = &runner;
                scope.spawn(move || {
                    let mut arrived = 0;
                    for value in submitter * PER_SUBMITTER..(submitter + 1) * PER_SUBMITTER {
                        let outcome = runner.lock().unwrap().submit(value).unwrap();
                        assert_eq!(status(outcome), Status::Success);
                        arrived += 1;
                    }
                    arrived
                })
            })
            .collect();
        submitters
            .into_iter()
            .map(|submitter| submitter.join().unwrap())
            .sum::<i32>()
    });
    assert_eq!(arrived, 4 * PER_SUBMITTER);
    assert_eq!(
        sorted(&output),
        (0..4 * PER_SUBMITTER)
            .map(|value| (value + 1) * 2)
            .collect::<Vec<_>>()
    );
}

/// Kills its runner, then fails, while a drain pushes to it.
struct KillingReceiver(PipelineControl);

impl LatticeTerminal for KillingReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for KillingReceiver {
    fn push(&self, _frame: FrameBox) {
        self.0.complete();
        panic!("receiver failed");
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn a_drain_that_fails_after_a_kill_still_cancels_the_chains_behind_it() {
    let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
    let source = runner.delegate();
    source
        .clone()
        .add_downstream(Arc::new(KillingReceiver(runner.control())));
    let pushed = runner.submit(1).unwrap();
    let behind = runner.submit(2).unwrap();
    assert!(panic::catch_unwind(AssertUnwindSafe(|| source.request(2))).is_err());
    // The chain the failing drain dropped unended reports itself cancelled, as the one behind it does.
    assert_eq!(status(pushed), Status::Cancelled);
    assert_eq!(status(behind), Status::Cancelled);
    assert_eq!(runner.size(), 0);
    assert!(runner.is_complete());
}

/// A callback that records, when it runs, whether each of `outcomes` had been set, as bits.
fn seeing_outcomes(outcomes: Vec<Arc<OutcomeSlot>>, seen: &Arc<AtomicUsize>) -> Callback {
    let seen = seen.clone();
    Box::new(move || {
        let bits = outcomes.iter().enumerate().fold(0, |bits, (at, outcome)| {
            bits | (usize::from(outcome.is_set()) << at)
        });
        seen.store(bits + 1, Ordering::SeqCst);
    })
}

#[test]
fn a_kill_fires_the_completion_callback_after_it_cancelled_the_queued_chains() {
    let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
    let source = runner.delegate();
    let (first, second) = (runner.submit(1).unwrap(), runner.submit(2).unwrap());
    let seen = Arc::new(AtomicUsize::new(0));
    assert!(
        source
            .on_complete(seeing_outcomes(vec![first.clone(), second.clone()], &seen))
            .is_ok()
    );
    assert_eq!(seen.load(Ordering::SeqCst), 0);
    runner.complete();
    assert_eq!(
        seen.load(Ordering::SeqCst),
        0b11 + 1,
        "both cancelled first"
    );
    assert_eq!(status(first), Status::Cancelled);
    assert_eq!(status(second), Status::Cancelled);
}

#[test]
fn a_kill_fires_the_callback_only_once_the_running_chain_has_ended() {
    let gate = Gate::new();
    let entering = gate.clone();
    let mut runner = PipelineRunner::new(
        &PipelineFrame::<i32>::builder().fan_out(move |value| {
            entering.pass();
            value
        }),
        |_| panic!("a cancelled chain reached the consumer"),
        true,
    );
    let source = executed(&runner);
    let active = runner.submit(1).unwrap();
    let queued = runner.submit(2).unwrap();
    let seen = Arc::new(AtomicUsize::new(0));
    assert!(
        source
            .on_complete(seeing_outcomes(vec![active.clone(), queued.clone()], &seen))
            .is_ok()
    );
    thread::scope(|scope| {
        let source = source.clone();
        let requesting = scope.spawn(move || source.request(1));
        gate.await_entered();
        runner.complete();
        assert_eq!(seen.load(Ordering::SeqCst), 0, "a chain is still running");
        gate.release();
        requesting.join().unwrap();
    });
    assert_eq!(seen.load(Ordering::SeqCst), 0b11 + 1, "both ended first");
    assert_eq!(status(active), Status::Cancelled);
    assert_eq!(status(queued), Status::Cancelled);
}

#[test]
fn a_graceful_completion_fires_the_callback_when_the_last_chain_has_ended() {
    let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
    let source = executed(&runner);
    let outcome = runner.submit(1).unwrap();
    let seen = Arc::new(AtomicUsize::new(0));
    assert!(
        source
            .on_complete(seeing_outcomes(vec![outcome.clone()], &seen))
            .is_ok()
    );
    runner.complete_gracefully();
    assert_eq!(seen.load(Ordering::SeqCst), 0, "a chain is still queued");
    drive(&runner, &source);
    assert_eq!(seen.load(Ordering::SeqCst), 1 + 1);
    assert_eq!(status(outcome), Status::Success);
}

#[test]
fn cancellation_settles_after_the_last_runner_and_control_leave_during_a_pull() {
    let mut runner = PipelineRunner::new(&PipelineFrame::<i32>::builder(), drop, true);
    let source = runner.delegate();
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    receiver.upstream.lock().unwrap().take();
    let weak = Arc::downgrade(&source);
    let (first, queued) = (runner.submit(1).unwrap(), runner.submit(2).unwrap());
    let seen = Arc::new(AtomicUsize::new(0));
    assert!(
        source
            .on_complete(seeing_outcomes(vec![first.clone(), queued.clone()], &seen))
            .is_ok()
    );
    let mut owners = Some((runner.control(), runner));
    let pulled = source.pull(
        &mut |frame| {
            let (control, runner) = owners.take().unwrap();
            control.complete();
            drop(control);
            drop(runner);
            drop(frame);
            assert!(pending(&queued));
            assert_eq!(seen.load(Ordering::SeqCst), 0);
        },
        &mut |_| false,
        1,
    );
    assert_eq!(pulled, 1);
    assert_eq!(
        (queued.is_set(), seen.load(Ordering::SeqCst)),
        (true, 0b11 + 1)
    );
    assert_eq!(queued.take().unwrap().status(), Status::Cancelled);
    assert_eq!(first.take().unwrap().status(), Status::Cancelled);
    drop(source);
    assert!(weak.upgrade().is_none());
}
