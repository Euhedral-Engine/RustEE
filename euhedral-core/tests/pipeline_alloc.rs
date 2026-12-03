//! A `PipelineFrame` chain run through `PipelineRunner` allocates nothing in steady state, and a
//! failed chain allocates only its error. Each test counts the allocations of its own thread.
#![cfg(not(loom))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_core::frames::{Chain, Failure, FrameBox, FrameError, PipelineFrame, Status};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::ingest::{IngestSink, PipelineRunner};

thread_local! {
    static COUNT_THIS_THREAD: Cell<bool> = const { Cell::new(false) };
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

struct Counting;

fn count() {
    if COUNT_THIS_THREAD.try_with(Cell::get).unwrap_or(false) {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
    }
}

/// The allocations `work` makes on this thread.
fn counted(work: impl FnOnce()) -> usize {
    COUNT_THIS_THREAD.with(|flag| flag.set(true));
    let before = ALLOCATIONS.with(Cell::get);
    work();
    let after = ALLOCATIONS.with(Cell::get);
    COUNT_THIS_THREAD.with(|flag| flag.set(false));
    after - before
}

// SAFETY: every call is forwarded unchanged to the system allocator; the counters use `const`
// static TLS and `try_with` so they never allocate or panic during thread teardown.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count();
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        count();
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

/// A receiver that takes nothing: the test pulls from the source itself.
struct Idle;

impl LatticeTerminal for Idle {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Idle {
    fn push(&self, _frame: FrameBox) {}

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// Pulls and runs queued frames on this thread until the runner holds none.
fn drive<C: Chain<Input = u64>>(runner: &PipelineRunner<u64, C>, source: &Arc<dyn LatticeSource>) {
    while runner.size() > 0 {
        let mut held: Option<FrameBox> = None;
        source.pull(&mut |frame| held = Some(frame), &mut |_| false, 1);
        let mut frame = held.expect("a queued chain was pulled");
        match frame.execute() {
            Ok(()) | Err(FrameError::Cancelled) => frame.do_finally(),
            Err(error) => frame.do_finally_with_error(error),
        }
    }
}

/// Allocations while `chains` chains run from checkout to the last consumer, submitted and
/// expected to end with the given status, or run.
fn allocations_of<C: Chain<Input = u64>>(
    runner: &mut PipelineRunner<u64, C>,
    chains: usize,
    submit: Option<Status>,
) -> usize {
    let source = runner.delegate();
    counted(|| {
        for input in 0..chains as u64 {
            if let Some(expected) = submit {
                let slot = runner.submit(input).expect("admitted");
                drive(runner, &source);
                assert!(matches!(slot.take(), Some(outcome) if outcome.status() == expected));
            } else {
                runner.run(input).expect("admitted");
                drive(runner, &source);
            }
        }
    })
}

#[test]
fn a_chain_through_the_runner_allocates_nothing_once_its_pools_are_warm() {
    let probe = counted(|| drop(std::hint::black_box(Box::new(7u64))));
    assert!(probe > 0, "the counting allocator is live");

    const CHAINS: usize = 500;
    let consumed = Arc::new(AtomicUsize::new(0));
    let consumer = consumed.clone();
    let mut runner = PipelineRunner::with_partitions(
        &PipelineFrame::<u64>::builder()
            .fan_out(|value| value + 1)
            .fan_in(|value| u128::from(value) * 3)
            .fan_out(|wide| wide as usize),
        move |_length: usize| {
            consumer.fetch_add(1, Ordering::Relaxed);
        },
        true,
        NonZeroUsize::MIN,
    );

    runner.delegate().add_downstream(Arc::new(Idle));
    // The warm-up grows the frame pool, the queue chunks and the slot pool to their steady size.
    allocations_of(&mut runner, 8, Some(Status::Success));
    allocations_of(&mut runner, 8, None);

    let run = allocations_of(&mut runner, CHAINS, None);
    let submit = allocations_of(&mut runner, CHAINS, Some(Status::Success));
    assert_eq!(consumed.load(Ordering::Relaxed), 16 + 2 * CHAINS);
    println!("run: {run} allocations over {CHAINS} chains; submit: {submit}");
    assert_eq!(run, 0, "run allocated {run} times over {CHAINS} chains");
    assert_eq!(
        submit, 0,
        "submit allocated {submit} times over {CHAINS} chains"
    );
    runner.complete();
}

#[test]
fn a_failed_outcome_allocates_nothing_beyond_its_error() {
    fn failure() -> FrameError {
        FrameError::failed("the stage failed")
    }
    let error = counted(|| drop(std::hint::black_box(failure())));
    assert!(error > 0, "the counting allocator is live");

    const CHAINS: usize = 500;
    let mut runner = PipelineRunner::new(
        &PipelineFrame::<u64>::builder()
            .fan_out(|value| value + 1)
            .try_fan_out(|_value| -> Result<u64, FrameError> { Err(failure()) }),
        drop,
        true,
    );
    runner.delegate().add_downstream(Arc::new(Idle));
    allocations_of(&mut runner, 8, Some(Status::Failed));

    let failed = allocations_of(&mut runner, CHAINS, Some(Status::Failed));
    assert_eq!(
        failed,
        CHAINS * error,
        "{CHAINS} failed chains allocated {failed} times, {error} per error"
    );
    runner.complete();
}
