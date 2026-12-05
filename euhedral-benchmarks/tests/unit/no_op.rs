use super::*;
use std::thread;

/// Runs `body` on a thread pinned to `cpu`, or returns `None` when this platform cannot pin.
fn pinned<R: Send>(cpu: usize, body: impl FnOnce() -> R + Send) -> Option<R> {
    thread::scope(|scope| {
        scope
            .spawn(|| affinity::set_affinity(cpu).then(body))
            .join()
            .unwrap()
    })
}

fn two_cpus() -> Option<(usize, usize)> {
    let base = affinity::base_mask();
    let mut cpus = base.iter();
    Some((cpus.next()?, cpus.next()?))
}

#[test]
fn a_pinned_worker_counts_into_the_cell_of_its_cpu_with_a_plain_store() {
    let Some((first, _)) = two_cpus() else { return };
    let tally = Tally::new(64, CpuSet::range(first, first + 1));
    let Some(slot) = pinned(first, || {
        for _ in 0..1000 {
            tally.increment();
        }
        tally.slot()
    }) else {
        return;
    };
    assert_eq!(
        slot,
        Slot {
            index: first,
            owned: true
        }
    );
    assert_eq!(tally.get(first), 1000);
    assert_eq!(tally.sum(), 1000);
}

#[test]
fn two_threads_on_one_cpu_cannot_both_own_its_cell() {
    let Some((first, _)) = two_cpus() else { return };
    let tally = Tally::new(64, CpuSet::range(first, first + 1));
    let slots: Vec<Slot> = (0..2)
        .map(|_| {
            pinned(first, || {
                tally.increment();
                tally.slot()
            })
        })
        .collect::<Option<_>>()
        .unwrap_or_default();
    if slots.is_empty() {
        return;
    }
    assert_eq!(slots.iter().filter(|slot| slot.owned).count(), 1);
    let shared = slots.iter().find(|slot| !slot.owned).unwrap();
    assert!(
        shared.index >= 64,
        "a shared cell comes after the CPU cells"
    );
    assert_eq!(tally.sum(), 2);
}

#[test]
fn a_thread_outside_the_worker_set_counts_into_a_shared_cell_exactly() {
    let tally = Arc::new(Tally::new(128, CpuSet::range(100, 101)));
    thread::scope(|scope| {
        for _ in 0..4 {
            let tally = tally.clone();
            scope.spawn(move || {
                for _ in 0..10_000 {
                    tally.increment();
                }
                assert!(!tally.slot().owned);
            });
        }
    });
    assert_eq!(tally.sum(), 40_000);
}

#[test]
fn a_thread_resolves_again_for_a_new_tally() {
    let first = Tally::new(128, CpuSet::range(100, 101));
    let second = Tally::new(128, CpuSet::range(100, 101));
    first.increment();
    second.increment();
    first.increment();
    second.increment();
    second.increment();
    assert_eq!(first.sum(), 2);
    assert_eq!(second.sum(), 3);
}

#[test]
fn tally_invalidates_cached_cell_pointer_across_dropped_and_new_instances() {
    let Some((first, _)) = two_cpus() else { return };
    let result = pinned(first, || {
        let t1 = Tally::new(64, CpuSet::range(first, first + 1));
        t1.increment();
        t1.increment();
        assert_eq!(t1.get(first), 2);
        assert!(t1.slot().owned);
        drop(t1);

        let t2 = Tally::new(64, CpuSet::range(first, first + 1));
        t2.increment();
        assert_eq!(t2.get(first), 1);
        assert_eq!(t2.sum(), 1);
        assert!(t2.slot().owned);
    });
    if result.is_none() {
        let t1 = Tally::new(128, CpuSet::range(100, 101));
        t1.increment();
        assert_eq!(t1.sum(), 1);
        drop(t1);

        let t2 = Tally::new(128, CpuSet::range(100, 101));
        t2.increment();
        assert_eq!(t2.sum(), 1);
    }
}

#[test]
fn tally_cached_pointer_remains_valid_after_moving_tally_by_value() {
    let tally = Tally::new(128, CpuSet::range(100, 101));
    tally.increment();
    assert_eq!(tally.sum(), 1);

    let moved = Arc::new(tally);
    moved.increment();
    moved.increment();
    assert_eq!(moved.sum(), 3);
}

#[test]
fn local_pool_push_pop_lifo_cap_overflow_and_drop_cleanup() {
    use std::rc::Rc;

    struct DropToken {
        id: usize,
        drops: Rc<Cell<usize>>,
    }

    impl Drop for DropToken {
        fn drop(&mut self) {
            self.drops.set(self.drops.get() + 1);
        }
    }

    let drops = Rc::new(Cell::new(0));
    let pool: LocalPool<DropToken, 3> = LocalPool::new();
    assert!(pool.pop().is_none());

    for id in 0..3 {
        pool.push(DropToken {
            id,
            drops: Rc::clone(&drops),
        });
    }
    assert_eq!(drops.get(), 0);

    // Overflow drops immediately without disturbing stored items.
    pool.push(DropToken {
        id: 99,
        drops: Rc::clone(&drops),
    });
    assert_eq!(drops.get(), 1);

    // LIFO pop returns the last pushed item within capacity.
    let popped = pool.pop().expect("top element");
    assert_eq!(popped.id, 2);
    drop(popped);
    assert_eq!(drops.get(), 2);

    // Dropping the pool drops the remaining two initialized items and ignores the empty slot.
    drop(pool);
    assert_eq!(drops.get(), 4);
}

#[test]
fn no_op_frame_stamp_transitions_and_execute_recording() {
    let tally = Arc::new(Tally::new(128, CpuSet::range(100, 101)));
    let recorders = Arc::new(Recorders::new(tally.cells()));

    let mut frame = NoOpFrame {
        tally: Arc::clone(&tally),
        home: None,
        latency: Some(Arc::clone(&recorders)),
        stamp: None,
    };

    // Untimed stamp when already None stays None, and execute records nothing.
    frame.stamp(false);
    assert!(frame.stamp.is_none());
    frame.sample();
    assert!(frame.stamp.is_none());
    assert_eq!(recorders.snapshot().count(), 0);

    // Timed stamp sets Instant; untimed stamp before execute clears stale stamp.
    frame.stamp(true);
    assert!(frame.stamp.is_some());
    frame.stamp(false);
    assert!(frame.stamp.is_none());
    frame.sample();
    assert_eq!(recorders.snapshot().count(), 0);

    // Timed stamp followed by execute records one sample and clears the stamp.
    frame.stamp(true);
    assert!(frame.stamp.is_some());
    frame.sample();
    assert!(frame.stamp.is_none());
    assert_eq!(recorders.snapshot().count(), 1);

    // Without recorders, timed stamp leaves stamp None.
    let mut unrecorded = NoOpFrame {
        tally,
        home: None,
        latency: None,
        stamp: None,
    };
    unrecorded.stamp(true);
    assert!(unrecorded.stamp.is_none());
    unrecorded.sample();
}

use crate::latency::Recorders;
use euhedral_core::frames::Failure;
use euhedral_core::generics::AbstractExecutor;
use euhedral_core::generics::{LatticeReceiver, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
#[allow(
    clippy::disallowed_types,
    reason = "a test fixture: the test thread takes the frames the source pushed"
)]
use std::sync::Mutex;

/// A receiver that keeps what the source pushes, for the test to run and finish by hand.
#[derive(Default)]
#[allow(
    clippy::disallowed_types,
    reason = "a test fixture: the test thread takes the frames the source pushed"
)]
struct Collector {
    frames: Mutex<Vec<FrameBox>>,
}

impl LatticeTerminal for Collector {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Collector {
    fn push(&self, frame: FrameBox) {
        self.frames.lock().unwrap().push(frame);
    }
    fn on_complete(&self) {}
    fn on_error(&self, _error: Failure) {}
}

impl Collector {
    /// Executes and finishes every frame pushed so far, in the order they were pushed.
    fn finish_all(&self) -> usize {
        let frames = std::mem::take(&mut *self.frames.lock().unwrap());
        let count = frames.len();
        for frame in frames {
            DefaultExecutor::new().run(frame);
        }
        count
    }
}

/// Verifies a source samples one push in `SAMPLE_EVERY` however its frames circulate: the frames a pooled source
/// pushes are the ones that came back last, so which frames circulate is not up to the source, and a frame's
/// identity cannot decide what is sampled. Two frames are made and both finish, then one frame is requested at a
/// time: the pool hands back the same one every time and the other never runs again.
fn assert_one_push_in_64_is_timed(source: Arc<RepeatingSource>, recorders: &Recorders) {
    let collector = Arc::new(Collector::default());
    source.clone().add_downstream(collector.clone());
    source.request(2);
    assert_eq!(collector.finish_all(), 2);
    let pushes: u64 = 2 + 640;
    for _ in 0..640 {
        source.request(1);
        assert_eq!(collector.finish_all(), 1);
    }
    assert_eq!(
        recorders.snapshot().count(),
        pushes.div_ceil(SAMPLE_EVERY),
        "pushes 0, 64, 128, ... are timed"
    );
}

#[test]
fn a_pooled_source_times_one_push_in_64_whichever_frames_circulate() {
    let tally = Arc::new(Tally::new(128, CpuSet::range(100, 101)));
    let recorders = Arc::new(Recorders::new(tally.cells()));
    let source = RepeatingSource::pooled(1, 2, &tally, Some(&recorders));
    assert_one_push_in_64_is_timed(source, &recorders);
}

#[test]
fn a_returning_source_times_one_push_in_64() {
    let tally = Arc::new(Tally::new(128, CpuSet::range(100, 101)));
    let recorders = Arc::new(Recorders::new(tally.cells()));
    let source = RepeatingSource::new(1, 8, 2, &tally, Some(&recorders));
    assert_one_push_in_64_is_timed(source, &recorders);
}

#[test]
fn a_source_without_recorders_times_nothing() {
    let tally = Arc::new(Tally::new(128, CpuSet::range(100, 101)));
    let source = RepeatingSource::pooled(1, 2, &tally, None);
    let collector = Arc::new(Collector::default());
    source.clone().add_downstream(collector.clone());
    source.request(200);
    assert_eq!(collector.finish_all(), 200);
    assert_eq!(tally.sum(), 200);
}
