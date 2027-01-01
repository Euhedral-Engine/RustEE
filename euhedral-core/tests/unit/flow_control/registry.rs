use super::*;
use crate::flow_control::Claim;
use crate::frames::FrameBox;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::AtomicU64;
use std::thread;

#[derive(Default)]
struct Handle {
    sequence: u64,
    requested: AtomicU64,
    complete_checks: AtomicU64,
    complete: AtomicBool,
}

impl Handle {
    fn new(sequence: u64) -> Arc<Self> {
        Arc::new(Self {
            sequence,
            ..Self::default()
        })
    }
}

impl UpstreamHandle for Handle {
    fn sequence(&self) -> u64 {
        self.sequence
    }

    fn pull(
        &self,
        _claim: &mut Claim,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> Option<u64> {
        Some(0)
    }

    fn request(&self, _claim: &mut Claim, demand: u64) {
        self.requested.fetch_add(demand, Ordering::Relaxed);
    }

    fn is_complete(&self) -> bool {
        self.complete_checks.fetch_add(1, Ordering::Relaxed);
        self.complete.load(Ordering::Relaxed)
    }
}

fn registry() -> Arc<UpstreamRegistry> {
    UpstreamRegistry::with_topology(8, CpuSet::new())
}

fn queue_address(registry: &Arc<UpstreamRegistry>) -> usize {
    registry
        .with_thread_queue(|queue| queue as *mut UpstreamQueue as usize)
        .unwrap()
}

/// Requests `demand` frames through the calling thread's queue.
fn request(registry: &Arc<UpstreamRegistry>, demand: u64) {
    registry.with_thread_queue(|queue| queue.request(demand));
}

#[test]
fn a_thread_reuses_its_queue() {
    let registry = registry();
    assert_eq!(queue_address(&registry), queue_address(&registry));
    assert_eq!(
        registry.thread_count(),
        0,
        "using a queue does not register"
    );
}

#[test]
fn threads_and_registries_have_separate_queues() {
    let first = registry();
    let second = registry();
    assert_ne!(queue_address(&first), queue_address(&second));

    let here = queue_address(&first);
    let registry = first.clone();
    let there = thread::spawn(move || queue_address(&registry))
        .join()
        .unwrap();
    assert_ne!(here, there);
}

#[test]
fn the_queue_is_not_lent_twice() {
    let registry = registry();
    let nested = registry.with_thread_queue(|_| registry.with_thread_queue(|_| ()));
    assert_eq!(nested, Some(None));
}

#[test]
fn registration_counts_each_thread_once() {
    let registry = registry();
    registry.register();
    registry.register();
    assert_eq!(registry.thread_count(), 1);

    let other = registry.clone();
    thread::spawn(move || {
        other.register();
        assert_eq!(other.thread_count(), 2);
        other.remove_thread();
    })
    .join()
    .unwrap();
    assert_eq!(registry.thread_count(), 1);
}

#[test]
fn removing_a_thread_withdraws_it_and_gives_it_a_fresh_queue() {
    let registry = registry();
    registry.register();
    registry.add_handle(Handle::new(0));
    registry.remove_thread();
    assert_eq!(registry.thread_count(), 0);
    registry.remove_thread();
    assert_eq!(registry.thread_count(), 0);

    let handle = Handle::new(1);
    registry.add_handle(handle.clone());
    request(&registry, 5);
    assert_eq!(
        handle.requested.load(Ordering::Relaxed),
        0,
        "the fresh queue is empty"
    );
}

#[test]
fn a_thread_that_exits_is_withdrawn() {
    let registry = registry();
    let worker = registry.clone();
    thread::spawn(move || worker.register()).join().unwrap();
    assert_eq!(registry.thread_count(), 0);
}

#[test]
fn workers_receive_handles_added_before_and_after_they_register() {
    let registry = registry();
    let early = Handle::new(0);
    registry.add_handle(early.clone());
    registry.register();
    let late = Handle::new(1);
    registry.add_handle(late.clone());
    assert_eq!(registry.upstream_handle_count(), 2);

    request(&registry, 1);
    request(&registry, 1);

    assert_eq!(early.requested.load(Ordering::Relaxed), 1);
    assert_eq!(late.requested.load(Ordering::Relaxed), 1);
}

#[test]
fn a_handle_added_during_service_runs_before_the_returning_handle() {
    use std::sync::{Mutex, mpsc};
    use std::time::Duration;

    const HANG_GUARD: Duration = Duration::from_secs(15);

    struct GatedHandle {
        requests: AtomicU64,
        started: mpsc::Sender<()>,
        added: Mutex<mpsc::Receiver<()>>,
    }

    impl UpstreamHandle for GatedHandle {
        fn sequence(&self) -> u64 {
            0
        }

        fn pull(
            &self,
            _claim: &mut Claim,
            _consumer: &mut dyn FnMut(FrameBox),
            _stop: &mut dyn FnMut(&FrameBox) -> bool,
            _demand: u64,
        ) -> Option<u64> {
            Some(0)
        }

        fn request(&self, _claim: &mut Claim, demand: u64) {
            if self.requests.fetch_add(demand, Ordering::Relaxed) == 0 {
                self.started.send(()).unwrap();
                self.added
                    .lock()
                    .unwrap()
                    .recv_timeout(HANG_GUARD)
                    .expect("the producer did not finish adding a handle");
            }
        }

        fn is_complete(&self) -> bool {
            false
        }
    }

    let registry = registry();
    let (started_tx, started_rx) = mpsc::channel();
    let (added_tx, added_rx) = mpsc::channel();
    let early = Arc::new(GatedHandle {
        requests: AtomicU64::new(0),
        started: started_tx,
        added: Mutex::new(added_rx),
    });
    let late = Handle::new(1);
    registry.register();
    registry.add_handle(early.clone());

    thread::scope(|scope| {
        let producer_registry = &registry;
        let arriving = late.clone();
        scope.spawn(move || {
            started_rx
                .recv_timeout(HANG_GUARD)
                .expect("the worker did not service the first handle");
            producer_registry.add_handle(arriving);
            added_tx.send(()).unwrap();
        });
        request(&registry, 1);
    });

    request(&registry, 1);
    assert_eq!(early.requests.load(Ordering::Relaxed), 1);
    assert_eq!(late.requested.load(Ordering::Relaxed), 1);
    request(&registry, 1);
    assert_eq!(early.requests.load(Ordering::Relaxed), 2);

    registry.remove_thread();
    assert_eq!(Arc::strong_count(&early), 2);
    assert_eq!(Arc::strong_count(&late), 2);
}

#[test]
fn a_thread_that_never_registers_sees_no_handles() {
    let registry = registry();
    let handle = Handle::new(0);
    registry.add_handle(handle.clone());

    request(&registry, 10);

    assert_eq!(handle.requested.load(Ordering::Relaxed), 0);
}

#[test]
fn registering_workers_skip_completed_handles_during_an_overlapping_compaction() {
    use std::sync::mpsc::{Receiver, SyncSender, sync_channel};
    use std::time::Duration;

    const HANG_GUARD: Duration = Duration::from_secs(15);

    struct GatedCompletion {
        handle: Handle,
        paused: AtomicBool,
        entered: SyncSender<()>,
        resume: LifecycleMutex<Receiver<()>>,
    }

    impl UpstreamHandle for GatedCompletion {
        fn sequence(&self) -> u64 {
            self.handle.sequence()
        }

        fn pull(
            &self,
            claim: &mut Claim,
            consumer: &mut dyn FnMut(FrameBox),
            stop: &mut dyn FnMut(&FrameBox) -> bool,
            demand: u64,
        ) -> Option<u64> {
            self.handle.pull(claim, consumer, stop, demand)
        }

        fn request(&self, claim: &mut Claim, demand: u64) {
            self.handle.request(claim, demand);
        }

        fn is_complete(&self) -> bool {
            if !self.paused.swap(true, Ordering::Relaxed) {
                self.entered.send(()).unwrap();
                self.resume
                    .lock()
                    .recv_timeout(HANG_GUARD)
                    .expect("the overlapping registration never released the compactor");
            }
            false
        }
    }

    let registry = registry();
    let (entered, waiting) = sync_channel(1);
    let (release, resume) = sync_channel(1);
    let first = Arc::new(GatedCompletion {
        handle: Handle::default(),
        paused: AtomicBool::new(false),
        entered,
        resume: LifecycleMutex::new(resume),
    });
    let complete = ReentrantHandle::new(&registry, ReentrySite::Register);
    registry.add_handle(first.clone());
    registry.add_handle(complete.clone());

    thread::scope(|scope| {
        let first_registry = registry.clone();
        let compactor = scope.spawn(move || first_registry.register());
        waiting
            .recv_timeout(HANG_GUARD)
            .expect("the compactor never reached its completion callback");
        complete.handle.complete.store(true, Ordering::Relaxed);
        registry.register();
        assert_eq!(complete.fast_calls.load(Ordering::Relaxed), 0);

        // Make a stale queue entry serviceable so a queued completed handle cannot hide in the test.
        complete.handle.complete.store(false, Ordering::Relaxed);
        let count = registry
            .with_thread_queue(UpstreamQueue::productive_handle_count)
            .unwrap();
        assert_eq!(count, 1);
        request(&registry, 1);
        assert_eq!(first.handle.requested.load(Ordering::Relaxed), 1);
        assert_eq!(complete.handle.requested.load(Ordering::Relaxed), 0);
        complete.handle.complete.store(true, Ordering::Relaxed);
        release.send(()).unwrap();
        compactor.join().unwrap();
    });
}

#[test]
fn complete_handles_are_not_handed_to_new_workers() {
    let registry = registry();
    let complete = Handle::new(0);
    registry.add_handle(complete.clone());
    complete.complete.store(true, Ordering::Relaxed);
    registry.remove_handle();

    registry.register();

    assert_eq!(registry.upstream_handle_count(), 0);
    assert_eq!(registry.thread_count(), 1);
    assert!(registry.state.lock().handles.is_empty());
    let queued = registry.with_thread_queue(|queue| queue.cached_upstream_count());
    assert_eq!(queued, Some(0));
}

#[test]
fn an_unregistered_cpu_has_no_rank() {
    let registry = registry();
    assert_eq!(registry.thread_rank(0), None);
    assert_eq!(registry.thread_rank(99), None);
}

#[test]
fn a_worker_ranks_its_cpu() {
    let registry = registry();
    registry.register_with(|| Some(3));
    assert_eq!(registry.thread_rank(3), Some(1));
    assert_eq!(registry.thread_rank(1), None);
    registry.remove_thread();
    assert_eq!(registry.thread_rank(3), None);
}

#[test]
fn performance_cpus_rank_first() {
    let registry = UpstreamRegistry::with_topology(8, CpuSet::from_words(&[0b0110]));
    let workers: Vec<_> = [0, 2, 5, 1]
        .into_iter()
        .map(|cpu| {
            let registry = registry.clone();
            let (registered, done) = (std::sync::mpsc::channel(), std::sync::mpsc::channel());
            let worker = thread::spawn(move || {
                registry.register_with(|| Some(cpu));
                registered.0.send(()).unwrap();
                done.1.recv().unwrap();
            });
            registered.1.recv().unwrap();
            (worker, done.0)
        })
        .collect();

    let ranks: Vec<_> = (0..8).map(|cpu| registry.thread_rank(cpu)).collect();
    assert_eq!(
        ranks,
        [Some(3), Some(1), Some(2), None, None, Some(4), None, None]
    );

    for (worker, done) in workers {
        done.send(()).unwrap();
        worker.join().unwrap();
    }
    assert!((0..8).all(|cpu| registry.thread_rank(cpu).is_none()));
}

#[test]
fn workers_without_a_known_cpu_count_but_have_no_rank() {
    let registry = registry();
    registry.register_with(|| None);
    assert_eq!(registry.thread_count(), 1);
    assert!((0..8).all(|cpu| registry.thread_rank(cpu).is_none()));
}

#[test]
fn a_dropped_registry_leaves_no_queue_behind() {
    let registry = registry();
    registry.register();
    drop(registry);
    let next = self::registry();
    next.register();
    let stale = THREAD_QUEUES.with(|queues| {
        queues
            .borrow()
            .iter()
            .filter(|queue| queue.registry.strong_count() == 0)
            .count()
    });
    assert_eq!(stale, 0);
}

#[test]
fn adding_many_live_handles_scans_linearly() {
    let registry = registry();
    let count = 512usize;
    let handles: Vec<_> = (0..count)
        .map(|sequence| {
            let handle = Handle::new(sequence as u64);
            registry.add_handle(handle.clone());
            handle
        })
        .collect();

    let total_checks: u64 = handles
        .iter()
        .map(|handle| handle.complete_checks.load(Ordering::Relaxed))
        .sum();
    assert!(
        total_checks <= (count * 2) as u64,
        "expected amortized O(H) checks across {count} attaches, got {total_checks}"
    );
    assert_eq!(registry.upstream_handle_count(), count as u64);
}

#[test]
fn churning_completed_handles_stays_bounded_and_linear() {
    let registry = registry();
    let live_count = 10usize;
    let churn_count = 500usize;
    let live: Vec<_> = (0..live_count)
        .map(|sequence| {
            let handle = Handle::new(sequence as u64);
            registry.add_handle(handle.clone());
            handle
        })
        .collect();

    let mut transient = Vec::with_capacity(churn_count);
    for index in 0..churn_count {
        let handle = Handle::new((live_count + index) as u64);
        registry.add_handle(handle.clone());
        handle.complete.store(true, Ordering::Relaxed);
        registry.remove_handle();
        transient.push(handle);
    }

    let max_expected_len = (live_count * 2).max(MIN_COMPACT_HANDLES) + 1;
    assert!(
        registry.state.lock().handles.len() <= max_expected_len,
        "retained handle list grew past bound: {} > {}",
        registry.state.lock().handles.len(),
        max_expected_len
    );
    let live_checks: u64 = live
        .iter()
        .map(|handle| handle.complete_checks.load(Ordering::Relaxed))
        .sum();
    let transient_checks: u64 = transient
        .iter()
        .map(|handle| handle.complete_checks.load(Ordering::Relaxed))
        .sum();
    assert!(
        transient_checks >= (churn_count - max_expected_len) as u64,
        "expected compacted transient handles to be checked, got {transient_checks}"
    );
    let total_checks = live_checks + transient_checks;
    assert!(
        total_checks <= ((live_count + churn_count) * 4) as u64,
        "expected linear checks under churn, got {total_checks}"
    );

    registry.register();
    assert_eq!(registry.state.lock().handles.len(), live_count);
    assert_eq!(registry.upstream_handle_count(), live_count as u64);
    for _ in 0..live_count {
        request(&registry, 1);
    }
    assert!(
        live.iter()
            .all(|handle| handle.requested.load(Ordering::Relaxed) == 1)
    );
}

#[test]
fn thread_queue_handle_reuses_queue_and_rejects_reentrant_borrow() {
    let registry = registry();
    let handle = registry.thread_queue_handle().unwrap();
    let via_handle = handle.with(|q| q as *mut UpstreamQueue as usize).unwrap();
    let via_registry = queue_address(&registry);
    assert_eq!(via_handle, via_registry);

    // Re-entrant borrows through either the handle or the registry return `None` without panicking.
    let nested = handle.with(|_| {
        let inner_handle = handle.with(|_| ());
        let inner_registry = registry.with_thread_queue(|_| ());
        (inner_handle, inner_registry)
    });
    assert_eq!(nested, Some((None, None)));

    // After the outer borrow ends, both paths borrow cleanly again.
    assert_eq!(
        handle.with(|q| q as *mut UpstreamQueue as usize),
        Some(via_handle)
    );
}

#[test]
fn wake_workers_bumps_epoch_unparks_registered_worker_and_is_lock_free() {
    use euhedral_data_structures::sync::HotScope;
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    const HANG_GUARD: Duration = Duration::from_secs(15);

    struct WakeOnDrop<'a>(&'a UpstreamRegistry);
    impl Drop for WakeOnDrop<'_> {
        fn drop(&mut self) {
            self.0.wake_workers();
        }
    }

    struct ReleaseOnDrop(Option<mpsc::Sender<()>>);
    impl ReleaseOnDrop {
        fn release(&mut self) {
            if let Some(tx) = self.0.take() {
                let _ = tx.send(());
            }
        }
    }
    impl Drop for ReleaseOnDrop {
        fn drop(&mut self) {
            self.release();
        }
    }

    let registry = registry();
    let initial_epoch = registry.wake_epoch();

    // 1. Unregistered external thread calling wake_workers inside HotScope takes zero lifecycle
    // locks and wakes a parked registered worker.
    let (ready_tx, ready_rx) = mpsc::channel();
    let (woken_tx, woken_rx) = mpsc::channel();
    thread::scope(|scope| {
        let _wake_guard = WakeOnDrop(&registry);
        let worker_registry = Arc::clone(&registry);
        let worker = scope.spawn(move || {
            worker_registry.register();
            let before = worker_registry.wake_epoch();
            let deadline = Instant::now() + HANG_GUARD;
            ready_tx.send(()).unwrap();
            while worker_registry.wake_epoch() == before {
                assert!(
                    Instant::now() < deadline,
                    "registered worker was not unparked by unregistered external wake_workers"
                );
                thread::park_timeout(deadline.saturating_duration_since(Instant::now()));
            }
            woken_tx.send(worker_registry.wake_epoch()).unwrap();
            worker_registry.remove_thread();
        });

        ready_rx
            .recv_timeout(HANG_GUARD)
            .expect("worker thread did not register");

        #[cfg(debug_assertions)]
        {
            let locks = HotScope::count_lifecycle_locks(|| registry.wake_workers());
            assert_eq!(
                locks, 0,
                "unregistered external wake_workers must take zero lifecycle locks"
            );
        }
        #[cfg(not(debug_assertions))]
        {
            let _hot = HotScope::enter();
            registry.wake_workers();
        }

        assert_eq!(registry.wake_epoch(), initial_epoch + 1);
        let observed = woken_rx
            .recv_timeout(HANG_GUARD)
            .expect("worker thread did not report external wakeup");
        assert_eq!(observed, initial_epoch + 1);
        worker.join().unwrap();
    });

    // 2. Registered worker calling wake_workers nested inside `with_view` immediately after a
    // peer worker registers still observes the fresh thread snapshot and unparks the peer while
    // taking zero lifecycle locks.
    registry.register();
    let epoch_before_nested = registry.wake_epoch();
    let (nested_ready_tx, nested_ready_rx) = mpsc::channel();
    let (nested_woken_tx, nested_woken_rx) = mpsc::channel();
    let (join_tx, join_rx) = mpsc::channel();
    let (unregister_tx, unregister_rx) = mpsc::channel();

    thread::scope(|scope| {
        let _wake_guard = WakeOnDrop(&registry);
        let mut unregister_guard = ReleaseOnDrop(Some(unregister_tx));
        let worker_registry = Arc::clone(&registry);
        let worker = scope.spawn(move || {
            join_rx
                .recv_timeout(HANG_GUARD)
                .expect("main thread did not enter with_view");
            worker_registry.register();
            let before = worker_registry.wake_epoch();
            let deadline = Instant::now() + HANG_GUARD;
            nested_ready_tx.send(()).unwrap();
            while worker_registry.wake_epoch() == before {
                assert!(
                    Instant::now() < deadline,
                    "newly registered worker was not unparked by wake_workers inside nested with_view"
                );
                thread::park_timeout(deadline.saturating_duration_since(Instant::now()));
            }
            nested_woken_tx.send(worker_registry.wake_epoch()).unwrap();
            unregister_rx
                .recv_timeout(HANG_GUARD)
                .expect("main thread did not release peer unregister gate");
            worker_registry.remove_thread();
        });

        registry.with_view(|_view| {
            join_tx.send(()).unwrap();
            nested_ready_rx
                .recv_timeout(HANG_GUARD)
                .expect("peer worker did not register during nested with_view");

            #[cfg(debug_assertions)]
            {
                let locks = HotScope::count_lifecycle_locks(|| registry.wake_workers());
                assert_eq!(
                    locks, 0,
                    "wake_workers inside nested with_view must take zero lifecycle locks"
                );
            }
            #[cfg(not(debug_assertions))]
            {
                let _hot = HotScope::enter();
                registry.wake_workers();
            }
        });

        assert_eq!(registry.wake_epoch(), epoch_before_nested + 1);
        let observed = nested_woken_rx
            .recv_timeout(HANG_GUARD)
            .expect("peer worker did not report nested wakeup");
        assert_eq!(observed, epoch_before_nested + 1);
        unregister_guard.release();
        worker.join().unwrap();
        // Peer unregister bumps wake_epoch because the main thread is still registered.
        assert_eq!(registry.wake_epoch(), epoch_before_nested + 2);
    });

    registry.remove_thread();
    let before_empty = registry.wake_epoch();
    registry.wake_workers();
    assert_eq!(registry.wake_epoch(), before_empty + 1);
}

#[test]
fn unregistering_primary_worker_wakes_remaining_worker_and_promotes_rank() {
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    const HANG_GUARD: Duration = Duration::from_secs(15);

    struct WakeOnDrop<'a>(&'a UpstreamRegistry);
    impl Drop for WakeOnDrop<'_> {
        fn drop(&mut self) {
            self.0.wake_workers();
        }
    }

    let registry = UpstreamRegistry::with_topology(4, CpuSet::from_words(&[0b0001]));
    registry.register_with(|| Some(0));
    assert_eq!(registry.thread_rank(0), Some(1));

    let (ready_tx, ready_rx) = mpsc::channel();
    let (promoted_tx, promoted_rx) = mpsc::channel();

    thread::scope(|scope| {
        let _wake_guard = WakeOnDrop(&registry);
        let peer_registry = Arc::clone(&registry);
        let peer = scope.spawn(move || {
            peer_registry.register_with(|| Some(1));
            assert_eq!(peer_registry.thread_rank(1), Some(2));
            let before = peer_registry.wake_epoch();
            let deadline = Instant::now() + HANG_GUARD;
            ready_tx.send(before).unwrap();
            while peer_registry.wake_epoch() == before {
                assert!(
                    Instant::now() < deadline,
                    "rank-2 worker stayed parked after rank-1 primary unregistered"
                );
                thread::park_timeout(deadline.saturating_duration_since(Instant::now()));
            }
            let new_rank = peer_registry.thread_rank(1);
            promoted_tx.send(new_rank).unwrap();
            peer_registry.remove_thread();
        });

        let before = ready_rx
            .recv_timeout(HANG_GUARD)
            .expect("rank-2 worker did not register");

        // Unregistering the rank-1 primary worker promotes CPU 1 to rank 1 and wakes it
        // automatically without any explicit wake_workers call.
        registry.remove_thread();
        assert!(registry.wake_epoch() > before);

        let new_rank = promoted_rx
            .recv_timeout(HANG_GUARD)
            .expect("rank-2 worker did not wake when primary unregistered");
        assert_eq!(new_rank, Some(1));
        peer.join().unwrap();
    });
}

#[test]
fn unregistering_last_worker_drains_handles_and_serves_concurrent_wake_on_reuse() {
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    const HANG_GUARD: Duration = Duration::from_secs(15);

    struct WakeOnDrop<'a>(&'a UpstreamRegistry);
    impl Drop for WakeOnDrop<'_> {
        fn drop(&mut self) {
            self.0.wake_workers();
        }
    }

    let registry = registry();

    // Register a sole worker, wake once so wake_handles holds its Thread handle, then unregister it.
    registry.register();
    registry.wake_workers();
    let epoch_after_first = registry.wake_epoch();
    registry.remove_thread();

    // The departing worker's Thread handle was drained without bumping wake_epoch.
    assert_eq!(registry.wake_epoch(), epoch_after_first);
    assert!(registry.wake_handles.pending.is_empty_seq_cst());
    assert!(
        registry
            .wake_handles
            .threads
            .try_claim()
            .expect("wake_handles claim is free")
            .threads
            .is_empty()
    );

    // Reuse the registry with a new worker and verify that a wake_workers() call that loses
    // try_claim() while another thread holds the claim is served by drain_wakes() without loss.
    let (ready_tx, ready_rx) = mpsc::channel();
    let (woken_tx, woken_rx) = mpsc::channel();
    thread::scope(|scope| {
        let _wake_guard = WakeOnDrop(&registry);
        let worker_registry = Arc::clone(&registry);
        let worker = scope.spawn(move || {
            worker_registry.register();
            let before = worker_registry.wake_epoch();
            let deadline = Instant::now() + HANG_GUARD;
            ready_tx.send(before).unwrap();
            while worker_registry.wake_epoch() == before {
                assert!(
                    Instant::now() < deadline,
                    "reused registry worker was not woken after contended wake_workers + drain_wakes"
                );
                thread::park_timeout(deadline.saturating_duration_since(Instant::now()));
            }
            woken_tx.send(worker_registry.wake_epoch()).unwrap();
            worker_registry.remove_thread();
        });

        let before = ready_rx
            .recv_timeout(HANG_GUARD)
            .expect("reused worker did not register");

        // Hold the wake claim while a peer calls wake_workers() so the peer bumps wake_epoch,
        // loses try_claim(), and returns expecting the claim holder / drain_wakes() to serve it.
        let held = registry
            .wake_handles
            .threads
            .try_claim()
            .expect("wake_handles claim is free");
        let caller_registry = Arc::clone(&registry);
        scope
            .spawn(move || caller_registry.wake_workers())
            .join()
            .unwrap();
        assert_eq!(registry.wake_epoch(), before + 1);
        held.release_seq_cst();

        // drain_wakes() must observe the unserved wake_epoch and pending thread snapshot and
        // unpark the newly registered worker.
        registry.drain_wakes();

        let observed = woken_rx
            .recv_timeout(HANG_GUARD)
            .expect("reused worker was not unparked by drain_wakes");
        assert_eq!(observed, before + 1);
        worker.join().unwrap();
    });
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReentrySite {
    Completion,
    FastDispatch,
    Register,
    RegisterFromCompletion,
    Drop,
}

struct ReentrantHandle {
    handle: Handle,
    registry: Weak<UpstreamRegistry>,
    nested: Arc<Handle>,
    site: ReentrySite,
    reentered: AtomicBool,
    fast_calls: AtomicUsize,
}

impl ReentrantHandle {
    fn new(registry: &Arc<UpstreamRegistry>, site: ReentrySite) -> Arc<Self> {
        Arc::new(Self {
            handle: Handle {
                sequence: 1,
                ..Handle::default()
            },
            registry: Arc::downgrade(registry),
            nested: Handle::new(2),
            site,
            reentered: AtomicBool::new(false),
            fast_calls: AtomicUsize::new(0),
        })
    }

    fn add_nested(&self, site: ReentrySite) {
        if self.site == site && !self.reentered.swap(true, Ordering::Relaxed) {
            let registry = self.registry.upgrade().unwrap();
            assert!(
                registry.state.try_lock().is_some(),
                "the callback cannot add its nested handle while the registry is locked"
            );
            registry.add_handle(self.nested.clone());
        }
    }
    fn register_again(&self, site: ReentrySite) {
        if self.site == site && !self.reentered.swap(true, Ordering::Relaxed) {
            let registry = self.registry.upgrade().unwrap();
            assert!(
                registry.state.try_lock().is_some(),
                "register callback ran under the registry lock"
            );
            registry.register();
        }
    }
}

impl UpstreamHandle for ReentrantHandle {
    fn sequence(&self) -> u64 {
        self.handle.sequence()
    }

    fn pull(
        &self,
        claim: &mut Claim,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> Option<u64> {
        self.handle.pull(claim, consumer, stop, demand)
    }

    fn request(&self, claim: &mut Claim, demand: u64) {
        self.handle.request(claim, demand);
    }

    fn is_complete(&self) -> bool {
        self.add_nested(ReentrySite::Completion);
        self.register_again(ReentrySite::RegisterFromCompletion);
        self.handle.is_complete()
    }

    fn fast_handle_erased(&self) -> Option<Box<dyn std::any::Any>> {
        self.fast_calls.fetch_add(1, Ordering::Relaxed);
        self.add_nested(ReentrySite::FastDispatch);
        self.register_again(ReentrySite::Register);
        None
    }
}

impl Drop for ReentrantHandle {
    fn drop(&mut self) {
        self.add_nested(ReentrySite::Drop);
    }
}

#[test]
fn registering_workers_receive_handles_added_by_completion_callbacks() {
    let registry = registry();
    let handle = ReentrantHandle::new(&registry, ReentrySite::Completion);
    registry.add_handle(handle.clone());
    registry.register();

    request(&registry, 1);
    request(&registry, 1);

    assert_eq!(registry.upstream_handle_count(), 2);
    assert_eq!(handle.handle.requested.load(Ordering::Relaxed), 1);
    assert_eq!(handle.nested.requested.load(Ordering::Relaxed), 1);
}

#[test]
fn workers_receive_handles_added_by_fast_dispatch_callbacks() {
    let registry = registry();
    registry.register();
    let handle = ReentrantHandle::new(&registry, ReentrySite::FastDispatch);
    registry.add_handle(handle.clone());

    request(&registry, 1);
    request(&registry, 1);

    assert_eq!(registry.upstream_handle_count(), 2);
    assert_eq!(handle.handle.requested.load(Ordering::Relaxed), 1);
    assert_eq!(handle.nested.requested.load(Ordering::Relaxed), 1);
}

#[test]
fn registering_workers_receive_handles_added_by_removed_handle_drop() {
    let registry = registry();
    let handle = ReentrantHandle::new(&registry, ReentrySite::Drop);
    let nested = handle.nested.clone();
    registry.add_handle(handle.clone());
    handle.handle.complete.store(true, Ordering::Relaxed);
    registry.remove_handle();
    drop(handle);

    registry.register();
    request(&registry, 1);

    assert_eq!(registry.upstream_handle_count(), 1);
    assert_eq!(nested.requested.load(Ordering::Relaxed), 1);
}

#[test]
fn a_worker_is_seeded_once_when_its_completion_callback_registers_again() {
    let registry = registry();
    let handle = ReentrantHandle::new(&registry, ReentrySite::RegisterFromCompletion);
    registry.add_handle(handle.clone());

    registry.register();
    request(&registry, 1);

    assert!(handle.reentered.load(Ordering::Relaxed));
    assert_eq!(registry.thread_count(), 1);
    assert_eq!(handle.fast_calls.load(Ordering::Relaxed), 1);
    assert_eq!(handle.handle.requested.load(Ordering::Relaxed), 1);
}

#[test]
fn a_worker_is_seeded_once_when_its_dispatch_callback_registers_again() {
    let registry = registry();
    let handle = ReentrantHandle::new(&registry, ReentrySite::Register);
    registry.add_handle(handle.clone());

    registry.register();
    request(&registry, 1);

    assert!(handle.reentered.load(Ordering::Relaxed));
    assert_eq!(registry.thread_count(), 1);
    assert_eq!(handle.fast_calls.load(Ordering::Relaxed), 1);
    assert_eq!(handle.handle.requested.load(Ordering::Relaxed), 1);
}

#[test]
fn interrupted_handle_publication_releases_the_attached_source() {
    use crate::flow_control::{LatticeHotSource, LatticeVertex};
    use crate::generics::LatticeSource;
    use std::panic::{self, AssertUnwindSafe};

    struct BrokenHandle;

    impl UpstreamHandle for BrokenHandle {
        fn sequence(&self) -> u64 {
            0
        }

        fn pull(
            &self,
            _claim: &mut Claim,
            _consumer: &mut dyn FnMut(FrameBox),
            _stop: &mut dyn FnMut(&FrameBox) -> bool,
            _demand: u64,
        ) -> Option<u64> {
            None
        }

        fn request(&self, _claim: &mut Claim, _demand: u64) {}

        fn is_complete(&self) -> bool {
            panic!("the handle failed during publication");
        }
    }

    let registry = registry();
    registry.add_handle(Arc::new(BrokenHandle));
    for sequence in 1..MIN_COMPACT_HANDLES as u64 {
        registry.add_handle(Handle::new(sequence));
    }
    let live_handles = registry.upstream_handle_count();
    let vertex = LatticeVertex::new(&registry, "interrupted-registration", 1);
    let source = Arc::new(LatticeHotSource::new());
    let source_ref = Arc::downgrade(&source);

    let failure = panic::catch_unwind(AssertUnwindSafe(|| vertex.ingest(source.clone())))
        .err()
        .expect("registry publication never panicked");

    assert_eq!(
        failure.downcast_ref::<&str>(),
        Some(&"the handle failed during publication")
    );
    assert!(source.is_complete());
    assert_eq!(registry.upstream_handle_count(), live_handles);
    drop(source);
    assert!(source_ref.upgrade().is_none());
}
