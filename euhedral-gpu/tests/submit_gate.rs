//! Public-API contract and concurrency tests for `SubmitGate`.

#![allow(
    clippy::disallowed_methods,
    reason = "concurrency tests drive deterministic interleavings across scoped threads with atomic gates"
)]

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
#[cfg(not(miri))]
use std::time::{Duration, Instant};

use euhedral_gpu::lanes::{
    ExclusiveSubmitGuard as ModExclusiveSubmitGuard, SharedSubmitGuard as ModSharedSubmitGuard,
    SubmitGate as ModSubmitGate,
};
use euhedral_gpu::{ExclusiveSubmitGuard, SharedSubmitGuard, SubmitGate};

#[cfg(not(miri))]
const HANG_GUARD: Duration = Duration::from_secs(10);

fn assert_send_sync<T: Send + Sync>() {}

fn wait_until(what: &str, mut cond: impl FnMut() -> bool) {
    #[cfg(not(miri))]
    let deadline = Instant::now() + HANG_GUARD;
    while !cond() {
        #[cfg(not(miri))]
        assert!(Instant::now() < deadline, "timed out waiting for: {what}");
        #[cfg(miri)]
        let _ = what;
        std::thread::yield_now();
    }
}

#[test]
fn types_are_reexported_and_send_sync() {
    assert_send_sync::<SubmitGate>();
    assert_send_sync::<ModSubmitGate>();
    let gate = SubmitGate::new();
    assert!(!gate.is_exclusive());
    assert_eq!(gate.shared_count(), 0);
    let shared: SharedSubmitGuard<'_> = gate.enter_shared();
    let shared: ModSharedSubmitGuard<'_> = shared;
    drop(shared);
    let exclusive: ExclusiveSubmitGuard<'_> = gate.enter_exclusive();
    let exclusive: ModExclusiveSubmitGuard<'_> = exclusive;
    drop(exclusive);
}

#[test]
fn try_enter_refusal_contract_leaves_state_unchanged() {
    let gate = SubmitGate::default();
    assert_eq!(gate.shared_count(), 0);
    assert!(!gate.is_exclusive());

    let s1 = gate.try_enter_shared().expect("uncontended shared");
    let s2 = gate.try_enter_shared().expect("second concurrent shared");
    assert_eq!(gate.shared_count(), 2);
    assert!(!gate.is_exclusive());

    // Exclusive refusal leaves active shared count intact.
    assert!(gate.try_enter_exclusive().is_none());
    assert_eq!(gate.shared_count(), 2);
    assert!(!gate.is_exclusive());

    drop(s1);
    assert_eq!(gate.shared_count(), 1);
    assert!(gate.try_enter_exclusive().is_none());
    drop(s2);
    assert_eq!(gate.shared_count(), 0);

    let ex = gate.try_enter_exclusive().expect("uncontended exclusive");
    assert!(gate.is_exclusive());
    assert_eq!(gate.shared_count(), 0);

    // Refusals while exclusive is held leave state unchanged.
    assert!(gate.try_enter_shared().is_none());
    assert!(gate.try_enter_exclusive().is_none());
    assert!(gate.is_exclusive());
    assert_eq!(gate.shared_count(), 0);

    drop(ex);
    assert!(!gate.is_exclusive());
    assert_eq!(gate.shared_count(), 0);
}

#[test]
fn panic_unwind_releases_shared_and_exclusive_guards_cleanly() {
    let gate = SubmitGate::new();

    let res = catch_unwind(AssertUnwindSafe(|| {
        let _shared = gate.enter_shared();
        assert_eq!(gate.shared_count(), 1);
        panic!("simulated panic under shared guard");
    }));
    assert!(res.is_err());
    assert_eq!(gate.shared_count(), 0);
    assert!(!gate.is_exclusive());

    let res = catch_unwind(AssertUnwindSafe(|| {
        let _exclusive = gate.enter_exclusive();
        assert!(gate.is_exclusive());
        panic!("simulated panic under exclusive guard");
    }));
    assert!(res.is_err());
    assert!(!gate.is_exclusive());
    assert_eq!(gate.shared_count(), 0);

    let _ok = gate
        .try_enter_exclusive()
        .expect("gate usable after unwind");
}

#[test]
fn concurrent_shared_guards_run_in_parallel() {
    const WORKERS: usize = 4;
    let gate = SubmitGate::new();
    let entered = AtomicUsize::new(0);
    let release = AtomicBool::new(false);

    std::thread::scope(|scope| {
        struct ReleaseOnDrop<'a>(&'a AtomicBool);
        impl Drop for ReleaseOnDrop<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Release);
            }
        }
        let _release_guard = ReleaseOnDrop(&release);

        for _ in 0..WORKERS {
            scope.spawn(|| {
                let _guard = gate.enter_shared();
                entered.fetch_add(1, Ordering::AcqRel);
                wait_until("all shared workers inside gate simultaneously", || {
                    release.load(Ordering::Acquire)
                });
            });
        }
        wait_until("all 4 shared guards active concurrently", || {
            entered.load(Ordering::Acquire) == WORKERS
        });
        assert_eq!(gate.shared_count(), WORKERS as u32);
        assert!(!gate.is_exclusive());
    });

    assert_eq!(gate.shared_count(), 0);
}

#[test]
fn waiting_exclusive_blocks_new_shared_for_writer_priority() {
    let gate = SubmitGate::new();
    let writer_started = AtomicBool::new(false);
    let writer_acquired = AtomicBool::new(false);
    let writer_release = AtomicBool::new(false);

    std::thread::scope(|scope| {
        struct UnwindCleanup<'a> {
            shared: Option<SharedSubmitGuard<'a>>,
            release: &'a AtomicBool,
        }
        impl Drop for UnwindCleanup<'_> {
            fn drop(&mut self) {
                self.shared.take();
                self.release.store(true, Ordering::Release);
            }
        }
        let mut cleanup = UnwindCleanup {
            shared: Some(gate.enter_shared()),
            release: &writer_release,
        };
        assert_eq!(gate.shared_count(), 1);

        scope.spawn(|| {
            writer_started.store(true, Ordering::Release);
            let _ex = gate.enter_exclusive();
            writer_acquired.store(true, Ordering::Release);
            wait_until("main thread releases exclusive writer", || {
                writer_release.load(Ordering::Acquire)
            });
        });

        // Wait until the writer has registered in `waiting`, which blocks new shared entries.
        wait_until("writer priority blocks new shared callers", || {
            writer_started.load(Ordering::Acquire) && gate.try_enter_shared().is_none()
        });
        assert!(!writer_acquired.load(Ordering::Acquire));
        assert_eq!(gate.shared_count(), 1);

        // Releasing the active shared guard lets the waiting exclusive writer acquire immediately.
        cleanup.shared.take();
        wait_until("writer acquires exclusive guard", || {
            writer_acquired.load(Ordering::Acquire)
        });
        assert!(gate.is_exclusive());
        assert!(gate.try_enter_shared().is_none());
        assert!(gate.try_enter_exclusive().is_none());
    });

    assert!(!gate.is_exclusive());
    assert_eq!(gate.shared_count(), 0);
}

#[test]
fn threaded_shared_and_exclusive_mutual_exclusion() {
    const SHARED_THREADS: usize = 3;
    const EXCLUSIVE_THREADS: usize = 2;
    const ROUNDS: usize = if cfg!(miri) { 12 } else { 200 };

    let gate = Arc::new(SubmitGate::new());
    let active_shared = Arc::new(AtomicUsize::new(0));
    let active_exclusive = Arc::new(AtomicUsize::new(0));
    let completed_shared = Arc::new(AtomicUsize::new(0));
    let completed_exclusive = Arc::new(AtomicUsize::new(0));

    std::thread::scope(|scope| {
        for _ in 0..SHARED_THREADS {
            let gate = gate.clone();
            let active_shared = active_shared.clone();
            let active_exclusive = active_exclusive.clone();
            let completed_shared = completed_shared.clone();
            scope.spawn(move || {
                for _ in 0..ROUNDS {
                    let _g = gate.enter_shared();
                    active_shared.fetch_add(1, Ordering::SeqCst);
                    assert_eq!(
                        active_exclusive.load(Ordering::SeqCst),
                        0,
                        "shared guard overlapped an active exclusive guard"
                    );
                    active_shared.fetch_sub(1, Ordering::SeqCst);
                    completed_shared.fetch_add(1, Ordering::Relaxed);
                }
            });
        }
        for _ in 0..EXCLUSIVE_THREADS {
            let gate = gate.clone();
            let active_shared = active_shared.clone();
            let active_exclusive = active_exclusive.clone();
            let completed_exclusive = completed_exclusive.clone();
            scope.spawn(move || {
                for _ in 0..ROUNDS {
                    let _g = gate.enter_exclusive();
                    let prev = active_exclusive.fetch_add(1, Ordering::SeqCst);
                    assert_eq!(prev, 0, "two exclusive guards overlapped");
                    assert_eq!(
                        active_shared.load(Ordering::SeqCst),
                        0,
                        "exclusive guard overlapped an active shared guard"
                    );
                    active_exclusive.fetch_sub(1, Ordering::SeqCst);
                    completed_exclusive.fetch_add(1, Ordering::Relaxed);
                }
            });
        }
    });

    assert_eq!(
        completed_shared.load(Ordering::Relaxed),
        SHARED_THREADS * ROUNDS
    );
    assert_eq!(
        completed_exclusive.load(Ordering::Relaxed),
        EXCLUSIVE_THREADS * ROUNDS
    );
    assert_eq!(gate.shared_count(), 0);
    assert!(!gate.is_exclusive());
}
