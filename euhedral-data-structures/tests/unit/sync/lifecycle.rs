use super::*;

/// Violations a test provoked, and the places they were reported at.
#[cfg(debug_assertions)]
mod violations {
    use super::*;

    static PLACES: Mutex<Vec<String>> = Mutex::new(Vec::new());
    /// The hook is process-wide, so the tests that install it take turns.
    static TURN: Mutex<()> = Mutex::new(());

    fn places() -> std::sync::MutexGuard<'static, Vec<String>> {
        PLACES.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Keeps the locations in this file; any other location is not a test's to swallow.
    fn record(at: &'static Location<'static>) {
        if at.file() == file!() {
            places().push(at.to_string());
        } else {
            HotScope::report_default(at);
        }
    }

    /// Runs `provoke` with the recorder installed and returns the places it was reported at.
    pub(super) fn recorded(provoke: impl FnOnce()) -> Vec<String> {
        let _turn = TURN.lock().unwrap_or_else(PoisonError::into_inner);
        places().clear();
        {
            let _hook = HotScope::install_violation_hook(record);
            provoke();
        }
        std::mem::take(&mut *places())
    }
}

#[cfg(debug_assertions)]
#[test]
fn a_lifecycle_lock_inside_a_hot_scope_reaches_the_hook_and_then_locks() {
    let mutex = LifecycleMutex::new(3);
    let places = violations::recorded(|| {
        let _hot = HotScope::enter();
        assert_eq!(*mutex.lock(), 3, "the lock proceeds after the report");
    });
    assert_eq!(places.len(), 1, "{places:?}");
    // The place is the lock call, in this file.
    assert!(places[0].contains("lifecycle.rs"), "{}", places[0]);
}

#[cfg(debug_assertions)]
#[test]
fn the_hook_is_restored_when_its_guard_drops_even_in_a_panic() {
    let mutex = LifecycleMutex::new(());
    let places = violations::recorded(|| {
        // An inner hook for a test that fails: its guard drops while the panic unwinds.
        fn other(_: &'static Location<'static>) {}
        let unwound = std::panic::catch_unwind(|| {
            let _inner = HotScope::install_violation_hook(other);
            panic!("a test fails while its hook is installed");
        });
        assert!(unwound.is_err());
        // The recorder is back: this violation reaches it.
        let _hot = HotScope::enter();
        drop(mutex.lock());
    });
    assert_eq!(places.len(), 1, "{places:?}");
}

/// The default report cannot be caught: code that catches panics would swallow one, so a panic could pass unseen.
#[cfg(all(debug_assertions, unix, not(miri)))]
#[test]
fn the_default_report_aborts_even_inside_catch_unwind() {
    use std::os::unix::process::ExitStatusExt;
    const CHILD: &str = "EUHEDRAL_LIFECYCLE_ABORT_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let mutex = LifecycleMutex::new(());
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _hot = HotScope::enter();
            drop(mutex.lock());
        }));
        // Reached only when the report was caught.
        std::process::exit(0);
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        // Under the harness's output capture, as an ordinary `cargo test` runs it.
        .args([
            "--exact",
            "sync::lifecycle::tests::the_default_report_aborts_even_inside_catch_unwind",
        ])
        .env(CHILD, "1")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.signal(), Some(6), "{stderr}");
    assert!(
        stderr.contains("lifecycle lock taken inside a hot scope, at ")
            && stderr.contains("lifecycle.rs")
            && stderr.contains("(thread "),
        "{stderr}"
    );
}

#[test]
fn leaving_the_hot_scope_allows_the_lock_and_restores_the_depth() {
    let mutex = LifecycleMutex::new(0);
    let outer = HotScope::enter();
    let inner = HotScope::enter();
    {
        let _cold = HotScope::leave();
        assert!(!HotScope::active());
        *mutex.lock() += 1;
    }
    // Release builds never report a scope.
    assert_eq!(HotScope::active(), cfg!(debug_assertions));
    drop(inner);
    assert_eq!(HotScope::active(), cfg!(debug_assertions));
    drop(outer);
    assert!(!HotScope::active());
    assert_eq!(*mutex.lock(), 1);
}

#[test]
fn a_poisoned_lock_gives_its_exclusive_owner_the_value() {
    let mut mutex = LifecycleMutex::new(7);
    let mut rw = LifecycleRwLock::new(8);
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut mutex_guard = mutex.lock();
        let mut write_guard = rw.write();
        *mutex_guard += 1;
        *write_guard += 1;
        panic!("poison both locks");
    }));
    assert!(unwound.is_err());

    assert_eq!(*mutex.lock(), 8);
    assert_eq!(*rw.read(), 9);
    assert_eq!(*mutex.try_lock().expect("a poisoned mutex is free"), 8);
    *mutex.get_mut() += 10;
    *rw.get_mut() += 20;

    assert_eq!(mutex.into_inner(), 18);
    assert_eq!(rw.into_inner(), 29);
}

#[test]
fn reacquiring_a_lifecycle_lock_observes_the_last_write() {
    let mut mutex = LifecycleMutex::new(0);
    let mut rw = LifecycleRwLock::new(0);
    *mutex.get_mut() = 73;
    *rw.get_mut() = 73;

    *mutex.lock() = 42;
    *rw.write() = 43;

    assert_eq!(*mutex.lock(), 42);
    assert_eq!(*rw.read(), 43);
    assert_eq!(mutex.into_inner(), 42);
    assert_eq!(rw.into_inner(), 43);
}

#[cfg(debug_assertions)]
#[test]
fn closing_a_suspended_hot_scope_leaves_the_thread_cold() {
    let hot = HotScope::enter();
    let cold = HotScope::leave();

    drop(hot);
    assert!(!HotScope::active());
    drop(cold);
    assert!(!HotScope::active());
}

#[cfg(debug_assertions)]
#[test]
fn a_hot_scope_opened_during_suspension_stays_hot_until_closed() {
    let outer = HotScope::enter();
    let cold = HotScope::leave();
    let inner = HotScope::enter();

    assert!(HotScope::active());
    drop(outer);
    assert!(HotScope::active());
    drop(cold);
    assert!(HotScope::active());
    drop(inner);
    assert!(!HotScope::active());
}

#[cfg(debug_assertions)]
#[test]
fn nested_suspensions_restore_only_live_hot_scopes() {
    let outer = HotScope::enter();
    let first = HotScope::leave();
    let inner = HotScope::enter();
    let second = HotScope::leave();

    drop(inner);
    assert!(!HotScope::active());
    drop(second);
    assert!(!HotScope::active());
    drop(first);
    assert!(HotScope::active());
    drop(outer);
    assert!(!HotScope::active());
}

#[cfg(debug_assertions)]
#[test]
fn a_guard_held_in_thread_local_storage_closes_on_thread_exit() {
    use std::cell::RefCell;

    thread_local! {
        static GUARD: RefCell<Option<HotGuard>> = const { RefCell::new(None) };
    }

    std::thread::spawn(|| {
        GUARD.with_borrow_mut(|guard| *guard = Some(HotScope::enter()));
        assert!(HotScope::active());
    })
    .join()
    .unwrap();
}

#[cfg(debug_assertions)]
#[test]
fn a_thread_local_destructor_can_enter_and_suspend_hot_scopes() {
    use std::sync::mpsc::channel;
    use std::time::Duration;

    struct Destructor(std::sync::mpsc::Sender<[bool; 5]>);
    impl Drop for Destructor {
        fn drop(&mut self) {
            let hot = HotScope::enter();
            let entered = HotScope::active();
            let cold = HotScope::leave();
            let suspended = HotScope::active();
            let nested = HotScope::enter();
            let reentered = HotScope::active();
            drop(nested);
            drop(cold);
            let restored = HotScope::active();
            drop(hot);
            let closed = HotScope::active();
            let _ = self
                .0
                .send([entered, suspended, reentered, restored, closed]);
        }
    }

    thread_local! {
        static DESTRUCTOR: RefCell<Option<Destructor>> = const { RefCell::new(None) };
    }

    let (report, observed) = channel();
    std::thread::spawn(move || {
        DESTRUCTOR.with_borrow_mut(|slot| *slot = Some(Destructor(report)));
        drop(HotScope::enter());
    })
    .join()
    .unwrap();

    assert_eq!(
        observed
            .recv_timeout(Duration::from_secs(10))
            .expect("the destructor did not report scope state"),
        [true, false, true, true, false],
    );
}

#[cfg(debug_assertions)]
#[test]
fn deep_suspension_preserves_guard_order_when_inline_scopes_close_first() {
    let mut outer: Vec<_> = (0..8).map(|_| HotScope::enter()).collect();
    let cold = HotScope::leave();
    drop(outer.remove(0));
    assert!(!HotScope::active());

    let nested = HotScope::enter();
    drop(cold);
    assert!(HotScope::active());
    drop(outer);
    assert!(HotScope::active());
    drop(nested);
    assert!(!HotScope::active());
}
