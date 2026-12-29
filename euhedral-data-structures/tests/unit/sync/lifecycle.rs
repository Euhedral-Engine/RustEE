use super::*;
use std::sync::Arc;

#[test]
fn a_lifecycle_lock_outside_a_hot_scope_locks() {
    let mutex = LifecycleMutex::new(1);
    *mutex.lock() += 1;
    assert_eq!(*mutex.lock(), 2);
    let rw = LifecycleRwLock::new(5);
    *rw.write() += 1;
    assert_eq!(*rw.read(), 6);
    assert!(!HotScope::active());
}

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
fn every_lock_call_reports_inside_a_hot_scope() {
    let mutex = LifecycleMutex::new(());
    let rw = LifecycleRwLock::new(());
    let places = violations::recorded(|| {
        let _hot = HotScope::enter();
        drop(rw.read());
        drop(rw.write());
        drop(mutex.try_lock());
    });
    assert_eq!(places.len(), 3, "{places:?}");
}

#[cfg(debug_assertions)]
#[test]
fn no_report_outside_a_hot_scope_or_while_left() {
    let mutex = LifecycleMutex::new(());
    let places = violations::recorded(|| {
        drop(mutex.lock());
        let _hot = HotScope::enter();
        let _cold = HotScope::leave();
        drop(mutex.lock());
    });
    assert!(places.is_empty(), "{places:?}");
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
fn a_scope_belongs_to_its_thread() {
    let _hot = HotScope::enter();
    let other = std::thread::spawn(HotScope::active);
    assert!(!other.join().unwrap());
}

#[test]
fn a_poisoned_lifecycle_lock_still_locks() {
    let mutex = Arc::new(LifecycleMutex::new(7));
    let rw = Arc::new(LifecycleRwLock::new(8));
    let (m, r) = (Arc::clone(&mutex), Arc::clone(&rw));
    let _ = std::thread::spawn(move || {
        let _m = m.lock();
        let _r = r.write();
        panic!("poison both");
    })
    .join();
    assert_eq!(*mutex.lock(), 7);
    assert_eq!(*rw.read(), 8);
    assert!(mutex.try_lock().is_some());
}

#[test]
fn try_lock_reports_a_held_mutex() {
    let mutex = LifecycleMutex::new(());
    let held = mutex.lock();
    assert!(mutex.try_lock().is_none());
    drop(held);
    assert!(mutex.try_lock().is_some());
}

#[test]
fn a_poisoned_lock_gives_its_exclusive_owner_the_value() {
    let mut mutex = LifecycleMutex::new(7);
    let mut rw = LifecycleRwLock::new(8);
    let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _mutex_guard = mutex.lock();
        let _write_guard = rw.write();
        panic!("poison both locks");
    }));
    assert!(unwound.is_err());

    *mutex.get_mut() += 10;
    *rw.get_mut() += 20;

    assert_eq!(mutex.into_inner(), 17);
    assert_eq!(rw.into_inner(), 28);
}

#[test]
fn reacquiring_a_lifecycle_lock_observes_the_last_write() {
    let mut mutex = LifecycleMutex::new(0);
    let mut rw = LifecycleRwLock::new(0);
    *mutex.get_mut() = 73;
    *rw.get_mut() = 73;

    *mutex.lock() = 42;
    *rw.write() = 42;

    assert_eq!(*mutex.lock(), 42);
    assert_eq!(*rw.read(), 42);
    assert_eq!(mutex.into_inner(), 42);
    assert_eq!(rw.into_inner(), 42);
}
