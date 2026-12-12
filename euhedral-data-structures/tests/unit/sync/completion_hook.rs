use super::*;
use std::sync::atomic::{AtomicUsize, Ordering as StdOrdering};
use std::sync::{Arc, OnceLock};
use std::thread;

fn counting(count: &Arc<AtomicUsize>) -> Callback {
    let count = count.clone();
    Box::new(move || {
        count.fetch_add(1, StdOrdering::SeqCst);
    })
}

#[test]
fn a_callback_registered_before_the_fire_runs_once_at_the_fire() {
    let hook = CompletionHook::new();
    let count = Arc::new(AtomicUsize::new(0));
    assert!(hook.register(counting(&count)).is_ok());
    assert_eq!(count.load(StdOrdering::SeqCst), 0, "not before the fire");
    assert!(hook.fire());
    assert_eq!(count.load(StdOrdering::SeqCst), 1);
    assert!(!hook.fire(), "a second fire does nothing");
    assert_eq!(count.load(StdOrdering::SeqCst), 1, "never twice");
}

#[test]
fn a_callback_registered_after_the_fire_runs_at_once_on_the_caller() {
    let hook = CompletionHook::new();
    assert!(hook.fire());
    let ran_on = Arc::new(OnceLock::new());
    let slot = ran_on.clone();
    assert!(
        hook.register(Box::new(move || {
            let _ = slot.set(thread::current().id());
        }))
        .is_ok()
    );
    assert_eq!(ran_on.get(), Some(&thread::current().id()));
}

#[test]
fn a_callback_runs_on_the_thread_that_fires() {
    let hook = CompletionHook::new();
    let ran_on = Arc::new(OnceLock::new());
    let slot = ran_on.clone();
    assert!(
        hook.register(Box::new(move || {
            let _ = slot.set(thread::current().id());
        }))
        .is_ok()
    );
    let firing = thread::scope(|scope| {
        scope
            .spawn(|| {
                hook.fire();
                thread::current().id()
            })
            .join()
            .unwrap()
    });
    assert_eq!(ran_on.get(), Some(&firing));
}

#[test]
fn a_second_registration_is_refused_and_the_first_stays() {
    let hook = CompletionHook::new();
    let first = Arc::new(AtomicUsize::new(0));
    let second = Arc::new(AtomicUsize::new(0));
    assert!(hook.register(counting(&first)).is_ok());
    let refused = hook.register(counting(&second)).expect_err("refused");
    hook.fire();
    assert_eq!(first.load(StdOrdering::SeqCst), 1);
    assert_eq!(second.load(StdOrdering::SeqCst), 0, "handed back unrun");
    refused();
    assert_eq!(second.load(StdOrdering::SeqCst), 1);
}

#[test]
fn a_rearmed_hook_holds_a_new_registration_until_the_next_fire() {
    let hook = CompletionHook::new();
    assert!(hook.fire());
    hook.rearm();
    let count = Arc::new(AtomicUsize::new(0));
    assert!(hook.register(counting(&count)).is_ok());
    assert_eq!(count.load(StdOrdering::SeqCst), 0);
    assert!(hook.fire());
    assert_eq!(count.load(StdOrdering::SeqCst), 1);
}

#[test]
fn the_drop_guard_fires_on_a_normal_exit_and_on_a_panic() {
    let hook = CompletionHook::new();
    let count = Arc::new(AtomicUsize::new(0));
    assert!(hook.register(counting(&count)).is_ok());
    drop(hook.fire_on_drop());
    assert_eq!(count.load(StdOrdering::SeqCst), 1);
    hook.rearm();
    assert!(hook.register(counting(&count)).is_ok());
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _guard = hook.fire_on_drop();
        panic!("between");
    }));
    assert!(outcome.is_err());
    assert_eq!(count.load(StdOrdering::SeqCst), 2);
}

#[test]
fn a_callback_may_register_again_while_it_runs() {
    let hook = Arc::new(CompletionHook::new());
    let count = Arc::new(AtomicUsize::new(0));
    let inner = hook.clone();
    let again = count.clone();
    assert!(
        hook.register(Box::new(move || {
            assert!(inner.register(counting(&again)).is_ok());
        }))
        .is_ok()
    );
    hook.fire();
    assert_eq!(
        count.load(StdOrdering::SeqCst),
        1,
        "ran at once, fired hook"
    );
}

#[test]
fn a_dropped_hook_that_never_fired_drops_its_callback_unrun() {
    let count = Arc::new(AtomicUsize::new(0));
    let hook = CompletionHook::new();
    assert!(hook.register(counting(&count)).is_ok());
    drop(hook);
    assert_eq!(count.load(StdOrdering::SeqCst), 0);
}

#[test]
fn a_registration_racing_a_fire_loses_nothing() {
    #[cfg(miri)]
    const ROUNDS: usize = 20;
    #[cfg(not(miri))]
    const ROUNDS: usize = 2_000;
    for _ in 0..ROUNDS {
        let hook = CompletionHook::new();
        let count = Arc::new(AtomicUsize::new(0));
        thread::scope(|scope| {
            scope.spawn(|| assert!(hook.register(counting(&count)).is_ok()));
            scope.spawn(|| hook.fire());
        });
        assert_eq!(count.load(StdOrdering::SeqCst), 1, "run once, never lost");
    }
}
