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
    hook.register(counting(&count));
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
    hook.register(Box::new(move || {
        let _ = slot.set(thread::current().id());
    }));
    assert_eq!(ran_on.get(), Some(&thread::current().id()));
}

#[test]
fn a_callback_runs_on_the_thread_that_fires() {
    let hook = CompletionHook::new();
    let ran_on = Arc::new(OnceLock::new());
    let slot = ran_on.clone();
    hook.register(Box::new(move || {
        let _ = slot.set(thread::current().id());
    }));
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
fn a_later_registration_replaces_an_earlier_one_that_has_not_run() {
    let hook = CompletionHook::new();
    let first = Arc::new(AtomicUsize::new(0));
    let second = Arc::new(AtomicUsize::new(0));
    hook.register(counting(&first));
    hook.register(counting(&second));
    hook.fire();
    assert_eq!(first.load(StdOrdering::SeqCst), 0);
    assert_eq!(second.load(StdOrdering::SeqCst), 1);
}

#[test]
fn a_callback_may_register_again_while_it_runs() {
    let hook = Arc::new(CompletionHook::new());
    let count = Arc::new(AtomicUsize::new(0));
    let inner = hook.clone();
    let again = count.clone();
    hook.register(Box::new(move || {
        inner.register(counting(&again));
    }));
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
    hook.register(counting(&count));
    drop(hook);
    assert_eq!(count.load(StdOrdering::SeqCst), 0);
}
