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
    struct DropCount(Arc<AtomicUsize>);

    impl Drop for DropCount {
        fn drop(&mut self) {
            self.0.fetch_add(1, StdOrdering::SeqCst);
        }
    }

    let calls = Arc::new(AtomicUsize::new(0));
    let drops = Arc::new(AtomicUsize::new(0));
    let called = Arc::clone(&calls);
    let captured = DropCount(Arc::clone(&drops));
    let hook = CompletionHook::new();
    assert!(
        hook.register(Box::new(move || {
            called.fetch_add(1, StdOrdering::SeqCst);
            drop(captured);
        }))
        .is_ok()
    );
    assert_eq!(calls.load(StdOrdering::SeqCst), 0);
    assert_eq!(drops.load(StdOrdering::SeqCst), 0);
    drop(hook);
    assert_eq!(calls.load(StdOrdering::SeqCst), 0);
    assert_eq!(drops.load(StdOrdering::SeqCst), 1);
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

#[test]
fn an_occupied_slot_registrant_runs_the_stored_callback_after_a_concurrent_fire() {
    let hook = CompletionHook::new();
    let ran_on = Arc::new(OnceLock::new());
    let recorded = Arc::clone(&ran_on);
    assert!(
        hook.register(Box::new(move || {
            recorded.set(thread::current().id()).expect("runs once");
        }))
        .is_ok()
    );

    let mut order = HookOrder::begin();
    assert!(!hook.load_fired(&mut order));
    let slot = hook
        .claim_slot(&mut order)
        .expect("the second registration claims the slot");
    thread::scope(|scope| {
        assert!(scope.spawn(|| hook.fire()).join().unwrap());
    });
    assert!(
        ran_on.get().is_none(),
        "the firing thread could not take the slot"
    );

    let refused_runs = Arc::new(AtomicUsize::new(0));
    let callback = counting(&refused_runs);
    let identity = &*callback as *const (dyn FnOnce() + Send);
    let refused = hook
        .register_claimed(slot, callback, &mut order)
        .expect_err("the slot is occupied");
    assert_eq!(ran_on.get(), Some(&thread::current().id()));
    assert!(std::ptr::addr_eq(identity, &*refused));
    assert_eq!(refused_runs.load(StdOrdering::SeqCst), 0);
    refused();
    assert_eq!(refused_runs.load(StdOrdering::SeqCst), 1);
}

#[test]
fn a_callback_panic_propagates_after_releasing_the_slot() {
    use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

    let hook = Arc::new(CompletionHook::new());
    let callback_hook = Arc::clone(&hook);
    assert!(
        hook.register(Box::new(move || {
            let claim = callback_hook
                .claim_slot(&mut HookOrder::begin())
                .expect("invocation must happen after release");
            drop(claim);
            resume_unwind(Box::new("stored callback"));
        }))
        .is_ok()
    );
    let panic =
        catch_unwind(AssertUnwindSafe(|| hook.fire())).expect_err("callback panic propagates");
    assert_eq!(panic.downcast_ref::<&str>(), Some(&"stored callback"));
    assert!(!hook.fire(), "the firing transition already happened");
}
