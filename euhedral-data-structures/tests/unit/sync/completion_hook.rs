use super::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering as StdOrdering};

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
fn a_callback_panic_propagates_after_releasing_the_slot() {
    let hook = Arc::new(CompletionHook::new());
    let callback_hook = Arc::clone(&hook);
    assert!(
        hook.register(Box::new(move || {
            let claim = callback_hook
                .protocol
                .slot
                .try_claim()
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
