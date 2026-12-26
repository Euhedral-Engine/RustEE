use super::*;
#[cfg(not(loom))]
use crate::sync::ClaimGuard;
#[cfg(not(loom))]
use crate::sync::claim_cell::ReleaseSite;
#[cfg(not(loom))]
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
#[cfg(not(loom))]
use euhedral_weak_memory::thread_view::ViewSeen;
use std::sync::atomic::{AtomicUsize, Ordering as StdOrdering};
use std::sync::{Arc, OnceLock};
use std::thread;

#[cfg(not(loom))]
type TestOrder = LocalOrder;
#[cfg(loom)]
type TestOrder = HookOrder;

#[cfg(not(loom))]
type TestStoredCallback = progress::Entry<Callback>;
#[cfg(loom)]
type TestStoredCallback = StoredCallback;

#[cfg(not(loom))]
fn load_fired(hook: &CompletionHook, order: &mut TestOrder) -> bool {
    // Assumed: a fresh view token; this test-only read has no caller view to pass on.
    hook.protocol.fired.recheck(order, Tracked::assume_new()).0
}

#[cfg(loom)]
fn load_fired(hook: &CompletionHook, order: &mut TestOrder) -> bool {
    hook.load_fired(order)
}

#[cfg(not(loom))]
fn claim_slot<'a>(
    hook: &'a CompletionHook,
    _order: &mut TestOrder,
) -> Option<ClaimGuard<'a, Option<TestStoredCallback>>> {
    hook.protocol.slot.try_claim()
}

#[cfg(loom)]
fn claim_slot<'a>(
    hook: &'a CompletionHook,
    order: &mut TestOrder,
) -> Option<ClaimGuard<'a, Option<TestStoredCallback>>> {
    hook.claim_slot(order)
}

#[cfg(not(loom))]
fn register_with_view(
    hook: &CompletionHook,
    slot: ClaimGuard<'_, Option<TestStoredCallback>>,
    callback: TestStoredCallback,
    order: &mut TestOrder,
    view: Tracked<ViewSeen>,
    (mut call, ticket): (Tracked<Call>, Tracked<Pending>),
    (site, started): (Tracked<ReleaseSite>, Tracked<RegistrationStart>),
) -> Result<(), Callback> {
    let (result, callback, _, ticket, trace, recorded, _, fire_claim) = registration::finish(
        &hook.protocol.fired,
        &hook.protocol.slot,
        slot,
        callback,
        order,
        view,
        (ticket, site),
    );
    registration::finish_registration(
        hook.protocol.fired.progress(),
        registration::lend_call(&mut call),
        ticket,
        result,
        callback,
        registration::with_recheck(trace),
        (recorded, started, registration::claim_ref(&fire_claim)),
        |callback| callback(),
    )
    .0
}

#[cfg(not(loom))]
fn register_claimed(
    hook: &CompletionHook,
    slot: ClaimGuard<'_, Option<TestStoredCallback>>,
    callback: Callback,
    order: &mut TestOrder,
) -> Result<(), Callback> {
    let mut call = hook.protocol.fired.progress().open_call();
    let (ticket, submission, offer, site, started) = registration::start_registration(
        &hook.protocol.fired,
        registration::lend_call(&mut call),
        registration::ghost_of(&callback),
    );
    let offered = progress::Entry::new(callback, submission, offer);
    register_with_view(
        hook,
        slot,
        offered,
        order,
        // Assumed: a fresh view token; the native test entry has no caller view to pass on.
        Tracked::assume_new(),
        (call, ticket),
        (site, started),
    )
}

#[cfg(loom)]
fn register_claimed(
    hook: &CompletionHook,
    slot: ClaimGuard<'_, Option<TestStoredCallback>>,
    callback: Callback,
    order: &mut TestOrder,
) -> Result<(), Callback> {
    hook.register_claimed(slot, callback, order)
}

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

    let mut order = TestOrder::begin();
    assert!(!load_fired(&hook, &mut order));
    let slot = claim_slot(&hook, &mut order).expect("the second registration claims the slot");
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
    let refused =
        register_claimed(&hook, slot, callback, &mut order).expect_err("the slot is occupied");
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
            let claim = claim_slot(&callback_hook, &mut TestOrder::begin())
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
