// verus: trusted
//! Locks for start, stop and rebalance, and the debug check that keeps them off the hot path.
//!
//! Code that runs per unit of work takes no lock. Locks remain for lifecycle work only: start, stop (shutdown, drop,
//! complete, close) and rebalance (attaching and detaching participants, resizing, moving work between owners).
//! [`LifecycleMutex`] and [`LifecycleRwLock`] are the lock types meant for that state, and each checks, in debug
//! builds, that it is not taken inside a [`HotScope`]. Code that runs per unit of work opens one, so a lifecycle lock
//! that such code reaches ends the test run instead of costing a stall in production.
//!
//! A violation prints "lifecycle lock taken inside a hot scope" with the location of the lock call and aborts the
//! process. A panic could be caught on the way out by code that treats a panic as the failure of one unit of work,
//! so the violation could pass unseen. A test that provokes a violation on purpose installs a hook
//! ([`HotScope::install_violation_hook`], debug builds only); the hook receives the location, and the lock then
//! proceeds. A hook that is not meant for a location forwards it to [`HotScope::report_default`].
//!
//! Release builds carry none of it: the scope is a no-op and the locks are the standard ones. A poisoned lock is
//! used as it stands.

// The wrappers are the one place a standard lock type is named.
#![allow(clippy::disallowed_types)]

use std::sync::{
    LockResult, Mutex, MutexGuard, PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard,
    TryLockResult,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(super) use specifications::mutex_value;
#[cfg(verus_keep_ghost)]
use specifications::{mutex_owner, poisoned_value, rw_read_owner, rw_write_owner};
#[cfg(verus_keep_ghost)]
use std::sync::TryLockError;

mod locks;
#[cfg(verus_keep_ghost)]
#[path = "lifecycle/verus/specifications.rs"]
mod specifications;

#[cfg(debug_assertions)]
use std::cell::Cell;
#[cfg(debug_assertions)]
use std::io::Write;
use std::marker::PhantomData;
#[cfg(debug_assertions)]
use std::panic::Location;
#[cfg(debug_assertions)]
use std::sync::atomic::{AtomicUsize, Ordering};
#[cfg(debug_assertions)]
use std::thread::ThreadId;

#[cfg(debug_assertions)]
thread_local! {
    /// How many hot scopes the current thread is inside.
    static DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// The installed violation hook, or `None` for the default (print and abort). Read only when a violation happens.
#[cfg(debug_assertions)]
static VIOLATION_HOOK: Mutex<Option<ViolationHook>> = Mutex::new(None);

#[cfg(debug_assertions)]
struct CountState {
    thread: Option<ThreadId>,
    previous: Option<ViolationHook>,
}

/// Serializes concurrent [`HotScope::count_lifecycle_locks`] calls; acquired outside [`HotScope`].
#[cfg(debug_assertions)]
static COUNT_TURN: LifecycleMutex<()> = LifecycleMutex::new(());

/// Active watching thread and previous hook for [`HotScope::count_lifecycle_locks`].
#[cfg(debug_assertions)]
static COUNT_STATE: Mutex<CountState> = Mutex::new(CountState {
    thread: None,
    previous: None,
});

/// Lifecycle lock count accumulated by the active [`HotScope::count_lifecycle_locks`] call.
#[cfg(debug_assertions)]
static COUNT_VIOLATIONS: AtomicUsize = AtomicUsize::new(0);

#[cfg(debug_assertions)]
fn count_hook(at: &'static Location<'static>) {
    let current = std::thread::current().id();
    let forward = {
        let state = COUNT_STATE.lock().unwrap_or_else(PoisonError::into_inner);
        if state.thread == Some(current) {
            COUNT_VIOLATIONS.fetch_add(1, Ordering::SeqCst);
            return;
        }
        state.previous
    };
    match forward {
        Some(hook) => hook(at),
        None => HotScope::report_default(at),
    }
}

/// What a debug build calls when a lifecycle lock is taken inside a hot scope, instead of aborting.
#[cfg(debug_assertions)]
pub type ViolationHook = fn(&'static Location<'static>);

/// Restores the previous violation hook when dropped.
#[cfg(debug_assertions)]
#[must_use = "the hook is removed when the guard drops"]
pub struct ViolationHookGuard {
    previous: Option<ViolationHook>,
}

#[cfg(debug_assertions)]
impl Drop for ViolationHookGuard {
    fn drop(&mut self) {
        *VIOLATION_HOOK
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = self.previous;
    }
}

/// Marks the code a thread runs once per unit of work, such as a cycle, a request, an offer or a completion.
///
/// [`enter`](Self::enter) opens a scope for the guard's lifetime; scopes nest. A lifecycle step that a hot path
/// legitimately reaches (the first initialization of a shared structure, the retirement of a replaced table) calls
/// [`leave`](Self::leave) first, which suspends the scopes until its guard drops. Every method does nothing in a
/// release build.
pub struct HotScope;

/// Keeps one hot scope open; dropping it closes the scope.
#[must_use = "the scope closes when the guard drops"]
pub struct HotGuard {
    // The depth is the current thread's: the guard stays on it.
    _thread: PhantomData<*const ()>,
}

/// Suspends the hot scopes of the current thread; dropping it restores them.
#[must_use = "the scopes return when the guard drops"]
pub struct ColdGuard {
    #[cfg(debug_assertions)]
    saved: u32,
    // The depth is the current thread's: the guard stays on it.
    _thread: PhantomData<*const ()>,
}

impl HotScope {
    /// Opens a hot scope on this thread.
    #[inline]
    pub fn enter() -> HotGuard {
        #[cfg(debug_assertions)]
        DEPTH.with(|depth| depth.set(depth.get() + 1));
        HotGuard {
            _thread: PhantomData,
        }
    }

    /// Suspends every open hot scope of this thread for a lifecycle step.
    #[inline]
    pub fn leave() -> ColdGuard {
        ColdGuard {
            #[cfg(debug_assertions)]
            saved: DEPTH.with(|depth| depth.replace(0)),
            _thread: PhantomData,
        }
    }

    /// Whether this thread is inside a hot scope. Always `false` in a release build.
    #[inline]
    pub fn active() -> bool {
        #[cfg(debug_assertions)]
        {
            DEPTH.with(|depth| depth.get() > 0)
        }
        #[cfg(not(debug_assertions))]
        {
            false
        }
    }

    /// Installs `hook` to receive violations instead of the abort, until the returned guard drops (also when the
    /// test panics). The hook is process-wide: it receives the violations of every thread, so a hook keeps the
    /// locations it expects and passes the rest to [`report_default`](Self::report_default).
    #[cfg(debug_assertions)]
    pub fn install_violation_hook(hook: ViolationHook) -> ViolationHookGuard {
        let previous = VIOLATION_HOOK
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .replace(hook);
        ViolationHookGuard { previous }
    }

    /// Runs `body` inside a [`HotScope`] and returns how many lifecycle locks `body` took on the
    /// calling thread.
    ///
    /// Thread safe across distinct threads: concurrent callers are serialized. Not re-entrant on
    /// the same thread. Violations on other threads are forwarded to the previously installed
    /// violation hook (or [`report_default`](Self::report_default)), and the previous hook is
    /// restored on return or unwind.
    #[cfg(debug_assertions)]
    pub fn count_lifecycle_locks(body: impl FnOnce()) -> usize {
        struct CountGuard {
            previous: Option<ViolationHook>,
        }

        impl Drop for CountGuard {
            fn drop(&mut self) {
                let mut hook = VIOLATION_HOOK
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner);
                *hook = self.previous;
                let mut state = COUNT_STATE.lock().unwrap_or_else(PoisonError::into_inner);
                state.thread = None;
            }
        }

        let _turn = {
            let _cold = Self::leave();
            COUNT_TURN.lock()
        };
        COUNT_VIOLATIONS.store(0, Ordering::SeqCst);
        let previous = {
            let mut hook = VIOLATION_HOOK
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            let previous = hook.replace(count_hook);
            let mut state = COUNT_STATE.lock().unwrap_or_else(PoisonError::into_inner);
            state.thread = Some(std::thread::current().id());
            state.previous = previous;
            previous
        };
        let _guard = CountGuard { previous };
        {
            let _hot = Self::enter();
            body();
        }
        let count = COUNT_VIOLATIONS.load(Ordering::SeqCst);
        drop(_guard);
        count
    }

    /// The default report: prints the location straight to stderr (a test harness's output capture would swallow
    /// it, and the abort discards what the capture holds) and aborts the process.
    #[cfg(debug_assertions)]
    pub fn report_default(at: &'static Location<'static>) -> ! {
        let _ = writeln!(
            std::io::stderr(),
            "lifecycle lock taken inside a hot scope, at {at} (thread {:?})",
            std::thread::current().name()
        );
        std::process::abort();
    }

    /// Reports a lifecycle lock taken inside a hot scope: to the hook, or by printing and aborting.
    #[cfg(debug_assertions)]
    #[cold]
    #[track_caller]
    fn violation() {
        let at = Location::caller();
        let hook = *VIOLATION_HOOK
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        match hook {
            Some(hook) => hook(at),
            None => Self::report_default(at),
        }
    }

    /// Reports a violation when a lifecycle lock is taken inside a hot scope.
    #[inline]
    #[track_caller]
    fn check_lifecycle_lock() {
        #[cfg(debug_assertions)]
        if Self::active() {
            Self::violation();
        }
    }
}

impl Drop for HotGuard {
    #[inline]
    fn drop(&mut self) {
        #[cfg(debug_assertions)]
        DEPTH.with(|depth| {
            debug_assert!(depth.get() > 0, "a hot scope closed twice");
            depth.set(depth.get().saturating_sub(1));
        });
    }
}

impl Drop for ColdGuard {
    #[inline]
    fn drop(&mut self) {
        #[cfg(debug_assertions)]
        DEPTH.with(|depth| depth.set(self.saved));
    }
}

verus! {

/// A mutex for lifecycle state. Poison is ignored, and in debug builds taking it inside a [`HotScope`] is a
/// violation.
pub struct LifecycleMutex<T>(Mutex<T>);
} // verus!

impl<T> LifecycleMutex<T> {
    /// A mutex holding `value`.
    pub const fn new(value: T) -> Self {
        Self(Mutex::new(value))
    }
}

impl<T: Default> Default for LifecycleMutex<T> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for LifecycleMutex<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

verus! {

/// A read-write lock for lifecycle state. Poison is ignored, and in debug builds taking it inside a [`HotScope`] is
/// a violation.
pub struct LifecycleRwLock<T>(RwLock<T>);
} // verus!

impl<T> LifecycleRwLock<T> {
    /// A lock holding `value`.
    pub const fn new(value: T) -> Self {
        Self(RwLock::new(value))
    }
}

impl<T: Default> Default for LifecycleRwLock<T> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for LifecycleRwLock<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

#[cfg(all(test, not(loom)))]
#[path = "../../tests/unit/sync/lifecycle.rs"]
mod tests;

verus! {
/// The access granted by the standard primitive while its result is held.
pub ghost enum GrantedAccess {
    Shared,
    Exclusive,
    Owner,
}

#[allow(dead_code, reason = "lock observations exist only in the proof")]
pub ghost struct LockCall<L, R> {
    lock: L,
    outcome: R,
    access: Option<GrantedAccess>,
}

impl<L, R> LockCall<L, R> {
    pub closed spec fn lock(&self) -> L {
        self.lock
    }

    pub closed spec fn access(&self) -> Option<GrantedAccess> {
        self.access
    }

    pub closed spec fn outcome(&self) -> R {
        self.outcome
    }
}

type ObservedLockCall<L, R> = (R, Ghost<LockCall<L, R>>);

#[verifier::external_body]
fn lock_mutex<'a, T>(lock: &'a Mutex<T>) -> (out: ObservedLockCall<&'a Mutex<T>, LockResult<MutexGuard<'a, T>>>)
    ensures out.1@.lock() == lock, out.1@.outcome() == out.0,
        out.1@.access() == (Some(GrantedAccess::Exclusive)),
        mutex_owner(if out.0 is Ok { out.0->Ok_0 } else { poisoned_value(out.0->Err_0) }) == lock,
{
    (lock.lock(), Ghost::assume_new())
}

#[verifier::external_body]
fn try_lock_mutex<'a, T>(
    lock: &'a Mutex<T>,
    Tracked(held): Tracked<Option<&MutexGuard<'a, T>>>,
) -> (out: ObservedLockCall<&'a Mutex<T>, TryLockResult<MutexGuard<'a, T>>>)
    requires held.is_some() ==> mutex_owner(*held.unwrap()) == lock,
    ensures
        held.is_some() ==> out.0 is Err && out.0->Err_0 is WouldBlock,
        match out.0 {
            Ok(guard) => mutex_owner(guard) == lock,
            Err(TryLockError::Poisoned(poisoned)) => mutex_owner(poisoned_value(poisoned)) == lock,
            Err(TryLockError::WouldBlock) => true,
        }, out.1@.lock() == lock, out.1@.outcome() == out.0,
        out.1@.access() == (if out.0 is Err && out.0->Err_0 is WouldBlock { None } else { Some(GrantedAccess::Exclusive) }),
{
    (lock.try_lock(), Ghost::assume_new())
}

#[verifier::external_body]
fn read_rwlock<'a, T>(lock: &'a RwLock<T>) -> (out: ObservedLockCall<&'a RwLock<T>, LockResult<RwLockReadGuard<'a, T>>>)
    ensures out.1@.lock() == lock, out.1@.outcome() == out.0,
        out.1@.access() == Some(GrantedAccess::Shared),
        rw_read_owner(if out.0 is Ok { out.0->Ok_0 } else { poisoned_value(out.0->Err_0) }) == lock,
{
    (lock.read(), Ghost::assume_new())
}

#[verifier::external_body]
fn write_rwlock<'a, T>(lock: &'a RwLock<T>) -> (out: ObservedLockCall<&'a RwLock<T>, LockResult<RwLockWriteGuard<'a, T>>>)
    ensures out.1@.lock() == lock, out.1@.outcome() == out.0,
        out.1@.access() == Some(GrantedAccess::Exclusive),
        rw_write_owner(if out.0 is Ok { out.0->Ok_0 } else { poisoned_value(out.0->Err_0) }) == lock,
{
    (lock.write(), Ghost::assume_new())
}

uninterp spec fn mutex_owned_value<T>(lock: Mutex<T>) -> T;
uninterp spec fn rwlock_owned_value<T>(lock: RwLock<T>) -> T;

#[verifier::external_body]
fn mutex_get_mut<T>(lock: &mut Mutex<T>) -> (out: ObservedLockCall<Mutex<T>, LockResult<&mut T>>)
    ensures out.1@.lock() == *old(lock), out.1@.outcome() == out.0,
        out.1@.access() == (Some(GrantedAccess::Owner)),
        *locks::recovered(out.0) == mutex_owned_value(*old(lock)),
        *final(locks::recovered(out.0)) == mutex_owned_value(*final(lock)),
{
    (lock.get_mut(), Ghost::assume_new())
}

#[verifier::external_body]
fn rwlock_get_mut<T>(lock: &mut RwLock<T>) -> (out: ObservedLockCall<RwLock<T>, LockResult<&mut T>>)
    ensures out.1@.lock() == *old(lock), out.1@.outcome() == out.0,
        out.1@.access() == (Some(GrantedAccess::Owner)),
        *locks::recovered(out.0) == rwlock_owned_value(*old(lock)),
        *final(locks::recovered(out.0)) == rwlock_owned_value(*final(lock)),
{
    (lock.get_mut(), Ghost::assume_new())
}

#[verifier::external_body]
fn mutex_into_inner<T>(lock: Mutex<T>) -> (out: ObservedLockCall<Mutex<T>, LockResult<T>>)
    ensures out.1@.lock() == lock, out.1@.outcome() == out.0,
        locks::recovered(out.0) == mutex_owned_value(lock),
        out.1@.access() == (Some(GrantedAccess::Owner)),
{
    (lock.into_inner(), Ghost::assume_new())
}

#[verifier::external_body]
fn rwlock_into_inner<T>(lock: RwLock<T>) -> (out: ObservedLockCall<RwLock<T>, LockResult<T>>)
    ensures out.1@.lock() == lock, out.1@.outcome() == out.0,
        locks::recovered(out.0) == rwlock_owned_value(lock),
        out.1@.access() == (Some(GrantedAccess::Owner)),
{
    (lock.into_inner(), Ghost::assume_new())
}

impl<T> LifecycleMutex<T> {
    pub open spec fn owns_guard(&self, guard: &MutexGuard<'_, T>) -> bool {
        mutex_owner(*guard) == self.primitive()
    }

    /// The value reached through exclusive access to the entire lock.
    pub closed spec fn owner_value(&self) -> T {
        mutex_owned_value(self.0)
    }

    pub closed spec fn primitive(&self) -> &Mutex<T> {
        &self.0
    }
}

impl<T> LifecycleRwLock<T> {
    pub open spec fn owns_read_guard(&self, guard: &RwLockReadGuard<'_, T>) -> bool {
        rw_read_owner(*guard) == self.primitive()
    }

    pub open spec fn owns_write_guard(&self, guard: &RwLockWriteGuard<'_, T>) -> bool {
        rw_write_owner(*guard) == self.primitive()
    }

    /// The value reached through exclusive access to the entire lock.
    pub closed spec fn owner_value(&self) -> T {
        rwlock_owned_value(self.0)
    }

    pub closed spec fn primitive(&self) -> &RwLock<T> {
        &self.0
    }
}

} // verus!
