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
    LockResult, Mutex, MutexGuard, RwLock, RwLockReadGuard, RwLockWriteGuard, TryLockResult,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub use locks::{recovered, recovered_try};
#[cfg(verus_keep_ghost)]
pub use specifications::{
    mutex_owner, mutex_value, poisoned_value, rw_read_owner, rw_read_value, rw_write_owner,
    rw_write_value,
};
#[cfg(verus_keep_ghost)]
use std::sync::TryLockError;

mod locks;
#[cfg(verus_keep_ghost)]
#[path = "lifecycle/verus/specifications.rs"]
mod specifications;

#[cfg(debug_assertions)]
use std::cell::{Cell, RefCell};
#[cfg(debug_assertions)]
use std::io::Write;
use std::marker::PhantomData;
#[cfg(debug_assertions)]
use std::panic::Location;
#[cfg(debug_assertions)]
use std::rc::Rc;
#[cfg(debug_assertions)]
use std::sync::PoisonError;
#[cfg(debug_assertions)]
use std::sync::atomic::{AtomicUsize, Ordering};
#[cfg(debug_assertions)]
use std::thread::ThreadId;

#[cfg(debug_assertions)]
thread_local! {
    static INLINE_SCOPES: RefCell<InlineScopes> = const { RefCell::new(InlineScopes {
        entries: [(0, false); 8],
        len: 0,
    }) };
    static LIVE_SCOPES: Cell<*const ScopeStack> = const { Cell::new(std::ptr::null()) };
    static CACHED_SCOPES: RefCell<Option<Rc<ScopeStack>>> = const { RefCell::new(None) };
}

#[cfg(debug_assertions)]
struct InlineScopes {
    entries: [(usize, bool); 8],
    len: usize,
}

#[cfg(debug_assertions)]
impl InlineScopes {
    fn push(&mut self, hot: bool) -> Option<usize> {
        if self.len == self.entries.len() {
            return None;
        }
        let id = next_scope_id(&self.entries[..self.len]);
        self.entries[self.len] = (id, hot);
        self.len += 1;
        Some(id)
    }

    fn remove(&mut self, id: usize) {
        let index = scope_index(&self.entries[..self.len], id);
        self.entries.copy_within(index + 1..self.len, index);
        self.len -= 1;
    }
}

#[cfg(debug_assertions)]
fn next_scope_id(scopes: &[(usize, bool)]) -> usize {
    scopes.last().map_or(0, |&(id, _)| {
        id.checked_add(1).expect("hot scope identity exhausted")
    })
}

#[cfg(debug_assertions)]
fn scope_index(scopes: &[(usize, bool)], id: usize) -> usize {
    scopes
        .iter()
        .rposition(|&(live, _)| live == id)
        .expect("closing a scope that is not open")
}

#[cfg(debug_assertions)]
#[derive(Default)]
struct ScopeStack(RefCell<Vec<(usize, bool)>>);

#[cfg(debug_assertions)]
impl Drop for ScopeStack {
    fn drop(&mut self) {
        LIVE_SCOPES.set(std::ptr::null());
    }
}

#[cfg(debug_assertions)]
struct ScopeEntry {
    overflow: Option<Rc<ScopeStack>>,
    id: usize,
}

// Scope entries expose no mutable state. Their private borrows end before caller code runs.
#[cfg(debug_assertions)]
impl std::panic::UnwindSafe for ScopeEntry {}

#[cfg(debug_assertions)]
impl std::panic::RefUnwindSafe for ScopeEntry {}

#[cfg(debug_assertions)]
impl ScopeEntry {
    fn open(hot: bool) -> Self {
        let ptr = LIVE_SCOPES.get();
        // SAFETY: A non-null pointer belongs to a live Rc on this thread.
        let has_overflow =
            unsafe { ptr.as_ref() }.is_some_and(|stack| !stack.0.borrow().is_empty());
        if !has_overflow && let Some(id) = INLINE_SCOPES.with_borrow_mut(|scopes| scopes.push(hot))
        {
            return Self { overflow: None, id };
        }
        let stack = if ptr.is_null() {
            let ptr = Rc::into_raw(Rc::new(ScopeStack::default()));
            LIVE_SCOPES.set(ptr);
            // SAFETY: This takes back the strong reference created by into_raw.
            let stack = unsafe { Rc::from_raw(ptr) };
            // During TLS teardown, the live guards keep the stack alive.
            let _ = CACHED_SCOPES.try_with(|cached| *cached.borrow_mut() = Some(stack.clone()));
            stack
        } else {
            // SAFETY: The cached stack or a guard owns this Rc on this thread.
            // The final owner clears the pointer before its allocation is freed.
            unsafe {
                Rc::increment_strong_count(ptr);
                Rc::from_raw(ptr)
            }
        };
        let id = {
            let mut scopes = stack.0.borrow_mut();
            let id = next_scope_id(&scopes);
            scopes.push((id, hot));
            id
        };
        Self {
            overflow: Some(stack),
            id,
        }
    }

    fn close(&self) {
        let Some(stack) = &self.overflow else {
            INLINE_SCOPES.with_borrow_mut(|scopes| scopes.remove(self.id));
            return;
        };
        let mut scopes = stack.0.borrow_mut();
        let index = scope_index(&scopes, self.id);
        scopes.remove(index);
    }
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
    #[cfg(debug_assertions)]
    entry: ScopeEntry,
    // The scope belongs to the current thread.
    _thread: PhantomData<*const ()>,
}

/// Suspends the hot scopes of the current thread; dropping it restores them.
#[must_use = "the scopes return when the guard drops"]
pub struct ColdGuard {
    #[cfg(debug_assertions)]
    entry: ScopeEntry,
    // The scope belongs to the current thread.
    _thread: PhantomData<*const ()>,
}

impl HotScope {
    /// Opens a hot scope on this thread.
    #[inline]
    pub fn enter() -> HotGuard {
        HotGuard {
            #[cfg(debug_assertions)]
            entry: ScopeEntry::open(true),
            _thread: PhantomData,
        }
    }

    /// Suspends every open hot scope of this thread for a lifecycle step.
    #[inline]
    pub fn leave() -> ColdGuard {
        ColdGuard {
            #[cfg(debug_assertions)]
            entry: ScopeEntry::open(false),
            _thread: PhantomData,
        }
    }

    /// Whether this thread is inside a hot scope. Always `false` in a release build.
    #[inline]
    pub fn active() -> bool {
        #[cfg(debug_assertions)]
        {
            // SAFETY: A non-null pointer belongs to a live Rc on this thread.
            unsafe { LIVE_SCOPES.get().as_ref() }
                .and_then(|stack| stack.0.borrow().last().map(|&(_, hot)| hot))
                .unwrap_or_else(|| {
                    INLINE_SCOPES.with_borrow(|scopes| {
                        scopes.entries[..scopes.len]
                            .last()
                            .is_some_and(|&(_, hot)| hot)
                    })
                })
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
        self.entry.close();
    }
}

impl Drop for ColdGuard {
    #[inline]
    fn drop(&mut self) {
        #[cfg(debug_assertions)]
        self.entry.close();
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

impl<T: std::fmt::Debug> std::fmt::Debug for LifecycleRwLock<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

#[cfg(test)]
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

#[verifier::external_body]
fn mutex_get_mut<T>(lock: &mut Mutex<T>) -> (out: ObservedLockCall<Mutex<T>, LockResult<&mut T>>)
    ensures out.1@.lock() == *old(lock), out.1@.outcome() == out.0,
        out.1@.access() == (Some(GrantedAccess::Owner)),
{
    (lock.get_mut(), Ghost::assume_new())
}

#[verifier::external_body]
fn rwlock_get_mut<T>(lock: &mut RwLock<T>) -> (out: ObservedLockCall<RwLock<T>, LockResult<&mut T>>)
    ensures out.1@.lock() == *old(lock), out.1@.outcome() == out.0,
        out.1@.access() == (Some(GrantedAccess::Owner)),
{
    (lock.get_mut(), Ghost::assume_new())
}

#[verifier::external_body]
fn mutex_into_inner<T>(lock: Mutex<T>) -> (out: ObservedLockCall<Mutex<T>, LockResult<T>>)
    ensures out.1@.lock() == lock, out.1@.outcome() == out.0,
        out.1@.access() == (Some(GrantedAccess::Owner)),
{
    (lock.into_inner(), Ghost::assume_new())
}

#[verifier::external_body]
fn rwlock_into_inner<T>(lock: RwLock<T>) -> (out: ObservedLockCall<RwLock<T>, LockResult<T>>)
    ensures out.1@.lock() == lock, out.1@.outcome() == out.0,
        out.1@.access() == (Some(GrantedAccess::Owner)),
{
    (lock.into_inner(), Ghost::assume_new())
}

impl<T> LifecycleMutex<T> {
    pub open spec fn owns_guard(&self, guard: &MutexGuard<'_, T>) -> bool {
        mutex_owner(*guard) == self.primitive()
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

    pub closed spec fn primitive(&self) -> &RwLock<T> {
        &self.0
    }
}

} // verus!
