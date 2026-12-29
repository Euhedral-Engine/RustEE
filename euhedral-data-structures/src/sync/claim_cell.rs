// verus: trusted
#[cfg(loom)]
use super::loom::{AtomicBool, Ordering, fence};
#[cfg(not(loom))]
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;

#[cfg(not(loom))]
use euhedral_weak_memory::thread_view::ViewSeen;
use std::cell::UnsafeCell;
use std::fmt;
use std::marker::PhantomData;
use std::mem;
#[cfg(loom)]
use std::ops::{Deref, DerefMut};
#[cfg(not(loom))]
use vstd::cell::pcell::PointsTo as PayloadPointsTo;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "claim_cell/verus/slot_occupancy.rs"]
pub(super) mod slot_occupancy;
#[cfg(verus_keep_ghost)]
pub(super) use slot_occupancy::{SlotRegistry, SlotToken, Visit};
#[cfg(all(not(loom), not(verus_keep_ghost)))]
pub(super) type SlotRegistry = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
pub(super) type SlotToken = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
pub(super) type Visit = ();

#[cfg(verus_keep_ghost)]
#[path = "claim_cell/verus/release_site.rs"]
pub(super) mod release_site;
#[cfg(verus_keep_ghost)]
pub(super) use release_site::{RecordedSite, ReleaseRegistry, ReleaseSite};
#[cfg(all(not(loom), not(verus_keep_ghost)))]
pub(super) type RecordedSite = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
pub(super) type ReleaseSite = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
pub(super) type ReleaseRegistry = ();

#[cfg(verus_keep_ghost)]
#[path = "claim_cell/verus/ownership.rs"]
pub(super) mod ownership;

#[cfg(not(loom))]
mod flag;
#[cfg(not(loom))]
mod guard;

#[cfg(all(not(loom), not(verus_keep_ghost)))]
use self::flag_erased::{ClaimToken, FlagInvariant, FlagRead, Instance, SharedMode, UnsharedMode};
#[cfg(all(not(loom), not(verus_keep_ghost)))]
pub(super) use self::flag_erased::{FailedRead, ReleaseOwner, ReleasedMessage};
#[cfg(all(not(loom), not(verus_keep_ghost)))]
pub(in crate::sync) use guard::UnsharedClaimCell;

#[cfg(all(not(loom), not(verus_keep_ghost)))]
mod flag_erased {
    pub(super) type Instance = ();
    pub(super) type ClaimToken = ();
    pub(super) type UnsharedMode = ();
    pub(super) type SharedMode = ();
    pub(super) type FlagRead = ();
    pub(in crate::sync) type FailedRead = ();
    pub(in crate::sync) type ReleasedMessage = ();
    pub(in crate::sync) type ReleaseOwner = ();
    pub(super) type FlagInvariant<T> = std::marker::PhantomData<T>;
}

#[cfg(verus_keep_ghost)]
pub use guard::{ClaimAttempt, StandaloneRelease, UnsharedClaimCell};
#[cfg(verus_keep_ghost)]
pub use ownership::{
    ClaimSample, ReleaseData, ReleaseOwner, ReleaseRole, claim_history, failure_precedes_free_tip,
    ordered_messages, release_still_in_history,
};

#[cfg(verus_keep_ghost)]
pub(super) type Instance = ownership::ClaimOwnership::Instance;
#[cfg(verus_keep_ghost)]
pub(super) type ClaimToken = ownership::ClaimOwnership::guard;
#[cfg(verus_keep_ghost)]
pub(super) type UnsharedMode = ownership::ClaimOwnership::unshared;
#[cfg(verus_keep_ghost)]
pub(super) type SharedMode = ownership::ClaimOwnership::shared;
#[cfg(verus_keep_ghost)]
pub type ClaimSnapshot = ownership::ClaimOwnership::samples;
#[cfg(verus_keep_ghost)]
pub type FailedRead = ownership::ClaimOwnership::failed_reads;
#[cfg(verus_keep_ghost)]
pub type FlagRead = ownership::ClaimOwnership::observed_states;
#[cfg(verus_keep_ghost)]
pub type ReleasedMessage = ownership::ClaimOwnership::released_messages;
verus! {
#[cfg(verus_keep_ghost)]
pub(super) type FlagInvariant<T> = euhedral_weak_memory::invariant::ObjectiveInvariant<
    (
        vstd::cell::CellId,
        vstd::tokens::InstanceId,
        vstd::cell::CellId,
        spec_fn(T) -> bool,
        Option<vstd::tokens::InstanceId>,
        spec_fn(T, Option<ReleaseOwner>) -> bool,
        Option<vstd::tokens::InstanceId>,
        spec_fn(T) -> Option<nat>,
    ),
    (
        euhedral_weak_memory::atomic_weak::AtomicPointsTo<bool>,
        (
            ownership::ClaimOwnership::current,
            (
                (Option<euhedral_weak_memory::thread_view::ViewAt<PayloadPointsTo<T>>>, Option<RecordedSite>),
                Option<SlotToken>,
            ),
        ),
    ),
    ownership::FlagPredicate,
>;

} // verus!

#[cfg(not(loom))]
use vstd::thread::IsThread;

verus! {

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
#[repr(transparent)]
struct RawPayload<T>(UnsafeCell<T>);

#[verifier::accept_recursive_types(T)]
struct ClaimPayload<T> {
    raw: RawPayload<T>,
    #[cfg(not(loom))]
    #[allow(dead_code, reason = "the constructor transfers this erased permission into the flag")]
    initialized: Tracked<Option<PayloadPointsTo<T>>>,
}

#[cfg(not(loom))]
impl<T> RawPayload<T> {
    pub uninterp spec fn id(&self) -> vstd::cell::CellId;
}

impl<T> ClaimPayload<T> {
    #[cfg(loom)]
    #[verifier::external_body]
    const fn new(value: T) -> Self
        opens_invariants none
        no_unwind
    {
        Self { raw: RawPayload(UnsafeCell::new(value)) }
    }

    #[cfg(loom)]
    #[verifier::external_body]
    fn get(&self) -> *mut T {
        self.raw.0.get()
    }

    #[cfg(not(loom))]
    pub closed spec fn id(&self) -> vstd::cell::CellId {
        self.raw.id()
    }

    #[cfg(not(loom))]
    #[inline(always)]
    #[verifier::external_body]
    const fn initialize(value: T) -> (cell: Self)
        ensures
            cell.initialized@.is_some(),
            cell.initialized@.unwrap().id() == cell.id(),
            *cell.initialized@.unwrap().value() == value,
        opens_invariants none
        no_unwind
    {
        Self { raw: RawPayload(UnsafeCell::new(value)), initialized: Tracked::assume_new() }
    }

    #[cfg(not(loom))]
    #[inline(always)]
    #[verifier::external_body]
    fn borrow<'a>(
        &'a self,
        Tracked(held): Tracked<&'a (ClaimToken, PayloadPointsTo<T>)>,
        Tracked(view): Tracked<ViewSeen>,
    ) -> (value: &'a T)
        requires held.1.id() == self.id(), view@.contains(held.0.value().1),
        ensures *value == *held.1.value(),
        opens_invariants none
        no_unwind
    {
        // SAFETY: the acquired permission owns this cell and forbids a mutable borrow.
        unsafe { &*self.raw.0.get() }
    }

    #[cfg(not(loom))]
    #[inline(always)]
    #[verifier::external_body]
    fn borrow_mut<'a>(
        &'a self,
        _token: &'a mut guard::GuardToken<T>,
        Tracked(view): Tracked<ViewSeen>,
    ) -> (value: &'a mut T)
        requires
            old(_token).0@.is_some(),
            old(_token).0@.unwrap().1.id() == self.id(),
            view@.contains(old(_token).0@.unwrap().0.value().1),
        ensures
            final(_token).0@.is_some(),
            final(_token).0@.unwrap().0 == old(_token).0@.unwrap().0,
            final(_token).0@.unwrap().1.id() == self.id(),
            *value == *old(_token).0@.unwrap().1.value(),
            *final(value) == *final(_token).0@.unwrap().1.value(),
        opens_invariants none
        no_unwind
    {
        // SAFETY: the acquired permission is exclusive for the resulting borrow.
        unsafe { &mut *self.raw.0.get() }
    }

    #[verifier::external_body]
    fn get_mut(&mut self) -> &mut T
        opens_invariants none
        no_unwind
    {
        self.raw.0.get_mut()
    }

    #[verifier::external_body]
    fn into_inner(self) -> T
        opens_invariants none
        no_unwind
    {
        self.raw.0.into_inner()
    }
}

/// A claim that one thread at a time may hold, and that a thread that finds it held leaves alone.
///
/// A flag set by a compare-and-set and cleared by a store (Java's `draining` flag), over state the holder is
/// licensed to use. The cell holds that state and hands it out through a guard, so nothing outside a claim can
/// reach it.
///
/// A claimer that loses the compare-and-set never waits: it writes what it wants before it tries (a pending
/// request), and the holder looks for it after it lets go.
///
/// - [`try_claim`](Self::try_claim) is a compare-and-set (`SeqCst` on success and failure, so a
///   failed claim still participates in the `SeqCst` total order for Dekker wakeups).
/// - Dropping the guard stores `false` with release ordering, enough to hand the state to the next claimer.
/// - [`ClaimGuard::release_seq_cst`] stores `false` with release ordering and then executes a
///   `SeqCst` fence, issuing a single StoreLoad barrier that orders subsequent reads (a queue's
///   emptiness, a completion flag) after the release across all architectures.
#[verifier::reject_recursive_types(T)]
pub struct ClaimCell<T> {
    #[cfg(loom)]
    claimed: AtomicBool,
    #[cfg(not(loom))]
    claimed: flag::ClaimFlag<T>,
    value: ClaimPayload<T>,
}

} // verus!

// SAFETY: the value is reached only through a guard, and the flag admits one guard at a time, so
// sharing the cell moves the `T` between threads without ever aliasing it.
unsafe impl<T: Send> Sync for ClaimCell<T> {}

#[cfg(loom)]
impl<T> ClaimCell<T> {
    /// A free cell holding `value`.
    pub fn new(value: T) -> Self {
        Self {
            claimed: AtomicBool::new(false),
            value: ClaimPayload::new(value),
        }
    }

    /// Claims the state or returns `None` after reading a claimed flag. The flag may change before
    /// the call returns. Never waits.
    #[inline]
    pub fn try_claim(&self) -> Option<ClaimGuard<'_, T>> {
        self.claimed
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .ok()
            .map(|_| ClaimGuard {
                cell: self,
                marker: PhantomData,
            })
    }

    /// Whether a claim is held now; a hint, since it may change before the caller acts on it.
    #[inline]
    pub fn is_claimed(&self) -> bool {
        self.claimed.load(Ordering::Relaxed)
    }

    /// The state, for the cell's exclusive owner.
    #[inline]
    pub fn get_mut(&mut self) -> &mut T {
        self.value.get_mut()
    }

    /// The state, for the cell's owner.
    #[inline]
    pub fn into_inner(self) -> T {
        self.value.into_inner()
    }
}

#[cfg(loom)]
impl<T: Default> Default for ClaimCell<T> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T> fmt::Debug for ClaimCell<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClaimCell")
            .field("claimed", &self.is_claimed())
            .finish_non_exhaustive()
    }
}

verus! {

/// The state of a [`ClaimCell`], held until the guard drops or [`release_seq_cst`](Self::release_seq_cst)
/// gives it back.
///
/// Like a mutex guard, it is `Send` when `T` is and `Sync` only when `T` is.
#[must_use = "dropping the guard at once releases the claim"]
#[verifier::reject_recursive_types(T)]
pub struct ClaimGuard<'a, T> {
    cell: &'a ClaimCell<T>,
    /// Keeps the auto traits off; the impls below say exactly when the guard is `Send` and `Sync`.
    marker: PhantomData<*const ()>,
    #[cfg(not(loom))]
    #[allow(dead_code, reason = "the claim token is erased")]
    token: guard::GuardToken<T>,
    #[cfg(not(loom))]
    #[allow(dead_code, reason = "the slot authority is erased")]
    occupancy: Tracked<Option<SlotToken>>,
}

} // verus!

// SAFETY: the guard is the cell's one access to a `T`, so moving it moves `&mut T`, which is
// `Send` exactly when `T` is.
unsafe impl<T: Send> Send for ClaimGuard<'_, T> {}
// SAFETY: a shared reference to the guard gives `&T`, which is `Send` exactly when `T` is `Sync`.
unsafe impl<T: Sync> Sync for ClaimGuard<'_, T> {}

#[cfg(loom)]
impl<T> ClaimGuard<'_, T> {
    /// Gives the claim back with a release store followed by a sequentially consistent fence.
    /// The fence orders the release before later rechecks.
    #[inline]
    pub fn release_seq_cst(self) {
        let cell = self.cell;
        mem::forget(self);
        cell.claimed.store(false, Ordering::Release);
        fence(Ordering::SeqCst);
    }
}

#[cfg(not(loom))]
verus! {

impl<'a, T> ClaimGuard<'a, T> {
    #[verifier::type_invariant]
    pub(super) closed spec fn holds_payload(&self) -> bool {
        &&& self.cell.intact()
        &&& self.token.0@.is_some()
        &&& self.cell.claimed.owns(self.token.0@.unwrap().0)
        &&& self.token.0@.unwrap().1.id() == self.cell.value.id()
    }

    #[inline(always)]
    #[verifier::external_body]
    fn use_view(&self) -> (view: Tracked<ViewSeen>)
        requires self.holds_payload(),
        ensures self.ready(view@@),
        opens_invariants none
        no_unwind
    {
        // A live owned guard reaches this thread through a Rust handoff.
        Tracked::assume_new()
    }

    #[inline(always)]
    #[verifier::external_body]
    fn into_parts(self) -> (parts: (&'a ClaimCell<T>, guard::GuardToken<T>, Tracked<Option<SlotToken>>))
        requires self.holds_payload(),
        ensures
            parts.0 == self.cell,
            parts.1 == self.token,
            parts.2 == self.occupancy,
        opens_invariants none
        no_unwind
    {
        let cell = self.cell;
        let token = guard::GuardToken(Tracked::assume_new());
        let occupancy = Tracked::assume_new();
        mem::forget(self);
        (cell, token, occupancy)
    }
}

} // verus!

#[cfg(loom)]
impl<T> Deref for ClaimGuard<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: the guard holds the cell's claim, so it is the only access to the value.
        unsafe { &*self.cell.value.get() }
    }
}

#[cfg(loom)]
impl<T> DerefMut for ClaimGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: as in `deref`, and `&mut self` makes the borrow exclusive.
        unsafe { &mut *self.cell.value.get() }
    }
}

impl<T> Drop for ClaimGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        #[cfg(not(loom))]
        {
            let mut order = LocalOrder::begin();
            let view = self.use_view();
            guard::release_parts(
                self.cell,
                &mut self.token,
                &mut self.occupancy,
                view,
                &mut order,
            );
        }
        #[cfg(loom)]
        self.cell.claimed.store(false, Ordering::Release);
    }
}

#[cfg(test)]
#[path = "../../tests/unit/sync/claim_cell.rs"]
mod tests;

#[cfg(all(loom, test))]
#[path = "../../tests/unit/sync/claim_cell_loom.rs"]
mod loom_tests;
