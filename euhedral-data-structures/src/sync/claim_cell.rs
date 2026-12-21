// verus: trusted
#[cfg(loom)]
use super::loom::{AtomicBool, Ordering, fence};
#[cfg(not(loom))]
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder, fence_sc};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, execution, sequenced_before};

#[cfg(not(loom))]
use euhedral_weak_memory::thread_view::ViewSeen;
use std::cell::UnsafeCell;
use std::fmt;
use std::marker::PhantomData;
use std::mem;
use std::ops::{Deref, DerefMut};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "claim_cell/verus/ownership.rs"]
pub(super) mod ownership;

#[cfg(not(loom))]
mod flag;

#[cfg(all(not(loom), not(verus_keep_ghost)))]
use self::flag_erased::{ClaimToken, FlagInvariant, Instance};

#[cfg(all(not(loom), not(verus_keep_ghost)))]
mod flag_erased {
    pub(super) type Instance = ();
    pub(super) type ClaimToken = ();
    pub(super) type FlagInvariant = ();
}

#[cfg(verus_keep_ghost)]
type Instance = ownership::ClaimOwnership::Instance;
#[cfg(verus_keep_ghost)]
type ClaimToken = ownership::ClaimOwnership::guard;
#[cfg(verus_keep_ghost)]
type FlagInvariant = euhedral_weak_memory::invariant::ObjectiveInvariant<
    (vstd::cell::CellId, vstd::tokens::InstanceId),
    (
        euhedral_weak_memory::atomic_weak::AtomicPointsTo<bool>,
        ownership::ClaimOwnership::current,
    ),
    ownership::FlagPredicate,
>;

#[cfg(not(loom))]
use vstd::thread::IsThread;

verus! {

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
#[repr(transparent)]
struct ClaimPayload<T>(UnsafeCell<T>);

impl<T> ClaimPayload<T> {
    #[verifier::external_body]
    const fn new(value: T) -> Self
        opens_invariants none
        no_unwind
    {
        Self(UnsafeCell::new(value))
    }

    #[verifier::external_body]
    fn get(&self) -> *mut T {
        self.0.get()
    }

    #[verifier::external_body]
    fn get_mut(&mut self) -> &mut T {
        self.0.get_mut()
    }

    #[verifier::external_body]
    fn into_inner(self) -> T {
        self.0.into_inner()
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
pub struct ClaimCell<T> {
    #[cfg(loom)]
    claimed: AtomicBool,
    #[cfg(not(loom))]
    claimed: flag::ClaimFlag,
    value: ClaimPayload<T>,
}

} // verus!

// SAFETY: the value is reached only through a guard, and the flag admits one guard at a time, so
// sharing the cell moves the `T` between threads without ever aliasing it.
unsafe impl<T: Send> Sync for ClaimCell<T> {}

impl<T> ClaimCell<T> {
    /// A free cell holding `value`.
    #[cfg(not(loom))]
    pub const fn new(value: T) -> Self {
        Self::new_with_namespace(value, Ghost::assume_new())
    }

    /// A free cell holding `value`.
    #[cfg(loom)]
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
        #[cfg(not(loom))]
        {
            self.try_claim_ordered(&mut LocalOrder::begin())
        }
        #[cfg(loom)]
        self.claimed
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .ok()
            .map(|_| ClaimGuard {
                cell: self,
                marker: PhantomData,
            })
    }

    #[cfg(not(loom))]
    #[inline]
    pub(super) fn try_claim_ordered(&self, order: &mut LocalOrder) -> Option<ClaimGuard<'_, T>> {
        let (guard, _, _) = self.try_claim_event(order, Tracked::assume_new());
        guard
    }

    /// Whether a claim is held now; a hint, since it may change before the caller acts on it.
    #[inline]
    pub fn is_claimed(&self) -> bool {
        #[cfg(not(loom))]
        {
            self.claimed.is_claimed()
        }
        #[cfg(loom)]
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
pub struct ClaimGuard<'a, T> {
    cell: &'a ClaimCell<T>,
    /// Keeps the auto traits off; the impls below say exactly when the guard is `Send` and `Sync`.
    marker: PhantomData<*const ()>,
    #[cfg(not(loom))]
    #[allow(dead_code, reason = "the claim token is erased")]
    token: Tracked<Option<ClaimToken>>,
}

} // verus!

// SAFETY: the guard is the cell's one access to a `T`, so moving it moves `&mut T`, which is
// `Send` exactly when `T` is.
unsafe impl<T: Send> Send for ClaimGuard<'_, T> {}
// SAFETY: a shared reference to the guard gives `&T`, which is `Send` exactly when `T` is `Sync`.
unsafe impl<T: Sync> Sync for ClaimGuard<'_, T> {}

impl<T> ClaimGuard<'_, T> {
    /// Gives the claim back with a release store followed by a sequentially consistent fence.
    /// The fence orders the release before later rechecks.
    #[inline]
    pub fn release_seq_cst(self) {
        #[cfg(not(loom))]
        {
            self.release_seq_cst_ordered(&mut LocalOrder::begin());
        }
        #[cfg(loom)]
        {
            let cell = self.cell;
            mem::forget(self);
            cell.claimed.store(false, Ordering::Release);
            fence(Ordering::SeqCst);
        }
    }

    #[cfg(not(loom))]
    #[inline]
    pub(super) fn release_seq_cst_ordered(self, order: &mut LocalOrder) {
        self.release_seq_cst_event(order);
    }
}

#[cfg(not(loom))]
verus! {

impl<T> ClaimCell<T> {
    pub closed spec fn wf(&self) -> bool {
        self.claimed.wf()
    }

    pub closed spec fn namespace(&self) -> int {
        self.claimed.namespace()
    }

    pub(super) closed spec fn location(&self) -> vstd::cell::CellId {
        self.claimed.loc()
    }

    pub(super) closed spec fn timestamp(&self, view: euhedral_weak_memory::thread_view::ThreadView) -> Option<nat> {
        self.claimed.timestamp(view)
    }

    pub(super) proof fn timestamp_monotone(
        &self,
        before: euhedral_weak_memory::thread_view::ThreadView,
        after: euhedral_weak_memory::thread_view::ThreadView,
    )
        requires
            after.contains(before),
            self.timestamp(before).is_some(),
        ensures
            self.timestamp(after).is_some(),
            self.timestamp(before).unwrap() <= self.timestamp(after).unwrap(),
    {
        self.claimed.timestamp_monotone(before, after);
    }

    const fn new_with_namespace(value: T, Ghost(namespace): Ghost<int>) -> (cell: Self)
        ensures cell.wf(), cell.namespace() == namespace,
    {
        Self {
            claimed: flag::ClaimFlag::new(Ghost(namespace)),
            value: ClaimPayload::new(value),
        }
    }

    #[inline]
    pub(super) fn try_claim_event<'a>(
        &'a self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((guard, attempt, thread): (Option<ClaimGuard<'a, T>>, Ghost<Event>, Tracked<IsThread>))
        requires self.wf(),
        ensures
            guard.is_some() ==> {
                &&& guard.unwrap().cell() == self
                &&& guard.unwrap().active()
                &&& guard.unwrap().ready(final(view)@)
                &&& guard.unwrap().claim_view().contains(final(view)@)
                &&& self.timestamp(old(view)@).is_some()
                    ==> self.timestamp(old(view)@).unwrap() < guard.unwrap().claim_timestamp()
            },
            final(view)@.contains(old(view)@),
            guard.is_none() ==> match attempt@.kind() {
                EventKind::FailedCas { location, .. } => location == self.location(),
                _ => false,
            },
            attempt@.occurred(),
            attempt@.execution() == execution(),
            attempt@.thread() == thread@@,
            final(order).last() == Some(attempt@),
            old(order).last().is_some() && old(order).last().unwrap().thread() == attempt@.thread()
                ==> sequenced_before(old(order).last().unwrap(), attempt@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let (claimed, token, attempt, thread) = self.claimed.claim(order, Tracked(view));
        if claimed {
            (Some(ClaimGuard { cell: self, marker: PhantomData, token }), attempt, thread)
        } else {
            (None, attempt, thread)
        }
    }
}

impl<T> ClaimGuard<'_, T> {
    pub(super) closed spec fn cell(&self) -> &ClaimCell<T> {
        self.cell
    }

    pub(super) closed spec fn active(&self) -> bool {
        &&& self.cell.wf()
        &&& self.token@.is_some()
        &&& self.cell.claimed.owns(self.token@.unwrap())
    }

    pub(super) closed spec fn claim_timestamp(&self) -> nat {
        self.token@.unwrap().value().0
    }

    pub(super) closed spec fn claim_view(&self) -> euhedral_weak_memory::thread_view::ThreadView {
        self.token@.unwrap().value().1
    }

    pub(super) closed spec fn ready(&self, view: euhedral_weak_memory::thread_view::ThreadView) -> bool {
        &&& self.cell.claimed.timestamp(view).is_some()
        &&& self.token@.unwrap().value().0 <= self.cell.claimed.timestamp(view).unwrap()
        &&& view.contains(self.token@.unwrap().value().1)
    }

    #[inline(always)]
    #[verifier::external_body]
    fn use_view(&self) -> (view: Tracked<ViewSeen>)
        requires self.active(),
        ensures self.ready(view@@),
        opens_invariants none
        no_unwind
    {
        // A live owned guard reaches this thread through a Rust handoff.
        Tracked::assume_new()
    }

    #[inline]
    fn release_inner(&mut self, order: &mut LocalOrder)
        -> ((unlock, thread, view): (Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>))
        requires old(self).active(),
        ensures
            final(self).token@.is_none(),
            final(self).cell() == old(self).cell(),
            unlock@.occurred(),
            unlock@.execution() == execution(),
            unlock@.thread() == thread@@,
            final(order).last() == Some(unlock@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == old(self).cell().claimed.loc()
                    && old(self).token@.unwrap().value().0 < timestamp
                    && !seq_cst
                    && old(self).cell().timestamp(view@@).is_some()
                    && timestamp <= old(self).cell().timestamp(view@@).unwrap(),
                _ => false,
            },
        opens_invariants [old(self).cell().namespace()]
        no_unwind
    {
        let Tracked(mut view) = self.use_view();
        let tracked held = self.token.borrow_mut().tracked_take();
        let (unlock, thread) = self.cell.claimed.release(order, Tracked(&mut view), Tracked(held));
        (unlock, thread, Tracked(view))
    }

    #[inline]
    pub(super) fn release_seq_cst_event(mut self, order: &mut LocalOrder)
        -> ((unlock, fence, thread, view): (
            Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>,
        ))
        requires self.active(),
        ensures
            unlock@.occurred(),
            fence@.occurred(),
            unlock@.execution() == fence@.execution(),
            fence@.execution() == execution(),
            fence@.kind() == EventKind::Fence,
            fence@.thread() == thread@@,
            final(order).last() == Some(fence@),
            sequenced_before(unlock@, fence@),
            match unlock@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.cell().location()
                    && self.claim_timestamp() < timestamp
                    && !seq_cst
                    && self.cell().timestamp(view@@).is_some()
                    && timestamp <= self.cell().timestamp(view@@).unwrap(),
                _ => false,
            },
        opens_invariants [self.cell().namespace()]
        no_unwind
    {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let (unlock, _releasing, Tracked(mut view)) = self.release_inner(order);
        let ghost released_at = view@;
        let (barrier, _fencing) = fence_sc(order, Tracked(&mut view));
        proof {
            _releasing.get().agrees(_fencing.get());
            self.cell.claimed.timestamp_monotone(released_at, view@);
        }
        self.finish_release();
        (unlock, barrier, _fencing, Tracked(view))
    }

    #[inline(always)]
    #[verifier::external_body]
    fn finish_release(self)
        requires self.token@.is_none(),
        opens_invariants none
        no_unwind
    {
        mem::forget(self);
    }
}

} // verus!

impl<T> Deref for ClaimGuard<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: the guard holds the cell's claim, so it is the only access to the value.
        unsafe { &*self.cell.value.get() }
    }
}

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
            self.release_inner(&mut order);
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
