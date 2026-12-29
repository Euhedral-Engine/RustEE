// verus: trusted
//! Preserves a box's ownership across a raw pointer transfer.

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(crate) tracked struct BoxLease<T> {
    _owned: core::marker::PhantomData<fn() -> T>,
}

impl<T> BoxLease<T> {
    pub uninterp spec fn pointer(&self) -> *mut T;

    pub uninterp spec fn value(&self) -> T;

    pub uninterp spec fn initialized_at(&self) -> ThreadView;
}

/// Allocation can call the global allocator with its own invariant effects.
#[inline(always)]
#[verifier::external_body]
pub(crate) fn allocate<T>(value: T) -> ((pointer, live, seen): (*mut T, Tracked<BoxLease<T>>, Tracked<ViewSeen>))
    ensures
        pointer.addr() != 0,
        live@.pointer() == pointer,
        live@.value() == value,
        live@.initialized_at() == seen@@,
    opens_invariants any
{
    into_raw(Box::new(value))
}

#[inline(always)]
#[verifier::external_body]
pub(crate) fn into_raw<T>(owned: Box<T>) -> ((pointer, live, seen): (*mut T, Tracked<BoxLease<T>>, Tracked<ViewSeen>))
    ensures
        pointer.addr() != 0,
        live@.pointer() == pointer,
        live@.value() == *owned,
        live@.initialized_at() == seen@@,
    opens_invariants none
    no_unwind
{
    (Box::into_raw(owned), Tracked::assume_new(), Tracked::assume_new())
}

/// Recovers the original box from its raw ownership lease.
///
/// # Safety
///
/// `pointer` must be the exact pointer, with its original provenance, from the matching
/// `into_raw` call. The initialized allocation must still be live and exclusively owned
/// by the caller, with no outstanding borrows or other accesses. Initialization and any
/// earlier access must happen before recovery on this thread.
#[inline(always)]
#[verifier::external_body]
pub(crate) unsafe fn into_box<T>(
    pointer: *mut T, Tracked(live): Tracked<BoxLease<T>>, Tracked(seen): Tracked<ViewSeen>,
) -> (owned: Box<T>)
    requires pointer == live.pointer(), pointer.addr() != 0, seen@.contains(live.initialized_at()),

    ensures *owned == live.value(),
    opens_invariants none
    no_unwind
{
    // SAFETY: The linear lease comes from the matching Box::into_raw call.
    unsafe { Box::from_raw(pointer) }
}

} // verus!

#[cfg(test)]
#[path = "../tests/unit/box_lease.rs"]
mod tests;
