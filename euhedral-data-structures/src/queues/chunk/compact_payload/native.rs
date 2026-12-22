// verus: trusted
//! Native operations supplied by the public CompactPointer contract.

use super::super::CompactPointer;
use crate::cleanup::run_quietly;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub unsafe trait ExCompactPointer: Sized {
    type ExternalTraitSpecificationFor: CompactPointer;
}

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub(super) tracked struct CompactLease<T> {
    _owned: core::marker::PhantomData<T>,
}

impl<T> CompactLease<T> {
    pub(super) uninterp spec fn pointer(&self) -> *mut u8;
    /// The value represented by this pointer word. Mutable pointee state follows its own permissions.
    pub(super) uninterp spec fn value(&self) -> T;
}

#[inline(always)]
#[verifier::external_body]
pub(super) fn encode<T: CompactPointer>(value: T)
    -> ((raw, lease, seen): (*mut u8, Tracked<CompactLease<T>>, Tracked<ViewSeen>))
    ensures
        lease@.pointer() == raw,
        lease@.value() == value,
        raw.addr() != 0,
        raw.addr() & 1usize == 0,
    opens_invariants any
    no_unwind
{
    (value.into_raw(), Tracked::assume_new(), Tracked::assume_new())
}

#[inline(always)]
#[verifier::external_body]
pub(super) unsafe fn borrow<'a, T: CompactPointer>(
    word: &'a *mut u8, Tracked(lease): Tracked<&'a CompactLease<T>>,
) -> (value: &'a T)
    requires *word == lease.pointer(),
    ensures *value == lease.value(),
    opens_invariants none
    no_unwind
{
    // SAFETY: The matching lease owns the word's pointer, and CompactPointer permits shared access in place.
    unsafe { &*core::ptr::from_ref(word).cast::<T>() }
}

#[inline(always)]
#[verifier::external_body]
pub(super) unsafe fn recover<T: CompactPointer>(raw: *mut u8, Tracked(lease): Tracked<CompactLease<T>>)
    -> (value: T)
    requires raw == lease.pointer(),
    ensures value == lease.value(),
    opens_invariants any
    no_unwind
{
    // SAFETY: The lease carries the original pointer and exclusive ownership. The lossless
    // conversion preserves the item in its current state, including changes through shared access.
    unsafe { T::from_raw(raw) }
}

#[inline(always)]
#[verifier::external_body]
pub(super) unsafe fn discard<T: CompactPointer>(raw: *mut u8, Tracked(lease): Tracked<CompactLease<T>>)
    requires raw == lease.pointer(),
    opens_invariants any
    no_unwind
{
    // SAFETY: The matching lease is consumed, including if the recovered value's destructor panics.
    run_quietly(|| drop(unsafe { T::from_raw(raw) }));
}

} // verus!
