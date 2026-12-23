// verus: trusted
//! Native operations supplied by the public CompactPointer contract.

use super::super::CompactPointer;
use crate::cleanup::{Dropped, run_quietly};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;

verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub unsafe trait ExCompactPointer: Sized {
    type ExternalTraitSpecificationFor: CompactPointer;
}

#[allow(dead_code, reason = "the tracked lease fields are read only by the proof")]
#[verifier::reject_recursive_types(T)]
pub(in crate::queues::chunk) tracked struct CompactLease<T> {
    ghost raw: *mut u8,
    ghost value: T,
    tracked initialized: ViewSeen,
}

impl<T> CompactLease<T> {
    pub(super) closed spec fn pointer(&self) -> *mut u8 { self.raw }
    /// The value represented by this pointer word. Mutable pointee state follows its own permissions.
    pub(in crate::queues::chunk) closed spec fn value(&self) -> T { self.value }
    pub(super) closed spec fn initialized_at(&self) -> ThreadView { self.initialized@ }
}

#[inline(always)]
#[verifier::external_body]
pub(super) fn encode<T: CompactPointer>(value: T)
    -> ((raw, lease, seen): (*mut u8, Tracked<CompactLease<T>>, Tracked<ViewSeen>))
    ensures
        lease@.pointer() == raw,
        lease@.value() == value,
        lease@.initialized_at() == seen@@,
        raw.addr() != 0,
        raw.addr() & 1usize == 0,
    opens_invariants any
    no_unwind
{
    let ghost original = value;
    let raw = value.into_raw();
    let tracked seen = Tracked::<ViewSeen>::assume_new().get();
    let tracked lease = CompactLease { raw, value: original, initialized: seen };
    (raw, Tracked(lease), Tracked(seen))
}

#[inline(always)]
#[verifier::external_body]
pub(super) unsafe fn borrow<'a, T: CompactPointer>(
    word: &'a *mut u8, Tracked(lease): Tracked<&'a CompactLease<T>>,
    Tracked(view): Tracked<&'a ViewSeen>,
) -> (value: &'a T)
    requires *word == lease.pointer(), view@.contains(lease.initialized_at()),
    ensures *value == lease.value(),
    opens_invariants none
    no_unwind
{
    // SAFETY: The matching lease owns the word's pointer, and CompactPointer permits shared access in place.
    unsafe { &*core::ptr::from_ref(word).cast::<T>() }
}

#[inline(always)]
#[verifier::external_body]
pub(super) unsafe fn recover<T: CompactPointer>(raw: *mut u8, Tracked(lease): Tracked<CompactLease<T>>, Tracked(view): Tracked<&ViewSeen>)
    -> (value: T)
    requires raw == lease.pointer(), view@.contains(lease.initialized_at()),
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
pub(super) unsafe fn discard<T: CompactPointer>(raw: *mut u8, Tracked(lease): Tracked<CompactLease<T>>, Tracked(view): Tracked<&ViewSeen>)
    -> (dropped: Tracked<Dropped<T>>)
    requires raw == lease.pointer(), view@.contains(lease.initialized_at()),
    ensures dropped@.value() == lease.value(),
    opens_invariants any
    no_unwind
{
    // SAFETY: The matching lease is consumed, including if the recovered value's destructor panics.
    run_quietly(|| drop(unsafe { T::from_raw(raw) }));
    Tracked::assume_new()
}

}

#[cfg(verus_keep_ghost)]
const _: fn() = || {
    use euhedral_weak_memory::thread_view::Objective;

    trait AmbiguousIfObjective<Marker> {
        fn check() {}
    }

    impl<T> AmbiguousIfObjective<()> for T {}
    impl<T: Objective> AmbiguousIfObjective<u8> for T {}

    let _ = <crate::queues::chunk::compact_payload::native::CompactLease<u64> as AmbiguousIfObjective<_>>::check;
    let _ =
        <crate::queues::chunk::compact_payload::CompactRead<u64> as AmbiguousIfObjective<_>>::check;
};
