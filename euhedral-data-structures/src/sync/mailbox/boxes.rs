// verus: trusted
//! Native box ownership across a raw pointer handoff.

use super::types::ValueAuth;
#[cfg(verus_keep_ghost)]
use super::types::ValueWitness;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

verus! {

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(super) tracked struct BoxLease<T> {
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
pub(super) fn allocate<T>(value: T) -> ((pointer, live, seen): (*mut T, Tracked<BoxLease<T>>, Tracked<ViewSeen>))
    ensures
        pointer.addr() != 0,
        live@.pointer() == pointer,
        live@.value() == value,
        live@.initialized_at() == seen@@,
    opens_invariants any
{
    (Box::into_raw(Box::new(value)), Tracked::assume_new(), Tracked::assume_new())
}

#[inline(always)]
#[verifier::external_body]
pub(super) fn into_box<T>(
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

#[verifier::reject_recursive_types(T)]
pub(super) tracked struct Disposal<T> {
    #[allow(dead_code, reason = "typed disposal agreement is only used in proofs")]
    authority: ValueAuth<T>,
}

impl<T> Disposal<T> {
    pub closed spec fn id(&self) -> Loc { self.authority.id() }

    pub closed spec fn value(&self) -> T { self.authority@@ }

    pub(super) proof fn agrees(tracked &self, tracked witness: &ValueWitness<T>)
        requires self.id() == witness.id(),
        ensures self.value() == witness@@,
    {
        self.authority.agree(witness);
    }
}

/// Destruction can run arbitrary `T::drop` and the global deallocator.
#[inline(always)]
#[verifier::external_body]
pub(super) fn dispose<T>(
    pointer: *mut T,
    Tracked(live): Tracked<BoxLease<T>>,
    Tracked(authority): Tracked<ValueAuth<T>>,
    Tracked(seen): Tracked<ViewSeen>,
) -> (receipt: Tracked<Disposal<T>>)
    requires
        pointer == live.pointer(),
        pointer.addr() != 0,
        seen@.contains(live.initialized_at()),
        authority@@ == live.value(),
    ensures receipt@.id() == authority.id(), receipt@.value() == live.value(),
    opens_invariants any
{
    drop(into_box(pointer, Tracked(live), Tracked(seen)));
    Tracked(Disposal { authority })
}

} // verus!
