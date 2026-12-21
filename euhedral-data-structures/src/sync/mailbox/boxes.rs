// verus: trusted
//! Native box ownership across a raw pointer handoff.

use super::types::ValueAuth;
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

#[inline(always)]
#[verifier::external_body]
pub(super) fn allocate<T>(value: T) -> ((pointer, live, seen): (*mut T, Tracked<BoxLease<T>>, Tracked<ViewSeen>))
    ensures
        pointer.addr() != 0,
        live@.pointer() == pointer,
        live@.value() == value,
        live@.initialized_at() == seen@@,
    opens_invariants none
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

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(super) tracked struct Disposal<T> {
    _value: core::marker::PhantomData<fn() -> T>,
}

impl<T> Disposal<T> {
    pub uninterp spec fn id(&self) -> Loc;
    pub uninterp spec fn value(&self) -> T;
}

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
    opens_invariants none
{
    drop(into_box(pointer, Tracked(live), Tracked(seen)));
    Tracked::assume_new()
}

} // verus!
