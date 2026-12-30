// verus: proven
//! Exclusive replacement under a full permission and its acquired view.

#![allow(unsafe_code, reason = "exchange consumes full permission")]

pub(super) use super::access::Permission;
use euhedral_data_structures::sync::Owned;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

pub(super) type Access<T> = (Permission<T>, ViewSeen);

#[verus_spec(slot =>
    ensures
        slot.1@.0.id() == slot.0.id(),
        slot.1@.0.value() == value,
        slot.1@.0.fraction() == 1real,
        slot.1@.0.thread_view() == slot.1@.1@,
)]
pub(super) fn create<T>(value: Option<T>) -> (Owned<Option<T>>, Tracked<Access<T>>) {
    proof_decl! { let tracked initial; }
    let cell = {
        proof_with! { => Tracked(initial) }
        Owned::new(value)
    };
    (cell, verus_exec_expr! { Tracked(initial) })
}

#[inline(always)]
#[verus_spec(result =>
    requires
        _access@.0.id() == cell.id(),
        _access@.0.fraction() == 1real,
        _access@.1@.contains(_access@.0.thread_view()),
    ensures
        result.0 == _access@.0.value(),
        result.1@.0.id() == cell.id(),
        result.1@.0.value() == value,
        result.1@.0.fraction() == 1real,
        result.1@.0.thread_view() == result.1@.1@,
        result.1@.1@.contains(_access@.1@),
)]
pub(super) fn exchange<T>(
    cell: &Owned<Option<T>>,
    value: Option<T>,
    _access: Tracked<Access<T>>,
) -> (Option<T>, Tracked<Access<T>>) {
    proof_decl! {
        let tracked (permission, view) = _access.get();
        let tracked updated;
    }
    // SAFETY: the caller supplies full permission and a view covering its last write.
    let old = unsafe {
        proof_with! { Tracked(permission), Tracked(view) => Tracked(updated) }
        cell.write(verus_exec_expr! {
            |slot: &mut Option<T>| -> (prior: Option<T>)
                ensures prior == *old(slot), *final(slot) == value,
            { core::mem::replace(slot, value) }
        })
    };
    (old, verus_exec_expr! { Tracked(updated) })
}
