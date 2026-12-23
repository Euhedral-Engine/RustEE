// verus: trusted
//! Native panic capture and disposal.

use super::Dropped;
use std::any::Any;
use std::marker::PhantomData;
use std::mem::forget;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;

verus! {

#[verifier::external_body]
pub struct PanicPayload(pub(crate) Box<dyn Any + Send>);

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub(super) struct VecDropRange<'a, T> {
    data: *mut T,
    next: usize,
    len: usize,
    _borrow: PhantomData<&'a mut Vec<T>>,
}

pub(super) uninterp spec fn remaining<T>(range: VecDropRange<'_, T>) -> Seq<T>;

/// The payload was caught by one of the native catches, not made elsewhere.
pub uninterp spec fn caught_panic(payload: PanicPayload) -> bool;

#[verifier::external_body]
pub(super) fn take_vec_slots<T>(values: &mut Vec<T>) -> (range: VecDropRange<'_, T>)
    ensures
        remaining(range) == old(values)@,
        final(values)@.len() == 0,
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
    no_unwind
{
    let data = values.as_mut_ptr();
    let len = values.len();
    // SAFETY: zero is within capacity. The range owns the prior initialized prefix through
    // the exclusive borrow and will destroy it in place before the allocation can be released.
    unsafe { values.set_len(0) };
    VecDropRange { data, next: 0, len, _borrow: PhantomData }
}

#[verifier::external_body]
pub(super) fn drop_vec_next<T>(range: &mut VecDropRange<'_, T>)
    -> ((dropped, result): (bool, Result<(), PanicPayload>))
    ensures
        dropped == (remaining(*old(range)).len() > 0),
        dropped ==> remaining(*final(range)) == remaining(*old(range)).skip(1),
        !dropped ==> remaining(*final(range)) == remaining(*old(range)) && result.is_ok(),
        result matches Err(payload) ==> caught_panic(payload),
    no_unwind
{
    if range.next == range.len {
        return (false, Ok(()));
    }
    let index = range.next;
    range.next += 1;
    // SAFETY: the exclusive range keeps the original Vec allocation live. `index < len` is
    // an initialized slot, and advancing `next` before the drop prevents a second attempt.
    let result = catch_unwind(AssertUnwindSafe(|| unsafe { range.data.add(index).drop_in_place() }));
    (true, result.map_err(PanicPayload))
}

#[verifier::external_body]
pub(crate) fn catch_slot_drop<T>(slots: &mut Vec<Option<T>>, occupied: usize, vacant: usize)
    -> (result: Result<(), PanicPayload>)
    requires
        occupied < old(slots)@.len(), vacant < old(slots)@.len(), occupied != vacant,
        old(slots)@[occupied as int].is_some(), old(slots)@[vacant as int].is_none(),
    ensures
        final(slots)@ == old(slots)@.update(occupied as int, None),
        result matches Err(payload) ==> caught_panic(payload),
    no_unwind
{
    let data = slots.as_mut_ptr();
    // SAFETY: `occupied` is initialized and exclusively borrowed. The captured panic is kept
    // until after the slot is restored, and no further drop uses the old contents.
    let result = catch_unwind(AssertUnwindSafe(|| unsafe { data.add(occupied).drop_in_place() }));
    // SAFETY: both slots are in the live allocation and have distinct indices. Only `None` is
    // copied. This restores an initialized slot without moving a `T` or creating an `Option<T>`
    // temporary on the stack.
    unsafe { ptr::copy_nonoverlapping(data.add(vacant), data.add(occupied), 1) };
    result.map_err(PanicPayload)
}

#[verifier::external_body]
pub(super) fn catch_drop<T>(value: T) -> ((result, dropped): (Result<(), PanicPayload>, Tracked<Dropped<T>>))
    ensures dropped@.value() == value,
    no_unwind
{
    let result = catch_unwind(AssertUnwindSafe(move || drop(value))).map_err(PanicPayload);
    (result, Tracked::assume_new())
}

#[verifier::external_body]
pub(crate) fn drop_value<T>(value: T) -> (dropped: Tracked<Dropped<T>>)
    ensures dropped@.value() == value,
{
    drop(value);
    Tracked::assume_new()
}

#[verifier::external_body]
pub(crate) fn resume(payload: PanicPayload) -> !
    requires caught_panic(payload),
{
    resume_unwind(payload.0)
}

#[verifier::external_body]
pub(super) fn forget_secondary(payload: PanicPayload)
    opens_invariants none
    no_unwind
{
    forget(payload);
}

} // verus!

pub(crate) fn run_quietly(cleanup: impl FnOnce()) {
    if let Err(payload) = catch_unwind(AssertUnwindSafe(cleanup)) {
        super::discard_panic(PanicPayload(payload));
    }
}
