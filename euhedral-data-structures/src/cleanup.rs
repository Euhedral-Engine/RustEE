// verus: proven
//! Per-item destruction for storage that owns the remaining items.

#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use native::remaining;
pub(crate) use native::{PanicPayload, catch_slot_drop, drop_value, resume, run_quietly};
use native::{VecDropRange, catch_drop, drop_vec_next, forget_secondary, take_vec_slots};

mod native;

verus! {

#[cold]
pub(crate) fn drop_quietly<T>(value: T)
    no_unwind
{
    if let Err(payload) = catch_drop(value) {
        discard_panic(payload);
    }
}

#[cold]
pub(crate) fn discard_panic(payload: PanicPayload)
    no_unwind
{
    if let Err(secondary) = catch_drop(payload) {
        forget_secondary(secondary);
    }
}

#[cold]
pub(crate) fn discard_vec<T>(values: &mut Vec<T>)
    ensures final(values)@.len() == 0,
    no_unwind
{
    let mut drain = take_vec_slots(values);
    discard_remaining(&mut drain);
}

pub(crate) fn clear_vec<T>(values: &mut Vec<T>)
    ensures
        final(values)@.len() == 0,
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
{
    let mut drain = take_vec_slots(values);
    clear_remaining(&mut drain);
}

fn clear_remaining<T>(drain: &mut VecDropRange<'_, T>)
    ensures remaining(*final(drain)).len() == 0,
{
    loop
        decreases remaining(*drain).len(),
    {
        let (dropped, result) = drop_vec_next(drain);
        if let Err(panic) = result {
            discard_remaining(drain);
            resume(panic);
        }
        if !dropped {
            return;
        }
    }
}

fn discard_remaining<T>(drain: &mut VecDropRange<'_, T>)
    ensures remaining(*final(drain)).len() == 0,
    no_unwind
{
    loop
        decreases remaining(*drain).len(),
    {
        let (dropped, result) = drop_vec_next(drain);
        if let Err(panic) = result {
            discard_panic(panic);
        }
        if !dropped {
            return;
        }
    }
}

} // verus!
