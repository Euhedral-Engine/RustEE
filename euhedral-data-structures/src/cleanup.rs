// verus: proven
//! Per-item destruction for storage that owns the remaining items.

use crate::collections::vec_support::{WholeVecDrain, vec_drain_all, vec_drain_next};
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::{allocated_capacity, drain_items};
use vstd::prelude::*;

pub(crate) use native::{PanicPayload, drop_value, resume, run_quietly};
use native::{catch_drop, forget_secondary};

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
fn discard_panic(payload: PanicPayload)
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
    let mut drain = vec_drain_all(values);
    discard_remaining(&mut drain);
}

pub(crate) fn clear_vec<T>(values: &mut Vec<T>)
    ensures
        final(values)@.len() == 0,
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
{
    let mut drain = vec_drain_all(values);
    clear_remaining(&mut drain);
}

fn clear_remaining<T>(drain: &mut WholeVecDrain<'_, T>)
    ensures drain_items(*final(drain)).len() == 0,
{
    loop
        decreases drain_items(*drain).len(),
    {
        match vec_drain_next(drain) {
            Some(item) => {
                if let Err(panic) = catch_drop(item) {
                    discard_remaining(drain);
                    resume(panic);
                }
            }
            None => return,
        }
    }
}

fn discard_remaining<T>(drain: &mut WholeVecDrain<'_, T>)
    ensures drain_items(*final(drain)).len() == 0,
    no_unwind
{
    loop
        decreases drain_items(*drain).len(),
    {
        match vec_drain_next(drain) {
            Some(item) => drop_quietly(item),
            None => return,
        }
    }
}

} // verus!
