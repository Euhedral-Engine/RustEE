// verus: trusted
//! Standard vector capacities and operations that preserve reserved storage.

use std::collections::TryReserveError;
use std::vec::Drain;
use vstd::prelude::*;

verus! {

pub(crate) uninterp spec fn allocated_capacity<T>(values: Vec<T>) -> usize;

#[verifier::external_body]
#[inline]
pub(crate) fn vec_with_capacity<T>(capacity: usize) -> (values: Vec<T>)
    ensures values@.len() == 0, allocated_capacity(values) >= capacity,
{
    Vec::with_capacity(capacity)
}

#[verifier::external_body]
#[inline]
pub(super) fn vec_try_reserve<T>(values: &mut Vec<T>, additional: usize) -> (result: Result<(), TryReserveError>)
    ensures
        final(values)@ == old(values)@,
        allocated_capacity(*final(values)) >= allocated_capacity(*old(values)),
        result.is_ok() ==> allocated_capacity(*final(values)) >= old(values)@.len() + additional,
        result.is_err() ==> allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
{
    values.try_reserve(additional)
}

#[verifier::external_body]
#[inline]
pub(crate) fn vec_push_reserved<T>(values: &mut Vec<T>, value: T)
    requires old(values)@.len() < allocated_capacity(*old(values)),
    ensures
        final(values)@ == old(values)@.push(value),
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
    opens_invariants none
    no_unwind
{
    values.push(value);
}

#[verifier::external_body]
#[inline]
pub(crate) fn vec_pop_reserved<T>(values: &mut Vec<T>) -> (value: Option<T>)
    ensures
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
        match value {
            Some(item) => old(values)@.len() > 0
                && item == old(values)@.last() && final(values)@ == old(values)@.drop_last(),
            None => old(values)@.len() == 0 && final(values)@ == old(values)@,
        },
    opens_invariants none
    no_unwind
{
    values.pop()
}

#[verifier::external_body]
#[inline]
#[allow(clippy::ptr_arg, reason = "the contract preserves the vector allocation")]
pub(super) fn vec_get_mut<T>(values: &mut Vec<T>, index: usize) -> (value: &mut T)
    requires index < old(values)@.len(),
    ensures
        *value == old(values)@[index as int],
        final(values)@ == old(values)@.update(index as int, *final(value)),
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
    no_unwind
{
    &mut values[index]
}

#[verifier::external_body]
#[inline]
pub(crate) fn vec_clear<T>(values: &mut Vec<T>)
    ensures
        final(values)@.len() == 0,
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
{
    values.clear();
}


#[verifier::external_body]
#[inline]
pub(super) fn vec_as_mut_slice<T>(values: &mut Vec<T>) -> (slice: &mut [T])
    ensures
        slice@ == old(values)@,
        final(slice)@ == final(values)@,
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
    no_unwind
{
    values.as_mut_slice()
}

#[verifier::external_body]
#[inline]
pub(crate) fn vec_remove<T>(values: &mut Vec<T>, index: usize) -> (removed: T)
    requires index < old(values)@.len(),
    ensures
        removed == old(values)@[index as int],
        final(values)@ == old(values)@.remove(index as int),
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
    opens_invariants none
    no_unwind
{
    values.remove(index)
}

#[verifier::external_body]
#[inline]
pub(super) fn vec_swap_remove<T>(values: &mut Vec<T>, index: usize) -> (removed: T)
    requires index < old(values)@.len(),
    ensures
        removed == old(values)@[index as int],
        final(values)@ == old(values)@.update(index as int, old(values)@.last()).drop_last(),
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
    no_unwind
{
    values.swap_remove(index)
}

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub(super) struct WholeVecDrain<'a, T>(Drain<'a, T>);

pub(super) uninterp spec fn drain_items<T>(drain: WholeVecDrain<'_, T>) -> Seq<T>;

#[verifier::external_body]
#[inline]
pub(super) fn vec_drain_all<T>(values: &mut Vec<T>) -> (drain: WholeVecDrain<'_, T>)
    ensures
        drain_items(drain) == old(values)@,
        final(values)@.len() == 0,
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
{
    WholeVecDrain(values.drain(..))
}

#[verifier::external_body]
#[inline]
pub(super) fn vec_drain_next<T>(drain: &mut WholeVecDrain<'_, T>) -> (value: Option<T>)
    ensures
        value.is_some() == (drain_items(*old(drain)).len() > 0),
        value is Some ==> value.unwrap() == drain_items(*old(drain))[0]
            && drain_items(*final(drain)) == drain_items(*old(drain)).skip(1),
        value is None ==> drain_items(*final(drain)) == drain_items(*old(drain)),
    no_unwind
{
    drain.0.next()
}

} // verus!
