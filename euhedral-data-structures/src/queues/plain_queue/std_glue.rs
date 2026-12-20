// verus: trusted
//! Standard-library operations whose exact effects the queue uses.

use crate::atomics::CachePadded;
#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;
use std::collections::VecDeque;
use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[inline]
pub(super) fn deque_ref<T>(padded: &CachePadded<VecDeque<T>>) -> (deque: &VecDeque<T>)
    ensures *deque == padded_inner(*padded),
{
    &padded.0
}

#[verifier::external_body]
#[inline]
pub(super) fn deque_mut<T>(padded: &mut CachePadded<VecDeque<T>>) -> (deque: &mut VecDeque<T>)
    ensures
        *deque == padded_inner(*old(padded)),
        *final(deque) == padded_inner(*final(padded)),
{
    &mut padded.0
}

#[verifier::external_body]
#[inline]
pub(super) fn deque_front<T>(deque: &VecDeque<T>) -> (front: Option<&T>)
    ensures
        front.is_some() == (deque@.len() > 0),
        front is Some ==> *front.unwrap() == deque@[0],
{
    deque.front()
}

#[verifier::external_body]
#[inline]
pub(super) fn append_vec_prefix<T>(deque: &mut VecDeque<T>, source: &mut Vec<T>, count: usize)
    requires count <= old(source)@.len(),
    ensures
        final(deque)@ == old(deque)@ + old(source)@.take(count as int),
        final(source)@ == old(source)@.skip(count as int),
{
    deque.extend(source.drain(..count));
}

} // verus!
