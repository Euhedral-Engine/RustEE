// verus: trusted
//! Standard-library operations whose exact effects the queue uses.

use super::{ClearGuard, PlainQueue};
use std::collections::LinkedList;
use std::panic::UnwindSafe;
use std::vec::Drain;
use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub(super) struct ChunkList<T>(LinkedList<T>);

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub(super) struct PrefixDrain<'a, T>(Drain<'a, T>);

pub(super) uninterp spec fn chain<T>(list: ChunkList<T>) -> Seq<T>;

pub(super) uninterp spec fn pending<T>(drain: PrefixDrain<'_, T>) -> Seq<T>;

pub(super) uninterp spec fn saved_suffix<T>(drain: PrefixDrain<'_, T>) -> Seq<T>;

#[verifier::prophetic]
pub(super) uninterp spec fn source_after_borrow<T>(drain: PrefixDrain<'_, T>) -> Seq<T>;

#[verifier::external_body]
#[inline]
pub(super) fn chain_new<T>() -> (list: ChunkList<T>)
    ensures chain(list).len() == 0,
{
    ChunkList(LinkedList::new())
}

#[verifier::external_body]
#[inline]
pub(super) fn chain_len<T>(list: &ChunkList<T>) -> (len: usize)
    ensures len == chain(*list).len(),
    no_unwind
{
    list.0.len()
}

#[verifier::external_body]
#[inline]
pub(super) fn chain_front<T>(list: &ChunkList<T>) -> (front: Option<&T>)
    ensures
        front.is_some() == (chain(*list).len() > 0),
        front is Some ==> *front.unwrap() == chain(*list)[0],
{
    list.0.front()
}

#[verifier::external_body]
#[inline]
pub(super) fn chain_front_mut<T>(list: &mut ChunkList<T>) -> (front: &mut T)
    requires chain(*old(list)).len() > 0,
    ensures
        *front == chain(*old(list))[0],
        chain(*final(list)) == chain(*old(list)).update(0, *final(front)),
    no_unwind
{
    list.0.front_mut().expect("active chunk chain")
}

#[verifier::external_body]
#[inline]
pub(super) fn chain_back_mut<T>(list: &mut ChunkList<T>) -> (back: &mut T)
    requires chain(*old(list)).len() > 0,
    ensures
        *back == chain(*old(list)).last(),
        chain(*final(list)) == chain(*old(list)).update(
            chain(*old(list)).len() as int - 1, *final(back),
        ),
    no_unwind
{
    list.0.back_mut().expect("active chunk chain")
}

#[verifier::external_body]
#[inline]
pub(super) fn chain_push_back<T>(list: &mut ChunkList<T>, item: T)
    ensures chain(*final(list)) == chain(*old(list)).push(item),
    no_unwind
{
    list.0.push_back(item);
}

#[verifier::external_body]
#[inline]
pub(super) fn chain_pop_front<T>(list: &mut ChunkList<T>) -> (front: Option<T>)
    ensures
        front.is_some() == (chain(*old(list)).len() > 0),
        front is Some ==> front.unwrap() == chain(*old(list))[0]
            && chain(*final(list)) == chain(*old(list)).skip(1),
        front is None ==> *final(list) == *old(list),
    no_unwind
{
    list.0.pop_front()
}

#[verifier::external_body]
#[inline]
pub(super) fn empty_slots<T>(len: usize) -> (slots: Vec<Option<T>>)
    ensures slots@ == Seq::new(len as nat, |_: int| None),
{
    std::iter::repeat_with(|| None).take(len).collect()
}

// The existing vector proves that this element count has a valid layout.
#[verifier::external_body]
#[inline]
pub(super) fn empty_matching_slots<T>(existing: &[Option<T>]) -> (slots: Vec<Option<T>>)
    ensures slots@ == Seq::new(existing@.len(), |_: int| None),
    no_unwind
{
    empty_slots(existing.len())
}

#[verifier::external_body]
#[inline]
pub(super) fn drain_vec_prefix<T>(source: &mut Vec<T>, count: usize) -> (drain: PrefixDrain<'_, T>)
    requires count <= old(source)@.len(),
    ensures
        pending(drain) == old(source)@.take(count as int),
        saved_suffix(drain) == old(source)@.skip(count as int),
        source_after_borrow(drain) == final(source)@,
{
    PrefixDrain(source.drain(..count))
}

#[verifier::external_body]
#[inline]
pub(super) fn drain_next<T>(drain: &mut PrefixDrain<'_, T>) -> (item: Option<T>)
    ensures
        item.is_some() == (pending(*old(drain)).len() > 0),
        item is Some ==> item.unwrap() == pending(*old(drain))[0]
            && pending(*final(drain)) == pending(*old(drain)).skip(1),
        item is None ==> pending(*final(drain)) == pending(*old(drain)),
        saved_suffix(*final(drain)) == saved_suffix(*old(drain)),
        source_after_borrow(*final(drain)) == source_after_borrow(*old(drain)),
{
    drain.0.next()
}

// Dropping the exhausted drain compacts its saved suffix into the borrowed vector.
#[verifier::external_body]
#[inline]
pub(super) fn finish_vec_prefix<T>(drain: PrefixDrain<'_, T>)
    requires pending(drain).len() == 0,
    ensures source_after_borrow(drain) == saved_suffix(drain),
{
    drop(drain);
}

} // verus!

// ChunkList uniquely owns its private LinkedList nodes and only mutates them through &mut self.
// The standard LinkedList omits this impl because its internal node pointers are NonNull.
impl<T: UnwindSafe> UnwindSafe for ChunkList<T> {}

impl<T> Drop for ClearGuard<'_, T> {
    fn drop(&mut self) {
        if let Some(queue) = &mut self.queue {
            queue.clear_items(true);
        }
    }
}

impl<T> Drop for PlainQueue<T> {
    fn drop(&mut self) {
        self.clear_items(true);
    }
}
