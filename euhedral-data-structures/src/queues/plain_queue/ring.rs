// verus: proven
//! One fixed-size ring in the queue's chunk chain.

use super::std_glue::{empty_matching_slots, empty_slots};
#[cfg(verus_keep_ghost)]
use crate::cleanup::caught_panic;
use crate::cleanup::{PanicPayload, catch_slot_drop};
use vstd::prelude::*;

verus! {

pub(super) struct RingChunk<T> {
    slots: Vec<Option<T>>,
    head: usize,
    tail: usize,
}

impl<T> RingChunk<T> {
    pub(super) closed spec fn slot_count(&self) -> nat {
        self.slots@.len()
    }

    closed spec fn occupied(&self, index: int) -> bool {
        if self.head <= self.tail {
            self.head <= index < self.tail
        } else {
            self.head <= index < self.slot_count() || 0 <= index < self.tail
        }
    }

    closed spec fn len(&self) -> nat {
        if self.head <= self.tail {
            (self.tail - self.head) as nat
        } else {
            (self.slot_count() + self.tail - self.head) as nat
        }
    }

    closed spec fn index(&self, offset: int) -> int {
        let sum = self.head + offset;
        if sum < self.slot_count() { sum } else { sum - self.slot_count() }
    }

    pub(super) closed spec fn contents(&self) -> Seq<T> {
        Seq::new(self.len(), |offset: int| self.slots@[self.index(offset)].unwrap())
    }

    pub(super) closed spec fn valid(&self) -> bool {
        &&& 2 <= self.slot_count()
        &&& self.head < self.slot_count()
        &&& self.tail < self.slot_count()
        &&& forall|index: int| 0 <= index < self.slot_count() ==>
            (#[trigger] self.slots@[index]).is_some() == self.occupied(index)
    }

    pub(super) fn new(len: usize) -> (ring: Self)
        requires len >= 2,
        ensures ring.slot_count() == len, ring.valid(), ring.contents().len() == 0,
    {
        Self { slots: empty_slots(len), head: 0, tail: 0 }
    }

    #[inline]
    pub(super) fn empty_like(&self) -> (ring: Self)
        requires self.valid(),
        ensures ring.slot_count() == self.slot_count(), ring.valid(), ring.contents().len() == 0,
        no_unwind
    {
        Self { slots: empty_matching_slots(self.slots.as_slice()), head: 0, tail: 0 }
    }

    #[inline]
    fn advance(index: usize, len: usize) -> (next: usize)
        requires index < len,
        ensures next == if index + 1 == len { 0 } else { index + 1 },
        no_unwind
    {
        if index + 1 == len { 0 } else { index + 1 }
    }

    #[inline]
    pub(super) fn is_full(&self) -> (full: bool)
        requires self.valid(),
        ensures
            full == (self.contents().len() + 1 == self.slot_count()),
            !full ==> self.contents().len() + 1 < self.slot_count(),
        no_unwind
    {
        Self::advance(self.tail, self.slots.len()) == self.head
    }

    #[inline]
    pub(super) fn is_empty(&self) -> (empty: bool)
        requires self.valid(),
        ensures empty == (self.contents().len() == 0),
        no_unwind
    {
        self.head == self.tail
    }

    #[inline]
    pub(super) fn front(&self) -> (front: Option<&T>)
        requires self.valid(),
        ensures
            front.is_some() == (self.contents().len() > 0),
            front is Some ==> *front.unwrap() == self.contents()[0],
    {
        self.slots[self.head].as_ref()
    }

    #[inline]
    pub(super) fn push(&mut self, item: T)
        requires old(self).valid(), old(self).contents().len() + 1 < old(self).slot_count(),
        ensures
            final(self).valid(),
            final(self).slot_count() == old(self).slot_count(),
            final(self).contents() == old(self).contents().push(item),
        no_unwind
    {
        let ghost before = *self;
        let tail = self.tail;
        self.slots[tail] = Some(item);
        self.tail = Self::advance(tail, self.slots.len());
        proof {
            assert(self.len() == before.len() + 1);
            assert(before.index(before.len() as int) == tail);
            assert forall|i: int| 0 <= i < self.slot_count() implies
                (#[trigger] self.slots@[i]).is_some() == self.occupied(i) by {
                assert(self.occupied(i) == (before.occupied(i) || i == tail));
            }
            assert(self.valid());
            assert forall|i: int| 0 <= i < self.len() implies
                (#[trigger] self.contents()[i]) == before.contents().push(item)[i] by {
                assert(self.index(i) == before.index(i));
                if i < before.len() {
                    assert(self.index(i) != tail);
                }
            }
            assert(self.contents() =~= before.contents().push(item));
        }
    }

    #[inline]
    pub(super) fn pop(&mut self) -> (item: T)
        requires old(self).valid(), old(self).contents().len() > 0,
        ensures
            final(self).valid(),
            final(self).slot_count() == old(self).slot_count(),
            final(self).contents() == old(self).contents().skip(1),
            item == old(self).contents()[0],
        no_unwind
    {
        let ghost before = *self;
        let head = self.head;
        let item = match self.slots[head].take() {
            Some(item) => item,
            _vacant => unreachable!("occupied ring slot"),
        };
        self.advance_past_vacant_head(Ghost(before));
        item
    }

    #[inline]
    pub(super) fn discard_front(&mut self) -> (result: Result<(), PanicPayload>)
        requires old(self).valid(), old(self).contents().len() > 0,
        ensures
            final(self).valid(),
            final(self).slot_count() == old(self).slot_count(),
            final(self).contents() == old(self).contents().skip(1),
            result matches Err(payload) ==> caught_panic(payload),
        no_unwind
    {
        let ghost before = *self;
        let head = self.head;
        let tail = self.tail;
        let result = catch_slot_drop(&mut self.slots, head, tail);
        self.advance_past_vacant_head(Ghost(before));
        result
    }

    #[inline]
    fn advance_past_vacant_head(&mut self, Ghost(before): Ghost<Self>)
        requires
            before.valid(), before.contents().len() > 0,
            old(self).head == before.head, old(self).tail == before.tail,
            old(self).slots@ == before.slots@.update(before.head as int, None),
        ensures
            final(self).valid(),
            final(self).slot_count() == before.slot_count(),
            final(self).contents() == before.contents().skip(1),
        no_unwind
    {
        let head = self.head;
        self.head = Self::advance(head, self.slots.len());
        proof {
            assert(self.len() + 1 == before.len());
            assert forall|i: int| 0 <= i < self.slot_count() implies
                (#[trigger] self.slots@[i]).is_some() == self.occupied(i) by {
                assert(self.occupied(i) == (before.occupied(i) && i != head));
            }
            assert(self.valid());
            assert forall|i: int| 0 <= i < self.len() implies
                (#[trigger] self.contents()[i]) == before.contents().skip(1)[i] by {
                assert(self.index(i) == before.index(i + 1));
                assert(self.index(i) != head);
            }
            assert(self.contents() =~= before.contents().skip(1));
        }
    }
}

} // verus!
