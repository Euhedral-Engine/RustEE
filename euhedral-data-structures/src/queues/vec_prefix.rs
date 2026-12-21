// verus: proven
//! A vector prefix is moved once, in order, and its remaining suffix is restored on close.

mod storage;

use storage::PrefixBuffer;
use vstd::prelude::*;

verus! {

pub(super) struct VecPrefixDrain<'a, T> {
    buffer: PrefixBuffer<'a, T>,
    taken: usize,
    original_len: usize,
}

impl<'a, T> VecPrefixDrain<'a, T> {
    pub(super) closed spec fn incoming(&self) -> Seq<T> { self.buffer.incoming() }
    pub(super) closed spec fn pending(&self) -> Seq<T> { self.buffer.pending() }
    pub(super) closed spec fn capacity(&self) -> usize { self.buffer.capacity() }
    pub(super) closed spec fn empty_header(&self) -> bool { self.buffer.empty_header() }

    #[verifier::prophetic]
    pub(super) closed spec fn restored(&self) -> Seq<T> { self.buffer.restored() }

    pub(super) closed spec fn cursor(&self) -> usize { self.taken }

    pub(super) closed spec fn valid(&self) -> bool {
        self.cursor() <= self.original_len
        && self.original_len == self.incoming().len()
        && self.original_len <= self.capacity()
        && self.empty_header()
        && self.pending() == self.incoming().skip(self.cursor() as int)
    }

    #[inline]
    pub(super) fn remaining(&self) -> (count: usize)
        requires self.valid(),
        ensures count == self.pending().len(),
        no_unwind
    {
        self.original_len - self.taken
    }

    #[inline]
    pub(super) fn taken(&self) -> (count: usize)
        ensures count == self.cursor(),
        no_unwind
    {
        self.taken
    }

    /// # Safety
    ///
    /// At least one item remains.
    #[inline]
    pub(super) unsafe fn take_next(&mut self) -> (item: T)
        requires old(self).valid(), old(self).pending().len() > 0,
        ensures
            final(self).valid(),
            item == old(self).pending()[0],
            final(self).pending() == old(self).pending().skip(1),
            final(self).incoming() == old(self).incoming(),
            final(self).cursor() == old(self).cursor() + 1,
            final(self).capacity() == old(self).capacity(),
            final(self).restored() == old(self).restored(),
        no_unwind
    {
        debug_assert!(self.taken < self.original_len);
        let index = self.taken;
        self.taken = index + 1;
        // SAFETY: index is the first unconsumed initialized slot.
        let item = unsafe { self.read_at(index) };
        assert(self.incoming().skip(index as int).skip(1) =~= self.incoming().skip(self.cursor() as int));
        item
    }

    /// # Safety
    ///
    /// The reservation covers `count` items in the remaining suffix.
    #[inline(always)]
    pub(super) unsafe fn take_batch<F: FnMut(usize, T)>(&mut self, count: usize, mut publish: F)
        requires
            old(self).valid(),
            count <= old(self).pending().len(),
            forall|index: usize, item: T| #[trigger] call_requires(publish, (index, item)),
        ensures
            final(self).valid(),
            final(self).incoming() == old(self).incoming(),
            final(self).pending() == old(self).pending().skip(count as int),
            final(self).cursor() == old(self).cursor() + count,
            final(self).capacity() == old(self).capacity(),
            final(self).restored() == old(self).restored(),
    {
        let ghost incoming = self.incoming();
        let ghost pending = self.pending();
        let ghost start = self.cursor();
        let ghost capacity = self.capacity();
        let ghost restored = self.restored();
        let mut index = 0;
        while index < count
            invariant
                self.valid(),
                self.incoming() == incoming,
                self.capacity() == capacity,
                self.restored() == restored,
                index <= count <= pending.len(),
                self.cursor() == start + index,
                self.pending() == pending.skip(index as int),
                forall|position: usize, item: T| #[trigger] call_requires(publish, (position, item)),
            decreases count - index,
        {
            // SAFETY: The remaining reservation fits inside the remaining initialized suffix.
            let item = unsafe { self.take_next() };
            assert(item == pending[index as int]);
            publish(index, item);
            assert(pending.skip(index as int).skip(1) =~= pending.skip(index as int + 1));
            index += 1;
        }
    }

}

} // verus!
