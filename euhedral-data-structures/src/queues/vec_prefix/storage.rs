// verus: trusted
//! Raw access while the guard owns the initialized suffix in an empty vector's allocation.

use super::VecPrefixDrain;
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
use std::ptr;
use vstd::prelude::*;

verus! {

#[verifier::prophetic]
uninterp spec fn borrow_result<T>(items: &mut Vec<T>) -> Seq<T>;

// The buffer and its ownership model cannot be separated by the cursor.
pub(super) struct PrefixBuffer<'a, T> {
    items: &'a mut Vec<T>,
    _incoming: Ghost<Seq<T>>,
    _pending: Ghost<Seq<T>>,
    _capacity: Ghost<usize>,
}

impl<'a, T> PrefixBuffer<'a, T> {
    pub(super) closed spec fn incoming(&self) -> Seq<T> { self._incoming@ }
    pub(super) closed spec fn pending(&self) -> Seq<T> { self._pending@ }
    pub(super) closed spec fn capacity(&self) -> usize { self._capacity@ }

    pub(super) closed spec fn empty_header(&self) -> bool {
        self.items@.len() == 0
        && allocated_capacity(*self.items) == self.capacity()
    }

    #[verifier::prophetic]
    pub(super) closed spec fn restored(&self) -> Seq<T> {
        borrow_result(self.items)
    }

}

impl<'a, T> VecPrefixDrain<'a, T> {
    #[verifier::external_body]
    #[inline]
    pub(in crate::queues) fn new(items: &'a mut Vec<T>) -> (drain: Self)
        ensures
            drain.valid(),
            drain.incoming() == old(items)@,
            drain.pending() == old(items)@,
            drain.cursor() == 0,
            drain.capacity() == allocated_capacity(*old(items)),
            allocated_capacity(*final(items)) == drain.capacity(),
            drain.restored() == final(items)@,
        no_unwind
    {
        let original_len = items.len();
        let ghost incoming = items@;
        let ghost capacity = allocated_capacity(*items);
        // SAFETY: The exclusive borrow retains every initialized slot in the buffer.
        unsafe { items.set_len(0) };
        let buffer = PrefixBuffer { items, _incoming: Ghost(incoming), _pending: Ghost(incoming), _capacity: Ghost(capacity) };
        Self { buffer, taken: 0, original_len }
    }

    /// # Safety
    ///
    /// The cursor has just advanced past the first initialized slot at `index`.
    #[verifier::external_body]
    #[inline]
    pub(super) unsafe fn read_at(&mut self, index: usize) -> (item: T)
        requires
            old(self).empty_header(),
            old(self).incoming().len() <= old(self).capacity(),
            index < old(self).incoming().len(),
            old(self).taken == index + 1,
            old(self).pending().len() == old(self).incoming().len() - index,
        ensures
            item == old(self).pending()[0],
            final(self).pending() == old(self).pending().skip(1),
            final(self).taken == old(self).taken,
            final(self).original_len == old(self).original_len,
            final(self).incoming() == old(self).incoming(),
            final(self).capacity() == old(self).capacity(),
            final(self).empty_header(),
            final(self).restored() == old(self).restored(),
        no_unwind
    {
        // SAFETY: The cursor advanced over the first initialized slot, which this read consumes.
        unsafe { ptr::read(self.buffer.items.as_ptr().add(index)) }
    }

    #[verifier::external_body]
    #[inline]
    pub(in crate::queues) fn close(self)
        requires self.valid(),
        ensures self.restored() == self.pending(),
        no_unwind
    {
        drop(self);
    }
}

} // verus!

impl<T> Drop for VecPrefixDrain<'_, T> {
    fn drop(&mut self) {
        let remaining = self.original_len - self.taken;
        if remaining > 0 && self.taken > 0 {
            let base = self.buffer.items.as_mut_ptr();
            // SAFETY: The initialized suffix may overlap its destination.
            unsafe { ptr::copy(base.add(self.taken), base, remaining) };
        }
        // SAFETY: The first `remaining` slots now own exactly the unconsumed suffix.
        unsafe { self.buffer.items.set_len(remaining) };
    }
}
