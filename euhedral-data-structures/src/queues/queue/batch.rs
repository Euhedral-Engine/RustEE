// verus: proven
//! Verified SPSC size queries (`size_long`, `is_empty`) and [`QueuedBatch`].

use super::{Consumer, Producer, Queue, Role, Single, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::role_types::{SpscDequeue, SpscEmptyFront};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};

#[verus_verify]
impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    /// Returns the element count at rest for bounded queues and for unbounded queues with
    /// `2 * backlog < 2^64 - W`, where `W` is twice the rounded chunk size minus two.
    /// During additions or removals the count is an estimate.
    /// A single producer can publish items before updating the tail. Multiple producers can
    /// advance the tail before publishing items.
    /// During a drain or transfer, completed progress becomes visible as the consumer crosses
    /// chunk boundaries and when the batch ends.
    #[inline]
    #[verus_spec(size =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.spsc_ready(),
        ensures
            final(view)@.contains(old(view)@),
            size < (1u64 << 63),
        opens_invariants any
        no_unwind
    )]
    pub fn size_long(&self) -> u64 {
        proof! {
            self.bind_arc();
            self.bind_spsc_ready();
        }
        proof_with! { Tracked(view) }
        self.core.size_long()
    }

    /// Reports whether the observed size is zero.
    #[inline]
    #[verus_spec(empty =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.spsc_ready(),
        ensures
            final(view)@.contains(old(view)@),
        opens_invariants any
        no_unwind
    )]
    pub fn is_empty(&self) -> bool {
        let size = {
            proof_with! { Tracked(view) }
            self.size_long()
        };
        size == 0
    }
}

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> Producer<T, P, S> {
    /// The queue's [size estimate and idle-size bounds](Queue::size_long).
    #[inline]
    #[verus_spec(size =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.spsc_attached_at(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.spsc_attached_at(final(view)@),
            size < (1u64 << 63),
        opens_invariants any
        no_unwind
    )]
    pub fn size_long(&self) -> u64 {
        proof_decl! {
            let ghost before = view@;
            self.bind_arc();
            self.expose_spsc_attached(before);
        }
        let size = {
            proof_with! { Tracked(&mut *view) }
            self.core.size_long()
        };
        proof! {
            self.spsc_attached_later(before, view@);
        }
        size
    }

    #[inline]
    #[verus_spec(empty =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.spsc_attached_at(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.spsc_attached_at(final(view)@),
        opens_invariants any
        no_unwind
    )]
    pub fn is_empty(&self) -> bool {
        let size = {
            proof_with! { Tracked(view) }
            self.size_long()
        };
        size == 0
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> Consumer<T, C, S> {
    /// The queue's [size estimate and idle-size bounds](Queue::size_long).
    #[inline]
    #[verus_spec(size =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.spsc_attached_at(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.spsc_attached_at(final(view)@),
            size < (1u64 << 63),
        opens_invariants any
        no_unwind
    )]
    pub fn size_long(&self) -> u64 {
        proof_decl! {
            let ghost before = view@;
            self.bind_arc();
            self.expose_spsc_attached(before);
        }
        let size = {
            proof_with! { Tracked(&mut *view) }
            self.core.size_long()
        };
        proof! {
            self.spsc_attached_later(before, view@);
        }
        size
    }

    #[inline]
    #[verus_spec(empty =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.spsc_attached_at(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.spsc_attached_at(final(view)@),
        opens_invariants any
        no_unwind
    )]
    pub fn is_empty(&self) -> bool {
        let size = {
            proof_with! { Tracked(view) }
            self.size_long()
        };
        size == 0
    }
}

verus! {

/// A single consumer's sampled item budget for one visit.
/// The visit stops when the budget is spent or its next item is unavailable.
/// Plain state: the holder of the consumer owns it.
pub struct QueuedBatch {
    left: u64,
}

impl QueuedBatch {
    /// Remaining sampled budget for this visit.
    pub closed spec fn remaining(&self) -> u64 {
        self.left
    }
}

} // verus!

#[verus_verify]
impl QueuedBatch {
    /// Samples the consumer's size estimate as the budget for this visit.
    #[verus_spec(batch =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            consumer.spsc_attached_at(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            consumer.spsc_attached_at(final(view)@),
            batch.remaining() < (1u64 << 63),
        opens_invariants any
        no_unwind
    )]
    pub fn of<T, S: SlotStorage<T>>(consumer: &Consumer<T, Single, S>) -> Self {
        let left = {
            proof_with! { Tracked(view) }
            consumer.size_long()
        };
        Self { left }
    }

    /// Takes the next item within the budget. An unavailable front item spends the rest of the batch.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<Option<SpscDequeue<T, S>>>, Tracked<Option<SpscEmptyFront>>)
        requires
            old(consumer).spsc_attached_at(old(view)@),
        ensures
            final(consumer).same_handle_as(old(consumer)),
            final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
            final(consumer).spsc_registry() == old(consumer).spsc_registry(),
            final(consumer).spsc_attached_at(final(view)@),
            final(consumer).droppable(final(view)@),
            final(consumer).can_use(final(view)@),
            final(consumer).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            result.is_some() == out.0@.is_some(),
            old(self).remaining() == 0 ==> result.is_none() && final(self).remaining() == 0 && out.1@.is_none(),
            old(self).remaining() > 0 && old(consumer).spsc_held_peek() ==> result.is_some(),
            old(self).remaining() > 0 && old(consumer).spsc_front_ready() ==> result.is_some(),
            old(self).remaining() > 0 ==> (result.is_none() == out.1@.is_some()),
            match result {
                Some(v) => {
                    &&& old(self).remaining() > 0
                    &&& final(self).remaining() == old(self).remaining() - 1
                    &&& final(consumer).spsc_ticket() == old(consumer).spsc_ticket() + 1
                    &&& !final(consumer).spsc_held_peek()
                    &&& !final(consumer).spsc_front_ready()
                    &&& out.0@ matches Some(deq)
                        && deq.registry() == old(consumer).spsc_registry()
                        && deq.ticket() == old(consumer).spsc_ticket()
                        && deq.item() == v
                }
                None => {
                    &&& final(self).remaining() == 0
                    &&& final(consumer).spsc_ticket() == old(consumer).spsc_ticket()
                    &&& (old(self).remaining() > 0 ==> {
                        &&& !final(consumer).spsc_held_peek()
                        &&& !final(consumer).spsc_front_ready()
                        &&& out.1@ matches Some(e)
                            && e.registry() == old(consumer).spsc_registry()
                            && e.ticket() == old(consumer).spsc_ticket()
                            && e.observed_from().contains(old(view)@)
                            && final(view)@.contains(e.observed_from())
                    })
                }
            },
        opens_invariants any
    )]
    pub fn next<T, S: SlotStorage<T>>(
        &mut self,
        consumer: &mut Consumer<T, Single, S>,
    ) -> Option<T> {
        proof_decl! {
            let tracked mut out_receipt: Option<SpscDequeue<T, S>> = None;
            let tracked mut out_empty: Option<SpscEmptyFront> = None;
        }
        let item = if self.left == 0 {
            proof! {
                ThreadView::contains_refl(view@);
                consumer.same_handle_refl();
                consumer.spsc_attached_later(view@, view@);
            }
            None
        } else {
            self.left -= 1;
            proof_decl! {
                let tracked poll_receipt;
                let tracked poll_empty;
            }
            let item = {
                proof_with! { Tracked(view) => (Tracked(poll_receipt), Tracked(poll_empty)) }
                consumer.poll()
            };
            if item.is_none() {
                self.left = 0;
            }
            proof! {
                out_receipt = poll_receipt;
                out_empty = poll_empty;
            }
            item
        };
        proof_with! { |= (Tracked(out_receipt), Tracked(out_empty)) }
        item
    }
}
