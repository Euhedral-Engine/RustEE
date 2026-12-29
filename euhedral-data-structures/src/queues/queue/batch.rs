// verus: proven
//! Verified queue size queries (`size_long`, `is_empty`) and [`QueuedBatch`].

use super::{Consumer, Producer, Queue, Role, Single, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::role_types::{
    MpDequeue, MpHeadObservation, MpOfferReceipt, SpscDequeue, SpscEmptyFront,
};
#[cfg(verus_keep_ghost)]
use crate::queues::{IdleSize, SizeObservation};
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
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<Option<&IdleSize>>
            -> sampled: Ghost<SizeObservation>
        requires
            idle matches Some(bound) ==> self.size_ready(*bound, old(view)@),
            self.spsc_ready() || self.mp_ready(),
        ensures
            final(view)@.contains(old(view)@),
            self.sampled_size(sampled@, old(view)@, final(view)@),
            !sampled@.is_bounded() ==> sampled@.window() == 2 * (self.configured_ring_slots() as int - 1),
            sampled@.is_bounded() == self.requested_bounded_capacity().is_some(),
            self.requested_bounded_capacity() matches Some(cap) ==> sampled@.window() == 2 * cap as int,
            idle matches Some(bound) ==> sampled@.positions(*bound),
            idle matches Some(bound) ==> sampled@.is_bounded() ==> sampled@.in_range(bound.count()),
            size < (1u64 << 63),
            size == sampled@.count(),
            idle matches Some(bound) ==> sampled@.in_range(bound.count()) ==> size == bound.count(),
        opens_invariants any
        no_unwind
    )]
    pub fn size_long(&self) -> u64 {
        proof_decl! { let ghost sample; self.expose_size(); self.bind_size_layout(); }
        proof! {
            self.bind_arc();
            if self.spsc_ready() {
                self.bind_spsc_ready();
            } else {
                self.bind_mp_ready();
            }
        }
        let size = {
            proof_with! { Tracked(view), Tracked(idle) => Ghost(sample) }
            self.core.size_long()
        };
        proof_with! { |= Ghost(sample) }
        size
    }

    /// Reports whether the observed size is zero.
    #[inline]
    #[verus_spec(empty =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<Option<&IdleSize>>
            -> sampled: Ghost<SizeObservation>
        requires
            idle matches Some(bound) ==> self.size_ready(*bound, old(view)@),
            self.spsc_ready() || self.mp_ready(),
        ensures
            final(view)@.contains(old(view)@),
            self.sampled_size(sampled@, old(view)@, final(view)@),
            !sampled@.is_bounded() ==> sampled@.window() == 2 * (self.configured_ring_slots() as int - 1),
            sampled@.is_bounded() == self.requested_bounded_capacity().is_some(),
            self.requested_bounded_capacity() matches Some(cap) ==> sampled@.window() == 2 * cap as int,
            idle matches Some(bound) ==> sampled@.positions(*bound),
            idle matches Some(bound) ==> sampled@.is_bounded() ==> sampled@.in_range(bound.count()),
            empty == (sampled@.count() == 0),
            idle matches Some(bound) ==> sampled@.in_range(bound.count()) ==> sampled@.count() == bound.count(),
            idle matches Some(bound) ==> sampled@.in_range(bound.count()) ==> empty == (bound.count() == 0),
        opens_invariants any
        no_unwind
    )]
    pub fn is_empty(&self) -> bool {
        proof_decl! { let ghost sample; }
        let size = {
            proof_with! { Tracked(view), Tracked(idle) => Ghost(sample) }
            self.size_long()
        };
        proof_with! { |= Ghost(sample) }
        size == 0
    }
}

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> Producer<T, P, S> {
    /// The queue's [size estimate and idle-size bounds](Queue::size_long).
    #[inline]
    #[verus_spec(size =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<Option<&IdleSize>>
            -> sampled: Ghost<SizeObservation>
        requires
            idle matches Some(bound) ==> self.size_ready(*bound, old(view)@),
            self.spsc_attached_at(old(view)@) || self.mp_ready(),
        ensures
            final(view)@.contains(old(view)@),
            self.sampled_size(sampled@, old(view)@, final(view)@),
            sampled@.is_bounded() == self.requested_bounded_capacity().is_some(),
            self.requested_bounded_capacity() matches Some(cap) ==> sampled@.window() == 2 * cap as int,
            idle matches Some(bound) ==> sampled@.positions(*bound),
            idle matches Some(bound) ==> sampled@.is_bounded() ==> sampled@.in_range(bound.count()),
            self.spsc_attached_at(old(view)@) ==> self.spsc_attached_at(final(view)@),
            size < (1u64 << 63),
            size == sampled@.count(),
            idle matches Some(bound) ==> sampled@.in_range(bound.count()) ==> size == bound.count(),
        opens_invariants any
        no_unwind
    )]
    pub fn size_long(&self) -> u64 {
        proof_decl! { let ghost sample; self.expose_size(); }
        proof_decl! {
            let ghost before = view@;
            let ghost was_spsc = self.spsc_attached_at(before);
            self.bind_arc();
            if was_spsc {
                self.expose_spsc_attached(before);
            } else {
                self.bind_mp_ready();
            }
        }
        let size = {
            proof_with! { Tracked(&mut *view), Tracked(idle) => Ghost(sample) }
            self.core.size_long()
        };
        proof! {
            if was_spsc {
                self.spsc_attached_later(before, view@);
            }
        }
        proof_with! { |= Ghost(sample) }
        size
    }

    #[inline]
    #[verus_spec(empty =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<Option<&IdleSize>>
            -> sampled: Ghost<SizeObservation>
        requires
            idle matches Some(bound) ==> self.size_ready(*bound, old(view)@),
            self.spsc_attached_at(old(view)@) || self.mp_ready(),
        ensures
            final(view)@.contains(old(view)@),
            self.sampled_size(sampled@, old(view)@, final(view)@),
            sampled@.is_bounded() == self.requested_bounded_capacity().is_some(),
            self.requested_bounded_capacity() matches Some(cap) ==> sampled@.window() == 2 * cap as int,
            idle matches Some(bound) ==> sampled@.positions(*bound),
            idle matches Some(bound) ==> sampled@.is_bounded() ==> sampled@.in_range(bound.count()),
            self.spsc_attached_at(old(view)@) ==> self.spsc_attached_at(final(view)@),
            empty == (sampled@.count() == 0),
            idle matches Some(bound) ==> sampled@.in_range(bound.count()) ==> empty == (bound.count() == 0),
        opens_invariants any
        no_unwind
    )]
    pub fn is_empty(&self) -> bool {
        proof_decl! { let ghost sample; }
        let size = {
            proof_with! { Tracked(view), Tracked(idle) => Ghost(sample) }
            self.size_long()
        };
        proof_with! { |= Ghost(sample) }
        size == 0
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> Consumer<T, C, S> {
    /// The queue's [size estimate and idle-size bounds](Queue::size_long).
    #[inline]
    #[verus_spec(size =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<Option<&IdleSize>>
            -> sampled: Ghost<SizeObservation>
        requires
            idle matches Some(bound) ==> self.size_ready(*bound, old(view)@),
            self.spsc_attached_at(old(view)@) || self.mp_attached_at(old(view)@) || C::MULTI,
        ensures
            final(view)@.contains(old(view)@),
            self.sampled_size(sampled@, old(view)@, final(view)@),
            sampled@.is_bounded() == self.requested_bounded_capacity().is_some(),
            self.requested_bounded_capacity() matches Some(cap) ==> sampled@.window() == 2 * cap as int,
            idle matches Some(bound) ==> sampled@.positions(*bound),
            idle matches Some(bound) ==> sampled@.is_bounded() ==> sampled@.in_range(bound.count()),
            self.spsc_attached_at(old(view)@) ==> self.spsc_attached_at(final(view)@),
            self.mp_attached_at(old(view)@) ==> self.mp_attached_at(final(view)@),
            size < (1u64 << 63),
            size == sampled@.count(),
            idle matches Some(bound) ==> sampled@.in_range(bound.count()) ==> size == bound.count(),
        opens_invariants any
        no_unwind
    )]
    pub fn size_long(&self) -> u64 {
        proof_decl! { let ghost sample; self.expose_size(); }
        proof_decl! {
            let ghost before = view@;
            let ghost was_spsc = self.spsc_attached_at(before);
            let ghost was_mp = self.mp_attached_at(before);
            self.bind_arc();
            if C::MULTI {
                self.expose_mc_protocol();
            } else if was_spsc {
                self.expose_spsc_attached(before);
            } else {
                self.expose_mp_attached(before);
            }
        }
        let size = {
            proof_with! { Tracked(&mut *view), Tracked(idle) => Ghost(sample) }
            self.core.size_long()
        };
        proof! {
            if was_spsc {
                self.spsc_attached_later(before, view@);
            }
            if was_mp {
                self.mp_attached_later(before, view@);
            }
        }
        proof_with! { |= Ghost(sample) }
        size
    }

    #[inline]
    #[verus_spec(empty =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<Option<&IdleSize>>
            -> sampled: Ghost<SizeObservation>
        requires
            idle matches Some(bound) ==> self.size_ready(*bound, old(view)@),
            self.spsc_attached_at(old(view)@) || self.mp_attached_at(old(view)@) || C::MULTI,
        ensures
            final(view)@.contains(old(view)@),
            self.sampled_size(sampled@, old(view)@, final(view)@),
            sampled@.is_bounded() == self.requested_bounded_capacity().is_some(),
            self.requested_bounded_capacity() matches Some(cap) ==> sampled@.window() == 2 * cap as int,
            idle matches Some(bound) ==> sampled@.positions(*bound),
            idle matches Some(bound) ==> sampled@.is_bounded() ==> sampled@.in_range(bound.count()),
            self.spsc_attached_at(old(view)@) ==> self.spsc_attached_at(final(view)@),
            self.mp_attached_at(old(view)@) ==> self.mp_attached_at(final(view)@),
            empty == (sampled@.count() == 0),
            idle matches Some(bound) ==> sampled@.in_range(bound.count()) ==> empty == (bound.count() == 0),
        opens_invariants any
        no_unwind
    )]
    pub fn is_empty(&self) -> bool {
        proof_decl! { let ghost sample; }
        let size = {
            proof_with! { Tracked(view), Tracked(idle) => Ghost(sample) }
            self.size_long()
        };
        proof_with! { |= Ghost(sample) }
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
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<Option<&IdleSize>>
            -> sampled: Ghost<SizeObservation>
        requires
            idle matches Some(bound) ==> consumer.size_ready(*bound, old(view)@),
            consumer.spsc_attached_at(old(view)@) || consumer.mp_attached_at(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            consumer.spsc_attached_at(old(view)@) ==> consumer.spsc_attached_at(final(view)@),
            consumer.mp_attached_at(old(view)@) ==> consumer.mp_attached_at(final(view)@),
            consumer.sampled_size(sampled@, old(view)@, final(view)@),
            sampled@.is_bounded() == consumer.requested_bounded_capacity().is_some(),
            consumer.requested_bounded_capacity() matches Some(cap) ==> sampled@.window() == 2 * cap as int,
            idle matches Some(bound) ==> sampled@.positions(*bound),
            idle matches Some(bound) ==> sampled@.is_bounded() ==> sampled@.in_range(bound.count()),
            batch.remaining() < (1u64 << 63),
            batch.remaining() == sampled@.count(),
            idle matches Some(bound) ==> sampled@.in_range(bound.count()) ==> batch.remaining() == bound.count(),
        opens_invariants any
        no_unwind
    )]
    pub fn of<T, S: SlotStorage<T>>(consumer: &Consumer<T, Single, S>) -> Self {
        proof_decl! { let ghost sample; }
        let left = {
            proof_with! { Tracked(view), Tracked(idle) => Ghost(sample) }
            consumer.size_long()
        };
        proof_with! { |= Ghost(sample) }
        Self { left }
    }

    /// Takes the next item within the budget. An unavailable front item spends the rest of the batch.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>
            -> out: (
                Tracked<Option<SpscDequeue<T, S>>>,
                Tracked<Option<SpscEmptyFront>>,
                Tracked<Option<MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
            )
        requires
            old(consumer).spsc_attached_at(old(view)@) || old(consumer).mp_attached_at(old(view)@),
            front matches Some(offer) ==> old(consumer).mp_attached_at(old(view)@)
                && offer.visible_to(old(consumer), old(view)@),
        ensures
            front matches Some(offer) ==> old(self).remaining() > 0
                && offer.slot_position() == old(consumer).mp_consumed() ==>
                result.is_some() && result == offer.item(),
            final(consumer).same_handle_as(old(consumer)),
            final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
            final(consumer).droppable(final(view)@),
            final(consumer).can_use(final(view)@),
            final(consumer).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            old(self).remaining() == 0 ==> {
                &&& result.is_none()
                &&& final(self).remaining() == 0
                &&& out.0@.is_none()
                &&& out.1@.is_none()
                &&& out.2@.is_none()
                &&& out.3@.is_none()
            },
            result.is_some() ==> old(self).remaining() > 0 && final(self).remaining() == old(self).remaining() - 1,
            result.is_none() ==> final(self).remaining() == 0,
            old(consumer).spsc_attached_at(old(view)@) ==> {
                &&& final(consumer).spsc_registry() == old(consumer).spsc_registry()
                &&& final(consumer).spsc_attached_at(final(view)@)
                &&& result.is_some() == out.0@.is_some()
                &&& out.2@.is_none()
                &&& out.3@.is_none()
                &&& (old(self).remaining() > 0 && old(consumer).spsc_held_peek() ==> result.is_some())
                &&& (old(self).remaining() > 0 && old(consumer).spsc_front_ready() ==> result.is_some())
                &&& (old(self).remaining() > 0 ==> (result.is_none() == out.1@.is_some()))
                &&& match result {
                    Some(v) => {
                        &&& final(consumer).spsc_ticket() == old(consumer).spsc_ticket() + 1
                        &&& !final(consumer).spsc_held_peek()
                        &&& !final(consumer).spsc_front_ready()
                        &&& out.0@ matches Some(deq)
                            && deq.registry() == old(consumer).spsc_registry()
                            && deq.ticket() == old(consumer).spsc_ticket()
                            && deq.item() == v
                    }
                    None => {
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
                }
            },
            old(consumer).mp_attached_at(old(view)@) ==> {
                &&& final(consumer).mp_attached_at(final(view)@)
                &&& out.0@.is_none()
                &&& out.1@.is_none()
                &&& result.is_some() == out.2@.is_some()
                &&& result.is_some() == out.3@.is_some()
                &&& (old(self).remaining() > 0 && old(consumer).mp_held_peek() ==> result.is_some())
                &&& match result {
                    Some(v) => {
                        &&& final(consumer).mp_consumed() == old(consumer).mp_consumed() + 1
                        &&& !final(consumer).mp_held_peek()
                        &&& final(consumer).mp_held_item().is_none()
                        &&& out.2@ matches Some(deq)
                            && deq.matches_consumer(final(consumer))
                            && deq.position() == old(consumer).mp_consumed()
                            && deq.item() == v
                        &&& out.3@ matches Some(ho)
                            && ho.matches_consumer(final(consumer))
                            && ho.position() == 2 * (old(consumer).mp_consumed() + 1)
                            && ho.seen_at() == final(view)@
                            && ho.release_before() == Some(old(view)@)
                            && ho.prior_position() == Some(2 * old(consumer).mp_consumed())
                    }
                    None => {
                        &&& final(consumer).mp_consumed() == old(consumer).mp_consumed()
                        &&& (old(self).remaining() > 0 ==> {
                            &&& !final(consumer).mp_held_peek()
                            &&& final(consumer).mp_held_item().is_none()
                        })
                    }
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
            let tracked mut out_mp_deq: Option<MpDequeue<T, S>> = None;
            let tracked mut out_mp_head: Option<MpHeadObservation> = None;
        }
        let item = if self.left == 0 {
            proof! {
                ThreadView::contains_refl(view@);
                consumer.same_handle_refl();
                if consumer.spsc_attached_at(view@) {
                    consumer.spsc_attached_later(view@, view@);
                } else {
                    consumer.mp_attached_later(view@, view@);
                }
            }
            None
        } else {
            self.left -= 1;
            proof_decl! {
                let tracked poll_receipt;
                let tracked poll_empty;
                let tracked poll_mp_deq;
                let tracked poll_mp_head;
            }
            let item = {
                proof_with! {
                    Tracked(view), Tracked(front) => (
                        Tracked(poll_receipt),
                        Tracked(poll_empty),
                        Tracked(poll_mp_deq),
                        Tracked(poll_mp_head),
                        _,
                    )
                }
                consumer.poll()
            };
            if item.is_none() {
                self.left = 0;
            }
            proof! {
                out_receipt = poll_receipt;
                out_empty = poll_empty;
                out_mp_deq = poll_mp_deq;
                out_mp_head = poll_mp_head;
            }
            item
        };
        proof_with! { |= (Tracked(out_receipt), Tracked(out_empty), Tracked(out_mp_deq), Tracked(out_mp_head)) }
        item
    }
}
