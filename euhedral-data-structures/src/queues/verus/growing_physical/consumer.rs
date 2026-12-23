// verus: proven
//! What the consumer does with a life: lend the front item, clear it, and read LINK.

use super::life::{Handoff, Life, Loan, Mark, PosState, Vacated};
use super::ring::one_ring_back_same_slot;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::LoadData;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

impl<R, E> Life<R, E> {
    /// Lends the published record at the consumed position to the consumer that read its Release.
    pub(in crate::queues) proof fn lend(tracked &mut self, load: LoadData) -> (tracked out: (Loan, R))
        requires
            old(self).valid(), old(self).consumed < old(self).end,
            old(self).state(old(self).consumed) == PosState::Published,
            old(self).stamp(old(self).consumed) == load.timestamp,
            load.order == Ordering::Acquire,
        ensures
            final(self).valid(), final(self).key == old(self).key, final(self).consumed == old(self).consumed,
            final(self).end == old(self).end, final(self).frozen == old(self).frozen,
            final(self).floor == old(self).floor, final(self).link_view == old(self).link_view,
            final(self).vacated == old(self).vacated,
            out.0.position == old(self).consumed, out.0.stamp == load.timestamp,
            out.1 == old(self).records[old(self).consumed],
            (old(self).key.records)(old(self).key.index(out.0.position), out.1, load.timestamp),
            final(self).holds(out.0.position, out.0.mark),
            final(self).state(out.0.position) == PosState::Loaned,
            final(self).stamp(out.0.position) == load.timestamp,
            forall |p: int| old(self).marks.contains_key(p) && p != out.0.position ==>
                #[trigger] final(self).state(p) == old(self).state(p) && final(self).stamp(p) == old(self).stamp(p),
            forall |p: int| old(self).marks.contains_key(p) && p != out.0.position ==>
                final(self).marks.contains_key(p) && #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
    {
        let ghost position = self.consumed;
        let ghost first = self.key.first;
        assert(self.marks.contains_key(position));
        assert(self.state(position).shelved());
        assert(self.shelved.contains_key(position));
        assert(self.records.contains_key(position));
        assert((self.key.records)(self.key.index(position), self.records[position], load.timestamp));
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = self.shelved.tracked_remove(position);
        let tracked record = self.records.tracked_remove(position);
        auth.update(&mut var, Mark { first, position, state: PosState::Loaned, stamp: load.timestamp });
        self.marks.tracked_insert(position, auth);
        (Loan { first, position, stamp: load.timestamp, mark: var }, record)
    }

    /// Retires the loaned position: the slot is vacant again at the view after the real clear.
    pub(in crate::queues) proof fn clear(tracked &mut self, tracked loan: Loan, tracked vacancy: E, after: ThreadView)
        requires
            old(self).valid(), old(self).holds(loan.position, loan.mark),
            after.contains(old(self).floor),
            (old(self).key.vacant)(old(self).key.index(loan.position), vacancy, after),
        ensures
            final(self).valid(), final(self).key == old(self).key,
            final(self).consumed == old(self).consumed + 1, final(self).end == old(self).end,
            final(self).frozen == old(self).frozen, final(self).floor == after,
            final(self).link_view == old(self).link_view,
            final(self).vacated[old(self).key.index(loan.position)] == (Vacated { ticket: loan.position, seen: after }),
            loan.position == old(self).consumed,
            forall |p: int| final(self).marks.contains_key(p) ==> #[trigger] final(self).state(p) == old(self).state(p) && final(self).stamp(p) == old(self).stamp(p),
            forall |p: int| final(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
    {
        use_type_invariant(&loan);
        let ghost position = loan.position;
        let ghost slots = self.key.slots();
        let ghost slot = self.key.index(position);
        let tracked Loan { mark, .. } = loan;
        self.marks.tracked_borrow(position).agree(&mark);
        assert(position == self.consumed);
        let tracked _gone = self.marks.tracked_remove(position);
        self.vacant.tracked_insert(slot, vacancy);
        self.vacated = self.vacated.insert(slot, Vacated { ticket: position, seen: after });
        self.consumed = position + 1;
        self.floor = after;
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) <==> (i < slots && !self.occupied(i)) by {
            if i == slot {
                assert(!self.occupied(i)) by {
                    if self.occupied(i) {
                        let q = choose |q: int| self.consumed <= q < self.end && #[trigger] self.key.index(q) == i;
                        self.key.same_slot_same_position(q, position);
                    }
                }
            } else {
                if self.occupied(i) {
                    let q = choose |q: int| self.consumed <= q < self.end && #[trigger] self.key.index(q) == i;
                    assert(old(self).occupied(i));
                }
                if old(self).occupied(i) {
                    let q = choose |q: int| old(self).consumed <= q < old(self).end && #[trigger] old(self).key.index(q) == i;
                    assert(q != position);
                    assert(self.consumed <= q < self.end);
                    assert(self.occupied(i));
                }
            }
        }
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) implies {
            &&& self.vacated.contains_key(i)
            &&& (self.key.vacant)(i, self.vacant[i], self.vacated[i].seen)
            &&& self.consumed - slots <= self.vacated[i].ticket < self.consumed
            &&& self.vacated[i].ticket % slots == i as int
            &&& self.floor.contains(self.vacated[i].seen)
            &&& self.vacated[i].ticket < self.key.first ==> self.vacated[i].seen == self.key.initial
        } by {
            if i != slot {
                assert(old(self).vacant.contains_key(i));
                let ticket = old(self).vacated[i].ticket;
                if ticket == position - slots {
                    one_ring_back_same_slot(position, slots);
                    self.key.index_is_mod(position);
                    assert(i as int == slot as int);
                    assert(false);
                }
                assert(after.contains(old(self).vacated[i].seen)) by {
                    ThreadView::contains_trans(after, old(self).floor, old(self).vacated[i].seen);
                }
            }
        }
    }

    /// The consumer read LINK at its own position with the Acquire of the LINK store. Every other
    /// slot is vacant: the claim line closed at LINK and the consumer retired everything before it.
    pub(in crate::queues) proof fn read_link(tracked self, load: LoadData, consumer: ThreadView) -> (tracked handoff: Handoff<R, E>)
        requires
            self.valid(), self.frozen == Some(self.consumed),
            self.state(self.consumed) == PosState::Linked, self.stamp(self.consumed) == load.timestamp,
            load.order == Ordering::Acquire, Some(load.message_view) == self.link_view,
            consumer.contains(self.floor), consumer.contains(load.message_view),
        ensures
            handoff.position == self.consumed, handoff.stamp == load.timestamp,
            handoff.link_view == load.message_view, handoff.consumer == consumer,
            consumer.contains(handoff.link_view),
            (self.key.link_records)(self.key.index(self.consumed), handoff.link, load.timestamp),
            handoff.vacated == self.vacated,
            forall |i: usize| #[trigger] handoff.rest.contains_key(i) <==>
                (i < self.key.slots() && i != self.key.index(self.consumed)),
            forall |i: usize| #[trigger] handoff.rest.contains_key(i) ==> {
                &&& (self.key.vacant)(i, handoff.rest[i], handoff.vacated[i].seen)
                &&& consumer.contains(handoff.vacated[i].seen)
            },
    {
        let ghost position = self.consumed;
        let ghost slots = self.key.slots();
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) <==> (i < slots && i != self.key.index(position)) by {
            if self.vacant.contains_key(i) {
                if i == self.key.index(position) {
                    assert(self.occupied(i));
                }
            }
            if i < slots && i != self.key.index(position) && self.occupied(i) {
                let q = choose |q: int| self.consumed <= q < self.end && #[trigger] self.key.index(q) == i;
                assert(q == position);
            }
        }
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) implies consumer.contains(self.vacated[i].seen) by {
            ThreadView::contains_trans(consumer, self.floor, self.vacated[i].seen);
        }
        assert(self.links.contains_key(position));
        let tracked Life { vacant, links, .. } = self;
        let tracked mut links = links;
        let tracked link = links.tracked_remove(position);
        Handoff {
            position, stamp: load.timestamp, link_view: load.message_view, consumer,
            vacated: self.vacated, link, rest: vacant,
        }
    }
}

} // verus!
