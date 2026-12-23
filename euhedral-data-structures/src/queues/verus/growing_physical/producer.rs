// verus: proven
//! What a claimant of a position does: take its slot, publish an item or end the life with LINK.

use super::life::{Life, LinkRight, Mark, PosState, SlotRight};
use crate::queues::sp_access::verus::{HeadFloor, HeadRight};
use crate::queues::verus::bounded_reuse_view::{SlotRetirement, covers_head_message, head_carries};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::StoreData;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use group_thread_view_axioms;

impl<R, E> Life<R, E> {
    /// The ledger holds the mark of `position`, which `mark` is the variable of.
    pub(in crate::queues) open spec fn holds(self, position: int, mark: GhostVar<Mark>) -> bool {
        self.marks.contains_key(position) && self.marks[position].id() == mark.id()
    }

    /// The view the next claimant must contain: the one the next slot was last cleared at.
    pub(in crate::queues) open spec fn next_seen(self) -> ThreadView {
        self.vacated[self.key.index(self.end)].seen
    }

    /// A claim within the credit of a head sample `head` at or before the consumed prefix leaves
    /// fewer than one ring of positions between the prefix and the new position.
    pub(in crate::queues) proof fn credit_bounds_claim(tracked &self, head: int)
        requires
            self.valid(), head <= self.consumed, self.end <= head + self.key.slots() - 1,
        ensures self.end - self.consumed < self.key.slots(),
    {
    }

    /// In the first round of a life the next slot is still vacant at the view the chunk came with.
    pub(in crate::queues) proof fn first_round_seen(tracked &self)
        requires self.valid(), self.end < self.key.first + self.key.slots(),
        ensures self.next_seen() == self.key.initial,
    {
        self.next_slot_is_vacant();
    }

    /// Claims the next position. The claimant owns the vacant right of its slot, which is vacant at
    /// the view of the last clear, one ring earlier, and already contained in the claimant's view.
    pub(in crate::queues) proof fn claim(tracked &mut self, producer: ThreadView) -> (tracked out: (SlotRight, E))
        requires
            old(self).valid(), old(self).frozen.is_none(),
            old(self).end - old(self).consumed < old(self).key.slots(),
            producer.contains(old(self).next_seen()),
        ensures
            final(self).valid(), final(self).key == old(self).key, final(self).consumed == old(self).consumed,
            final(self).frozen.is_none(), final(self).link_view == old(self).link_view, final(self).floor == old(self).floor, final(self).vacated == old(self).vacated,
            final(self).end == old(self).end + 1,
            out.0.position == old(self).end,
            out.0.vacated.ticket == old(self).end - old(self).key.slots(),
            out.0.vacated.seen == old(self).next_seen(),
            (old(self).key.vacant)(old(self).key.index(old(self).end), out.1, out.0.vacated.seen),
            final(self).holds(out.0.position, out.0.mark),
            final(self).state(out.0.position) == PosState::Claimed,
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).state(p) == old(self).state(p) && final(self).stamp(p) == old(self).stamp(p),
            forall |p: int| old(self).marks.contains_key(p) ==>
                final(self).marks.contains_key(p) && #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
    {
        self.next_slot_is_vacant();
        let ghost slots = self.key.slots();
        let ghost position = self.end;
        let ghost slot = self.key.index(position);
        let ghost vacated = self.vacated[slot];
        let ghost first = self.key.first;
        let tracked (auth, mark) = GhostVarAuth::new(Mark { first, position, state: PosState::Claimed, stamp: 0 });
        let tracked vacancy = self.vacant.tracked_remove(slot);
        self.marks.tracked_insert(position, auth);
        self.end = position + 1;
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) <==> (i < slots && !self.occupied(i)) by {
            if i == slot {
                assert(self.key.index(position) == i);
                assert(self.occupied(i));
            } else if i < slots && self.occupied(i) {
                let q = choose |q: int| self.consumed <= q < self.end && #[trigger] self.key.index(q) == i;
                assert(q < position);
                assert(old(self).occupied(i));
            }
            if i != slot && i < slots && !self.occupied(i) {
                assert(!old(self).occupied(i)) by {
                    if old(self).occupied(i) {
                        let q = choose |q: int| old(self).consumed <= q < old(self).end && #[trigger] old(self).key.index(q) == i;
                        assert(self.key.index(q) == i);
                    }
                }
            }
        }
        (SlotRight { first, position, vacated, mark }, vacancy)
    }

    /// Publishes an item at a claimed position with the Release store receipt of its slot.
    pub(in crate::queues) proof fn publish(
        tracked &mut self, tracked right: SlotRight, tracked record: R, store: StoreData,
    )
        requires
            old(self).valid(), old(self).holds(right.position, right.mark),
            store.order == Ordering::Release,
            (old(self).key.records)(old(self).key.index(right.position), record, store.timestamp),
        ensures
            final(self).valid(), final(self).key == old(self).key, final(self).consumed == old(self).consumed,
            final(self).end == old(self).end, final(self).frozen == old(self).frozen,
            final(self).floor == old(self).floor, final(self).vacated == old(self).vacated, final(self).link_view == old(self).link_view,
            final(self).state(right.position) == PosState::Published,
            final(self).stamp(right.position) == store.timestamp,
            forall |p: int| old(self).marks.contains_key(p) && p != right.position ==>
                #[trigger] final(self).state(p) == old(self).state(p) && final(self).stamp(p) == old(self).stamp(p),
            forall |p: int| old(self).marks.contains_key(p) && p != right.position ==>
                final(self).marks.contains_key(p) && #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
    {
        use_type_invariant(&right);
        let ghost position = right.position;
        let tracked SlotRight { mark, .. } = right;
        self.marks.tracked_borrow(position).agree(&mark);
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = mark;
        auth.update(&mut var, Mark { first: self.key.first, position, state: PosState::Published, stamp: store.timestamp });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.records.tracked_insert(position, record);
    }

    /// Closes the claim line behind the last claimed position: it is the one that stores LINK.
    pub(in crate::queues) proof fn freeze(tracked &mut self, tracked right: SlotRight) -> (tracked link: LinkRight)
        requires
            old(self).valid(), old(self).holds(right.position, right.mark),
            old(self).frozen.is_none(), right.position == old(self).end - 1,
        ensures
            final(self).valid(), final(self).key == old(self).key, final(self).consumed == old(self).consumed,
            final(self).end == old(self).end, final(self).frozen == Some(right.position), final(self).link_view == old(self).link_view,
            final(self).floor == old(self).floor, final(self).vacated == old(self).vacated,
            link.position == right.position, link.vacated == right.vacated,
            final(self).holds(link.position, link.mark),
            final(self).state(link.position) == PosState::Freezing,
            forall |p: int| old(self).marks.contains_key(p) && p != right.position ==>
                #[trigger] final(self).state(p) == old(self).state(p) && final(self).stamp(p) == old(self).stamp(p),
            forall |p: int| old(self).marks.contains_key(p) && p != right.position ==>
                final(self).marks.contains_key(p) && #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
    {
        use_type_invariant(&right);
        let ghost position = right.position;
        let tracked SlotRight { first, vacated, mark, .. } = right;
        self.marks.tracked_borrow(position).agree(&mark);
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = mark;
        auth.update(&mut var, Mark { first, position, state: PosState::Freezing, stamp: 0 });
        self.marks.tracked_insert(position, auth);
        self.frozen = Some(position);
        LinkRight { first, position, vacated, mark: var }
    }

    /// Stores LINK: the Release store receipt of the link word ends the life.
    pub(in crate::queues) proof fn link(tracked &mut self, tracked right: LinkRight, tracked record: R, store: StoreData)
        requires
            old(self).valid(), old(self).holds(right.position, right.mark),
            old(self).frozen == Some(right.position), store.order == Ordering::Release,
            (old(self).key.link_records)(old(self).key.index(right.position), record, store.timestamp),
        ensures
            final(self).valid(), final(self).key == old(self).key, final(self).consumed == old(self).consumed,
            final(self).end == old(self).end, final(self).frozen == old(self).frozen,
            final(self).floor == old(self).floor, final(self).vacated == old(self).vacated,
            final(self).state(right.position) == PosState::Linked,
            final(self).stamp(right.position) == store.timestamp,
            final(self).link_view == Some(store.message_view), final(self).vacated == old(self).vacated,
            forall |p: int| old(self).marks.contains_key(p) && p != right.position ==>
                #[trigger] final(self).state(p) == old(self).state(p) && final(self).stamp(p) == old(self).stamp(p),
            forall |p: int| old(self).marks.contains_key(p) && p != right.position ==>
                final(self).marks.contains_key(p) && #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
    {
        use_type_invariant(&right);
        let ghost position = right.position;
        let tracked LinkRight { mark, .. } = right;
        self.marks.tracked_borrow(position).agree(&mark);
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = mark;
        auth.update(&mut var, Mark { first: self.key.first, position, state: PosState::Linked, stamp: store.timestamp });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.links.tracked_insert(position, record);
        self.link_view = Some(store.message_view);
    }

    /// The claimant's view contains the view its slot was last cleared at: the head sample it holds by
    /// Acquire is past that clear (one ring before the claim), and every head Release past it carries it.
    /// In the first round the slot is vacant at the view the chunk's vacancy came with.
    pub(in crate::queues) proof fn next_seen_from_head_sample(
        tracked &self, head: HeadRight, floor: HeadFloor, retirement: SlotRetirement, producer: ThreadView,
    )
        requires
            self.valid(), self.end - self.consumed < self.key.slots(),
            covers_head_message(head, floor), producer.contains(floor.seen),
            2 * (self.end - self.key.slots()) < floor.position,
            self.end - self.key.slots() >= self.key.first ==> {
                &&& head_carries(head, retirement)
                &&& retirement.ticket == self.end - self.key.slots()
                &&& retirement.seen == self.next_seen()
            },
            self.end - self.key.slots() < self.key.first ==> producer.contains(self.key.initial),
        ensures producer.contains(self.next_seen()),
    {
        self.next_slot_is_vacant();
        let ticket = self.end - self.key.slots();
        if ticket >= self.key.first {
            assert(head.word().hist().thread_view(floor.stamp).contains(retirement.seen));
            assert(floor.seen.contains(retirement.seen));
        } else {
            assert(self.next_seen() == self.key.initial);
        }
    }
}

} // verus!
