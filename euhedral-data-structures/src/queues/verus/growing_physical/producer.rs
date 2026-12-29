// verus: proven
//! What a claimant of a position does: take its slot, publish an item or end the life with LINK.

use super::life::{Life, LinkRight, Mark, PosState, SlotRight, release_into_empty, seen_at};
use super::tickets::{Ticket, TicketInstance, TicketNext};
use crate::queues::sp_access::verus::{HeadFloor, HeadRight};
use crate::queues::verus::bounded_reuse_view::{SlotRetirement, covers_head_message, head_carries};
use crate::queues::verus::front_history::{FrontMessage, front_history};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, store_release,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;
use vstd::tokens::ValueToken;

verus! {

broadcast use {group_thread_view_axioms, group_view_history};

/// A ticket names a position the record of tickets has handed out without mutating `next`.
proof fn check_right(tracked instance: &TicketInstance, tracked next: &TicketNext, tracked ticket: &Ticket)
    requires
        ticket.instance_id() == instance.id(), next.instance_id() == instance.id(),
    ensures
        instance.first() <= ticket.element().0 < next.value(),
{
    instance.in_range(ticket.element(), next, ticket);
}

/// A ticket names a position the record of tickets has handed out.
proof fn observe_right(tracked instance: &TicketInstance, tracked next: &mut TicketNext, tracked ticket: &Ticket)
    requires
        ticket.instance_id() == instance.id(), old(next).instance_id() == instance.id(),
    ensures
        final(next).instance_id() == old(next).instance_id(), final(next).value() == old(next).value(),
        instance.first() <= ticket.element().0 < old(next).value(),
{
    instance.observe(ticket.element(), next, ticket);
}

impl<R, E, V> Life<R, E, V> {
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
    pub(in crate::queues) proof fn first_round_seen(&self)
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
            final(self).reader@ == old(self).reader@,
            final(self).instance == old(self).instance,
            final(self).valid(), final(self).key == old(self).key, final(self).consumed == old(self).consumed,
            final(self).frozen.is_none(), final(self).link_view == old(self).link_view,
            final(self).floor == old(self).floor, final(self).vacated == old(self).vacated,
            final(self).end == old(self).end + 1,
            final(self).records == old(self).records, final(self).links == old(self).links,
            final(self).shelved == old(self).shelved,
            final(self).points == old(self).points, final(self).empties == old(self).empties,
            final(self).messages == old(self).messages,
            final(self).loaned_word == old(self).loaned_word,
            final(self).vacant == old(self).vacant.remove(old(self).key.index(old(self).end)),
            final(self).marks.dom() == old(self).marks.dom().insert(old(self).end),
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p] == old(self).marks[p],
            out.0.position == old(self).end,
            out.0.mark@.seen == old(self).next_seen(), out.0.mark@.granted == producer,
            (old(self).key.vacant)(old(self).key.index(old(self).end), out.1, out.0.mark@.seen),
            final(self).marks[out.0.position].id() == out.0.mark.id(),
            final(self).marks[out.0.position]@ == out.0.mark@,
            final(self).state(out.0.position) == PosState::Claimed,
            final(self).tickets[out.0.position] == out.0.ticket,
            out.0.ticket.instance_id() == old(self).key.registry,
    {
        self.next_slot_is_vacant();
        let ghost slots = self.key.slots();
        let ghost position = self.end;
        let ghost slot = self.key.index(position);
        let ghost seen = self.vacated[slot].seen;
        let ghost first = self.key.first;
        let tracked (auth, mark) = GhostVarAuth::new(Mark { first, position, state: PosState::Claimed, stamp: 0, seen, granted: producer });
        let tracked ticket = self.instance.append(position, Ghost(auth.id()), &mut self.next);
        let tracked vacancy = self.vacant.tracked_remove(slot);
        self.marks.tracked_insert(position, auth);
        self.tickets.tracked_insert(position, ticket);
        self.end = position + 1;
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) <==> (i < slots && !self.occupied(i)) by {
            if i == slot {
                assert(self.key.index(position) == i);
                assert(self.occupied(i));
            } else if i < slots && self.occupied(i) {
                let q = choose |q: int| self.live(q) && #[trigger] self.key.index(q) == i;
                assert(q < position);
                assert(old(self).occupied(i));
            }
            if i != slot && i < slots && !self.occupied(i) {
                assert(!old(self).occupied(i)) by {
                    if old(self).occupied(i) {
                        let q = choose |q: int| old(self).live(q) && #[trigger] old(self).key.index(q) == i;
                        assert(self.key.index(q) == i);
                    }
                }
            }
        }
        (SlotRight { position, ticket, mark }, vacancy)
    }

    /// Publishes an item at a claimed position: the Release store of the slot's word that the
    /// record is about, at a view that contains the one the slot was last cleared at.
    pub(in crate::queues) proof fn publish(
        tracked &mut self, before: Life<R, E, V>, tracked right: SlotRight, tracked record: R, tracked point: AtomicPointsTo<V>,
        word: V, store: StoreData, start: ThreadView, after: ThreadView,
    )
        requires
            before.valid(),
            old(self).without_word(before, before.key.index(right.position)), right.ticket.instance_id() == before.key.registry,
            (before.key.full)(word), store.order == Ordering::Release,
            start.contains(right.mark@.seen), start.contains(right.mark@.granted),
            before.points.contains_key(before.key.index(right.position)),
            store_release(before.points[before.key.index(right.position)], point, start, after, word,
                store.timestamp, store.message_view),
            (before.key.records)(before.key.index(right.position), record, point,
                FrontMessage { stamp: store.timestamp, word, message: store.message_view }),
        ensures
            final(self).reader@ == before.reader@,
            final(self).instance == before.instance,
            final(self).valid(), final(self).key == before.key, final(self).consumed == before.consumed,
            final(self).end == before.end, final(self).frozen == before.frozen,
            final(self).floor == before.floor, final(self).vacated == before.vacated,
            final(self).link_view == before.link_view, final(self).vacant == before.vacant,
            final(self).links == before.links,
            final(self).empties == before.empties,
            final(self).records == before.records.insert(right.position, record),
            final(self).points == before.points.insert(before.key.index(right.position), point),
            final(self).loaned_word == before.loaned_word,
            final(self).all_points() == before.all_points().insert(before.key.index(right.position), point),
            final(self).messages == before.messages.insert(before.key.index(right.position),
                Some(FrontMessage { stamp: store.timestamp, word, message: store.message_view })),
            final(self).marks.dom() == before.marks.dom(),
            forall |p: int| before.marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == before.marks[p].id(),
            forall |p: int| before.marks.contains_key(p) && p != right.position ==>
                #[trigger] final(self).marks[p] == before.marks[p],
            final(self).state(right.position) == PosState::Published,
            final(self).marks[right.position].id() == right.mark.id(),
            final(self).stamp(right.position) == store.timestamp,
            store.message_view.contains(right.mark@.granted),
            final(self).marks[right.position]@.seen == before.marks[right.position]@.seen,
            final(self).marks[right.position]@.granted == before.marks[right.position]@.granted,
    {
        use_type_invariant(&right);
        let ghost position = right.position;
        let ghost slot = self.key.index(position);
        observe_right(&self.instance, &mut self.next, &right.ticket);
        self.right_state(&right.ticket, &right.mark);
        assert(self.live(position));
        self.key.index_is_mod(position);
        assert(slot < self.key.slots());
        assert(self.empties.contains_key(slot) && self.vacated.contains_key(slot));
        before.slot_words(slot);
        point.get_timestamp_loc(before.points[slot], self.floor);
        assert(seen_at(point, self.floor, self.empties[slot]));
        assert(self.state(position) is Claimed);
        assert(self.message(position) is None);
        assert(self.messages[slot] == None::<FrontMessage<V>>);
        assert(front_history(before.points[slot], self.empties[slot], self.key.empty, None));
        assert(self.marks[position]@.seen == self.vacated[slot].seen);
        let ghost seen = right.mark@.seen;
        let ghost granted = right.mark@.granted;
        let ghost full = FrontMessage { stamp: store.timestamp, word, message: store.message_view };
        before.points[slot].get_timestamp_monotonic(start, seen);
        assert(seen_at(before.points[slot], seen, self.empties[slot]));
        assert(seen_at(before.points[slot], start, self.empties[slot]));
        release_into_empty(before.points[slot], point, self.empties[slot], self.key.empty, start, after, word, store);
        before.points[slot].preserves_prefix(point, self.empties[slot], self.floor,
            word, store.timestamp, store.message_view);
        let tracked SlotRight { mark, .. } = right;
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = mark;
        auth.update(&mut var, Mark { first: self.key.first, position, state: PosState::Published, stamp: store.timestamp, seen, granted });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.records.tracked_insert(position, record);
        self.points.tracked_insert(slot, point);
        self.messages = self.messages.insert(slot, Some(full));
        assert(point.hist().get(self.empties[slot]) == before.points[slot].hist().get(self.empties[slot]));
        if let Some((li, _)) = self.loaned_word {
            assert(position != self.consumed);
            before.live_slots_differ(position, before.consumed);
            assert(slot != li);
        }
        assert(self.all_points() =~= before.all_points().insert(slot, point));
        assert(self.marks[position]@.granted == granted);
        assert(self.message(position).unwrap().message.contains(self.marks[position]@.granted));
        assert(self.rights_valid());
        assert(self.records_valid());
        assert(self.words_valid());
        assert(self.vacancies_valid());
    }
    /// Closes the claim line behind the last claimed position: it is the one that stores LINK.
    pub(in crate::queues) proof fn freeze(tracked &mut self, tracked right: SlotRight) -> (tracked link: LinkRight)
        requires
            old(self).valid(), right.ticket.instance_id() == old(self).key.registry,
            old(self).frozen.is_none(), right.position == old(self).end - 1,
        ensures
            final(self).reader@ == old(self).reader@,
            final(self).instance == old(self).instance,
            final(self).valid(), final(self).key == old(self).key, final(self).consumed == old(self).consumed,
            final(self).end == old(self).end, final(self).frozen == Some(right.position),
            final(self).link_view == old(self).link_view, final(self).floor == old(self).floor,
            final(self).vacated == old(self).vacated, final(self).vacant == old(self).vacant,
            final(self).records == old(self).records, final(self).links == old(self).links,
            final(self).points == old(self).points,
            final(self).empties == old(self).empties, final(self).messages == old(self).messages,
            final(self).loaned_word == old(self).loaned_word,
            final(self).marks.dom() == old(self).marks.dom(),
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
            forall |p: int| old(self).marks.contains_key(p) && p != right.position ==>
                #[trigger] final(self).marks[p] == old(self).marks[p],
            link.position == right.position, link.mark@.seen == right.mark@.seen,
            link.mark@.granted == right.mark@.granted,
            link.ticket.instance_id() == old(self).key.registry,
            final(self).state(link.position) == PosState::Freezing,
            final(self).marks[right.position]@.seen == old(self).marks[right.position]@.seen,
            final(self).marks[right.position]@.granted == old(self).marks[right.position]@.granted,
    {
        use_type_invariant(&right);
        let ghost position = right.position;
        observe_right(&self.instance, &mut self.next, &right.ticket);
        self.right_state(&right.ticket, &right.mark);
        let tracked SlotRight { ticket, mark, .. } = right;
        let ghost seen = mark@.seen;
        let ghost granted = mark@.granted;
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = mark;
        auth.update(&mut var, Mark { first: self.key.first, position, state: PosState::Freezing, stamp: 0, seen, granted });
        self.marks.tracked_insert(position, auth);
        self.frozen = Some(position);
        LinkRight { position, ticket, mark: var }
    }

    /// Stores LINK: the Release store of the slot's word ends the life.
    pub(in crate::queues) proof fn link(
        tracked &mut self, before: Life<R, E, V>, tracked right: LinkRight, tracked record: R, tracked point: AtomicPointsTo<V>,
        word: V, store: StoreData, start: ThreadView, after: ThreadView,
    )
        requires
            before.valid(),
            old(self).without_word(before, before.key.index(right.position)), right.ticket.instance_id() == before.key.registry,
            word == before.key.link, store.order == Ordering::Release,
            start.contains(right.mark@.seen), start.contains(right.mark@.granted),
            before.points.contains_key(before.key.index(right.position)),
            store_release(before.points[before.key.index(right.position)], point, start, after, word,
                store.timestamp, store.message_view),
            (before.key.link_records)(before.key.index(right.position), record, point,
                FrontMessage { stamp: store.timestamp, word, message: store.message_view }),
        ensures
            final(self).reader@ == before.reader@,
            final(self).instance == before.instance,
            final(self).valid(), final(self).key == before.key, final(self).consumed == before.consumed,
            final(self).end == before.end, final(self).frozen == before.frozen,
            final(self).floor == before.floor, final(self).vacated == before.vacated,
            final(self).vacant == before.vacant, final(self).records == before.records,
            final(self).empties == before.empties,
            final(self).links == before.links.insert(right.position, record),
            final(self).points == before.points.insert(before.key.index(right.position), point),
            final(self).loaned_word == before.loaned_word,
            final(self).all_points() == before.all_points().insert(before.key.index(right.position), point),
            final(self).messages == before.messages.insert(before.key.index(right.position),
                Some(FrontMessage { stamp: store.timestamp, word, message: store.message_view })),
            final(self).link_view == Some(store.message_view),
            final(self).marks.dom() == before.marks.dom(),
            forall |p: int| before.marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == before.marks[p].id(),
            forall |p: int| before.marks.contains_key(p) && p != right.position ==>
                #[trigger] final(self).marks[p] == before.marks[p],
            final(self).state(right.position) == PosState::Linked,
            final(self).stamp(right.position) == store.timestamp,
            store.message_view.contains(right.mark@.granted),
            final(self).marks[right.position]@.seen == before.marks[right.position]@.seen,
            final(self).marks[right.position]@.granted == before.marks[right.position]@.granted,
    {
        use_type_invariant(&right);
        let ghost position = right.position;
        let ghost slot = self.key.index(position);
        observe_right(&self.instance, &mut self.next, &right.ticket);
        self.right_state(&right.ticket, &right.mark);
        assert(self.live(position));
        self.key.index_is_mod(position);
        assert(slot < self.key.slots());
        assert(self.empties.contains_key(slot) && self.vacated.contains_key(slot));
        before.slot_words(slot);
        point.get_timestamp_loc(before.points[slot], self.floor);
        assert(seen_at(point, self.floor, self.empties[slot]));
        assert(self.state(position) is Freezing);
        assert(self.frozen == Some(position));
        assert(self.message(position) is None);
        assert(self.messages[slot] == None::<FrontMessage<V>>);
        assert(front_history(before.points[slot], self.empties[slot], self.key.empty, None));
        let ghost seen = right.mark@.seen;
        let ghost granted = right.mark@.granted;
        let ghost full = FrontMessage { stamp: store.timestamp, word, message: store.message_view };
        before.points[slot].get_timestamp_monotonic(start, seen);
        assert(seen_at(before.points[slot], seen, self.empties[slot]));
        assert(seen_at(before.points[slot], start, self.empties[slot]));
        release_into_empty(before.points[slot], point, self.empties[slot], self.key.empty, start, after, word, store);
        before.points[slot].preserves_prefix(point, self.empties[slot], self.floor,
            word, store.timestamp, store.message_view);
        let tracked LinkRight { mark, .. } = right;
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = mark;
        auth.update(&mut var, Mark { first: self.key.first, position, state: PosState::Linked, stamp: store.timestamp, seen, granted });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.links.tracked_insert(position, record);
        self.points.tracked_insert(slot, point);
        self.messages = self.messages.insert(slot, Some(full));
        assert(point.hist().get(self.empties[slot]) == before.points[slot].hist().get(self.empties[slot]));
        self.link_view = Some(store.message_view);
        if let Some((li, _)) = self.loaned_word {
            assert(position != self.consumed);
            before.live_slots_differ(position, before.consumed);
            assert(slot != li);
        }
        assert(self.all_points() =~= before.all_points().insert(slot, point));
        assert(self.rights_valid());
        assert(self.records_valid());
        assert(self.words_valid());
        assert(self.vacancies_valid());
    }

    /// Lends a claimed position's tag word, whether the life is still active or frozen with its LINK word delegated.
    pub(in crate::queues) proof fn extract_claimed_word(
        tracked &mut self, tracked right: &SlotRight, link_point: Option<AtomicPointsTo<V>>,
    ) -> (tracked word: AtomicPointsTo<V>)
        requires
            old(self).valid_with_link(link_point),
            right.ticket.instance_id() == old(self).key.registry,
        ensures
            final(self).without_word(*old(self), old(self).key.index(right.position)),
            final(self).with_link_word(link_point).without_word(
                old(self).with_link_word(link_point), old(self).key.index(right.position),
            ),
            old(self).with_link_word(link_point).points.contains_key(old(self).key.index(right.position)),
            word == old(self).with_link_word(link_point).points[old(self).key.index(right.position)],
            word == old(self).with_link_word(link_point).all_points()[old(self).key.index(right.position)],
            word.loc() == old(self).key.cells[old(self).key.index(right.position) as int],
            link_point matches Some(_) ==> old(self).key.index(right.position)
                != old(self).key.index(old(self).frozen.unwrap()),
            old(self).loaned_word matches Some((li, _)) ==> old(self).key.index(right.position) != li,
    {
        use_type_invariant(right);
        let ghost full = self.with_link_word(link_point);
        assert(full.valid());
        assert(self.rights_valid()) by {
            assert(full.marks == self.marks && full.tickets == self.tickets && full.shelved == self.shelved);
            assert(full.key == self.key && full.consumed == self.consumed && full.end == self.end
                && full.frozen == self.frozen && full.link_view == self.link_view && full.floor == self.floor
                && full.instance == self.instance && full.next == self.next && full.reader == self.reader);
            assert(forall |p: int| #[trigger] self.marks.contains_key(p) <==> full.marks.contains_key(p));
            assert(forall |p: int| #[trigger] self.tickets.contains_key(p) <==> full.tickets.contains_key(p));
            assert(forall |p: int| #[trigger] self.shelved.contains_key(p) <==> full.shelved.contains_key(p));
        };
        let ghost position = right.position;
        let ghost slot = self.key.index(position);
        check_right(&self.instance, &self.next, &right.ticket);
        self.right_state(&right.ticket, &right.mark);
        assert(full.live(position));
        full.key.index_is_mod(position);
        assert(slot < full.key.slots());
        if let Some((li, _)) = self.loaned_word {
            assert(full.hold() is Loaned);
            assert(full.state(full.consumed) is Loaned);
            assert(full.state(position) is Claimed);
            assert(position != full.consumed);
            full.live_slots_differ(position, full.consumed);
            assert(slot != li);
        }
        full.slot_words(slot);
        match link_point {
            None => {
                self.points.tracked_remove(slot)
            },
            Some(lp) => {
                let ghost link_pos = self.frozen.unwrap();
                let ghost link_slot = self.key.index(link_pos);
                assert(full.state(position) is Claimed);
                assert(full.state(link_pos) is Freezing);
                assert(position != link_pos);
                assert(full.live(link_pos));
                if slot == link_slot {
                    full.key.same_slot_same_position(position, link_pos);
                }
                assert(slot != link_slot);
                assert(self.points.contains_key(slot));
                let tracked word = self.points.tracked_remove(slot);
                assert(self.points.insert(link_slot, lp) =~= full.points.remove(slot));
                word
            },
        }
    }

    /// Publishes an item at a claimed position, preserving either active validity or delegated-LINK validity.
    pub(in crate::queues) proof fn publish_claimed_word(
        tracked &mut self, before: Life<R, E, V>, link_point: Option<AtomicPointsTo<V>>,
        tracked right: SlotRight, tracked record: R, tracked point: AtomicPointsTo<V>,
        word: V, store: StoreData, start: ThreadView, after: ThreadView,
    )
        requires
            before.valid_with_link(link_point),
            old(self).without_word(before, before.key.index(right.position)),
            right.ticket.instance_id() == before.key.registry,
            (before.key.full)(word), store.order == Ordering::Release,
            start.contains(right.mark@.seen), start.contains(right.mark@.granted),
            before.with_link_word(link_point).points.contains_key(before.key.index(right.position)),
            store_release(before.with_link_word(link_point).points[before.key.index(right.position)],
                point, start, after, word, store.timestamp, store.message_view),
            (before.key.records)(before.key.index(right.position), record, point,
                FrontMessage { stamp: store.timestamp, word, message: store.message_view }),
        ensures
            final(self).reader@ == before.reader@,
            final(self).instance == before.instance,
            final(self).valid_with_link(link_point),
            final(self).loaned_word == before.loaned_word,
            final(self).key == before.key, final(self).consumed == before.consumed,
            final(self).end == before.end, final(self).frozen == before.frozen,
            final(self).floor == before.floor, final(self).vacated == before.vacated,
            final(self).link_view == before.link_view, final(self).vacant == before.vacant,
            final(self).links == before.links, final(self).empties == before.empties,
            final(self).records == before.records.insert(right.position, record),
            final(self).points == before.points.insert(before.key.index(right.position), point),
            final(self).with_link_word(link_point).valid(),
            final(self).with_link_word(link_point).points
                == before.with_link_word(link_point).points.insert(before.key.index(right.position), point),
            final(self).with_link_word(link_point).all_points()
                == before.with_link_word(link_point).all_points().insert(before.key.index(right.position), point),
            final(self).messages == before.messages.insert(before.key.index(right.position),
                Some(FrontMessage { stamp: store.timestamp, word, message: store.message_view })),
            final(self).marks.dom() == before.marks.dom(),
            forall |p: int| before.marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == before.marks[p].id(),
            forall |p: int| before.marks.contains_key(p) && p != right.position ==>
                #[trigger] final(self).marks[p] == before.marks[p],
            before.key.first <= right.position < before.end,
            before.marks.contains_key(right.position),
            before.state(right.position) is Claimed,
            Some(right.position) != before.frozen,
            final(self).state(right.position) == PosState::Published,
            final(self).marks[right.position].id() == right.mark.id(),
            final(self).stamp(right.position) == store.timestamp,
            store.message_view.contains(right.mark@.granted),
            final(self).marks[right.position]@.seen == before.marks[right.position]@.seen,
            final(self).marks[right.position]@.granted == before.marks[right.position]@.granted,
            point.loc() == before.with_link_word(link_point).points[before.key.index(right.position)].loc(),
            point.hist().get(before.empties[before.key.index(right.position)])
                == before.with_link_word(link_point).points[before.key.index(right.position)].hist().get(before.empties[before.key.index(right.position)]),
    {
        match link_point {
            None => {
                use_type_invariant(&right);
                check_right(&self.instance, &self.next, &right.ticket);
                self.right_state(&right.ticket, &right.mark);
                let ghost slot = before.key.index(right.position);
                if let Some((li, _)) = before.loaned_word {
                    assert(before.state(before.consumed) is Loaned);
                    assert(right.position != before.consumed);
                    before.live_slots_differ(right.position, before.consumed);
                    assert(slot != li);
                }
                before.slot_words(slot);
                assert(before.points[slot].hist().contains_timestamp(before.empties[slot]));
                self.publish(before, right, record, point, word, store, start, after);
            },
            Some(lp) => {
                use_type_invariant(&right);
                let ghost full_before = before.with_link_word(link_point);
                assert(full_before.valid());
                assert(self.rights_valid()) by {
                    assert(full_before.marks == self.marks && full_before.tickets == self.tickets && full_before.shelved == self.shelved);
                    assert(full_before.key == self.key && full_before.consumed == self.consumed && full_before.end == self.end
                        && full_before.frozen == self.frozen && full_before.link_view == self.link_view && full_before.floor == self.floor
                        && full_before.instance == self.instance && full_before.next == self.next && full_before.reader == self.reader);
                    assert(forall |p: int| #[trigger] self.marks.contains_key(p) <==> full_before.marks.contains_key(p));
                    assert(forall |p: int| #[trigger] self.tickets.contains_key(p) <==> full_before.tickets.contains_key(p));
                    assert(forall |p: int| #[trigger] self.shelved.contains_key(p) <==> full_before.shelved.contains_key(p));
                };
                let ghost position = right.position;
                let ghost slot = self.key.index(position);
                let ghost link_pos = self.frozen.unwrap();
                let ghost link_slot = self.key.index(link_pos);
                check_right(&self.instance, &self.next, &right.ticket);
                self.right_state(&right.ticket, &right.mark);
                assert(full_before.live(position) && full_before.live(link_pos));
                assert(position != link_pos);
                if slot == link_slot {
                    full_before.key.same_slot_same_position(position, link_pos);
                }
                assert(slot != link_slot);
                if let Some((li, _)) = before.loaned_word {
                    assert(full_before.state(full_before.consumed) is Loaned);
                    assert(position != full_before.consumed);
                    full_before.live_slots_differ(position, full_before.consumed);
                    assert(slot != li);
                }
                full_before.key.index_is_mod(position);
                assert(slot < full_before.key.slots());
                full_before.slot_words(slot);
                point.get_timestamp_loc(full_before.points[slot], self.floor);
                assert(seen_at(point, self.floor, self.empties[slot]));
                assert(full_before.state(position) is Claimed);
                assert(full_before.messages[slot] == None::<FrontMessage<V>>);
                let ghost seen = right.mark@.seen;
                let ghost granted = right.mark@.granted;
                let ghost full_msg = FrontMessage { stamp: store.timestamp, word, message: store.message_view };
                full_before.points[slot].get_timestamp_monotonic(start, seen);
                release_into_empty(full_before.points[slot], point, self.empties[slot],
                    self.key.empty, start, after, word, store);
                full_before.points[slot].preserves_prefix(point, self.empties[slot], self.floor,
                    word, store.timestamp, store.message_view);
                let tracked SlotRight { mark, .. } = right;
                let tracked mut auth = self.marks.tracked_remove(position);
                let tracked mut var = mark;
                auth.update(&mut var, Mark { first: self.key.first, position, state: PosState::Published, stamp: store.timestamp, seen, granted });
                self.marks.tracked_insert(position, auth);
                self.shelved.tracked_insert(position, var);
                self.records.tracked_insert(position, record);
                self.points.tracked_insert(slot, point);
                self.messages = self.messages.insert(slot, Some(full_msg));
                assert(point.hist().get(self.empties[slot]) == full_before.points[slot].hist().get(self.empties[slot]));
                let ghost full_after = self.with_link_word(link_point);
                assert(full_after.points =~= full_before.points.insert(slot, point));
                assert(full_after.all_points() =~= full_before.all_points().insert(slot, point));
                assert(full_after.marks.dom() =~= full_before.marks.dom());
                assert(full_after.rights_valid());
                assert(full_after.records_valid()) by {
                    assert forall |p: int| #[trigger] full_after.records.contains_key(p) <==>
                        (full_after.marks.contains_key(p) && full_after.state(p) is Published) by {
                        if p != position {
                            assert(full_before.records.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Published));
                        }
                    };
                    assert forall |p: int| #[trigger] full_after.records.contains_key(p) implies
                        (full_after.key.records)(full_after.key.index(p), full_after.records[p],
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap()) by {
                        if p != position {
                            assert(full_before.records.contains_key(p));
                            if full_before.key.index(p) == slot {
                                full_before.key.same_slot_same_position(p, position);
                            }
                            assert(full_after.all_points()[full_after.key.index(p)] == full_before.all_points()[full_before.key.index(p)]);
                            assert(full_after.message(p) == full_before.message(p));
                        }
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) <==>
                        (full_after.marks.contains_key(p) && full_after.state(p) is Linked) by {
                        if p != position {
                            assert(full_before.links.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Linked));
                        }
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) implies
                        (full_after.key.link_records)(full_after.key.index(p), full_after.links[p],
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap()) by {
                        assert(full_before.links.contains_key(p));
                        if full_before.key.index(p) == slot {
                            full_before.key.same_slot_same_position(p, position);
                        }
                    };
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.state(p) is Loaned implies {
                        &&& (full_after.key.records)(full_after.key.index(p), full_after.reader@.lent.unwrap(),
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap())
                        &&& seen_at(full_after.all_points()[full_after.key.index(p)], full_after.floor, full_after.message(p).unwrap().stamp)
                    } by {
                        assert(p != position);
                        assert(full_before.marks.contains_key(p) && full_before.state(p) is Loaned);
                        if full_before.key.index(p) == slot {
                            full_before.key.same_slot_same_position(p, position);
                        }
                    };
                };
                assert(full_after.words_valid());
                assert(full_after.vacancies_valid()) by {
                    assert(full_after.vacant == full_before.vacant);
                    assert(full_after.key == full_before.key);
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) <==> (i < full_after.key.slots() && !full_after.occupied(i)) by {
                        assert(full_before.vacant.contains_key(i) <==> (i < full_before.key.slots() && !full_before.occupied(i)));
                        assert(full_after.occupied(i) <==> full_before.occupied(i)) by {
                            if full_after.occupied(i) {
                                let q = choose |q: int| full_after.live(q) && #[trigger] full_after.key.index(q) == i;
                                assert(full_before.live(q) && full_before.key.index(q) == i);
                            }
                            if full_before.occupied(i) {
                                let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == i;
                                assert(full_after.live(q) && full_after.key.index(q) == i);
                            }
                        };
                    };
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) implies {
                        &&& (full_after.key.vacant)(i, full_after.vacant[i], full_after.vacated[i].seen)
                        &&& full_after.consumed - full_after.key.slots() <= full_after.vacated[i].ticket < full_after.consumed
                        &&& full_after.vacated[i].ticket % full_after.key.slots() == i as int
                        &&& full_after.vacated[i].ticket < full_after.key.first ==> full_after.vacated[i].seen == full_after.key.initial
                        &&& seen_at(full_after.all_points()[i], full_after.vacated[i].seen, full_after.empties[i])
                        &&& full_after.vacated[i].seen.contains(full_after.all_points()[i].hist().thread_view(full_after.empties[i]))
                        &&& full_after.messages[i] is None
                    } by {
                        assert(full_before.vacant.contains_key(i));
                        assert(i != slot) by {
                            if i == slot {
                                assert(full_before.live(position) && full_before.key.index(position) == slot);
                                assert(full_before.occupied(slot));
                            }
                        };
                    };
                };
            },
        }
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
            self.end - self.key.slots() >= self.key.first ==> {
                &&& 2 * (self.end - self.key.slots()) < floor.position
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
