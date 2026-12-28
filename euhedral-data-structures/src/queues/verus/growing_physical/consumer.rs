// verus: proven
//! What the consumer does with a life: poll the front slot, lend its item, give it back or take it
//! out, retire the position or publish the item again, and read LINK.

use super::life::{
    Handoff, Hold, Life, Mark, PosState, Reader, RetiredLife, Vacated, release_into_empty, seen_at,
};
use super::ring::one_ring_back_same_slot;
use crate::queues::verus::front_history::{
    FrontMessage, classify_acquire, clear_visible_front, front_history, record_retirement,
};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_relaxed,
    store_release,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;

verus! {

broadcast use {group_thread_view_axioms, group_view_history};

impl<R, E, V> Life<R, E, V> {
    /// What the consumer's variable says is what the life holds.
    pub(in crate::queues) proof fn agree_reader(tracked &self, tracked reader: &GhostVar<Reader<R, E>>)
        requires self.rights_valid(), reader.id() == self.key.reader,
        ensures
            reader@.consumed == self.consumed, reader@.floor == self.floor, reader@.hold == self.hold(),
            reader@.lent is Some <==> reader@.hold is Loaned,
            reader@ == self.reader@,
    {
        self.reader.agree(reader);
    }

    /// An Acquire load of the front slot at a view that contains the consumer's floor: when the slot
    /// holds no message, the load reads the vacant word.
    pub(in crate::queues) proof fn poll_empty(
        tracked &self, tracked reader: &GhostVar<Reader<R, E>>, load: LoadData, start: ThreadView,
        after: ThreadView, observed: V,
    )
        requires
            self.valid(), self.loaned_word.is_none(), reader.id() == self.key.reader, start.contains(reader@.floor),
            load.order == Ordering::Acquire,
            load_acquire(self.points[self.key.index(reader@.consumed)], start, after, observed,
                load.timestamp, load.message_view),
        ensures self.message(self.consumed) is None ==> observed == self.key.empty,
    {
        self.agree_reader(reader);
        let slot = self.key.index(self.consumed);
        self.key.index_is_mod(self.consumed);
        assert(slot < self.key.slots());
        self.slot_words(slot);
        self.points[slot].get_timestamp_monotonic(start, self.floor);
        assert(seen_at(self.points[slot], start, self.empties[slot]));
        if self.message(self.consumed) is None {
            classify_acquire(self.points[slot], start, after, self.empties[slot], self.key.empty,
                self.messages[slot], observed, load);
        }
    }

    /// Lends the published record at the consumed position to the consumer that read its word with
    /// an Acquire load: the stamp, the message and the record are the life's, not the caller's.
    pub(in crate::queues) proof fn lend(
        tracked &mut self, tracked reader: &mut GhostVar<Reader<R, E>>, load: LoadData, start: ThreadView,
        after: ThreadView, observed: V,
    ) -> (tracked out: R)
        requires
            old(self).valid(), old(reader).id() == old(self).key.reader, old(reader)@.hold == Hold::Free,
            start.contains(old(reader)@.floor), load.order == Ordering::Acquire,
            (old(self).key.full)(observed),
            load_acquire(old(self).points[old(self).key.index(old(reader)@.consumed)], start, after, observed,
                load.timestamp, load.message_view),
        ensures
            final(self).reader@.taken == old(self).reader@.taken,
            final(self).instance == old(self).instance,
            final(self).valid(), final(self).key == old(self).key, final(self).consumed == old(self).consumed,
            final(self).end == old(self).end, final(self).frozen == old(self).frozen,
            final(self).link_view == old(self).link_view, final(self).vacated == old(self).vacated,
            final(self).links == old(self).links,
            final(self).vacant == old(self).vacant, final(self).points == old(self).points,
            final(self).empties == old(self).empties, final(self).messages == old(self).messages,
            final(self).loaned_word == old(self).loaned_word,
            final(self).records == old(self).records.remove(old(self).consumed),
            final(self).floor == after, final(self).marks.dom() == old(self).marks.dom(),
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
            forall |p: int| old(self).marks.contains_key(p) && p != old(self).consumed ==>
                #[trigger] final(self).marks[p] == old(self).marks[p],
            old(self).consumed < old(self).end,
            old(self).state(old(self).consumed) == PosState::Published,
            after.contains(old(self).marks[old(self).consumed]@.granted),
            final(self).state(old(self).consumed) == PosState::Loaned,
            final(self).reader@ == (Reader { consumed: old(self).consumed, floor: after, hold: Hold::Loaned, taken: None::<E>, lent: Some(out) }),
            final(reader).id() == old(reader).id(), final(reader)@ == (Reader { consumed: old(self).consumed, floor: after, hold: Hold::Loaned, taken: None::<E>, lent: Some(out) }),
            old(self).message(old(self).consumed) matches Some(full) && load.timestamp == full.stamp
                && observed == full.word && after.contains(full.message),
            out == old(self).records[old(self).consumed],
            (old(self).key.records)(old(self).key.index(old(self).consumed), out,
                old(self).points[old(self).key.index(old(self).consumed)], old(self).message(old(self).consumed).unwrap()),
            final(self).marks[old(self).consumed]@.seen == old(self).marks[old(self).consumed]@.seen,
            final(self).marks[old(self).consumed]@.granted == old(self).marks[old(self).consumed]@.granted,
    {
        self.agree_reader(reader);
        let ghost position = self.consumed;
        let ghost slot = self.key.index(position);
        self.key.index_is_mod(position);
        assert(slot < self.key.slots());
        self.slot_words(slot);
        self.points[slot].get_timestamp_monotonic(start, self.floor);
        assert(seen_at(self.points[slot], start, self.empties[slot]));
        classify_acquire(self.points[slot], start, after, self.empties[slot], self.key.empty,
            self.messages[slot], observed, load);
        assert(self.messages[slot] is Some);
        if position == self.end {
            assert(!self.occupied(slot)) by {
                if self.occupied(slot) {
                    let q = choose |q: int| self.live(q) && #[trigger] self.key.index(q) == slot;
                    assert(false);
                }
            }
            assert(self.vacant.contains_key(slot));
            assert(false);
        }
        assert(position < self.end);
        assert(self.marks.contains_key(position));
        assert(self.state(position).has_message());
        assert(self.state(position) is Published);
        assert(self.records.contains_key(position));
        let ghost full = self.message(position).unwrap();
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = self.shelved.tracked_remove(position);
        let tracked record = self.records.tracked_remove(position);
        auth.update(&mut var, Mark { first: self.key.first, position, state: PosState::Loaned, stamp: full.stamp, seen: auth@.seen, granted: auth@.granted });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.floor = after;
        assert forall |i: usize| i < self.key.slots() implies
            after.contains(#[trigger] self.points[i].hist().thread_view(self.empties[i]))
            && self.points[i].covers_messages(self.empties[i], after) by {
            old(self).slot_words(i);
            ThreadView::contains_trans(after, start, old(self).floor);
            ThreadView::contains_trans(after, old(self).floor, self.points[i].hist().thread_view(self.empties[i]));
            self.points[i].covers_later(self.empties[i], old(self).floor, after);
        }
        self.reader.update(reader, Reader { consumed: position, floor: after, hold: Hold::Loaned, taken: None::<E>, lent: Some(record) });
        record
    }
    /// Gives the lent record back unchanged: the item stays published at the same position.
    pub(in crate::queues) proof fn give_back(tracked &mut self, tracked reader: &mut GhostVar<Reader<R, E>>, tracked record: R)
        requires
            old(self).valid(), old(self).loaned_word.is_none(),
            old(reader).id() == old(self).key.reader, old(reader)@.hold == Hold::Loaned,
            Some(record) == old(reader)@.lent,
        ensures
            final(self).reader@.taken == old(self).reader@.taken,
            final(self).instance == old(self).instance,
            final(self).valid(), final(self).key == old(self).key, final(self).consumed == old(self).consumed,
            final(self).end == old(self).end, final(self).frozen == old(self).frozen,
            final(self).link_view == old(self).link_view, final(self).vacated == old(self).vacated,
            final(self).links == old(self).links,
            final(self).vacant == old(self).vacant, final(self).points == old(self).points,
            final(self).empties == old(self).empties, final(self).messages == old(self).messages,
            final(self).loaned_word == old(self).loaned_word,
            final(self).floor == old(self).floor,
            final(self).records == old(self).records.insert(old(self).consumed, record),
            final(self).marks.dom() == old(self).marks.dom(),
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
            forall |p: int| old(self).marks.contains_key(p) && p != old(self).consumed ==>
                #[trigger] final(self).marks[p] == old(self).marks[p],
            final(self).state(old(self).consumed) == PosState::Published,
            final(self).stamp(old(self).consumed) == old(self).stamp(old(self).consumed),
            final(self).reader@ == (Reader { consumed: old(self).consumed, floor: old(self).floor, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(reader).id() == old(reader).id(), final(reader)@ == (Reader { consumed: old(self).consumed, floor: old(self).floor, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(self).marks[old(self).consumed]@.seen == old(self).marks[old(self).consumed]@.seen,
            final(self).marks[old(self).consumed]@.granted == old(self).marks[old(self).consumed]@.granted,
    {
        self.agree_reader(reader);
        let ghost position = self.consumed;
        assert(self.marks.contains_key(position) && self.state(position) is Loaned);
        let ghost slot = self.key.index(position);
        assert((self.key.records)(slot, record, self.points[slot], self.message(position).unwrap()));
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = self.shelved.tracked_remove(position);
        let ghost mark = auth@;
        auth.update(&mut var, Mark { state: PosState::Published, ..mark });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.records.tracked_insert(position, record);
        self.reader.update(reader, Reader { consumed: position, floor: self.floor, hold: Hold::Free, taken: None::<E>, lent: None });
        assert(self.rights_valid());
        assert(self.records_valid());
        assert(self.words_valid());
        assert(self.vacancies_valid());
    }

    /// Gives a repacked record back at the current consumed position and advances `floor` to `after`.
    pub(in crate::queues) proof fn give_back_repacked(
        tracked &mut self,
        tracked reader: &mut GhostVar<Reader<R, E>>,
        tracked record: R,
        after: ThreadView,
    )
        requires
            old(self).valid(),
            old(self).loaned_word.is_none(),
            old(reader).id() == old(self).key.reader,
            old(reader)@.hold == Hold::Loaned,
            after.contains(old(self).floor),
            (old(self).key.records)(
                old(self).key.index(old(self).consumed),
                record,
                old(self).points[old(self).key.index(old(self).consumed)],
                old(self).message(old(self).consumed).unwrap(),
            ),
        ensures
            final(self).reader@.taken == old(self).reader@.taken,
            final(self).instance == old(self).instance,
            final(self).valid(),
            final(self).key == old(self).key,
            final(self).consumed == old(self).consumed,
            final(self).end == old(self).end,
            final(self).frozen == old(self).frozen,
            final(self).link_view == old(self).link_view,
            final(self).vacated == old(self).vacated,
            final(self).links == old(self).links,
            final(self).vacant == old(self).vacant,
            final(self).points == old(self).points,
            final(self).empties == old(self).empties,
            final(self).messages == old(self).messages,
            final(self).loaned_word == old(self).loaned_word,
            final(self).floor == after,
            final(self).records == old(self).records.insert(old(self).consumed, record),
            final(self).marks.dom() == old(self).marks.dom(),
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
            forall |p: int| old(self).marks.contains_key(p) && p != old(self).consumed ==>
                #[trigger] final(self).marks[p] == old(self).marks[p],
            final(self).state(old(self).consumed) == PosState::Published,
            final(self).stamp(old(self).consumed) == old(self).stamp(old(self).consumed),
            final(self).reader@ == (Reader { consumed: old(self).consumed, floor: after, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (Reader { consumed: old(self).consumed, floor: after, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(self).marks[old(self).consumed]@.seen == old(self).marks[old(self).consumed]@.seen,
            final(self).marks[old(self).consumed]@.granted == old(self).marks[old(self).consumed]@.granted,
    {
        self.agree_reader(reader);
        let ghost before = *self;
        let ghost position = self.consumed;
        assert(self.marks.contains_key(position) && self.state(position) is Loaned);
        let ghost slot = self.key.index(position);
        self.key.index_is_mod(position);
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = self.shelved.tracked_remove(position);
        let ghost mark = auth@;
        auth.update(&mut var, Mark { state: PosState::Published, ..mark });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.records.tracked_insert(position, record);
        self.floor = after;
        self.reader.update(reader, Reader { consumed: position, floor: after, hold: Hold::Free, taken: None::<E>, lent: None });
        assert(self.rights_valid());
        assert(self.records_valid());
        assert(self.words_valid()) by {
            assert forall |i: usize| #[trigger] self.empties.contains_key(i) implies {
                &&& self.messages.contains_key(i) && self.vacated.contains_key(i)
                &&& self.all_points()[i].loc() == self.key.cells[i as int]
                &&& crate::queues::verus::front_history::front_history(
                    self.all_points()[i], self.empties[i], self.key.empty, self.messages[i],
                )
                &&& super::life::seen_at(self.all_points()[i], self.floor, self.empties[i])
                &&& self.floor.contains(self.all_points()[i].hist().thread_view(self.empties[i]))
                &&& self.all_points()[i].covers_messages(self.empties[i], self.floor)
                &&& self.floor.contains(self.vacated[i].seen)
            } by {
                before.slot_words(i);
                self.points[i].get_timestamp_monotonic(after, before.floor);
                self.points[i].covers_later(self.empties[i], before.floor, after);
                ThreadView::contains_trans(after, before.floor, before.points[i].hist().thread_view(before.empties[i]));
                ThreadView::contains_trans(after, before.floor, before.vacated[i].seen);
            };
        };
        assert(self.vacancies_valid());
    }

    /// Withdraws the front slot's atomic word while its record is loaned (for compact peek).
    pub(in crate::queues) proof fn withdraw_front_word(
        tracked &mut self, tracked reader: &GhostVar<Reader<R, E>>,
    ) -> (tracked point: AtomicPointsTo<V>)
        requires
            old(self).valid(), old(self).loaned_word.is_none(),
            reader.id() == old(self).key.reader, reader@.hold == Hold::Loaned,
        ensures
            final(self).valid(),
            final(self).loaned_word == Some((old(self).key.index(old(self).consumed), point)),
            point == old(self).points[old(self).key.index(old(self).consumed)],
            point.loc() == old(self).key.cells[old(self).key.index(old(self).consumed) as int],
            final(self).points == old(self).points.remove(old(self).key.index(old(self).consumed)),
            final(self).all_points() == old(self).all_points(),
            *final(self) == (Life {
                points: old(self).points.remove(old(self).key.index(old(self).consumed)),
                loaned_word: Some((old(self).key.index(old(self).consumed), point)),
                ..*old(self)
            }),
    {
        self.agree_reader(reader);
        let ghost slot = self.key.index(self.consumed);
        self.key.index_is_mod(self.consumed);
        self.slot_words(slot);
        let tracked point = self.points.tracked_remove(slot);
        self.loaned_word = Some((slot, point));
        assert(self.all_points() =~= old(self).all_points());
        point
    }

    /// Restores the front slot's atomic word before giving back or taking the loaned front.
    pub(in crate::queues) proof fn restore_front_word(
        tracked &mut self, tracked reader: &GhostVar<Reader<R, E>>, tracked point: AtomicPointsTo<V>,
    )
        requires
            old(self).valid(),
            reader.id() == old(self).key.reader, reader@.hold == Hold::Loaned,
            old(self).loaned_word == Some((old(self).key.index(old(self).consumed), point)),
        ensures
            final(self).valid(),
            final(self).loaned_word.is_none(),
            final(self).points == old(self).points.insert(old(self).key.index(old(self).consumed), point),
            final(self).all_points() == old(self).all_points(),
            *final(self) == (Life {
                points: old(self).points.insert(old(self).key.index(old(self).consumed), point),
                loaned_word: None,
                ..*old(self)
            }),
    {
        self.agree_reader(reader);
        let ghost slot = self.key.index(self.consumed);
        self.key.index_is_mod(self.consumed);
        self.points.tracked_insert(slot, point);
        self.loaned_word = None;
        assert(self.all_points() =~= old(self).all_points());
    }

    /// Takes the loaned item out: the word is cleared with the Relaxed store the consumer made and the
    /// consumer keeps the position and the vacant right until it retires or publishes again.
    pub(in crate::queues) proof fn take(
        tracked &mut self, before: Life<R, E, V>, tracked reader: &mut GhostVar<Reader<R, E>>, tracked vacancy: E,
        tracked point: AtomicPointsTo<V>, clear: StoreData, start: ThreadView, cleared: ThreadView, after: ThreadView,
    ) -> (tracked held: E)
        requires
            before.valid(), before.loaned_word.is_none(),
            old(self).without_word(before, before.key.index(before.consumed)), old(reader).id() == before.key.reader, old(reader)@.hold == Hold::Loaned,
            start.contains(old(reader)@.floor), clear.order == Ordering::Relaxed, after.contains(cleared),
            store_relaxed(before.points[before.key.index(old(reader)@.consumed)], point, start, cleared,
                before.key.empty, clear.timestamp, clear.message_view),
            (before.key.vacant)(before.key.index(old(reader)@.consumed), vacancy, after),
        ensures
            final(self).reader@.taken == Some(vacancy),
            held == vacancy,
            final(self).instance == before.instance,
            final(self).valid(), final(self).key == before.key, final(self).consumed == before.consumed,
            final(self).end == before.end, final(self).frozen == before.frozen,
            final(self).link_view == before.link_view, final(self).vacated == before.vacated,
            final(self).links == before.links, final(self).records == before.records,
            final(self).vacant == before.vacant, final(self).floor == after,
            final(self).points == before.points.insert(before.key.index(before.consumed), point),
            final(self).empties == before.empties.insert(before.key.index(before.consumed), clear.timestamp),
            final(self).messages == before.messages.insert(before.key.index(before.consumed), None),
            final(self).loaned_word == before.loaned_word,
            final(self).marks.dom() == before.marks.dom(),
            forall |p: int| before.marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == before.marks[p].id(),
            forall |p: int| before.marks.contains_key(p) && p != before.consumed ==>
                #[trigger] final(self).marks[p] == before.marks[p],
            final(self).state(before.consumed) == PosState::Taken,
            final(self).reader@ == (Reader { consumed: before.consumed, floor: after, hold: Hold::Taken, taken: Some(vacancy), lent: None::<R> }),
            final(reader).id() == old(reader).id(), final(reader)@ == (Reader { consumed: before.consumed, floor: after, hold: Hold::Taken, taken: Some(vacancy), lent: None::<R> }),
            final(self).marks[before.consumed]@.seen == before.marks[before.consumed]@.seen,
            final(self).marks[before.consumed]@.granted == before.marks[before.consumed]@.granted,
    {
        self.agree_reader(reader);
        let ghost position = self.consumed;
        let ghost slot = self.key.index(position);
        self.key.index_is_mod(position);
        assert(slot < self.key.slots());
        assert(self.marks.contains_key(position) && self.state(position) is Loaned);
        assert(self.live(position));
        let ghost full = self.message(position).unwrap();
        before.slot_words(slot);
        before.points[slot].get_timestamp_monotonic(start, self.floor);
        assert(seen_at(before.points[slot], start, full.stamp));
        assert(self.messages[slot] == Some(full));
        assert(before.points[slot].hist().is_max_timestamp(full.stamp));
        assert(before.points[slot].get_timestamp(start).unwrap() < clear.timestamp);
        assert(point.hist().is_max_timestamp(clear.timestamp)) by {
            assert(point.hist().contains_timestamp(clear.timestamp));
            assert forall |ts: nat| #[trigger] point.hist().contains_timestamp(ts) implies ts <= clear.timestamp by {
                if ts != clear.timestamp {
                    assert(before.points[slot].hist().contains_timestamp(ts));
                    assert(ts <= full.stamp);
                }
            }
        }
        record_retirement(before.points[slot], point, full.stamp, self.key.empty, clear);
        ThreadView::contains_trans(start, self.floor, full.message);
        clear_visible_front(
            before.points[slot], point, self.empties[slot], self.key.empty, full,
            self.floor, start, cleared, clear,
        );
        point.covers_later(clear.timestamp, cleared, after);
        let ghost old_floor = self.floor;
        let ghost old_points = before.points;
        let ghost slots = self.key.slots();
        point.get_timestamp_monotonic(after, cleared);
        assert(after.contains(start));
        ThreadView::contains_trans(after, start, old_floor);
        assert forall |i: usize| i < slots && i != slot implies seen_at(#[trigger] old_points[i], after, self.empties[i])
            && after.contains(old_points[i].hist().thread_view(self.empties[i]))
            && old_points[i].covers_messages(self.empties[i], after) by {
            before.slot_words(i);
            old_points[i].get_timestamp_monotonic(after, old_floor);
            old_points[i].covers_later(self.empties[i], old_floor, after);
            ThreadView::contains_trans(after, old_floor, old_points[i].hist().thread_view(self.empties[i]));
        }
        ThreadView::contains_trans(after, cleared, clear.message_view);
        assert(after.contains(point.hist().thread_view(clear.timestamp)));
        assert forall |i: usize| i < slots implies after.contains(#[trigger] self.vacated[i].seen) by {
            before.slot_words(i);
            ThreadView::contains_trans(after, old_floor, self.vacated[i].seen);
        }
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = self.shelved.tracked_remove(position);
        let ghost mark = auth@;
        auth.update(&mut var, Mark { state: PosState::Taken, ..mark });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.points.tracked_insert(slot, point);
        self.empties = self.empties.insert(slot, clear.timestamp);
        self.messages = self.messages.insert(slot, None);
        self.floor = after;
        assert(seen_at(point, after, clear.timestamp));
        self.reader.update(reader, Reader { consumed: position, floor: after, hold: Hold::Taken, taken: Some(vacancy), lent: None });
        assert(self.rights_valid());
        assert(self.records_valid());
        assert(self.words_valid());
        assert(self.vacancies_valid());
        vacancy
    }

    /// Retires the taken position: the slot is vacant again at the view of the clear.
    pub(in crate::queues) proof fn retire(tracked &mut self, tracked reader: &mut GhostVar<Reader<R, E>>, tracked vacancy: E)
        requires
            old(self).valid(), old(reader).id() == old(self).key.reader, old(reader)@.hold == Hold::Taken,
            old(reader)@.taken == Some(vacancy),
        ensures
            final(self).reader@.taken == None,
            final(self).instance == old(self).instance,
            final(self).valid(), final(self).key == old(self).key,
            final(self).consumed == old(self).consumed + 1, final(self).end == old(self).end,
            final(self).frozen == old(self).frozen, final(self).floor == old(self).floor,
            final(self).link_view == old(self).link_view, final(self).records == old(self).records,
            final(self).links == old(self).links, final(self).points == old(self).points,
            final(self).empties == old(self).empties, final(self).messages == old(self).messages,
            final(self).loaned_word == old(self).loaned_word,
            final(self).vacant == old(self).vacant.insert(old(self).key.index(old(self).consumed),
                vacancy),
            final(self).vacated == old(self).vacated.insert(old(self).key.index(old(self).consumed),
                Vacated { ticket: old(self).consumed, seen: old(self).floor }),
            final(self).marks.dom() == old(self).marks.dom(),
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
            forall |p: int| old(self).marks.contains_key(p) && p != old(self).consumed ==>
                #[trigger] final(self).marks[p] == old(self).marks[p],
            final(self).state(old(self).consumed) == PosState::Retired,
            final(self).reader@ == (Reader { consumed: old(self).consumed + 1, floor: old(self).floor, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(reader).id() == old(reader).id(), final(reader)@ == (Reader { consumed: old(self).consumed + 1, floor: old(self).floor, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(self).marks[old(self).consumed]@.seen == old(self).marks[old(self).consumed]@.seen,
            final(self).marks[old(self).consumed]@.granted == old(self).marks[old(self).consumed]@.granted,
    {
        self.agree_reader(reader);
        let ghost position = self.consumed;
        let ghost slots = self.key.slots();
        let ghost slot = self.key.index(position);
        self.key.index_is_mod(position);
        assert(self.marks.contains_key(position) && self.state(position) is Taken);
        assert(self.message(position) is None);
        assert(self.frozen != Some(position));
        self.slot_words(slot);
        assert forall |i: usize| i < slots implies (#[trigger] self.vacated.contains_key(i) && self.points.contains_key(i)
            && self.empties.contains_key(i) && self.messages.contains_key(i)) by { self.slot_words(i); }
        let ghost floor = self.floor;
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = self.shelved.tracked_remove(position);
        let ghost mark = auth@;
        auth.update(&mut var, Mark { state: PosState::Retired, ..mark });
        self.marks.tracked_insert(position, auth);
        self.vacant.tracked_insert(slot, vacancy);
        self.vacated = self.vacated.insert(slot, Vacated { ticket: position, seen: floor });
        self.consumed = position + 1;
        self.reader.update(reader, Reader { consumed: position + 1, floor, hold: Hold::Free, taken: None::<E>, lent: None });
        assert(self.key.sound());
        assert(self.key.first <= self.consumed <= self.end);
        assert(self.end - self.consumed <= slots);
        assert(forall |p: int| #[trigger] self.marks.contains_key(p) <==> self.key.first <= p < self.end);
        assert(forall |p: int| #[trigger] self.marks.contains_key(p) ==> (self.state(p) is Retired <==> p < self.consumed));
        assert(forall |p: int| #[trigger] self.marks.contains_key(p) ==> (self.shelved.contains_key(p) <==> self.state(p).shelved()));
        assert(forall |p: int| #[trigger] self.marks.contains_key(p) && self.state(p) is Loaned ==> p == self.consumed);
        assert(forall |p: int| #[trigger] self.marks.contains_key(p) && self.state(p) is Taken ==> p == self.consumed);
        if self.consumed < self.end {
            assert(self.marks.contains_key(self.consumed));
            assert(!(self.state(self.consumed) is Loaned));
            assert(!(self.state(self.consumed) is Taken));
        }
        assert(self.reader@.hold == self.hold());
        assert(self.links_consistent());
        assert(self.rights_valid());
        assert(self.records_valid());
        assert(self.words_valid());
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) <==> (i < slots && !self.occupied(i)) by {
            if i == slot {
                assert(!self.occupied(i)) by {
                    if self.occupied(i) {
                        let q = choose |q: int| self.live(q) && #[trigger] self.key.index(q) == i;
                        self.key.same_slot_same_position(q, position);
                    }
                }
            } else {
                if self.occupied(i) {
                    let q = choose |q: int| self.live(q) && #[trigger] self.key.index(q) == i;
                    assert(old(self).occupied(i));
                }
                if old(self).occupied(i) {
                    let q = choose |q: int| old(self).live(q) && #[trigger] old(self).key.index(q) == i;
                    assert(q != position);
                    assert(self.live(q));
                    assert(self.occupied(i));
                }
            }
        }
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) implies {
            &&& (self.key.vacant)(i, self.vacant[i], self.vacated[i].seen)
            &&& self.consumed - slots <= self.vacated[i].ticket < self.consumed
            &&& self.vacated[i].ticket % slots == i as int
            &&& self.vacated[i].ticket < self.key.first ==> self.vacated[i].seen == self.key.initial
            &&& seen_at(self.points[i], self.vacated[i].seen, self.empties[i])
            &&& self.vacated[i].seen.contains(self.points[i].hist().thread_view(self.empties[i]))
            &&& self.messages[i] is None
        } by {
            if i != slot {
                assert(old(self).vacant.contains_key(i));
                let ticket = old(self).vacated[i].ticket;
                if ticket == position - slots {
                    one_ring_back_same_slot(position, slots);
                    assert(i as int == slot as int);
                    assert(false);
                }
            }
        }
    }

    /// Publishes a new record at the taken position. The transfer caller ties it to the sink's Err value.
    pub(in crate::queues) proof fn republish(
        tracked &mut self, before: Life<R, E, V>, tracked reader: &mut GhostVar<Reader<R, E>>, tracked record: R,
        tracked point: AtomicPointsTo<V>, word: V, store: StoreData, start: ThreadView, after: ThreadView,
    )
        requires
            before.valid(),
            old(self).without_word(before, before.key.index(before.consumed)), old(reader).id() == before.key.reader, old(reader)@.hold == Hold::Taken,
            start.contains(old(reader)@.floor), (before.key.full)(word), store.order == Ordering::Release,
            store_release(before.points[before.key.index(old(reader)@.consumed)], point, start, after, word,
                store.timestamp, store.message_view),
            (before.key.records)(before.key.index(old(reader)@.consumed), record, point,
                FrontMessage { stamp: store.timestamp, word, message: store.message_view }),
        ensures
            final(self).reader@.taken == None,
            final(self).instance == before.instance,
            final(self).valid(), final(self).key == before.key, final(self).consumed == before.consumed,
            final(self).end == before.end, final(self).frozen == before.frozen,
            final(self).link_view == before.link_view, final(self).vacated == before.vacated,
            final(self).links == before.links, final(self).vacant == before.vacant,
            final(self).empties == before.empties, final(self).floor == after,
            final(self).records == before.records.insert(before.consumed, record),
            final(self).points == before.points.insert(before.key.index(before.consumed), point),
            final(self).messages == before.messages.insert(before.key.index(before.consumed),
                Some(FrontMessage { stamp: store.timestamp, word, message: store.message_view })),
            final(self).loaned_word == before.loaned_word,
            final(self).marks.dom() == before.marks.dom(),
            forall |p: int| before.marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == before.marks[p].id(),
            forall |p: int| before.marks.contains_key(p) && p != before.consumed ==>
                #[trigger] final(self).marks[p] == before.marks[p],
            final(self).state(before.consumed) == PosState::Published,
            final(self).stamp(before.consumed) == store.timestamp,
            final(self).reader@ == (Reader { consumed: before.consumed, floor: after, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(reader).id() == old(reader).id(), final(reader)@ == (Reader { consumed: before.consumed, floor: after, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(self).marks[before.consumed]@.seen == before.marks[before.consumed]@.seen,
            final(self).marks[before.consumed]@.granted == before.marks[before.consumed]@.granted,
    {
        self.agree_reader(reader);
        let ghost position = self.consumed;
        let ghost slot = self.key.index(position);
        self.key.index_is_mod(position);
        assert(slot < self.key.slots());
        assert(self.marks.contains_key(position) && self.state(position) is Taken);
        assert(self.live(position));
        before.slot_words(slot);
        assert(self.message(position) is None);
        assert(self.messages[slot] == None::<FrontMessage<V>>);
        assert(front_history(before.points[slot], self.empties[slot], self.key.empty, None));
        before.points[slot].get_timestamp_monotonic(start, self.floor);
        assert(seen_at(before.points[slot], start, self.empties[slot]));
        release_into_empty(before.points[slot], point, self.empties[slot], self.key.empty, start, after, word, store);
        before.points[slot].preserves_prefix(point, self.empties[slot], self.floor,
            word, store.timestamp, store.message_view);
        let ghost full = FrontMessage { stamp: store.timestamp, word, message: store.message_view };
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = self.shelved.tracked_remove(position);
        let ghost mark = auth@;
        auth.update(&mut var, Mark { state: PosState::Published, stamp: store.timestamp, ..mark });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.records.tracked_insert(position, record);
        self.points.tracked_insert(slot, point);
        self.messages = self.messages.insert(slot, Some(full));
        self.floor = after;
        assert forall |i: usize| i < self.key.slots() implies
            after.contains(#[trigger] self.points[i].hist().thread_view(self.empties[i]))
            && self.points[i].covers_messages(self.empties[i], after) by {
            before.slot_words(i);
            ThreadView::contains_strict_contains(after, start);
            ThreadView::contains_trans(after, start, before.floor);
            ThreadView::contains_trans(after, before.floor, before.points[i].hist().thread_view(self.empties[i]));
            if i == slot {
                assert(self.points[slot].hist().get(self.empties[slot]) == before.points[slot].hist().get(self.empties[slot]));
            }
            self.points[i].covers_later(self.empties[i], before.floor, after);
        }
        self.reader.update(reader, Reader { consumed: position, floor: after, hold: Hold::Free, taken: None::<E>, lent: None });
    }

    /// The consumer read LINK at its own position with an Acquire load. Every other slot is vacant:
    /// the claim line closed at LINK and the consumer retired everything before it.
    pub(in crate::queues) proof fn read_link(
        tracked self, tracked reader: &GhostVar<Reader<R, E>>, load: LoadData, start: ThreadView,
        after: ThreadView, observed: V,
    ) -> (tracked handoff: Handoff<R, E, V>)
        requires
            self.valid(), reader.id() == self.key.reader, reader@.hold == Hold::Free,
            start.contains(reader@.floor), load.order == Ordering::Acquire, observed == self.key.link,
            load_acquire(self.points[self.key.index(reader@.consumed)], start, after, observed,
                load.timestamp, load.message_view),
        ensures
            handoff.position == self.consumed, handoff.stamp == load.timestamp,
            handoff.consumer == after, after.contains(handoff.link_view),
            handoff.link_view == load.message_view,
            self.link_view == Some(handoff.link_view),
            self.frozen == Some(self.consumed),
            self.links.contains_key(self.consumed), handoff.link == self.links[self.consumed],
            handoff.message == self.message(self.consumed).unwrap(),
            handoff.message.stamp == load.timestamp, handoff.message.word == self.key.link,
            (self.key.link_records)(self.key.index(self.consumed), handoff.link,
                self.points[self.key.index(self.consumed)], handoff.message),
            forall |i: usize| #[trigger] handoff.rest.contains_key(i) <==>
                (i < self.key.slots() && i != self.key.index(self.consumed)),
            forall |i: usize| #[trigger] handoff.rest.contains_key(i) ==> (self.key.vacant)(i, handoff.rest[i], after),
            handoff.points == self.points, handoff.empties == self.empties,
            forall |i: usize| #[trigger] handoff.points.contains_key(i) <==> i < self.key.slots(),
            forall |i: usize| #[trigger] handoff.empties.contains_key(i) <==> i < self.key.slots(),
            forall |i: usize| i < self.key.slots() ==> {
                &&& (#[trigger] handoff.points[i]).loc() == self.key.cells[i as int]
                &&& seen_at(handoff.points[i], after, handoff.empties[i])
                &&& handoff.points[i].covers_messages(handoff.empties[i], after)
                &&& front_history(handoff.points[i], handoff.empties[i],
                    self.key.empty, if i == self.key.index(self.consumed) { Some(handoff.message) } else { None })
            },
    {
        self.agree_reader(reader);
        let ghost position = self.consumed;
        let ghost slots = self.key.slots();
        let ghost slot = self.key.index(position);
        self.key.index_is_mod(position);
        assert(slot < slots);
        self.slot_words(slot);
        self.points[slot].get_timestamp_monotonic(start, self.floor);
        assert(seen_at(self.points[slot], start, self.empties[slot]));
        classify_acquire(self.points[slot], start, after, self.empties[slot], self.key.empty,
            self.messages[slot], observed, load);
        assert(self.messages[slot] is Some);
        if position == self.end {
            assert(!self.occupied(slot)) by {
                if self.occupied(slot) {
                    let q = choose |q: int| self.live(q) && #[trigger] self.key.index(q) == slot;
                    assert(false);
                }
            }
            assert(self.vacant.contains_key(slot));
            assert(false);
        }
        assert(self.marks.contains_key(position) && self.live(position));
        assert(self.state(position).has_message());
        assert(self.state(position) is Linked);
        assert(self.frozen == Some(position));
        assert(self.end == position + 1);
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) <==> (i < slots && i != slot) by {
            if self.vacant.contains_key(i) && i == slot {
                assert(self.occupied(i));
            }
            if i < slots && i != slot && self.occupied(i) {
                let q = choose |q: int| self.live(q) && #[trigger] self.key.index(q) == i;
                assert(q == position);
            }
        }
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) implies (self.key.vacant)(i, self.vacant[i], after) by {
            assert(i < slots);
            self.slot_words(i);
            assert(after.contains(start) && start.contains(self.floor) && self.floor.contains(self.vacated[i].seen));
            ThreadView::contains_trans(after, start, self.floor);
            ThreadView::contains_trans(after, self.floor, self.vacated[i].seen);
        }
        ThreadView::contains_trans(after, start, self.floor);
        assert forall |i: usize| #[trigger] self.points.contains_key(i) <==> i < slots by {
            assert(self.loaned_word.is_none());
        };
        assert forall |i: usize| #[trigger] self.empties.contains_key(i) <==> i < slots by {
            assert(self.words_valid());
        };
        assert forall |i: usize| i < slots implies {
            &&& (#[trigger] self.points[i]).loc() == self.key.cells[i as int]
            &&& seen_at(self.points[i], after, self.empties[i])
            &&& self.points[i].covers_messages(self.empties[i], after)
            &&& front_history(self.points[i], self.empties[i],
                self.key.empty, if i == slot { Some(self.message(position).unwrap()) } else { None })
        } by {
            self.slot_words(i);
            self.points[i].get_timestamp_monotonic(after, self.floor);
            self.points[i].covers_later(self.empties[i], self.floor, after);
            if i != slot {
                assert(self.vacant.contains_key(i));
                assert(self.messages[i] is None);
            }
        }
        assert(self.links.contains_key(position));
        let ghost message = self.message(position).unwrap();
        let ghost points = self.points;
        let ghost empties = self.empties;
        let tracked Life { vacant, links, points: held, .. } = self;
        let tracked mut links = links;
        let tracked link = links.tracked_remove(position);
        Handoff {
            position, stamp: load.timestamp, link_view: load.message_view, consumer: after,
            link, rest: vacant, points: held, empties, message,
        }
    }

    /// Borrows the physical word permission of the consumer's current slot when `consumed` is below
    /// any delegated frozen `LINK` position.
    pub(in crate::queues) proof fn extract_consumer_word(
        tracked &mut self,
        tracked reader: &GhostVar<Reader<R, E>>,
        link_point: Option<AtomicPointsTo<V>>,
    ) -> (tracked word: AtomicPointsTo<V>)
        requires
            old(self).valid_with_link(link_point),
            old(self).loaned_word.is_none(),
            reader.id() == old(self).key.reader,
            link_point.is_some() ==> reader@.consumed < old(self).frozen.unwrap(),
        ensures
            final(self).without_word(*old(self), old(self).key.index(reader@.consumed)),
            word == old(self).with_link_word(link_point).points[old(self).key.index(reader@.consumed)],
            word.loc() == old(self).key.cells[old(self).key.index(reader@.consumed) as int],
    {
        let ghost full = old(self).with_link_word(link_point);
        assert(full.valid());
        self.reader.agree(reader);
        let ghost position = self.consumed;
        let ghost slot = self.key.index(position);
        self.key.index_is_mod(position);
        full.slot_words(slot);
        match link_point {
            None => self.points.tracked_remove(slot),
            Some(lp) => {
                let ghost link_pos = self.frozen.unwrap();
                let ghost link_slot = self.key.index(link_pos);
                assert(full.live(link_pos));
                assert(position < link_pos < full.end);
                assert(full.live(position));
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

    /// Classifies an Acquire load of the consumer's current slot under either active or delegated-LINK validity.
    /// Allows `start` to establish `seen_at` directly (so a consumer entering a fresh generation via `LINK`
    /// can observe `EMPTY` using `gen_init_view` before observing any producer write).
    pub(in crate::queues) proof fn poll_empty_with_link(
        tracked &self,
        tracked reader: &GhostVar<Reader<R, E>>,
        link_point: Option<AtomicPointsTo<V>>,
        load: LoadData,
        start: ThreadView,
        after: ThreadView,
        observed: V,
    )
        requires
            self.valid_with_link(link_point),
            self.loaned_word.is_none(),
            reader.id() == self.key.reader,
            link_point.is_some() ==> reader@.consumed < self.frozen.unwrap(),
            seen_at(self.with_link_word(link_point).points[self.key.index(reader@.consumed)],
                start, self.empties[self.key.index(reader@.consumed)]),
            load.order == Ordering::Acquire,
            load_acquire(self.with_link_word(link_point).points[self.key.index(reader@.consumed)],
                start, after, observed, load.timestamp, load.message_view),
        ensures
            self.message(self.consumed) is None ==> observed == self.key.empty,
    {
        let ghost full = self.with_link_word(link_point);
        self.reader.agree(reader);
        let ghost slot = self.key.index(self.consumed);
        self.key.index_is_mod(self.consumed);
        full.slot_words(slot);
        if self.message(self.consumed) is None {
            classify_acquire(full.points[slot], start, after, self.empties[slot], self.key.empty,
                self.messages[slot], observed, load);
        }
    }

    /// Lends the published record at `consumed` under either active or delegated-LINK validity.
    /// When the consumer freshly entered this generation via `LINK`, `after` contains `full.message`
    /// which carries `key.initial` (`self.floor`), advancing `self.floor` to `after` without requiring
    /// `start` to contain `self.floor`.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn lend_with_link(
        tracked &mut self,
        tracked reader: &mut GhostVar<Reader<R, E>>,
        link_point: Option<AtomicPointsTo<V>>,
        load: LoadData,
        start: ThreadView,
        after: ThreadView,
        observed: V,
    ) -> (tracked out: R)
        requires
            old(self).valid_with_link(link_point),
            old(self).loaned_word.is_none(),
            old(reader).id() == old(self).key.reader,
            old(reader)@.hold == Hold::Free,
            link_point.is_some() ==> old(reader)@.consumed < old(self).frozen.unwrap(),
            seen_at(old(self).with_link_word(link_point).points[old(self).key.index(old(reader)@.consumed)],
                start, old(self).empties[old(self).key.index(old(reader)@.consumed)]),
            load.order == Ordering::Acquire,
            (old(self).key.full)(observed),
            load_acquire(old(self).with_link_word(link_point).points[old(self).key.index(old(reader)@.consumed)],
                start, after, observed, load.timestamp, load.message_view),
            old(self).message(old(reader)@.consumed) matches Some(full) && load.timestamp == full.stamp
                ==> after.contains(old(self).floor),
        ensures
            final(self).reader@.taken == old(self).reader@.taken,
            final(self).instance == old(self).instance,
            final(self).valid_with_link(link_point),
            final(self).loaned_word.is_none(),
            final(self).key == old(self).key,
            final(self).consumed == old(self).consumed,
            final(self).end == old(self).end,
            final(self).frozen == old(self).frozen,
            final(self).link_view == old(self).link_view,
            final(self).vacated == old(self).vacated,
            final(self).links == old(self).links,
            final(self).vacant == old(self).vacant,
            final(self).points == old(self).points,
            final(self).empties == old(self).empties,
            final(self).messages == old(self).messages,
            final(self).records == old(self).records.remove(old(self).consumed),
            final(self).floor == after,
            final(self).marks.dom() == old(self).marks.dom(),
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
            forall |p: int| old(self).marks.contains_key(p) && p != old(self).consumed ==>
                #[trigger] final(self).marks[p] == old(self).marks[p],
            old(self).consumed < old(self).end,
            Some(old(self).consumed) != old(self).frozen,
            old(self).state(old(self).consumed) == PosState::Published,
            after.contains(old(self).marks[old(self).consumed]@.granted),
            final(self).state(old(self).consumed) == PosState::Loaned,
            final(self).reader@ == (Reader { consumed: old(self).consumed, floor: after, hold: Hold::Loaned, taken: None::<E>, lent: Some(out) }),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (Reader { consumed: old(self).consumed, floor: after, hold: Hold::Loaned, taken: None::<E>, lent: Some(out) }),
            old(self).message(old(self).consumed) matches Some(full) && load.timestamp == full.stamp
                && observed == full.word && after.contains(full.message),
            out == old(self).records[old(self).consumed],
            (old(self).key.records)(old(self).key.index(old(self).consumed), out,
                old(self).with_link_word(link_point).points[old(self).key.index(old(self).consumed)],
                old(self).message(old(self).consumed).unwrap()),
            final(self).marks[old(self).consumed]@.seen == old(self).marks[old(self).consumed]@.seen,
            final(self).marks[old(self).consumed]@.granted == old(self).marks[old(self).consumed]@.granted,
    {
        let ghost full_before = old(self).with_link_word(link_point);
        assert(full_before.valid());
        self.reader.agree(reader);
        let ghost position = self.consumed;
        let ghost slot = self.key.index(position);
        self.key.index_is_mod(position);
        assert(slot < self.key.slots());
        full_before.slot_words(slot);
        classify_acquire(full_before.points[slot], start, after, self.empties[slot], self.key.empty,
            self.messages[slot], observed, load);
        assert(self.messages[slot] is Some);
        if position == self.end {
            assert(!full_before.occupied(slot)) by {
                if full_before.occupied(slot) {
                    let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == slot;
                    assert(false);
                }
            };
            assert(full_before.vacant.contains_key(slot));
            assert(false);
        }
        assert(position < self.end);
        assert(full_before.marks.contains_key(position));
        assert(full_before.state(position).has_message());
        assert(full_before.state(position) is Published);
        assert(full_before.records.contains_key(position));
        assert(self.records.contains_key(position));
        let ghost full = self.message(position).unwrap();
        assert(after.contains(old(self).floor));
        let tracked mut auth = self.marks.tracked_remove(position);
        let tracked mut var = self.shelved.tracked_remove(position);
        let tracked record = self.records.tracked_remove(position);
        auth.update(&mut var, Mark { first: self.key.first, position, state: PosState::Loaned, stamp: full.stamp, seen: auth@.seen, granted: auth@.granted });
        self.marks.tracked_insert(position, auth);
        self.shelved.tracked_insert(position, var);
        self.floor = after;
        self.reader.update(reader, Reader { consumed: position, floor: after, hold: Hold::Loaned, taken: None::<E>, lent: Some(record) });
        let ghost full_after = self.with_link_word(link_point);
        assert(full_after.points =~= full_before.points);
        assert forall |i: usize| i < self.key.slots() implies
            seen_at(#[trigger] full_after.points[i], after, self.empties[i])
            && after.contains(full_after.points[i].hist().thread_view(self.empties[i]))
            && full_after.points[i].covers_messages(self.empties[i], after)
            && after.contains(self.vacated[i].seen) by {
            full_before.slot_words(i);
            assert(full_after.points[i] == full_before.points[i]);
            full_before.points[i].get_timestamp_monotonic(after, old(self).floor);
            full_before.points[i].covers_later(self.empties[i], old(self).floor, after);
            ThreadView::contains_trans(after, old(self).floor, full_before.points[i].hist().thread_view(self.empties[i]));
            ThreadView::contains_trans(after, old(self).floor, self.vacated[i].seen);
        };
        assert forall |p: int| #[trigger] full_after.marks.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
            assert(full_before.marks.contains_key(p) <==> full_before.key.first <= p < full_before.end);
        };
        assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
            assert(full_before.tickets.contains_key(p) <==> full_before.key.first <= p < full_before.end);
        };
        assert forall |p: int| #[trigger] full_after.marks.contains_key(p) implies {
            &&& full_before.marks.contains_key(p)
            &&& full_after.marks[p]@.first == full_after.key.first
            &&& full_after.marks[p]@.position == p
            &&& (full_after.state(p) is Retired <==> p < full_after.consumed)
            &&& (full_after.shelved.contains_key(p) <==> full_after.state(p).shelved())
            &&& (full_after.state(p) is Loaned ==> p == full_after.consumed)
            &&& (full_after.state(p) is Taken ==> p == full_after.consumed)
        } by {
            assert(full_before.marks.contains_key(p));
        };
        assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) implies {
            &&& full_before.tickets.contains_key(p)
            &&& full_after.tickets[p].instance_id() == full_after.key.registry
            &&& full_after.tickets[p].element().0 == p
            &&& full_after.tickets[p].element().1@ == full_after.marks[p].id()
        } by {
            assert(full_before.tickets.contains_key(p));
        };
        assert forall |p: int| #[trigger] full_after.shelved.contains_key(p) implies {
            &&& full_after.marks.contains_key(p)
            &&& full_after.shelved[p].id() == full_after.marks[p].id()
            &&& full_after.shelved[p]@ == full_after.marks[p]@
        } by {
            if p != position {
                assert(full_before.shelved.contains_key(p));
            }
        };
        assert(full_after.reader@.hold == full_after.hold());
        assert(full_after.links_consistent()) by {
            if let Some(link) = full_after.frozen {
                assert(full_before.marks.contains_key(link));
                assert(link != position);
            }
            assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.live(p) implies
                (full_after.frozen == Some(p) || !full_after.state(p).at_link()) by {
                assert(full_before.marks.contains_key(p));
            };
        };
        assert(full_after.rights_valid());
        assert forall |p: int| #[trigger] full_after.records.contains_key(p) <==>
            (full_after.marks.contains_key(p) && full_after.state(p) is Published) by {
            assert(full_before.records.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Published));
        };
        assert forall |p: int| #[trigger] full_after.links.contains_key(p) <==>
            (full_after.marks.contains_key(p) && full_after.state(p) is Linked) by {
            assert(full_before.links.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Linked));
        };
        assert forall |p: int| #[trigger] full_after.records.contains_key(p) implies {
            &&& full_before.records.contains_key(p)
            &&& full_after.marks.contains_key(p) && full_after.state(p) is Published
            &&& (full_after.key.records)(full_after.key.index(p), full_after.records[p], full_after.points[full_after.key.index(p)], full_after.message(p).unwrap())
        } by {
            assert(full_before.records.contains_key(p));
        };
        assert forall |p: int| #[trigger] full_after.links.contains_key(p) implies {
            &&& full_before.links.contains_key(p)
            &&& full_after.marks.contains_key(p) && full_after.state(p) is Linked
            &&& (full_after.key.link_records)(full_after.key.index(p), full_after.links[p], full_after.points[full_after.key.index(p)], full_after.message(p).unwrap())
        } by {
            assert(full_before.links.contains_key(p));
        };
        assert(full_after.records_valid());
        assert(full_after.words_valid());
        assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) <==>
            (i < full_after.key.slots() && !full_after.occupied(i)) by {
            assert(full_before.vacant.contains_key(i) <==> (i < full_before.key.slots() && !full_before.occupied(i)));
            if full_after.occupied(i) {
                let q = choose |q: int| full_after.live(q) && #[trigger] full_after.key.index(q) == i;
                assert(full_before.live(q) && full_before.key.index(q) == i);
            }
            if full_before.occupied(i) {
                let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == i;
                assert(full_after.live(q) && full_after.key.index(q) == i);
            }
        };
        assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) implies {
            &&& full_before.vacant.contains_key(i)
            &&& (full_after.key.vacant)(i, full_after.vacant[i], full_after.vacated[i].seen)
            &&& full_after.consumed - full_after.key.slots() <= full_after.vacated[i].ticket < full_after.consumed
            &&& full_after.vacated[i].ticket % full_after.key.slots() == i as int
            &&& full_after.vacated[i].ticket < full_after.key.first ==> full_after.vacated[i].seen == full_after.key.initial
            &&& seen_at(full_after.points[i], full_after.vacated[i].seen, full_after.empties[i])
            &&& full_after.vacated[i].seen.contains(full_after.points[i].hist().thread_view(full_after.empties[i]))
            &&& full_after.messages[i] is None
        } by {
            assert(full_before.vacant.contains_key(i));
        };
        assert(full_after.vacancies_valid());
        record
    }

    /// Takes the loaned item out under either active or delegated-LINK validity.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn take_with_link(
        tracked &mut self,
        before: Life<R, E, V>,
        link_point: Option<AtomicPointsTo<V>>,
        tracked reader: &mut GhostVar<Reader<R, E>>,
        tracked vacancy: E,
        tracked point: AtomicPointsTo<V>,
        clear: StoreData,
        start: ThreadView,
        cleared: ThreadView,
        after: ThreadView,
    ) -> (tracked held: E)
        requires
            before.valid_with_link(link_point),
            before.loaned_word.is_none(),
            old(self).without_word(before, before.key.index(before.consumed)),
            old(reader).id() == before.key.reader,
            old(reader)@.hold == Hold::Loaned,
            link_point.is_some() ==> old(reader)@.consumed < before.frozen.unwrap(),
            start.contains(old(reader)@.floor),
            clear.order == Ordering::Relaxed,
            after.contains(cleared),
            store_relaxed(before.with_link_word(link_point).points[before.key.index(old(reader)@.consumed)],
                point, start, cleared, before.key.empty, clear.timestamp, clear.message_view),
            (before.key.vacant)(before.key.index(old(reader)@.consumed), vacancy, after),
        ensures
            final(self).reader@.taken == Some(vacancy),
            held == vacancy,
            final(self).instance == before.instance,
            final(self).valid_with_link(link_point),
            final(self).loaned_word.is_none(),
            final(self).key == before.key,
            final(self).consumed == before.consumed,
            final(self).end == before.end,
            final(self).frozen == before.frozen,
            final(self).link_view == before.link_view,
            final(self).vacated == before.vacated,
            final(self).links == before.links,
            final(self).records == before.records,
            final(self).vacant == before.vacant,
            final(self).floor == after,
            final(self).points == before.points.insert(before.key.index(before.consumed), point),
            final(self).empties == before.empties.insert(before.key.index(before.consumed), clear.timestamp),
            final(self).messages == before.messages.insert(before.key.index(before.consumed), None),
            final(self).marks.dom() == before.marks.dom(),
            forall |p: int| before.marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == before.marks[p].id(),
            forall |p: int| before.marks.contains_key(p) && p != before.consumed ==>
                #[trigger] final(self).marks[p] == before.marks[p],
            final(self).state(before.consumed) == PosState::Taken,
            final(self).reader@ == (Reader { consumed: before.consumed, floor: after, hold: Hold::Taken, taken: Some(vacancy), lent: None::<R> }),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (Reader { consumed: before.consumed, floor: after, hold: Hold::Taken, taken: Some(vacancy), lent: None::<R> }),
            final(self).marks[before.consumed]@.seen == before.marks[before.consumed]@.seen,
            final(self).marks[before.consumed]@.granted == before.marks[before.consumed]@.granted,
    {
        match link_point {
            None => self.take(before, reader, vacancy, point, clear, start, cleared, after),
            Some(lp) => {
                let ghost full_before = before.with_link_word(link_point);
                assert(full_before.valid());
                self.reader.agree(reader);
                let ghost position = self.consumed;
                let ghost slot = self.key.index(position);
                let ghost link_pos = before.frozen.unwrap();
                let ghost link_slot = self.key.index(link_pos);
                self.key.index_is_mod(position);
                assert(slot < self.key.slots());
                assert(full_before.live(position) && full_before.live(link_pos));
                if slot == link_slot {
                    full_before.key.same_slot_same_position(position, link_pos);
                }
                assert(slot != link_slot);
                assert(full_before.marks.contains_key(position) && full_before.state(position) is Loaned);
                let ghost full = full_before.message(position).unwrap();
                full_before.slot_words(slot);
                full_before.points[slot].get_timestamp_monotonic(start, self.floor);
                assert(seen_at(full_before.points[slot], start, full.stamp));
                assert(full_before.messages[slot] == Some(full));
                assert(full_before.points[slot].hist().is_max_timestamp(full.stamp));
                assert(full_before.points[slot].get_timestamp(start).unwrap() < clear.timestamp);
                assert(point.hist().is_max_timestamp(clear.timestamp)) by {
                    assert(point.hist().contains_timestamp(clear.timestamp));
                    assert forall |ts: nat| #[trigger] point.hist().contains_timestamp(ts) implies ts <= clear.timestamp by {
                        if ts != clear.timestamp {
                            assert(full_before.points[slot].hist().contains_timestamp(ts));
                            assert(ts <= full.stamp);
                        }
                    };
                };
                record_retirement(full_before.points[slot], point, full.stamp, self.key.empty, clear);
                ThreadView::contains_trans(start, self.floor, full.message);
                clear_visible_front(
                    full_before.points[slot], point, self.empties[slot], self.key.empty, full,
                    self.floor, start, cleared, clear,
                );
                point.covers_later(clear.timestamp, cleared, after);
                let ghost old_floor = self.floor;
                let ghost slots = self.key.slots();
                point.get_timestamp_monotonic(after, cleared);
                assert(after.contains(start));
                ThreadView::contains_trans(after, start, old_floor);
                assert forall |i: usize| i < slots && i != slot implies
                    seen_at(#[trigger] full_before.points[i], after, self.empties[i])
                    && after.contains(full_before.points[i].hist().thread_view(self.empties[i]))
                    && full_before.points[i].covers_messages(self.empties[i], after) by {
                    full_before.slot_words(i);
                    full_before.points[i].get_timestamp_monotonic(after, old_floor);
                    full_before.points[i].covers_later(self.empties[i], old_floor, after);
                    ThreadView::contains_trans(after, old_floor, full_before.points[i].hist().thread_view(self.empties[i]));
                };
                ThreadView::contains_trans(after, cleared, clear.message_view);
                assert(after.contains(point.hist().thread_view(clear.timestamp)));
                assert forall |i: usize| i < slots implies after.contains(#[trigger] self.vacated[i].seen) by {
                    full_before.slot_words(i);
                    ThreadView::contains_trans(after, old_floor, self.vacated[i].seen);
                };
                let tracked mut auth = self.marks.tracked_remove(position);
                let tracked mut var = self.shelved.tracked_remove(position);
                let ghost mark = auth@;
                auth.update(&mut var, Mark { state: PosState::Taken, ..mark });
                self.marks.tracked_insert(position, auth);
                self.shelved.tracked_insert(position, var);
                self.points.tracked_insert(slot, point);
                self.empties = self.empties.insert(slot, clear.timestamp);
                self.messages = self.messages.insert(slot, None);
                self.floor = after;
                self.reader.update(reader, Reader { consumed: position, floor: after, hold: Hold::Taken, taken: Some(vacancy), lent: None });
                let ghost full_after = self.with_link_word(link_point);
                assert(full_after.points =~= full_before.points.insert(slot, point));
                assert forall |p: int| #[trigger] full_after.marks.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                    assert(full_before.marks.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                };
                assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                    assert(full_before.tickets.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                };
                assert forall |p: int| #[trigger] full_after.marks.contains_key(p) implies {
                    &&& full_before.marks.contains_key(p)
                    &&& full_after.marks[p]@.first == full_after.key.first
                    &&& full_after.marks[p]@.position == p
                    &&& (full_after.state(p) is Retired <==> p < full_after.consumed)
                    &&& (full_after.shelved.contains_key(p) <==> full_after.state(p).shelved())
                    &&& (full_after.state(p) is Loaned ==> p == full_after.consumed)
                    &&& (full_after.state(p) is Taken ==> p == full_after.consumed)
                } by {
                    assert(full_before.marks.contains_key(p));
                };
                assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) implies {
                    &&& full_before.tickets.contains_key(p)
                    &&& full_after.tickets[p].instance_id() == full_after.key.registry
                    &&& full_after.tickets[p].element().0 == p
                    &&& full_after.tickets[p].element().1@ == full_after.marks[p].id()
                } by {
                    assert(full_before.tickets.contains_key(p));
                };
                assert forall |p: int| #[trigger] full_after.shelved.contains_key(p) implies {
                    &&& full_after.marks.contains_key(p)
                    &&& full_after.shelved[p].id() == full_after.marks[p].id()
                    &&& full_after.shelved[p]@ == full_after.marks[p]@
                } by {
                    if p != position {
                        assert(full_before.shelved.contains_key(p));
                    }
                };
                assert(full_after.reader@.hold == full_after.hold());
                assert(full_after.links_consistent()) by {
                    if let Some(link) = full_after.frozen {
                        assert(full_before.marks.contains_key(link));
                        assert(link != position);
                    }
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.live(p) implies
                        (full_after.frozen == Some(p) || !full_after.state(p).at_link()) by {
                        assert(full_before.marks.contains_key(p));
                    };
                };
                assert(full_after.rights_valid());
                assert forall |p: int| #[trigger] full_after.records.contains_key(p) <==>
                    (full_after.marks.contains_key(p) && full_after.state(p) is Published) by {
                    assert(full_before.records.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Published));
                };
                assert forall |p: int| #[trigger] full_after.links.contains_key(p) <==>
                    (full_after.marks.contains_key(p) && full_after.state(p) is Linked) by {
                    assert(full_before.links.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Linked));
                };
                assert forall |p: int| #[trigger] full_after.records.contains_key(p) implies {
                    &&& full_before.records.contains_key(p)
                    &&& full_after.marks.contains_key(p) && full_after.state(p) is Published
                    &&& (full_after.key.records)(full_after.key.index(p), full_after.records[p], full_after.points[full_after.key.index(p)], full_after.message(p).unwrap())
                } by {
                    assert(full_before.records.contains_key(p));
                    assert(p != position);
                    if full_after.key.index(p) == slot {
                        full_before.key.same_slot_same_position(p, position);
                        assert(false);
                    }
                };
                assert forall |p: int| #[trigger] full_after.links.contains_key(p) implies {
                    &&& full_before.links.contains_key(p)
                    &&& full_after.marks.contains_key(p) && full_after.state(p) is Linked
                    &&& (full_after.key.link_records)(full_after.key.index(p), full_after.links[p], full_after.points[full_after.key.index(p)], full_after.message(p).unwrap())
                } by {
                    assert(full_before.links.contains_key(p));
                    assert(p != position);
                    if full_after.key.index(p) == slot {
                        full_before.key.same_slot_same_position(p, position);
                        assert(false);
                    }
                };
                assert(full_after.records_valid());
                assert(full_after.words_valid());
                assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) <==>
                    (i < slots && !full_after.occupied(i)) by {
                    assert(full_before.vacant.contains_key(i) <==> (i < slots && !full_before.occupied(i)));
                    if full_after.occupied(i) {
                        let q = choose |q: int| full_after.live(q) && #[trigger] full_after.key.index(q) == i;
                        assert(full_before.live(q) && full_before.key.index(q) == i);
                    }
                    if full_before.occupied(i) {
                        let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == i;
                        assert(full_after.live(q) && full_after.key.index(q) == i);
                    }
                };
                assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) implies {
                    &&& full_before.vacant.contains_key(i)
                    &&& (full_after.key.vacant)(i, full_after.vacant[i], full_after.vacated[i].seen)
                    &&& full_after.consumed - slots <= full_after.vacated[i].ticket < full_after.consumed
                    &&& full_after.vacated[i].ticket % slots == i as int
                    &&& full_after.vacated[i].ticket < full_after.key.first ==> full_after.vacated[i].seen == full_after.key.initial
                    &&& seen_at(full_after.points[i], full_after.vacated[i].seen, full_after.empties[i])
                    &&& full_after.vacated[i].seen.contains(full_after.points[i].hist().thread_view(full_after.empties[i]))
                    &&& full_after.messages[i] is None
                } by {
                    assert(full_before.vacant.contains_key(i));
                    assert(i != slot) by {
                        if i == slot {
                            assert(full_before.live(position) && full_before.key.index(position) == slot);
                            assert(full_before.occupied(slot));
                            assert(false);
                        }
                    };
                };
                assert(full_after.vacancies_valid());
                vacancy
            },
        }
    }

    /// Retires the taken position under either active or delegated-LINK validity.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn retire_with_link(
        tracked &mut self,
        link_point: Option<AtomicPointsTo<V>>,
        tracked reader: &mut GhostVar<Reader<R, E>>,
        tracked vacancy: E,
    )
        requires
            old(self).valid_with_link(link_point),
            old(self).loaned_word.is_none(),
            old(reader).id() == old(self).key.reader,
            old(reader)@.hold == Hold::Taken,
            old(reader)@.taken == Some(vacancy),
            link_point.is_some() ==> old(reader)@.consumed < old(self).frozen.unwrap(),
        ensures
            final(self).reader@.taken == None,
            final(self).instance == old(self).instance,
            final(self).valid_with_link(link_point),
            final(self).loaned_word.is_none(),
            final(self).key == old(self).key,
            final(self).consumed == old(self).consumed + 1,
            final(self).end == old(self).end,
            final(self).frozen == old(self).frozen,
            final(self).floor == old(self).floor,
            final(self).link_view == old(self).link_view,
            final(self).records == old(self).records,
            final(self).links == old(self).links,
            final(self).points == old(self).points,
            final(self).empties == old(self).empties,
            final(self).messages == old(self).messages,
            final(self).vacant == old(self).vacant.insert(old(self).key.index(old(self).consumed), vacancy),
            final(self).vacated == old(self).vacated.insert(old(self).key.index(old(self).consumed),
                Vacated { ticket: old(self).consumed, seen: old(self).floor }),
            final(self).marks.dom() == old(self).marks.dom(),
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
            forall |p: int| old(self).marks.contains_key(p) && p != old(self).consumed ==>
                #[trigger] final(self).marks[p] == old(self).marks[p],
            final(self).state(old(self).consumed) == PosState::Retired,
            final(self).reader@ == (Reader { consumed: old(self).consumed + 1, floor: old(self).floor, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (Reader { consumed: old(self).consumed + 1, floor: old(self).floor, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(self).marks[old(self).consumed]@.seen == old(self).marks[old(self).consumed]@.seen,
            final(self).marks[old(self).consumed]@.granted == old(self).marks[old(self).consumed]@.granted,
    {
        match link_point {
            None => self.retire(reader, vacancy),
            Some(lp) => {
                let ghost full_before = old(self).with_link_word(link_point);
                assert(full_before.valid());
                self.reader.agree(reader);
                let ghost position = self.consumed;
                let ghost slots = self.key.slots();
                let ghost slot = self.key.index(position);
                self.key.index_is_mod(position);
                assert(full_before.marks.contains_key(position) && full_before.state(position) is Taken);
                assert(full_before.message(position) is None);
                assert(self.frozen != Some(position));
                full_before.slot_words(slot);
                assert forall |i: usize| i < slots implies (
                    #[trigger] full_before.vacated.contains_key(i)
                    && full_before.points.contains_key(i)
                    && full_before.empties.contains_key(i)
                    && full_before.messages.contains_key(i)
                ) by { full_before.slot_words(i); };
                let ghost floor = self.floor;
                let tracked mut auth = self.marks.tracked_remove(position);
                let tracked mut var = self.shelved.tracked_remove(position);
                let ghost mark = auth@;
                auth.update(&mut var, Mark { state: PosState::Retired, ..mark });
                self.marks.tracked_insert(position, auth);
                self.vacant.tracked_insert(slot, vacancy);
                self.vacated = self.vacated.insert(slot, Vacated { ticket: position, seen: floor });
                self.consumed = position + 1;
                self.reader.update(reader, Reader { consumed: position + 1, floor, hold: Hold::Free, taken: None::<E>, lent: None });
                let ghost full_after = self.with_link_word(link_point);
                assert(full_after.key.sound());
                assert(full_after.key.first <= full_after.consumed <= full_after.end);
                assert(full_after.end - full_after.consumed <= slots);
                assert(full_after.points =~= full_before.points);
                assert forall |p: int| #[trigger] full_after.marks.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                    assert(full_before.marks.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                };
                assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                    assert(full_before.tickets.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                };
                assert forall |p: int| #[trigger] full_after.marks.contains_key(p) implies {
                    &&& full_before.marks.contains_key(p)
                    &&& full_after.marks[p]@.first == full_after.key.first
                    &&& full_after.marks[p]@.position == p
                    &&& (full_after.state(p) is Retired <==> p < full_after.consumed)
                    &&& (full_after.shelved.contains_key(p) <==> full_after.state(p).shelved())
                    &&& (full_after.state(p) is Loaned ==> p == full_after.consumed)
                    &&& (full_after.state(p) is Taken ==> p == full_after.consumed)
                } by {
                    assert(full_before.marks.contains_key(p));
                };
                assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) implies {
                    &&& full_before.tickets.contains_key(p)
                    &&& full_after.tickets[p].instance_id() == full_after.key.registry
                    &&& full_after.tickets[p].element().0 == p
                    &&& full_after.tickets[p].element().1@ == full_after.marks[p].id()
                } by {
                    assert(full_before.tickets.contains_key(p));
                };
                assert forall |p: int| #[trigger] full_after.shelved.contains_key(p) implies {
                    &&& full_after.marks.contains_key(p)
                    &&& full_after.shelved[p].id() == full_after.marks[p].id()
                    &&& full_after.shelved[p]@ == full_after.marks[p]@
                } by {
                    assert(full_before.shelved.contains_key(p));
                };
                if full_after.consumed < full_after.end {
                    assert(full_after.marks.contains_key(full_after.consumed));
                    assert(!(full_after.state(full_after.consumed) is Loaned));
                    assert(!(full_after.state(full_after.consumed) is Taken));
                }
                assert(full_after.reader@.hold == full_after.hold());
                assert(full_after.links_consistent()) by {
                    if let Some(link) = full_after.frozen {
                        assert(full_before.marks.contains_key(link));
                        assert(link != position);
                    }
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.live(p) implies
                        (full_after.frozen == Some(p) || !full_after.state(p).at_link()) by {
                        assert(full_before.marks.contains_key(p));
                    };
                };
                assert(full_after.rights_valid());
                assert forall |p: int| #[trigger] full_after.records.contains_key(p) <==>
                    (full_after.marks.contains_key(p) && full_after.state(p) is Published) by {
                    assert(full_before.records.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Published));
                };
                assert forall |p: int| #[trigger] full_after.links.contains_key(p) <==>
                    (full_after.marks.contains_key(p) && full_after.state(p) is Linked) by {
                    assert(full_before.links.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Linked));
                };
                assert forall |p: int| #[trigger] full_after.records.contains_key(p) implies {
                    &&& full_before.records.contains_key(p)
                    &&& full_after.marks.contains_key(p) && full_after.state(p) is Published
                    &&& (full_after.key.records)(full_after.key.index(p), full_after.records[p], full_after.points[full_after.key.index(p)], full_after.message(p).unwrap())
                } by {
                    assert(full_before.records.contains_key(p));
                };
                assert forall |p: int| #[trigger] full_after.links.contains_key(p) implies {
                    &&& full_before.links.contains_key(p)
                    &&& full_after.marks.contains_key(p) && full_after.state(p) is Linked
                    &&& (full_after.key.link_records)(full_after.key.index(p), full_after.links[p], full_after.points[full_after.key.index(p)], full_after.message(p).unwrap())
                } by {
                    assert(full_before.links.contains_key(p));
                };
                assert(full_after.records_valid());
                assert(full_after.words_valid());
                assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) <==> (i < slots && !full_after.occupied(i)) by {
                    if i == slot {
                        assert(!full_after.occupied(i)) by {
                            if full_after.occupied(i) {
                                let q = choose |q: int| full_after.live(q) && #[trigger] full_after.key.index(q) == i;
                                full_after.key.same_slot_same_position(q, position);
                            }
                        };
                    } else {
                        assert(full_before.vacant.contains_key(i) <==> (i < slots && !full_before.occupied(i)));
                        if full_after.occupied(i) {
                            let q = choose |q: int| full_after.live(q) && #[trigger] full_after.key.index(q) == i;
                            assert(full_before.occupied(i));
                        }
                        if full_before.occupied(i) {
                            let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == i;
                            assert(q != position);
                            assert(full_after.live(q));
                            assert(full_after.occupied(i));
                        }
                    }
                };
                assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) implies {
                    &&& (full_after.key.vacant)(i, full_after.vacant[i], full_after.vacated[i].seen)
                    &&& full_after.consumed - slots <= full_after.vacated[i].ticket < full_after.consumed
                    &&& full_after.vacated[i].ticket % slots == i as int
                    &&& full_after.vacated[i].ticket < full_after.key.first ==> full_after.vacated[i].seen == full_after.key.initial
                    &&& seen_at(full_after.points[i], full_after.vacated[i].seen, full_after.empties[i])
                    &&& full_after.vacated[i].seen.contains(full_after.points[i].hist().thread_view(full_after.empties[i]))
                    &&& full_after.messages[i] is None
                } by {
                    if i != slot {
                        assert(full_before.vacant.contains_key(i));
                        let ticket = full_before.vacated[i].ticket;
                        if ticket == position - slots {
                            one_ring_back_same_slot(position, slots);
                            assert(i as int == slot as int);
                            assert(false);
                        }
                    }
                };
            },
        }
    }

    /// Withdraws the front slot's atomic word while its record is loaned under either active or
    /// delegated-LINK validity (for compact peek on MP queues).
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn withdraw_front_word_with_link(
        tracked &mut self,
        tracked reader: &GhostVar<Reader<R, E>>,
        link_point: Option<AtomicPointsTo<V>>,
    ) -> (tracked point: AtomicPointsTo<V>)
        requires
            old(self).valid_with_link(link_point),
            old(self).loaned_word.is_none(),
            reader.id() == old(self).key.reader,
            reader@.hold == Hold::Loaned,
            link_point.is_some() ==> reader@.consumed < old(self).frozen.unwrap(),
        ensures
            final(self).valid_with_link(link_point),
            final(self).loaned_word == Some((old(self).key.index(old(self).consumed), point)),
            point == old(self).with_link_word(link_point).points[old(self).key.index(old(self).consumed)],
            point.loc() == old(self).key.cells[old(self).key.index(old(self).consumed) as int],
            final(self).points == old(self).points.remove(old(self).key.index(old(self).consumed)),
            final(self).with_link_word(link_point).all_points() == old(self).with_link_word(link_point).all_points(),
            *final(self) == (Life {
                points: old(self).points.remove(old(self).key.index(old(self).consumed)),
                loaned_word: Some((old(self).key.index(old(self).consumed), point)),
                ..*old(self)
            }),
    {
        match link_point {
            None => self.withdraw_front_word(reader),
            Some(lp) => {
                let ghost full_before = old(self).with_link_word(link_point);
                assert(full_before.valid());
                self.reader.agree(reader);
                let ghost position = self.consumed;
                let ghost slot = self.key.index(position);
                let ghost link_pos = self.frozen.unwrap();
                let ghost link_slot = self.key.index(link_pos);
                self.key.index_is_mod(position);
                assert(full_before.live(position) && full_before.live(link_pos));
                if slot == link_slot {
                    full_before.key.same_slot_same_position(position, link_pos);
                }
                assert(slot != link_slot);
                full_before.slot_words(slot);
                let tracked point = self.points.tracked_remove(slot);
                self.loaned_word = Some((slot, point));
                let ghost full_after = self.with_link_word(link_point);
                assert(full_after == (Life {
                    points: full_after.points,
                    loaned_word: full_after.loaned_word,
                    ..full_before
                }));
                assert(full_after.all_points() =~= full_before.all_points());
                assert forall |i: usize| #[trigger] full_after.points.contains_key(i) <==> (
                    i < full_after.key.slots() && !(full_after.loaned_word matches Some((li, _)) && li == i)
                ) by {
                    assert(full_before.points.contains_key(i) <==> i < full_before.key.slots());
                };
                assert(full_after.links_consistent()) by {
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.live(p) implies
                        (full_after.frozen == Some(p) || !full_after.state(p).at_link()) by {
                        assert(full_before.marks.contains_key(p));
                    };
                };
                assert(full_after.rights_valid()) by {
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                        assert(full_before.marks.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                    };
                    assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                        assert(full_before.tickets.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                    };
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) implies {
                        &&& full_before.marks.contains_key(p)
                        &&& full_after.marks[p]@.first == full_after.key.first
                        &&& full_after.marks[p]@.position == p
                        &&& (full_after.state(p) is Retired <==> p < full_after.consumed)
                        &&& (full_after.shelved.contains_key(p) <==> full_after.state(p).shelved())
                        &&& (full_after.state(p) is Loaned ==> p == full_after.consumed)
                        &&& (full_after.state(p) is Taken ==> p == full_after.consumed)
                    } by {
                        assert(full_before.marks.contains_key(p));
                    };
                    assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) implies {
                        &&& full_before.tickets.contains_key(p)
                        &&& full_after.tickets[p].instance_id() == full_after.key.registry
                        &&& full_after.tickets[p].element().0 == p
                        &&& full_after.tickets[p].element().1@ == full_after.marks[p].id()
                    } by {
                        assert(full_before.tickets.contains_key(p));
                    };
                    assert forall |p: int| #[trigger] full_after.shelved.contains_key(p) implies {
                        &&& full_after.marks.contains_key(p)
                        &&& full_after.shelved[p].id() == full_after.marks[p].id()
                        &&& full_after.shelved[p]@ == full_after.marks[p]@
                    } by {
                        assert(full_before.shelved.contains_key(p));
                    };
                };
                assert(full_after.records_valid()) by {
                    assert forall |p: int| #[trigger] full_after.records.contains_key(p) <==>
                        (full_after.marks.contains_key(p) && full_after.state(p) is Published) by {
                        assert(full_before.records.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Published));
                    };
                    assert forall |p: int| #[trigger] full_after.records.contains_key(p) implies
                        (full_after.key.records)(full_after.key.index(p), full_after.records[p],
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap()) by {
                        assert(full_before.records.contains_key(p));
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) <==>
                        (full_after.marks.contains_key(p) && full_after.state(p) is Linked) by {
                        assert(full_before.links.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Linked));
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) implies
                        (full_after.key.link_records)(full_after.key.index(p), full_after.links[p],
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap()) by {
                        assert(full_before.links.contains_key(p));
                    };
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.state(p) is Loaned implies {
                        &&& (full_after.key.records)(full_after.key.index(p), full_after.reader@.lent.unwrap(),
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap())
                        &&& seen_at(full_after.all_points()[full_after.key.index(p)], full_after.floor, full_after.message(p).unwrap().stamp)
                    } by {
                        assert(full_before.marks.contains_key(p));
                    };
                };
                assert(full_after.words_valid());
                assert(full_after.vacancies_valid()) by {
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) <==> (i < full_after.key.slots() && !full_after.occupied(i)) by {
                        assert(full_before.vacant.contains_key(i) <==> (i < full_before.key.slots() && !full_before.occupied(i)));
                        if full_after.occupied(i) {
                            let q = choose |q: int| full_after.live(q) && #[trigger] full_after.key.index(q) == i;
                            assert(full_before.live(q) && full_before.key.index(q) == i);
                        }
                        if full_before.occupied(i) {
                            let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == i;
                            assert(full_after.live(q) && full_after.key.index(q) == i);
                        }
                    };
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) implies {
                        &&& full_after.vacated.contains_key(i)
                        &&& (full_after.key.vacant)(i, full_after.vacant[i], full_after.vacated[i].seen)
                        &&& full_after.consumed - full_after.key.slots() <= full_after.vacated[i].ticket < full_after.consumed
                        &&& full_after.vacated[i].ticket % full_after.key.slots() == i as int
                        &&& full_after.vacated[i].ticket < full_after.key.first ==> full_after.vacated[i].seen == full_after.key.initial
                        &&& seen_at(full_after.all_points()[i], full_after.vacated[i].seen, full_after.empties[i])
                        &&& full_after.vacated[i].seen.contains(full_after.all_points()[i].hist().thread_view(full_after.empties[i]))
                        &&& full_after.messages[i] is None
                    } by {
                        assert(full_before.vacant.contains_key(i));
                        full_before.slot_words(i);
                    };
                };
                assert(full_after.valid());
                point
            },
        }
    }

    /// Restores the front slot's atomic word under either active or delegated-LINK validity.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn restore_front_word_with_link(
        tracked &mut self,
        tracked reader: &GhostVar<Reader<R, E>>,
        link_point: Option<AtomicPointsTo<V>>,
        tracked point: AtomicPointsTo<V>,
    )
        requires
            old(self).valid_with_link(link_point),
            reader.id() == old(self).key.reader,
            reader@.hold == Hold::Loaned,
            link_point.is_some() ==> reader@.consumed < old(self).frozen.unwrap(),
            old(self).loaned_word == Some((old(self).key.index(old(self).consumed), point)),
        ensures
            final(self).valid_with_link(link_point),
            final(self).loaned_word.is_none(),
            final(self).points == old(self).points.insert(old(self).key.index(old(self).consumed), point),
            final(self).with_link_word(link_point).all_points() == old(self).with_link_word(link_point).all_points(),
            *final(self) == (Life {
                points: old(self).points.insert(old(self).key.index(old(self).consumed), point),
                loaned_word: None,
                ..*old(self)
            }),
    {
        match link_point {
            None => self.restore_front_word(reader, point),
            Some(lp) => {
                let ghost full_before = old(self).with_link_word(link_point);
                assert(full_before.valid());
                self.reader.agree(reader);
                let ghost position = self.consumed;
                let ghost slot = self.key.index(position);
                let ghost link_pos = self.frozen.unwrap();
                let ghost link_slot = self.key.index(link_pos);
                self.key.index_is_mod(position);
                assert(full_before.live(position) && full_before.live(link_pos));
                if slot == link_slot {
                    full_before.key.same_slot_same_position(position, link_pos);
                }
                assert(slot != link_slot);
                self.points.tracked_insert(slot, point);
                self.loaned_word = None;
                let ghost full_after = self.with_link_word(link_point);
                assert(full_after == (Life {
                    points: full_after.points,
                    loaned_word: full_after.loaned_word,
                    ..full_before
                }));
                assert(full_after.all_points() =~= full_before.all_points());
                assert forall |i: usize| #[trigger] full_after.points.contains_key(i) <==> (
                    i < full_after.key.slots() && !(full_after.loaned_word matches Some((li, _)) && li == i)
                ) by {
                    assert(full_before.points.contains_key(i) <==> (
                        i < full_before.key.slots() && i != slot
                    ));
                };
                assert(full_after.links_consistent()) by {
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.live(p) implies
                        (full_after.frozen == Some(p) || !full_after.state(p).at_link()) by {
                        assert(full_before.marks.contains_key(p));
                    };
                };
                assert(full_after.rights_valid()) by {
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                        assert(full_before.marks.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                    };
                    assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                        assert(full_before.tickets.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                    };
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) implies {
                        &&& full_before.marks.contains_key(p)
                        &&& full_after.marks[p]@.first == full_after.key.first
                        &&& full_after.marks[p]@.position == p
                        &&& (full_after.state(p) is Retired <==> p < full_after.consumed)
                        &&& (full_after.shelved.contains_key(p) <==> full_after.state(p).shelved())
                        &&& (full_after.state(p) is Loaned ==> p == full_after.consumed)
                        &&& (full_after.state(p) is Taken ==> p == full_after.consumed)
                    } by {
                        assert(full_before.marks.contains_key(p));
                    };
                    assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) implies {
                        &&& full_before.tickets.contains_key(p)
                        &&& full_after.tickets[p].instance_id() == full_after.key.registry
                        &&& full_after.tickets[p].element().0 == p
                        &&& full_after.tickets[p].element().1@ == full_after.marks[p].id()
                    } by {
                        assert(full_before.tickets.contains_key(p));
                    };
                    assert forall |p: int| #[trigger] full_after.shelved.contains_key(p) implies {
                        &&& full_after.marks.contains_key(p)
                        &&& full_after.shelved[p].id() == full_after.marks[p].id()
                        &&& full_after.shelved[p]@ == full_after.marks[p]@
                    } by {
                        assert(full_before.shelved.contains_key(p));
                    };
                };
                assert(full_after.records_valid()) by {
                    assert forall |p: int| #[trigger] full_after.records.contains_key(p) <==>
                        (full_after.marks.contains_key(p) && full_after.state(p) is Published) by {
                        assert(full_before.records.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Published));
                    };
                    assert forall |p: int| #[trigger] full_after.records.contains_key(p) implies
                        (full_after.key.records)(full_after.key.index(p), full_after.records[p],
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap()) by {
                        assert(full_before.records.contains_key(p));
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) <==>
                        (full_after.marks.contains_key(p) && full_after.state(p) is Linked) by {
                        assert(full_before.links.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Linked));
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) implies
                        (full_after.key.link_records)(full_after.key.index(p), full_after.links[p],
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap()) by {
                        assert(full_before.links.contains_key(p));
                    };
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.state(p) is Loaned implies {
                        &&& (full_after.key.records)(full_after.key.index(p), full_after.reader@.lent.unwrap(),
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap())
                        &&& seen_at(full_after.all_points()[full_after.key.index(p)], full_after.floor, full_after.message(p).unwrap().stamp)
                    } by {
                        assert(full_before.marks.contains_key(p));
                    };
                };
                assert(full_after.words_valid());
                assert(full_after.vacancies_valid()) by {
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) <==> (i < full_after.key.slots() && !full_after.occupied(i)) by {
                        assert(full_before.vacant.contains_key(i) <==> (i < full_before.key.slots() && !full_before.occupied(i)));
                        if full_after.occupied(i) {
                            let q = choose |q: int| full_after.live(q) && #[trigger] full_after.key.index(q) == i;
                            assert(full_before.live(q) && full_before.key.index(q) == i);
                        }
                        if full_before.occupied(i) {
                            let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == i;
                            assert(full_after.live(q) && full_after.key.index(q) == i);
                        }
                    };
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) implies {
                        &&& full_after.vacated.contains_key(i)
                        &&& (full_after.key.vacant)(i, full_after.vacant[i], full_after.vacated[i].seen)
                        &&& full_after.consumed - full_after.key.slots() <= full_after.vacated[i].ticket < full_after.consumed
                        &&& full_after.vacated[i].ticket % full_after.key.slots() == i as int
                        &&& full_after.vacated[i].ticket < full_after.key.first ==> full_after.vacated[i].seen == full_after.key.initial
                        &&& seen_at(full_after.all_points()[i], full_after.vacated[i].seen, full_after.empties[i])
                        &&& full_after.vacated[i].seen.contains(full_after.all_points()[i].hist().thread_view(full_after.empties[i]))
                        &&& full_after.messages[i] is None
                    } by {
                        assert(full_before.vacant.contains_key(i));
                        full_before.slot_words(i);
                    };
                };
                assert(full_after.valid());
            },
        }
    }

    /// Gives the lent record back unchanged under either active or delegated-LINK validity.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn give_back_with_link(
        tracked &mut self,
        tracked reader: &mut GhostVar<Reader<R, E>>,
        link_point: Option<AtomicPointsTo<V>>,
        tracked record: R,
    )
        requires
            old(self).valid_with_link(link_point),
            old(self).loaned_word.is_none(),
            old(reader).id() == old(self).key.reader,
            old(reader)@.hold == Hold::Loaned,
            Some(record) == old(reader)@.lent,
            link_point.is_some() ==> old(reader)@.consumed < old(self).frozen.unwrap(),
        ensures
            final(self).reader@.taken == old(self).reader@.taken,
            final(self).instance == old(self).instance,
            final(self).valid_with_link(link_point),
            final(self).loaned_word.is_none(),
            final(self).key == old(self).key,
            final(self).consumed == old(self).consumed,
            final(self).end == old(self).end,
            final(self).frozen == old(self).frozen,
            final(self).link_view == old(self).link_view,
            final(self).vacated == old(self).vacated,
            final(self).links == old(self).links,
            final(self).vacant == old(self).vacant,
            final(self).points == old(self).points,
            final(self).empties == old(self).empties,
            final(self).messages == old(self).messages,
            final(self).floor == old(self).floor,
            final(self).records == old(self).records.insert(old(self).consumed, record),
            old(self).marks.contains_key(old(self).consumed),
            final(self).marks.dom() == old(self).marks.dom(),
            forall |p: int| old(self).marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == old(self).marks[p].id(),
            forall |p: int| old(self).marks.contains_key(p) && p != old(self).consumed ==>
                #[trigger] final(self).marks[p] == old(self).marks[p],
            final(self).state(old(self).consumed) == PosState::Published,
            final(self).stamp(old(self).consumed) == old(self).stamp(old(self).consumed),
            final(self).reader@ == (Reader { consumed: old(self).consumed, floor: old(self).floor, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (Reader { consumed: old(self).consumed, floor: old(self).floor, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(self).marks[old(self).consumed]@.seen == old(self).marks[old(self).consumed]@.seen,
            final(self).marks[old(self).consumed]@.granted == old(self).marks[old(self).consumed]@.granted,
    {
        match link_point {
            None => {
                self.reader.agree(reader);
                assert(old(self).marks.contains_key(old(self).consumed));
                self.give_back(reader, record);
            },
            Some(_) => {
                let ghost full_before = old(self).with_link_word(link_point);
                assert(full_before.valid());
                self.reader.agree(reader);
                let ghost position = self.consumed;
                let ghost slot = self.key.index(position);
                assert(full_before.marks.contains_key(position) && full_before.state(position) is Loaned);
                assert((full_before.key.records)(slot, record, full_before.points[slot], full_before.message(position).unwrap()));
                let tracked mut auth = self.marks.tracked_remove(position);
                let tracked mut var = self.shelved.tracked_remove(position);
                let ghost mark = auth@;
                auth.update(&mut var, Mark { state: PosState::Published, ..mark });
                self.marks.tracked_insert(position, auth);
                self.shelved.tracked_insert(position, var);
                self.records.tracked_insert(position, record);
                self.reader.update(reader, Reader { consumed: position, floor: self.floor, hold: Hold::Free, taken: None::<E>, lent: None });
                let ghost full_after = self.with_link_word(link_point);
                assert(full_after.points =~= full_before.points);
                assert forall |p: int| #[trigger] full_after.marks.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                    assert(full_before.marks.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                };
                assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                    assert(full_before.tickets.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                };
                assert forall |p: int| #[trigger] full_after.marks.contains_key(p) implies {
                    &&& full_before.marks.contains_key(p)
                    &&& full_after.marks[p]@.first == full_after.key.first
                    &&& full_after.marks[p]@.position == p
                    &&& (full_after.state(p) is Retired <==> p < full_after.consumed)
                    &&& (full_after.shelved.contains_key(p) <==> full_after.state(p).shelved())
                    &&& (full_after.state(p) is Loaned ==> p == full_after.consumed)
                    &&& (full_after.state(p) is Taken ==> p == full_after.consumed)
                } by {
                    assert(full_before.marks.contains_key(p));
                };
                assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) implies {
                    &&& full_before.tickets.contains_key(p)
                    &&& full_after.tickets[p].instance_id() == full_after.key.registry
                    &&& full_after.tickets[p].element().0 == p
                    &&& full_after.tickets[p].element().1@ == full_after.marks[p].id()
                } by {
                    assert(full_before.tickets.contains_key(p));
                };
                assert forall |p: int| #[trigger] full_after.shelved.contains_key(p) implies {
                    &&& full_after.marks.contains_key(p)
                    &&& full_after.shelved[p].id() == full_after.marks[p].id()
                    &&& full_after.shelved[p]@ == full_after.marks[p]@
                } by {
                    if p != position {
                        assert(full_before.shelved.contains_key(p));
                    }
                };
                assert(full_after.reader@.hold == full_after.hold());
                assert(full_after.links_consistent()) by {
                    if let Some(link) = full_after.frozen {
                        assert(full_before.marks.contains_key(link));
                        assert(link != position);
                    }
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.live(p) implies
                        (full_after.frozen == Some(p) || !full_after.state(p).at_link()) by {
                        assert(full_before.marks.contains_key(p));
                    };
                };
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
                        }
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) <==>
                        (full_after.marks.contains_key(p) && full_after.state(p) is Linked) by {
                        assert(full_before.links.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Linked));
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) implies
                        (full_after.key.link_records)(full_after.key.index(p), full_after.links[p],
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap()) by {
                        assert(full_before.links.contains_key(p));
                    };
                };
                assert(full_after.words_valid());
                assert(full_after.vacancies_valid()) by {
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) <==> (i < full_after.key.slots() && !full_after.occupied(i)) by {
                        assert(full_before.vacant.contains_key(i) <==> (i < full_before.key.slots() && !full_before.occupied(i)));
                        if full_after.occupied(i) {
                            let q = choose |q: int| full_after.live(q) && #[trigger] full_after.key.index(q) == i;
                            assert(full_before.live(q) && full_before.key.index(q) == i);
                        }
                        if full_before.occupied(i) {
                            let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == i;
                            assert(full_after.live(q) && full_after.key.index(q) == i);
                        }
                    };
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) implies {
                        &&& full_after.vacated.contains_key(i)
                        &&& (full_after.key.vacant)(i, full_after.vacant[i], full_after.vacated[i].seen)
                        &&& full_after.consumed - full_after.key.slots() <= full_after.vacated[i].ticket < full_after.consumed
                        &&& full_after.vacated[i].ticket % full_after.key.slots() == i as int
                        &&& full_after.vacated[i].ticket < full_after.key.first ==> full_after.vacated[i].seen == full_after.key.initial
                        &&& seen_at(full_after.all_points()[i], full_after.vacated[i].seen, full_after.empties[i])
                        &&& full_after.vacated[i].seen.contains(full_after.all_points()[i].hist().thread_view(full_after.empties[i]))
                        &&& full_after.messages[i] is None
                    } by {
                        assert(full_before.vacant.contains_key(i));
                        full_before.slot_words(i);
                    };
                };
            },
        }
    }

    /// Publishes a new record at the taken position under either active or delegated-LINK validity.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn republish_with_link(
        tracked &mut self,
        before: Life<R, E, V>,
        link_point: Option<AtomicPointsTo<V>>,
        tracked reader: &mut GhostVar<Reader<R, E>>,
        tracked record: R,
        tracked point: AtomicPointsTo<V>,
        word: V,
        store: StoreData,
        start: ThreadView,
        after: ThreadView,
    )
        requires
            before.valid_with_link(link_point),
            before.loaned_word.is_none(),
            old(self).without_word(before, before.key.index(before.consumed)),
            old(reader).id() == before.key.reader,
            old(reader)@.hold == Hold::Taken,
            link_point.is_some() ==> old(reader)@.consumed < before.frozen.unwrap(),
            start.contains(old(reader)@.floor),
            (before.key.full)(word),
            store.order == Ordering::Release,
            store_release(
                before.with_link_word(link_point).points[before.key.index(old(reader)@.consumed)],
                point, start, after, word, store.timestamp, store.message_view,
            ),
            (before.key.records)(before.key.index(old(reader)@.consumed), record, point,
                FrontMessage { stamp: store.timestamp, word, message: store.message_view }),
        ensures
            final(self).reader@.taken == None,
            final(self).instance == before.instance,
            final(self).valid_with_link(link_point),
            final(self).loaned_word.is_none(),
            final(self).key == before.key,
            final(self).consumed == before.consumed,
            final(self).end == before.end,
            final(self).frozen == before.frozen,
            final(self).link_view == before.link_view,
            final(self).vacated == before.vacated,
            final(self).links == before.links,
            final(self).vacant == before.vacant,
            final(self).empties == before.empties,
            final(self).floor == after,
            final(self).records == before.records.insert(before.consumed, record),
            final(self).points == before.points.insert(before.key.index(before.consumed), point),
            final(self).messages == before.messages.insert(before.key.index(before.consumed),
                Some(FrontMessage { stamp: store.timestamp, word, message: store.message_view })),
            before.marks.contains_key(before.consumed),
            final(self).marks.dom() == before.marks.dom(),
            forall |p: int| before.marks.contains_key(p) ==> #[trigger] final(self).marks[p].id() == before.marks[p].id(),
            forall |p: int| before.marks.contains_key(p) && p != before.consumed ==>
                #[trigger] final(self).marks[p] == before.marks[p],
            final(self).state(before.consumed) == PosState::Published,
            final(self).stamp(before.consumed) == store.timestamp,
            final(self).reader@ == (Reader { consumed: before.consumed, floor: after, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (Reader { consumed: before.consumed, floor: after, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            final(self).marks[before.consumed]@.seen == before.marks[before.consumed]@.seen,
            final(self).marks[before.consumed]@.granted == before.marks[before.consumed]@.granted,
    {
        match link_point {
            None => {
                self.reader.agree(reader);
                assert(before.marks.contains_key(before.consumed));
                self.republish(before, reader, record, point, word, store, start, after);
            },
            Some(_) => {
                let ghost full_before = before.with_link_word(link_point);
                assert(full_before.valid());
                self.reader.agree(reader);
                let ghost position = self.consumed;
                let ghost slot = self.key.index(position);
                let ghost link_pos = before.frozen.unwrap();
                let ghost link_slot = self.key.index(link_pos);
                self.key.index_is_mod(position);
                assert(slot < self.key.slots());
                assert(full_before.live(position) && full_before.live(link_pos));
                if slot == link_slot {
                    full_before.key.same_slot_same_position(position, link_pos);
                }
                assert(slot != link_slot);
                assert(full_before.marks.contains_key(position) && full_before.state(position) is Taken);
                full_before.slot_words(slot);
                assert(full_before.messages[slot] == None::<FrontMessage<V>>);
                full_before.points[slot].get_timestamp_monotonic(start, self.floor);
                release_into_empty(full_before.points[slot], point, self.empties[slot],
                    self.key.empty, start, after, word, store);
                full_before.points[slot].preserves_prefix(point, self.empties[slot], self.floor,
                    word, store.timestamp, store.message_view);
                let ghost full_msg = FrontMessage { stamp: store.timestamp, word, message: store.message_view };
                let tracked mut auth = self.marks.tracked_remove(position);
                let tracked mut var = self.shelved.tracked_remove(position);
                let ghost mark = auth@;
                auth.update(&mut var, Mark { state: PosState::Published, stamp: store.timestamp, ..mark });
                self.marks.tracked_insert(position, auth);
                self.shelved.tracked_insert(position, var);
                self.records.tracked_insert(position, record);
                self.points.tracked_insert(slot, point);
                self.messages = self.messages.insert(slot, Some(full_msg));
                self.floor = after;
                self.reader.update(reader, Reader { consumed: position, floor: after, hold: Hold::Free, taken: None::<E>, lent: None });
                let ghost full_after = self.with_link_word(link_point);
                assert(full_after.points =~= full_before.points.insert(slot, point));
                assert forall |i: usize| i < self.key.slots() implies {
                    &&& seen_at(#[trigger] full_after.points[i], after, self.empties[i])
                    &&& after.contains(full_after.points[i].hist().thread_view(self.empties[i]))
                    &&& full_after.points[i].covers_messages(self.empties[i], after)
                    &&& after.contains(self.vacated[i].seen)
                } by {
                    full_before.slot_words(i);
                    ThreadView::contains_strict_contains(after, start);
                    ThreadView::contains_trans(after, start, before.floor);
                    ThreadView::contains_trans(after, before.floor, full_before.points[i].hist().thread_view(self.empties[i]));
                    ThreadView::contains_trans(after, before.floor, self.vacated[i].seen);
                    full_after.points[i].covers_later(self.empties[i], before.floor, after);
                    if i == slot {
                        assert(point.hist().get(self.empties[slot]) == full_before.points[slot].hist().get(self.empties[slot]));
                        point.get_timestamp_loc(full_before.points[slot], before.floor);
                        point.get_timestamp_monotonic(after, before.floor);
                    } else {
                        full_before.points[i].get_timestamp_monotonic(after, before.floor);
                    }
                };
                assert forall |p: int| #[trigger] full_after.marks.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                    assert(full_before.marks.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                };
                assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) <==> full_after.key.first <= p < full_after.end by {
                    assert(full_before.tickets.contains_key(p) <==> full_before.key.first <= p < full_before.end);
                };
                assert forall |p: int| #[trigger] full_after.marks.contains_key(p) implies {
                    &&& full_before.marks.contains_key(p)
                    &&& full_after.marks[p]@.first == full_after.key.first
                    &&& full_after.marks[p]@.position == p
                    &&& (full_after.state(p) is Retired <==> p < full_after.consumed)
                    &&& (full_after.shelved.contains_key(p) <==> full_after.state(p).shelved())
                    &&& (full_after.state(p) is Loaned ==> p == full_after.consumed)
                    &&& (full_after.state(p) is Taken ==> p == full_after.consumed)
                } by {
                    assert(full_before.marks.contains_key(p));
                };
                assert forall |p: int| #[trigger] full_after.tickets.contains_key(p) implies {
                    &&& full_before.tickets.contains_key(p)
                    &&& full_after.tickets[p].instance_id() == full_after.key.registry
                    &&& full_after.tickets[p].element().0 == p
                    &&& full_after.tickets[p].element().1@ == full_after.marks[p].id()
                } by {
                    assert(full_before.tickets.contains_key(p));
                };
                assert forall |p: int| #[trigger] full_after.shelved.contains_key(p) implies {
                    &&& full_after.marks.contains_key(p)
                    &&& full_after.shelved[p].id() == full_after.marks[p].id()
                    &&& full_after.shelved[p]@ == full_after.marks[p]@
                } by {
                    if p != position {
                        assert(full_before.shelved.contains_key(p));
                    }
                };
                assert(full_after.reader@.hold == full_after.hold());
                assert(full_after.links_consistent()) by {
                    if let Some(link) = full_after.frozen {
                        assert(full_before.marks.contains_key(link));
                        assert(link != position);
                    }
                    assert forall |p: int| #[trigger] full_after.marks.contains_key(p) && full_after.live(p) implies
                        (full_after.frozen == Some(p) || !full_after.state(p).at_link()) by {
                        assert(full_before.marks.contains_key(p));
                    };
                };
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
                        }
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) <==>
                        (full_after.marks.contains_key(p) && full_after.state(p) is Linked) by {
                        assert(full_before.links.contains_key(p) <==> (full_before.marks.contains_key(p) && full_before.state(p) is Linked));
                    };
                    assert forall |p: int| #[trigger] full_after.links.contains_key(p) implies
                        (full_after.key.link_records)(full_after.key.index(p), full_after.links[p],
                            full_after.all_points()[full_after.key.index(p)], full_after.message(p).unwrap()) by {
                        assert(full_before.links.contains_key(p));
                        if full_before.key.index(p) == slot {
                            full_before.key.same_slot_same_position(p, position);
                        }
                    };
                };
                assert(full_after.words_valid()) by {
                    assert(full_after.message(position).unwrap().message == store.message_view);
                    ThreadView::contains_trans(store.message_view, start, before.floor);
                    ThreadView::contains_trans(store.message_view, before.floor, before.marks[position]@.granted);
                };
                assert(full_after.vacancies_valid()) by {
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) <==> (i < full_after.key.slots() && !full_after.occupied(i)) by {
                        assert(full_before.vacant.contains_key(i) <==> (i < full_before.key.slots() && !full_before.occupied(i)));
                        if full_after.occupied(i) {
                            let q = choose |q: int| full_after.live(q) && #[trigger] full_after.key.index(q) == i;
                            assert(full_before.live(q) && full_before.key.index(q) == i);
                        }
                        if full_before.occupied(i) {
                            let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == i;
                            assert(full_after.live(q) && full_after.key.index(q) == i);
                        }
                    };
                    assert forall |i: usize| #[trigger] full_after.vacant.contains_key(i) implies {
                        &&& full_after.vacated.contains_key(i)
                        &&& (full_after.key.vacant)(i, full_after.vacant[i], full_after.vacated[i].seen)
                        &&& full_after.consumed - full_after.key.slots() <= full_after.vacated[i].ticket < full_after.consumed
                        &&& full_after.vacated[i].ticket % full_after.key.slots() == i as int
                        &&& full_after.vacated[i].ticket < full_after.key.first ==> full_after.vacated[i].seen == full_after.key.initial
                        &&& seen_at(full_after.all_points()[i], full_after.vacated[i].seen, full_after.empties[i])
                        &&& full_after.vacated[i].seen.contains(full_after.all_points()[i].hist().thread_view(full_after.empties[i]))
                        &&& full_after.messages[i] is None
                    } by {
                        assert(full_before.vacant.contains_key(i));
                        full_before.slot_words(i);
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

    /// Consumes a frozen `Life` whose delegated LINK slot is at `consumed`, returning every other
    /// slot's vacancy and word permission plus the residual retired ticket/mark authorities.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn retire_frozen_link(
        tracked self,
        tracked reader: &GhostVar<Reader<R, E>>,
        link_point: AtomicPointsTo<V>,
    ) -> (tracked out: (
        Map<usize, E>,
        Map<usize, AtomicPointsTo<V>>,
        Ghost<Map<usize, nat>>,
        RetiredLife,
    ))
        requires
            self.valid_with_link(Some(link_point)),
            self.loaned_word.is_none(),
            reader.id() == self.key.reader,
            reader@.hold == Hold::Free,
            self.frozen == Some(self.consumed),
        ensures
            ({
                let slots = self.key.slots();
                let link_slot = self.key.index(self.consumed);
                &&& forall |i: usize| #[trigger] out.0.contains_key(i) <==> (i < slots && i != link_slot)
                &&& forall |i: usize| #[trigger] out.0.contains_key(i) ==> (self.key.vacant)(i, out.0[i], self.floor)
                &&& forall |i: usize| #[trigger] out.1.contains_key(i) <==> (i < slots && i != link_slot)
                &&& forall |i: usize| #[trigger] out.2@.contains_key(i) <==> i < slots
                &&& forall |i: usize| i < slots && i != link_slot ==> {
                    &&& (#[trigger] out.1[i]).loc() == self.key.cells[i as int]
                    &&& seen_at(out.1[i], self.floor, out.2@[i])
                    &&& self.floor.contains(out.1[i].hist().thread_view(out.2@[i]))
                    &&& out.1[i].covers_messages(out.2@[i], self.floor)
                    &&& front_history(out.1[i], out.2@[i], self.key.empty, None)
                }
                &&& out.3.valid(self.key.registry, self.key.first)
                &&& out.3.frozen == self.consumed
                &&& out.3.marks == self.marks
                &&& out.3.tickets == self.tickets
                &&& out.3.next == self.next
            }),
    {
        let ghost full = self.with_link_word(Some(link_point));
        assert(full.valid());
        self.reader.agree(reader);
        let ghost position = self.consumed;
        let ghost slots = self.key.slots();
        let ghost link_slot = self.key.index(position);
        self.key.index_is_mod(position);
        assert(full.end == position + 1);
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) <==> (i < slots && i != link_slot) by {
            assert(full.vacant.contains_key(i) <==> (i < slots && !full.occupied(i)));
            if i == link_slot {
                assert(full.live(position) && full.key.index(position) == link_slot);
                assert(full.occupied(link_slot));
            } else if i < slots && full.occupied(i) {
                let q = choose |q: int| full.live(q) && #[trigger] full.key.index(q) == i;
                assert(q == position);
                assert(false);
            }
        };
        assert forall |i: usize| #[trigger] self.vacant.contains_key(i) implies (self.key.vacant)(i, self.vacant[i], self.floor) by {
            assert(full.vacant.contains_key(i));
            full.slot_words(i);
            assert(self.floor.contains(self.vacated[i].seen));
            assert((full.key.vacant)(i, full.vacant[i], full.vacated[i].seen));
        };
        assert forall |i: usize| #[trigger] self.points.contains_key(i) <==> (i < slots && i != link_slot) by {
            assert(full.points.contains_key(i) <==> i < slots);
            assert(!self.points.contains_key(link_slot));
            if i < slots && i != link_slot {
                assert(full.points.contains_key(i));
                assert(self.points.contains_key(i));
            }
        };
        assert forall |i: usize| i < slots && i != link_slot implies {
            &&& (#[trigger] self.points[i]).loc() == self.key.cells[i as int]
            &&& seen_at(self.points[i], self.floor, self.empties[i])
            &&& self.floor.contains(self.points[i].hist().thread_view(self.empties[i]))
            &&& self.points[i].covers_messages(self.empties[i], self.floor)
            &&& front_history(self.points[i], self.empties[i], self.key.empty, None)
        } by {
            full.slot_words(i);
            assert(full.vacant.contains_key(i));
            assert(full.points[i] == self.points[i]);
            assert(full.messages[i] is None);
        };
        let ghost empties = self.empties;
        let ghost first = self.key.first;
        let ghost registry = self.key.registry;
        assert(full.marks[position]@.state is Freezing);
        assert forall |p: int| first <= p < position implies #[trigger] full.marks[p]@.state is Retired by {
            assert(full.marks.contains_key(p));
        };
        let tracked Life { next, tickets, marks, vacant, points, .. } = self;
        let tracked retired = RetiredLife { first, frozen: position, next, tickets, marks };
        assert(retired.valid(registry, first)) by {
            assert forall |p: int| #[trigger] retired.marks.contains_key(p) <==> first <= p <= position by {
                assert(full.marks.contains_key(p) <==> first <= p < full.end);
            };
            assert forall |p: int| #[trigger] retired.tickets.contains_key(p) <==> first <= p <= position by {
                assert(full.tickets.contains_key(p) <==> first <= p < full.end);
            };
            assert forall |p: int| #[trigger] retired.tickets.contains_key(p) implies {
                &&& retired.tickets[p].instance_id() == registry
                &&& retired.tickets[p].element().0 == p
                &&& retired.tickets[p].element().1@ == retired.marks[p].id()
            } by {
                assert(full.tickets.contains_key(p));
            };
        };
        (vacant, points, Ghost(empties), retired)
    }
}

} // verus!
