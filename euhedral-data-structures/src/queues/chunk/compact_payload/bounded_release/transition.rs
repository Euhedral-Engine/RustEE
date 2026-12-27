// verus: proven
//! Compact slot custody before and after one physical Release.

use super::super::physical::{CompactCommit, CompactHistory, PublicationParts, records};
use super::super::{CompactLease, CompactPointer, CompactPublication, PointerSlot};
use crate::queues::consumer_reader::FrontClaim;
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::live::{
    LiveInterval, LiveParts, PhysicalWriter, WriterProgress, assemble, live_parts_valid,
    reader_matches_head, writer_matches,
};
use crate::queues::verus::bounded_physical::parked::{
    parked_front_id, parked_front_token, parked_mark_id, parked_reader, parked_well_formed,
};
use crate::queues::verus::bounded_physical::publications::{active_matches, record_released};
use crate::queues::verus::bounded_physical::{
    PhysicalKey, all_cells, distinct_slots, finish_release, frame_insert, frame_replace,
    loan_floor, loan_matches, physical_parts_valid, physical_valid, rear::reserve_writable,
};
use crate::queues::verus::bounded_spsc::{RearReservation, Window};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::growing_spsc::{
    SpscKey, SpscOptInterval, SpscParts, spsc_bounded, spsc_into_bounded,
};
use crate::queues::verus::publication_registry::{
    EnqueuedPublication, Publication, PublicationInstance, registry_empties,
};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PeekPublication, group_view_history};
use euhedral_weak_memory::invariant::pointer_publication::{PeekWriteTransition, PointerWrite};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
use std::ptr;
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues::chunk) type Key<T> = Option<SpscKey<PublicationParts<T>, (), *mut u8>>;
pub(in crate::queues::chunk) type Live<T> = SpscParts<PublicationParts<T>, (), *mut u8>;
type BoundedKeyT<T> = PhysicalKey<PublicationParts<T>, (), *mut u8>;
type BoundedLiveT<T> = LiveParts<PublicationParts<T>, (), *mut u8>;

#[verifier::reject_recursive_types(T)]
pub tracked struct CompactWrite<'a, T: CompactPointer> {
    pub(super) ghost core: &'a Core<T, PointerSlot<T>>,
    pub(super) ghost slots: Seq<PointerSlot<T>>,
    pub(super) tracked writer: PhysicalWriter,
    pub(super) tracked role: RoleRight,
    pub(super) tracked owner: ViewAt<CompactLease<T>>,
    pub(super) tracked registry: &'a PublicationInstance,
}

#[verifier::reject_recursive_types(T)]
pub tracked struct PendingWrite<'a, T> {
    tracked state: BoundedLiveT<T>,
    tracked rear: RearReservation,
    tracked writer: PhysicalWriter,
    tracked owner: ViewAt<CompactLease<T>>,
    tracked empty: Ghost<(nat, ThreadView)>,
    tracked registry: &'a PublicationInstance,
}

impl<'a, T: CompactPointer> CompactWrite<'a, T> {
    pub(super) open spec fn ready_at(self, skey: Key<T>, write: PointerWrite) -> bool {
        skey matches Some(SpscKey::Bounded(key)) && {
        let index = key.index(self.writer@.end);
        &&& key.window.matches_core(self.core)
        &&& key.registry == Some(self.registry.id())
        &&& self.writer.id() == key.writer
        &&& !self.writer@.reserved
        &&& self.role.matches(&self.core.role_fields().producer_flag())
        &&& write.2.contains(self.role.required_view())
        &&& write.2.contains(self.writer@.seen)
        &&& write.2.contains(key.initial)
        &&& write.2 == self.owner.thread_view()
        &&& write.2.contains(self.owner.value().initialized_at())
        &&& write.1 == self.owner.value().pointer()
        &&& write.1.addr() != 0 && write.1.addr() != crate::queues::queue_utils::LINK_ADDRESS
        &&& 2 * self.writer@.end < self.writer@.tickets.positions().epoch
        &&& index < self.slots.len()
        &&& write.0 == key.window.cells[index as int]
        &&& write.0 == self.slots[index as int].ptr.loc()
        &&& key.payload == crate::queues::chunk::compact_allocation::compact_payload_word()
        &&& key.vacancy == ptr::null_mut::<u8>()
        &&& key.records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>|
            records(self.slots, i, right, point, message))
        }
    }

    pub(super) open spec fn completion_at(
        self, skey: Key<T>, write: PointerWrite, publication: PeekPublication, result: (RoleRight, PhysicalWriter, Ghost<CompactCommit<T>>, EnqueuedPublication<PublicationParts<T>, *mut u8>), after: ThreadView,
    ) -> bool {
        skey matches Some(SpscKey::Bounded(key)) && {
        let (role, writer, receipt, enqueued) = result;
        &&& role == self.role
        &&& writer.id() == self.writer.id()
        &&& writer@ == (WriterProgress { end: self.writer@.end + 1, seen: after, ..self.writer@ })
        &&& receipt@.appends(self.slots, key.index(self.writer@.end), self.owner.value().value(), write.2, after)
        &&& receipt@.history().message.word == write.1
        &&& receipt@.history().message.word == publication.value()
        &&& receipt@.history().release == publication.receipt()
        &&& Some(enqueued.registry()) == key.registry
        &&& enqueued.record() == (Publication {
            ticket: self.writer@.end, cell: write.0, message: receipt@.history().message,
            payload: receipt@.payload,
        })
        &&& after.contains(write.2)
        }
    }


    pub(super) proof fn prove_ready(self, key: Key<T>, write: PointerWrite)
        requires self.ready_at(key, write),
        ensures self.ready(key, write),
    {}

    pub(super) proof fn project_completion(
        self, key: Key<T>, write: PointerWrite, publication: PeekPublication,
        result: (RoleRight, PhysicalWriter, Ghost<CompactCommit<T>>, EnqueuedPublication<PublicationParts<T>, *mut u8>), after: ThreadView,
    )
        requires self.completed(key, write, publication, result, after),
        ensures self.completion_at(key, write, publication, result, after),
    {}
}

impl<'a, T: CompactPointer> PeekWriteTransition<Key<T>, Live<T>, SpscOptInterval> for CompactWrite<'a, T> {
    type Pending = PendingWrite<'a, T>;
    type Completed = (RoleRight, PhysicalWriter, Ghost<CompactCommit<T>>, EnqueuedPublication<PublicationParts<T>, *mut u8>);

    closed spec fn ready(self, key: Key<T>, write: PointerWrite) -> bool {
        self.ready_at(key, write)
    }

    closed spec fn holds_point(
        self, skey: Key<T>, write: PointerWrite, point: AtomicPointsTo<*mut u8>, pending: PendingWrite<'a, T>,
    ) -> bool {
        skey matches Some(SpscKey::Bounded(key)) && {
        let (parts, (authority, (parked, journal))) = pending.state;
        let window = Window::from_parts(parts.0);
        let index = key.index(self.writer@.end);
        &&& pending.writer == self.writer && pending.owner == self.owner
        &&& self.writer@.pending_refresh.is_none()
        &&& authority.id() == key.writer && authority@ == self.writer@
        &&& self.writer@.initial == key.initial && self.writer@.park_token.is_none()
        &&& window.end() == self.writer@.end && window.tickets == self.writer@.tickets
        &&& window.tickets.visible(self.writer@.seen)
        &&& self.writer@.seen.contains(self.writer@.floor.seen)
        &&& window.tickets.positions().epoch == self.writer@.floor.position + 2 * key.window.capacity
        &&& crate::queues::verus::bounded_reuse_view::covers_head_message(window.head, self.writer@.floor)
        &&& window.reservation() == Some(window.end())
        &&& pending.rear.matches(key.window, window.end()) && pending.rear.role() == self.role
        &&& point.loc() == write.0
        &&& sees_latest(point, write.2, pending.empty@.0)
        &&& !parts.1.0.contains_key(index) && !parts.1.1.1.1.contains_key(index)
        &&& parts.1.1.1.0.0.id() == key.reader
        &&& forall |j: usize| #[trigger] parts.1.1.0@.contains_key(j)
            ==> self.writer@.seen.contains(parts.1.1.0@[j].1.message)
                || parts.1.1.1.0.0@.seen.contains(parts.1.1.0@[j].1.message)
        &&& reader_matches_head(window, parts.1.1.1.0.0@)
        &&& pending.registry == self.registry
        &&& key.registry == Some(pending.registry.id())
        &&& active_matches(key, window, parts.1.1.0@, journal, self.registry.id())
        &&& loan_matches(key, window, parts.1.0.insert(index, (point, pending.empty)), parts.1.1.1.0.1@)
        &&& parts.1.1.1.0.0@.loan_floor == loan_floor(parts.1.1.1.0.1@)
        &&& (parts.1.1.1.0.1@ matches Some((front, _)) ==> front != index)
        &&& physical_valid(key, window, all_cells(parts.1.0, parts.1.1.1.0.1@).insert(index, (point, pending.empty)),
            parts.1.1.0@, parts.1.1.1.0.0@, parts.1.1.1.1)
        &&& parked_well_formed(parked) && parked_mark_id(parked) == key.parking
        &&& parked_front_id(parked) == key.front_park
        &&& parked_front_token(parked).is_some() == window.parked_claim
        &&& (parked_front_token(parked) matches Some((pv, (t, fc))) ==> {
            let idx = key.index(window.first() - 1);
            &&& t == window.first() - 1
            &&& idx != index
            &&& parts.1.0.contains_key(idx)
            &&& parts.1.1.1.0.0@.seen.contains(pv)
            &&& window.claim matches Some(c)
            &&& fc == FrontClaim {
                slot: c.loc,
                stamp: c.stamp,
                history: (key.claim_history)(parts.1.0[idx].0),
            }
        })
        &&& parked_reader(parked).is_some() == parts.1.1.1.0.0@.parked
        &&& (parked_reader(parked) matches Some(reader) ==> reader.id() == key.reader
            && reader@ == parts.1.1.1.0.0@ && !reader@.claimed() && !reader@.taken && !reader@.front_parked)
        &&& forall |t: int, v: ThreadView| #[trigger] registry_empties(journal.0).contains((t, v)) ==> {
            let idx = key.index(t);
            &&& t <= window.end()
            &&& (t == window.end() ==> {
                let c = all_cells(parts.1.0, parts.1.1.1.0.1@).insert(index, (point, pending.empty))[idx];
                c.0.get_timestamp(v) matches Some(s) && s <= c.1@.0
            })
        }
        &&& parts.1.1.1.0.0@.republished ==> {
            let ridx = key.index(parts.1.1.1.0.0@.ticket);
            let cell = all_cells(parts.1.0, parts.1.1.1.0.1@).insert(index, (point, pending.empty))[ridx];
            &&& parts.1.1.0@.contains_key(ridx)
            &&& cell.0.get_timestamp(parts.1.1.1.0.0@.seen) matches Some(s)
                && parts.1.1.0@[ridx].1.stamp <= s
        }
        }
    }

    closed spec fn completed(
        self, key: Key<T>, write: PointerWrite, publication: PeekPublication, result: Self::Completed, after: ThreadView,
    ) -> bool {
        self.completion_at(key, write, publication, result, after)
    }

    proof fn prepare(tracked self, skey: Key<T>, write: PointerWrite, tracked spsc: Live<T>)
        -> (tracked out: (AtomicPointsTo<*mut u8>, PendingWrite<'a, T>))
    {
        let ghost key = match skey { Some(SpscKey::Bounded(k)) => k, _ => arbitrary() };
        let tracked state = spsc_into_bounded(spsc, skey.unwrap());
        live_parts_valid(key, state);
        physical_parts_valid(key, state.0);
        state.1.0.agree(&self.writer);
        let ghost progress = self.writer@;
        assert(progress.pending_refresh.is_none());
        let ghost i = key.index(progress.end);
        let tracked (parts, (authority, (parked, journal))) = state;
        let tracked (parts, rear) = reserve_writable(self.core, key, parts, progress.floor, write.2, self.role);
        physical_parts_valid(key, parts);
        let tracked (words, (mut cells, (publication, ((consumer, Ghost(loan)), mut vacant)))) = parts;
        let ghost window = Window::from_parts(words);
        if let Some((front, _)) = loan {
            distinct_slots(key, window.first() - 1, window.end());
            assert(front != i);
        }
        if window.parked_claim {
            distinct_slots(key, window.first() - 1, window.end());
            assert(key.index(window.first() - 1) != i);
        }
        let tracked (point, empty) = cells.tracked_remove(i);
        let tracked _vacancy = vacant.tracked_remove(i);
        assert(parts.1.0 == cells.insert(i, (point, empty)));
        frame_insert(cells, loan, i, (point, empty));
        assert(parts.1.1.1.1 == vacant.insert(i, ()));
        let tracked pending = PendingWrite {
            state: ((words, (cells, (publication, ((consumer, Ghost(loan)), vacant)))), (authority, (parked, journal))),
            rear, writer: self.writer, owner: self.owner, empty, registry: self.registry,
        };
        (point, pending)
    }

    proof fn finish(
        request: Self, skey: Key<T>, write: PointerWrite, prior: AtomicPointsTo<*mut u8>, after: ThreadView,
        tracked point: AtomicPointsTo<*mut u8>, tracked publication: PeekPublication, tracked pending: PendingWrite<'a, T>,
    ) -> (tracked out: (Live<T>, Self::Completed))
    {
        let ghost key = match skey { Some(SpscKey::Bounded(k)) => k, _ => arbitrary() };
        let tracked PendingWrite { state, rear, mut writer, owner, empty, registry } = pending;
        let tracked (parts, (mut authority, (parked, journal))) = state;
        let tracked (words, (mut cells, (publications, ((consumer, Ghost(loan)), vacant)))) = parts;
        let ghost progress = writer@;
        let ghost i = key.index(progress.end);
        publication.recorded_message(point);
        let tracked published = CompactPublication { lease: owner, write: publication };
        let ghost store = published.receipt();
        let ghost message = FrontMessage { stamp: store.timestamp, word: write.1, message: store.message_view };
        let tracked recorded = published.pack_recorded(request.slots, i, point);
        let ghost receipt = CompactCommit {
            history: CompactHistory {
                message, before: prior, after: point, empty: empty@.0, seen_before: write.2, release: store,
            },
            payload: recorded,
        };
        receipt.bind_record(request.slots, i);
        request.slots[i as int].bounded_word_is_tag();
        let ghost prior_cells = cells.insert(i, (prior, empty));
        frame_replace(cells, loan, i, (prior, empty), (point, empty));
        cells.tracked_insert(i, (point, empty));
        assert(cells[i] == (point, empty));
        assert(cells.insert(i, (prior, empty)) =~= prior_cells);
        assert(all_cells(cells, loan).insert(i, (prior, empty)) == all_cells(prior_cells, loan));
        assert(physical_valid(key, Window::from_parts(words), all_cells(prior_cells, loan),
            publications@, consumer@, vacant));
        let tracked parts = (words, (cells, (publications, ((consumer, Ghost(loan)), vacant))));
        let ghost prior_parts = parts;
        let tracked (next, role) = finish_release(key, parts, rear, recorded,
            prior, write.1, store, write.2, after);
        let ghost record = Publication { ticket: progress.end, cell: write.0, message, payload: receipt.payload };
        assert forall |v: ThreadView| #[trigger] registry_empties(journal.0).contains((progress.end, v)) implies
            !v.contains(message.message) by {
            let c = all_cells(cells, loan).insert(i, (prior, empty))[i];
            assert(c == (prior, empty));
            assert(prior.get_timestamp(v) matches Some(s) && s <= empty@.0);
            point.get_timestamp_loc(prior, v);
            assert(empty@.0 < store.timestamp);
            if v.contains(message.message) {
                point.get_timestamp_monotonic(v, message.message);
                assert(store.timestamp <= prior.get_timestamp(v).unwrap());
                assert(false);
            }
        };
        let tracked (journal, enqueued) = record_released(key, prior_parts, next, journal, registry,
            key.registry.unwrap(), record);
        assert forall |t: int, v: ThreadView| #[trigger] registry_empties(journal.0).contains((t, v)) implies
            t < Window::from_parts(next.0).end() by {
            assert(t <= progress.end);
            assert(Window::from_parts(next.0).end() == progress.end + 1);
        };
        if next.1.1.1.0.0@.republished {
            let ghost ridx = key.index(next.1.1.1.0.0@.ticket);
            distinct_slots(key, next.1.1.1.0.0@.ticket, progress.end);
            assert(ridx != i);
            assert(all_cells(next.1.0, next.1.1.1.0.1@)[ridx] == all_cells(prior_cells, loan)[ridx]);
            assert(next.1.1.0@[ridx] == publications@[ridx]);
        }
        physical_parts_valid(key, next);
        progress.tickets.tail_word().get_timestamp_monotonic(after, progress.seen);
        progress.tickets.epoch_word().get_timestamp_monotonic(after, progress.seen);
        authority.update(&mut writer, WriterProgress { end: progress.end + 1, seen: after, ..progress });
        assert(writer_matches(Window::from_parts(next.0), key.window.capacity, writer@));
        assert(after.contains(write.2));
        assert forall |j: usize| #[trigger] next.1.1.0@.contains_key(j)
            implies writer@.seen.contains(next.1.1.0@[j].1.message)
                || next.1.1.1.0.0@.seen.contains(next.1.1.0@[j].1.message) by {
            if j != i {
                assert(publications@.contains_key(j));
                if progress.seen.contains(publications@[j].1.message) {
                    ThreadView::contains_trans(write.2, progress.seen, publications@[j].1.message);
                    ThreadView::contains_trans(after, write.2, publications@[j].1.message);
                }
            }
        }
        (spsc_bounded(key, assemble(key, next, authority, parked, journal)), (role, writer, Ghost(receipt), enqueued))
    }
}

} // verus!
