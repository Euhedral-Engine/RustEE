// verus: proven
//! A shared tail update grants every position of the successful reservation inside the same opening.

use super::custody::{ChunkGenerations, SlotGrant};
use super::observations::{self, ReadLog, TailRead};
use super::{MpQueueWords, TailReservation};
use crate::queues::chunk::front_selection::{FrontWord, Marker};
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::queue_utils::{INCREMENT, RESIZING};
use crate::queues::sp_access::verus::{MpEpochHistory, MpTailHistory, TicketEvidence};
use crate::queues::verus::growing_physical::life::{Life, LifeKey};
use crate::queues::verus::growing_physical::parts::{LifeContext, LifeParts, SharedLife};
use crate::queues::verus::growing_physical::shares::{Guarded, guarded_key, remaining};
use crate::queues::verus::growing_physical::tickets::{TicketInstance, TicketNext};
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents, sees_latest};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, UpdateData, group_view_history, load_relaxed, update_success,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::sync::atomic::Ordering;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;
use vstd::tokens::ValueToken;
use vstd::wrapping::i64_specs::wrapping_add;
use vstd::wrapping::i64_specs::wrapping_sub;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Record<T, S> = Guarded<<S as FrontWord>::Record, ChunkLease<T, S>>;
type Vacancy<T, S> = Guarded<<S as FrontWord>::Vacancy, ChunkLease<T, S>>;
type Key<S> = LifeKey<<S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>>;
pub(in crate::queues) type Slots<T, S> = Life<Record<T, S>, Vacancy<T, S>, Marker<S>>;
type Cursor<T, S> = (AtomicPointsTo<i64>, (Ghost<MpTailHistory>, Ghost<ChunkGenerations<T, S>>));
type Snapshot<T, S> = (Slots<T, S>, Cursor<T, S>);
pub(in crate::queues) type Witness<T, S> = Option<GhostVar<Snapshot<T, S>>>;
type Authority<T, S> = Option<GhostVarAuth<Snapshot<T, S>>>;
pub(in crate::queues) type Sample = (TailRead, Ghost<TicketEvidence>, Ghost<LoadData>);
type Words<T, S> = (AtomicPointsTo<i64>, AtomicPointsTo<*mut Chunk<T, S>>);
pub(in crate::queues) type Protocol<T, S> = ((Cursor<T, S>, Authority<T, S>), (Words<T, S>, ReadLog));
type Context<T, S> = LifeContext<Record<T, S>, Vacancy<T, S>, Marker<S>, Protocol<T, S>>;
type State<T, S> = (LifeParts<Record<T, S>, Vacancy<T, S>, Marker<S>>, Protocol<T, S>);
pub(in crate::queues) type Shared<T, S> = ObjectiveInvariant<Context<T, S>, State<T, S>, SharedLife>;
pub(in crate::queues) type Grant<T, S> = (SlotGrant<ChunkLease<T, S>>, <S as FrontWord>::Vacancy);
pub(in crate::queues) type Batch<T, S> = (TailReservation, Map<int, Grant<T, S>>);

/// A fixed generation and credit window. Each contender independently samples its three words.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct Window<T, S: SlotStorage<T>> {
    pub words: MpQueueWords,
    pub first_stamp: nat,
    pub epoch: AtomicPointsTo<i64>,
    pub epochs: MpEpochHistory,
    pub reads: TicketInstance,
    pub limit: int,
    pub generation: nat,
    pub chunk: AtomicPointsTo<*mut Chunk<T, S>>,
    pub owner: Ghost<ChunkLease<T, S>>,
    pub key: Key<S>,
    pub id: Loc,
    pub instance: TicketInstance,
    pub base: ThreadView,
    pub pointer: *mut Chunk<T, S>,
    /// A cursor observer records the exact CAS without serializing later slot publications.
    pub cursor_only: bool,
}

impl<T, S: SlotStorage<T>> Window<T, S> {
    pub(in crate::queues) open spec fn active(self) -> bool {
        let slots = self.owner@.chunk_value().slot_values();
        &&& self.words.epoch() == self.epoch.loc()
        &&& self.epochs.valid(self.epoch)
        &&& self.epochs.positions()[self.epochs.tip()] == self.limit
        &&& self.limit % 2 == 0
        &&& 0 < self.limit - 2 * self.key.first <= self.words.window() < TICKET_PERIOD
        &&& self.limit <= 2 * (self.key.first + self.key.slots())
        &&& sees_latest(self.epoch, self.base, self.epochs.tip())
        &&& sees_latest(self.chunk, self.base, self.generation)
        &&& self.chunk.hist().get_value(self.generation) == Some(self.pointer)
        &&& self.key.slots() == slots.len()
        &&& forall |i: int| 0 <= i < slots.len() ==> #[trigger] self.key.cells[i] == S::physical_cell(slots[i])
    }

    pub(in crate::queues) open spec fn tail_read(self, read: TailRead) -> bool {
        let (tail, position) = read.1@;
        &&& observations::issued(read, self.reads)
        &&& self.words.tail() == tail.observation().word
        &&& tail.observation().ticket & RESIZING == 0
        &&& represents(tail.observation().ticket, position)
        &&& position % 2 == 0 && 2 * self.key.first <= position <= self.limit
        &&& tail.observation().seen.contains(tail.observation().message)
        &&& tail.observation().seen.contains(self.base)
        &&& tail.observation().seen.contains(self.key.initial)
    }

    pub(in crate::queues) open spec fn ready(self, sample: Sample, seen: ThreadView) -> bool {
        let (tail, position) = sample.0.1@;
        let credit = sample.1@;
        let sampled = credit.observation().seen;
        &&& self.active()
        &&& self.tail_read(sample.0)
        &&& credit.recorded(self.epoch, seen)
        &&& credit.observation().stamp == self.epochs.tip()
        &&& represents(credit.observation().ticket, self.limit)
        &&& position < self.limit <==> tail.observation().ticket != credit.observation().ticket
        &&& sampled.contains(tail.observation().seen)
        &&& sampled.contains(self.base) && sampled.contains(self.key.initial)
        &&& sample.2@.timestamp == self.generation
        &&& load_relaxed(self.chunk, sampled, seen, self.pointer, sample.2@.timestamp, sample.2@.message_view)
        &&& self.chunk.get_timestamp(sampled) matches Some(floor) ==> floor <= self.generation
    }

    pub(in crate::queues) open spec fn attempt<const SINGLE: bool>(
        self, sample: Sample, current: i64, wanted: i64, count: i64,
    ) -> bool {
        &&& current == sample.0.1@.0.observation().ticket
        &&& current != sample.1@.observation().ticket
        &&& 0 < wanted && wanted % 2 == 0
        &&& if SINGLE { wanted == INCREMENT && count == INCREMENT } else {
            let room = wrapping_sub(sample.1@.observation().ticket, current);
            0 < room && count == if wanted < room { wanted } else { room }
        }
    }

    pub(in crate::queues) open spec fn holds(self, live: Slots<T, S>, cursor: Cursor<T, S>) -> bool {
        let (tail, (progress, ledger)) = cursor;
        let progress = progress@;
        &&& tail.loc() == self.words.tail()
        &&& progress.valid(tail)
        &&& tail.get_timestamp(self.base) matches Some(floor) && self.first_stamp <= floor
        &&& forall |at: nat| self.first_stamp <= at && #[trigger] progress.positions().contains_key(at) ==> {
            &&& 2 * self.key.first <= progress.positions()[at] <= self.limit
            &&& progress.positions()[at] % 2 == 0
            &&& tail.hist().value(at) & RESIZING == 0
        }
        &&& progress.positions()[progress.tip()] == 2 * live.end <= self.limit
        &&& live.frozen.is_none()
        &&& ledger@.valid(self.chunk, tail) && ledger@.tip() == progress.tip()
        &&& ledger@.tail() == tail.loc() && self.base.contains(ledger@.base())
        &&& ledger@.knows(self.generation) && ledger@.identity(self.generation) == self.owner@
        &&& ledger@.generation_at(ledger@.tip()) == self.generation
    }

    pub(in crate::queues) open spec fn context(self, observer: Option<Loc>) -> Context<T, S> {
        (guarded_key(self.key, self.owner@, self.id), self.instance,
            |live: Slots<T, S>, state: Protocol<T, S>| {
                let ((cursor, auth), (words, receipts)) = state;
                &&& self.holds(live, cursor)
                &&& words == (self.epoch, self.chunk)
                &&& observations::recorded(receipts, self.reads, cursor.0, cursor.1.0@)
                &&& auth.is_some() == observer.is_some()
                &&& auth matches Some(a) ==> a.id() == observer.unwrap()
                    && a@.1 == cursor && (!self.cursor_only ==> a@.0 == live)
            })
    }

    /// A caller retaining a witness can establish an exact serial schedule. Shared callers use None.
    pub(in crate::queues) proof fn start(
        self, tracked life: Slots<T, S>, tracked tail: AtomicPointsTo<i64>, tracked progress: MpTailHistory,
        tracked ledger: ChunkGenerations<T, S>, tracked words: Words<T, S>, tracked next: TicketNext, serial: bool,
    ) -> (tracked out: (Shared<T, S>, Witness<T, S>))
        requires
            life.valid(), life.loaned_word.is_none(), life.key == guarded_key(self.key, self.owner@, self.id), life.instance == self.instance,
            self.holds(life, (tail, (Ghost(progress), Ghost(ledger)))),
            self.active(), words == (self.epoch, self.chunk),
            next.instance_id() == self.reads.id(), next.value() == self.reads.first(),
        ensures
            out.0.constant() == self.context(observer(out.1)),
            out.1.is_some() == serial,
            serial ==> out.1.unwrap()@ == (life, (tail, (Ghost(progress), Ghost(ledger)))),
    {
        let tracked cursor = (tail, (Ghost(progress), Ghost(ledger)));
        let tracked (auth, witness) = if serial {
            let tracked (auth, witness) = GhostVarAuth::new((life, cursor));
            (Some(auth), Some(witness))
        } else { (None, None) };
        let key = self.context(observer(witness));
        (Shared::new(key, life.share(key, ((cursor, auth), (words, (next, Map::tracked_empty())))), 0), witness)
    }

    pub(in crate::queues) open spec fn granted(
        self, winner: TailReservation, index: int, granted: Grant<T, S>, seen: ThreadView,
    ) -> bool {
        let (grant, cell) = granted;
        let slot = self.key.index(index);
        &&& grant.issued_for(winner, self.generation)
        &&& grant.right().ticket.instance_id() == self.key.registry
        &&& grant.right().position == index
        &&& grant.right().mark@.granted == seen && grant.right().mark@.seen == self.key.initial
        &&& grant.share().resource() == self.owner@
        &&& grant.share().valid(self.id, remaining((slot + 1) as nat))
        &&& (self.key.vacant)(slot, cell, self.key.initial)
    }

    pub(in crate::queues) open spec fn issued(
        self, sample: Sample, batch: Batch<T, S>, count: i64, seen: ThreadView,
    ) -> bool {
        let (winner, grants) = batch;
        &&& self.instance.id() == self.key.registry
        &&& winner.interval() == (self.words.tail(), sample.0.1@.0.observation().stamp + 1, sample.0.1@.1, sample.0.1@.1 + count)
        &&& self.owner@.binds(self.pointer)
        &&& seen.contains(self.owner@.initialized_at())
        &&& forall |p: int| #[trigger] grants.contains_key(p) <==> sample.0.1@.1 <= 2 * p < sample.0.1@.1 + count
        &&& forall |p: int| #[trigger] grants.contains_key(p) ==> self.granted(winner, p, grants[p], seen)
    }

    /// Retain the successful CAS evidence when returning the native reservation.
    pub(in crate::queues) open spec fn won(
        self, sample: Sample, current: i64, count: i64, wanted: i64, event: UpdateData,
        batch: Batch<T, S>, prior: Witness<T, S>, after: Witness<T, S>, before: ThreadView, seen: ThreadView,
    ) -> bool {
        &&& event.load_timestamp == sample.0.1@.0.observation().stamp
        &&& 0 < count <= wanted && count % 2 == 0
        &&& count == if wanted <= self.limit - sample.0.1@.1 {
            wanted as int
        } else { self.limit - sample.0.1@.1 }
        &&& self.issued(sample, batch, count, seen)
        &&& prior.is_some() ==> {
            let old_state = prior.unwrap()@;
            let state = after.unwrap()@;
            let ledger = state.1.1.1@;
            &&& !self.cursor_only ==> {
                &&& state.0.consumed == old_state.0.consumed
                &&& state.0.points == old_state.0.points && state.0.empties == old_state.0.empties
            }
            &&& ledger.slots() == old_state.1.1.1@.slots() && ledger.base() == old_state.1.1.1@.base()
            &&& ledger.has_tail(event.load_timestamp + 1)
            &&& ledger.generation_at(event.load_timestamp + 1) == self.generation
            &&& state.1.1.0@.tip() == event.load_timestamp + 1
            &&& state.1.1.0@.positions() == old_state.1.1.0@.positions().insert(
                event.load_timestamp + 1, sample.0.1@.1 + count)
            &&& update_success(old_state.1.0, state.1.0, before, seen, current,
                wrapping_add(current, count), Ordering::AcqRel, event)
        }
    }

    proof fn take_interval(
        self, tracked ledger: &ChunkGenerations<T, S>, tracked winner: &TailReservation,
        tracked live: &mut Slots<T, S>, tracked seen: ViewSeen, end: int,
    ) -> (tracked out: Map<int, Grant<T, S>>)
        requires
            ledger.tail() == winner.interval().0, ledger.has_tail(winner.interval().1),
            ledger.generation_at(winner.interval().1) == self.generation,
            ledger.knows(self.generation), ledger.identity(self.generation) == self.owner@,
            old(live).valid(), old(live).key == guarded_key(self.key, self.owner@, self.id),
            old(live).frozen.is_none(), seen@.contains(self.key.initial),
            winner.interval().2 <= 2 * old(live).end <= 2 * end == winner.interval().3,
            end <= self.key.first + self.key.slots(),
            self.key.slots() == self.owner@.chunk_value().slot_values().len(),
            forall |i: int| 0 <= i < self.key.slots() ==> #[trigger] self.key.cells[i]
                == S::physical_cell(self.owner@.chunk_value().slot_values()[i]),
        ensures
            final(live).valid(), final(live).key == old(live).key, final(live).instance == old(live).instance,
            final(live).consumed == old(live).consumed, final(live).end == end, final(live).frozen.is_none(),
            final(live).points == old(live).points, final(live).empties == old(live).empties,
            forall |p: int| #[trigger] out.contains_key(p) <==> old(live).end <= p < end,
            forall |p: int| #[trigger] out.contains_key(p) ==> self.granted(*winner, p, out[p], seen@),
        decreases end - old(live).end,
    {
        if live.end == end { return Map::tracked_empty(); }
        let p = live.end;
        live.first_round_seen();
        self.key.index_is_mod(p);
        assert(0 <= p % self.key.slots() < self.key.slots()) by (nonlinear_arith)
            requires self.key.slots() > 0;
        assert(self.key.cells[self.key.index(p) as int]
            == S::physical_cell(self.owner@.chunk_value().slot_values()[self.key.index(p) as int]));
        let tracked grant = ledger.claim_slot(winner, self.generation, live, self.key, self.id, seen);
        let tracked mut rest = self.take_interval(ledger, winner, live, seen, end);
        rest.tracked_insert(p, grant);
        rest
    }
    pub(in crate::queues) proof fn finish(
        self, tracked shared: Shared<T, S>, tracked instance: TicketInstance, tracked witness: Witness<T, S>,
    ) -> (tracked out: (Slots<T, S>, AtomicPointsTo<i64>, MpTailHistory, ChunkGenerations<T, S>, Words<T, S>))
        requires shared.constant() == self.context(observer(witness)), instance == self.instance,
        ensures
            out.0.valid(), out.0.key == guarded_key(self.key, self.owner@, self.id), out.0.instance == self.instance,
            self.holds(out.0, (out.1, (Ghost(out.2), Ghost(out.3)))),
            out.4 == (self.epoch, self.chunk),
            witness matches Some(w) ==> w@.1 == (out.1, (Ghost(out.2), Ghost(out.3)))
                && (!self.cursor_only ==> w@.0 == out.0),
        opens_invariants [shared.namespace()]
    {
        let tracked (life, (((tail, (progress, record)), auth), (words, _))) =
            Life::open_shared(shared.constant(), shared.into_inner(), instance);
        if witness.is_some() { auth.tracked_unwrap().agree(&witness.tracked_unwrap()); }
        let tracked ledger = ChunkGenerations::with_tail(record, self.chunk, &tail);
        let tracked progress = MpTailHistory::with_tail(progress, &tail);
        (life, tail, progress, ledger, words)
    }

    pub(in crate::queues::sp_access) proof fn commit(
        self, sample: Sample, tracked live: &mut Slots<T, S>, tracked ledger: &mut ChunkGenerations<T, S>,
        before: AtomicPointsTo<i64>, prior: MpTailHistory, tail: AtomicPointsTo<i64>, progress: MpTailHistory,
        tracked winner: TailReservation, old_view: ThreadView, tracked seen: ViewSeen, count: i64,
        current: i64, next: i64, operation: UpdateData,
    ) -> (tracked out: Batch<T, S>)
        requires
            old(live).valid(), old(live).key == guarded_key(self.key, self.owner@, self.id),
            old(live).instance == self.instance,
            self.holds(*old(live), (before, (Ghost(prior), Ghost(*old(ledger))))),
            sample.0.1@.0.recorded(before, sample.1@.observation().seen), sample.1@.observation().seen.contains(self.base),
            prior.positions()[sample.0.1@.0.observation().stamp] == sample.0.1@.1,
            next & RESIZING == 0,
            sample.0.1@.0.observation().stamp == prior.tip() == operation.load_timestamp,
            sample.0.1@.0.observation().ticket == current, current & RESIZING == 0,
            before.hist().is_max_timestamp(operation.load_timestamp),
            old_view.contains(sample.1@.observation().seen), old_view.contains(self.key.initial), seen@.contains(old_view),
            sample.1@.observation().seen.contains(sample.0.1@.0.observation().message),
            self.chunk.hist().get_value(self.generation) == Some(self.pointer),
            self.chunk.get_timestamp(sample.1@.observation().seen) matches Some(floor) ==> floor <= self.generation,
            self.key.slots() == self.owner@.chunk_value().slot_values().len(),
            forall |i: int| 0 <= i < self.key.slots() ==> #[trigger] self.key.cells[i]
                == S::physical_cell(self.owner@.chunk_value().slot_values()[i]),
            progress.valid(tail), progress.tip() == prior.tip() + 1,
            progress.positions() == prior.positions().insert(progress.tip(), sample.0.1@.1 + count),
            sample.0.1@.1 % 2 == 0, count % 2 == 0, 0 < count, sample.0.1@.1 + count <= self.limit,
            self.limit <= 2 * (self.key.first + self.key.slots()),
            winner.interval() == (self.words.tail(), prior.tip() + 1, sample.0.1@.1, sample.0.1@.1 + count),
            update_success(before, tail, old_view, seen@, current, next, Ordering::AcqRel, operation),
        ensures
            self.holds(*final(live), (tail, (Ghost(progress), Ghost(*final(ledger))))),
            final(live).valid(), final(live).key == old(live).key, final(live).instance == old(live).instance,
            final(live).consumed == old(live).consumed, final(live).points == old(live).points,
            final(live).empties == old(live).empties,
            final(ledger).has_tail(winner.interval().1),
            final(ledger).generation_at(winner.interval().1) == self.generation,
            final(ledger).slots() == old(ledger).slots(), final(ledger).base() == old(ledger).base(),
            self.issued(sample, out, count, seen@), out.0 == winner,
    {
        let read = sample.0.1@.0.observation();
        assert(before.hist().thread_view(read.stamp) == read.message);
        assert(before.hist().value(read.stamp) == current);
        ThreadView::contains_trans(sample.1@.observation().seen, self.base, ledger.base());
        ledger.sampled_generation(self.chunk, before, read.stamp, sample.1@.observation().seen, self.generation, self.pointer);
        ThreadView::contains_trans(old_view, sample.1@.observation().seen, self.owner@.initialized_at());
        ThreadView::contains_trans(seen@, old_view, self.owner@.initialized_at());
        ledger.advance(self.chunk, before, tail, old_view, seen@, current, next, operation);
        assert(ledger.knows(self.generation));
        assert(ledger.identity(self.generation) == self.owner@);
        assert(tail.hist().get(read.stamp) == before.hist().get(read.stamp));
        assert(sample.0.1@.0.recorded(tail, sample.1@.observation().seen));
        assert(self.holds(*live, (before, (Ghost(prior), Ghost(*old(ledger))))));
        let end = (sample.0.1@.1 + count) / 2;
        let tracked grants = self.take_interval(ledger, &winner, live, seen, end);
        assert forall |at: nat| self.first_stamp <= at && #[trigger] progress.positions().contains_key(at) implies {
            &&& 2 * self.key.first <= progress.positions()[at] <= self.limit
            &&& progress.positions()[at] % 2 == 0
            &&& tail.hist().value(at) & RESIZING == 0
        } by {
            if at != progress.tip() {
                assert(prior.positions().contains_key(at));
                assert(tail.hist().value(at) == before.hist().value(at));
            } else {
                assert(tail.hist().value(at) == next);
            }
        };
        assert(self.holds(*live, (tail, (Ghost(progress), Ghost(*ledger)))));
        (winner, grants)
    }

}

pub(in crate::queues) open spec fn observer<T, S: SlotStorage<T>>(w: Witness<T, S>) -> Option<Loc> {
    if w.is_some() { Some(w.unwrap().id()) } else { None }
}

} // verus!
