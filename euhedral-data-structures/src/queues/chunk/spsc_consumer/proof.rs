// verus: proven
//! Proof witnesses, specs, and invariant-step helpers for unified SPSC consumer operations.

use super::super::compact_allocation::{
    CompactInitialization, CompactVacantSlot, assemble_compact_but, compact_entry_vacant,
    compact_payload_word, prove_compact_entry_vacant,
};
use super::super::compact_payload::CompactRead;
use super::super::compact_payload::physical::{
    PublicationParts as CompactRecord, compact_parked_front_facts, compact_parked_front_valid,
    records as compact_records,
};
use super::super::empty_slots::sealed::physical_cells;
use super::super::front_selection::FrontWord;
use super::super::spsc_ops::SpscSlotSpec;
use super::super::spsc_ops_types::{
    SpscClaimed, SpscReaderToken, SpscRegistry, SpscShared, SpscTicketInstance,
};
use super::super::tagged_allocation::{
    TaggedInitialization, TaggedLinkCell, TaggedVacantSlot, assemble_tagged_but,
    prove_tagged_entry_vacant, tagged_entry_vacant, tagged_payload_word, tagged_vacancy,
    take_tagged_vacancy,
};
use super::super::tagged_payload::ReadableValue;
use super::super::tagged_payload::physical::{
    PublicationParts as TaggedRecord, Vacancy as TaggedVacancy, records as tagged_records,
    tagged_parked_front_facts, tagged_parked_front_valid,
};
use super::super::{CompactPointer, EMPTY, FULL, LINK, PointerSlot, TaggedSlot};
use crate::queues::consumer_reader::{ClaimedHistory, PhysicalReader, ReaderProgress};
use crate::queues::verus::bounded_physical::front_loan::{FrontWordLoan, restore};
use crate::queues::verus::bounded_physical::live::{
    LiveInterval, LiveParts, WriterProgress, claimed_front, finish_clear_live, live_parts_valid,
    republish_taken_live_spsc, take_front_live_spsc,
};
use crate::queues::verus::bounded_physical::parked::ParkedSlot;
use crate::queues::verus::bounded_physical::publications::ActivePublications;
use crate::queues::verus::bounded_physical::{
    Cells, LoanedCell, PhysicalKey, cell_valid, current, physical_parts_valid,
};
use crate::queues::verus::bounded_spsc::{Window, WindowParts};
use crate::queues::verus::front_history::{FrontMessage, front_history};
use crate::queues::verus::growing_physical::life::{Handoff, Life, Reader as LifeReader, seen_at};
use crate::queues::verus::growing_physical::parts::LifeParts;
use crate::queues::verus::growing_spsc::consumer::{
    growing_extract_front_word, growing_open_front_life, growing_reobserve_front,
    growing_restore_front_word, growing_retire_front, growing_take_front,
};
use crate::queues::verus::growing_spsc::{
    GrowingReaderMeta, GrowingReaderToken, GrowingSpscParts, HandoffMeta, SpscInterval, SpscKey,
    SpscParts, growing_spsc_valid, spsc_bounded, spsc_growing, spsc_into_bounded,
    spsc_into_growing,
};
use crate::queues::verus::publication_registry::{ClaimedPublication, EmptyObservation};
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
use crate::queues::verus::spsc_front_park::ParkedFrontEntry;
use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_relaxed,
    store_release,
};
use euhedral_weak_memory::thread_view::{
    Objective, ThreadView, ViewSeen, group_thread_view_axioms,
};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// The logical ticket of the consumer's current front slot (whether free or already claimed).
pub(in crate::queues) open spec fn spsc_front_ticket(reader: PhysicalReader) -> int {
    reader@.ticket - (if reader@.claimed() { 1int } else { 0int })
}

/// Optional front atomic word loan held while a `PointerSlot` peek borrow is active.
#[verifier::reject_recursive_types(V)]
pub(in crate::queues) tracked struct SpscFrontWordLoan<V> {
    pub tracked bounded: Option<FrontWordLoan<V>>,
    pub tracked growing: Option<AtomicPointsTo<V>>,
}

/// A claimed SPSC front slot held by the sole consumer, with optional compact word loan.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct SpscHeldFront<T, S: SpscSlotSpec<T>> {
    pub ghost phantom: core::marker::PhantomData<T>,
    pub tracked front: ParkedFrontEntry<S::FrontReadable, S::Record, S::MarkerWord>,
    pub tracked word_loan: Option<SpscFrontWordLoan<S::MarkerWord>>,
}

impl<T, S: SpscSlotSpec<T>> SpscHeldFront<T, S> {
    pub(in crate::queues) open spec fn word_loan_matches(
        &self,
        shared: &SpscShared<S>,
        reader: PhysicalReader,
    ) -> bool {
        match self.word_loan {
            None => {
                if shared.is_bounded() {
                    !reader@.loaned()
                } else {
                    reader@.loan_floor matches Some((tag, _)) && tag == 0
                }
            }
            Some(SpscFrontWordLoan { bounded: Some(loan), growing: None }) => {
                &&& shared.is_bounded()
                &&& loan.matches(reader)
                &&& reader@.loan_floor == Some(loan.cell().1@)
                &&& loan.cell().0 == self.front.point
            }
            Some(SpscFrontWordLoan { bounded: None, growing: Some(point) }) => {
                &&& !shared.is_bounded()
                &&& reader@.loan_floor matches Some((tag, _)) && tag == 2
                &&& point == self.front.point
            }
            Some(_) => false,
        }
    }

    pub(in crate::queues) open spec fn valid_for(
        &self,
        shared: &SpscShared<S>,
        registry: InstanceId,
        slots: Seq<S>,
        reader: PhysicalReader,
        view: ThreadView,
        need_loan: bool,
    ) -> bool {
        &&& reader.id() == shared.spsc_key().reader()
        &&& reader@.claimed()
        &&& !reader@.taken
        &&& !reader@.republished
        &&& !reader@.parked
        &&& !reader@.front_parked
        &&& self.front.ticket == reader@.ticket - 1
        &&& S::spsc_parked_front_valid(slots, registry, reader@.claim.unwrap(), view, self.front)
        &&& self.word_loan_matches(shared, reader)
        &&& self.word_loan.is_some() == need_loan
    }

    pub(in crate::queues) proof fn valid_later(
        &self,
        shared: &SpscShared<S>,
        registry: InstanceId,
        slots: Seq<S>,
        reader: PhysicalReader,
        earlier: ThreadView,
        later: ThreadView,
        need_loan: bool,
    )
        requires
            self.valid_for(shared, registry, slots, reader, earlier, need_loan),
            later.contains(earlier),
        ensures
            self.valid_for(shared, registry, slots, reader, later, need_loan),
    {
        S::spsc_parked_front_valid_later(
            slots, registry, reader@.claim.unwrap(), earlier, later, self.front,
        );
    }
}

/// A taken SPSC front slot held across `Sink::push` in `sc_transfer`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct SpscTakenSlot<T, S: SpscSlotSpec<T>> {
    pub ghost phantom: core::marker::PhantomData<T>,
    pub tracked vacancy: S::Vacancy,
    pub tracked claim: SpscClaimed<S>,
    pub ghost ticket: int,
    pub ghost index: usize,
    pub ghost empty_stamp: nat,
    pub ghost seen: ThreadView,
}

impl<T, S: SpscSlotSpec<T>> SpscTakenSlot<T, S> {
    pub(in crate::queues) open spec fn valid_for(
        &self,
        shared: &SpscShared<S>,
        registry: InstanceId,
        slots: Seq<S>,
        reader: PhysicalReader,
        rmeta: Option<SpscReaderToken<S>>,
        view: ThreadView,
    ) -> bool {
        &&& reader.id() == shared.spsc_key().reader()
        &&& !reader@.claimed()
        &&& reader@.taken
        &&& !reader@.republished
        &&& !reader@.parked
        &&& !reader@.front_parked
        &&& self.ticket == reader@.ticket - 1
        &&& 0 <= self.ticket
        &&& self.index < slots.len()
        &&& self.index as int == self.ticket % slots.len() as int
        &&& self.claim.registry() == registry
        &&& self.claim.record().ticket == self.ticket
        &&& self.seen.contains(self.claim.record().message.message)
        &&& self.claim.ready(view)
        &&& reader@.seen.contains(self.claim.record().message.message)
        &&& self.claim.record().cell == slots[self.index as int].link_location()
        &&& (S::spsc_vacant(slots))(self.index, self.vacancy, self.seen)
        &&& view.contains(self.seen)
        &&& view.contains(reader@.seen)
        &&& reader@.seen.contains(self.seen)
        &&& if shared.is_bounded() {
            !reader@.loaned() && rmeta.is_none()
        } else {
            &&& reader@.loan_floor matches Some((tag, _)) && tag == 0
            &&& rmeta matches Some(rm) && {
                &&& rm.id() == shared.growing_key().reader_meta
                &&& rm@.taken_vacancy == Some(self.vacancy)
                &&& rm@.pending_handoff.is_none()
            }
        }
    }
}

/// Consumer handoff payload returned when `observe_spsc` acquires `LINK` on a growing chunk.
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct SpscLinkObserved<S: FrontWord> {
    pub tracked handoff: Handoff<Option<S::Record>, S::Vacancy, S::MarkerWord>,
    pub ghost meta: HandoffMeta<S::Record, S::Vacancy, S::MarkerWord>,
    pub ghost load: LoadData,
    pub ghost before: ThreadView,
    pub ghost after: ThreadView,
    pub ghost old_gen: nat,
    pub ghost old_idx: usize,
}

impl<S: FrontWord> SpscLinkObserved<S> {
    pub(in crate::queues) open spec fn valid_for<T>(
        &self,
        shared: &SpscShared<S>,
        slots: Seq<S>,
        old_ticket: int,
        old_gen: nat,
        old_share_id: Loc,
        old_marker_claim: Loc,
        reader: PhysicalReader,
        rmeta: SpscReaderToken<S>,
        view: ThreadView,
    ) -> bool
    where
        S: SpscSlotSpec<T>,
    {
        let gkey = shared.growing_key();
        &&& !shared.is_bounded()
        &&& self.old_gen == old_gen
        &&& self.old_idx < slots.len()
        &&& self.old_idx as int == old_ticket % slots.len() as int
        &&& self.after == view
        &&& self.load.order == Ordering::Acquire
        &&& self.handoff.position == old_ticket
        &&& self.handoff.stamp == self.load.timestamp
        &&& self.handoff.consumer == self.after
        &&& self.handoff.link_view == self.load.message_view
        &&& self.after.contains(self.handoff.link_view)
        &&& self.handoff.message == (FrontMessage {
            stamp: self.load.timestamp,
            word: S::spsc_link_word(),
            message: self.load.message_view,
        })
        &&& self.meta.position == old_ticket
        &&& self.meta.link_stamp == self.load.timestamp
        &&& self.meta.link_word == S::spsc_link_word()
        &&& self.meta.link_view == self.load.message_view
        &&& self.meta.link_cell == slots[self.old_idx as int].link_location()
        &&& self.meta.old_share_id == old_share_id
        &&& self.meta.old_marker_claim == old_marker_claim
        &&& self.meta.next_first == old_ticket
        &&& self.after.contains(self.meta.next_initial)
        &&& reader.id() == gkey.reader
        &&& reader@.ticket == old_ticket
        &&& reader@.loan_floor == Some((1nat, self.after))
        &&& reader@.seen == self.after
        &&& !reader@.claimed() && !reader@.taken && !reader@.republished && !reader@.parked && !reader@.front_parked
        &&& rmeta.id() == gkey.reader_meta
        &&& rmeta@.generation == old_gen + 1
        &&& rmeta@.life_key.first == old_ticket
        &&& rmeta@.life_key.cells == self.meta.next_cells
        &&& rmeta@.life_key.vacant == self.meta.next_vacant
        &&& rmeta@.life_key.records == self.meta.next_records
        &&& rmeta@.life_key.link_records == self.meta.next_link_records
        &&& rmeta@.life_key.initial == self.meta.next_initial
        &&& rmeta@.instance == self.meta.next_instance
        &&& rmeta@.entry_bound == self.meta.next_entry_bound
        &&& rmeta@.share_id == self.meta.next_share_id
        &&& rmeta@.marker_claim == self.meta.next_marker_claim
        &&& rmeta@.pending_handoff == Some((old_gen, self.meta))
        &&& rmeta@.taken_vacancy.is_none()
        &&& (forall |i: usize| #[trigger] self.handoff.rest.contains_key(i) <==>
            (i < slots.len() && i != self.old_idx))
        &&& (forall |i: usize| #[trigger] self.handoff.rest.contains_key(i) ==>
            (S::spsc_vacant(slots))(i, self.handoff.rest[i], self.after))
        &&& (forall |i: usize| #[trigger] self.handoff.points.contains_key(i) <==> i < slots.len())
        &&& (forall |i: usize| #[trigger] self.handoff.empties.contains_key(i) <==> i < slots.len())
        &&& (forall |i: usize| i < slots.len() ==> {
            &&& (#[trigger] self.handoff.points[i]).loc() == slots[i as int].link_location()
            &&& seen_at(self.handoff.points[i], self.after, self.handoff.empties[i])
            &&& self.after.contains(self.handoff.points[i].hist().thread_view(self.handoff.empties[i]))
            &&& self.handoff.points[i].covers_messages(self.handoff.empties[i], self.after)
            &&& front_history(
                self.handoff.points[i], self.handoff.empties[i], S::link_vacancy(),
                if i == self.old_idx { Some(self.handoff.message) } else { None },
            )
        })
        &&& load_acquire(
            self.handoff.points[self.old_idx], self.before, self.after,
            S::spsc_link_word(), self.load.timestamp, self.load.message_view,
        )
    }
}

/// Outcome of a single Acquire observation of the consumer's current front slot.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct SpscObserveOut<T, S: SpscSlotSpec<T>> {
    pub tracked full: Option<SpscHeldFront<T, S>>,
    pub tracked link: Option<SpscLinkObserved<S>>,
    pub tracked empty: Option<EmptyObservation>,
}

/// Common environment matching a consumer's current chunk slots against the unified SPSC invariant.
pub(in crate::queues) open spec fn spsc_consumer_env<T, S: SpscSlotSpec<T>>(
    slot: &S,
    shared: &SpscShared<S>,
    registry: &SpscRegistry,
    reader: PhysicalReader,
    rmeta: Option<SpscReaderToken<S>>,
    instance: Option<SpscTicketInstance>,
    view: ThreadView,
    slots: Seq<S>,
    ticket: int,
) -> bool {
    &&& shared.spsc_key().registry() == Some(registry.id())
    &&& reader.id() == shared.spsc_key().reader()
    &&& !reader@.parked
    &&& !reader@.front_parked
    &&& view.contains(reader@.seen)
    &&& slots.len() == shared.spsc_key().slots()
    &&& 0 < slots.len() <= usize::MAX
    &&& 0 <= ticket
    &&& 0 <= ticket % (slots.len() as int) < slots.len()
    &&& *slot == slots[ticket % (slots.len() as int)]
    &&& if shared.is_bounded() {
        let key = shared.constant();
        &&& S::spsc_bounded_key_typed(key, slots)
        &&& key.claim_history == S::spsc_claim_history()
        &&& key.same_item == S::spsc_same_item()
        &&& rmeta.is_none()
        &&& instance.is_none()
    } else {
        let gkey = shared.growing_key();
        &&& gkey.vacancy == S::link_vacancy()
        &&& gkey.payload == S::spsc_payload_word()
        &&& gkey.link == S::spsc_link_word()
        &&& gkey.claim_history == S::spsc_claim_history()
        &&& gkey.same_item == S::spsc_same_item()
        &&& rmeta matches Some(rm) && {
            &&& rm.id() == gkey.reader_meta
            &&& rm@.pending_handoff.is_none()
            &&& instance == Some(rm@.instance)
            &&& rm@.life_key.cells == physical_cells(slots, |s: S| s.link_location())
            &&& rm@.life_key.vacant == S::spsc_vacant(slots)
            &&& rm@.life_key.records == S::spsc_records(slots)
            &&& rm@.life_key.link_records == S::spsc_link_records(slots)
        }
    }
}

pub(in crate::queues) open spec fn spsc_observe_ready<T, S: SpscSlotSpec<T>>(
    slot: &S,
    shared: &SpscShared<S>,
    registry: &SpscRegistry,
    reader: PhysicalReader,
    rmeta: Option<SpscReaderToken<S>>,
    instance: Option<SpscTicketInstance>,
    held: Option<SpscHeldFront<T, S>>,
    view: ThreadView,
    slots: Seq<S>,
) -> bool {
    &&& spsc_consumer_env(slot, shared, registry, reader, rmeta, instance, view, slots, spsc_front_ticket(reader))
    &&& !reader@.taken
    &&& (!shared.is_bounded() ==> (rmeta matches Some(rm) && rm@.taken_vacancy.is_none()))
    &&& held.is_some() == reader@.claimed()
    &&& match held {
        Some(hf) => hf.valid_for(shared, registry.id(), slots, reader, view, false),
        None => {
            if shared.is_bounded() {
                !reader@.loaned()
            } else {
                reader@.loan_floor matches Some((tag, _)) && tag == 0
            }
        }
    }
}

pub(in crate::queues) open spec fn spsc_observe_done<T, S: SpscSlotSpec<T>>(
    slot: &S,
    shared: &SpscShared<S>,
    registry: &SpscRegistry,
    old_reader: PhysicalReader,
    new_reader: PhysicalReader,
    old_rmeta: Option<SpscReaderToken<S>>,
    new_rmeta: Option<SpscReaderToken<S>>,
    old_held: Option<SpscHeldFront<T, S>>,
    old_view: ThreadView,
    new_view: ThreadView,
    slots: Seq<S>,
    need_loan: bool,
    state: u8,
    out: SpscObserveOut<T, S>,
) -> bool {
    &&& new_view.contains(old_view)
    &&& new_reader.id() == old_reader.id()
    &&& new_reader@.published == old_reader@.published
    &&& !new_reader@.parked && !new_reader@.front_parked && !new_reader@.taken
    &&& new_rmeta.is_some() == old_rmeta.is_some()
    &&& (state == EMPTY || state == FULL || state == LINK)
    &&& (shared.is_bounded() ==> state != LINK)
    &&& (old_held.is_some() ==> state == FULL)
    &&& (old_reader@.republished ==> state == FULL)
    &&& (!shared.is_bounded() && old_held.is_none()
        && old_reader@.ticket == old_rmeta.unwrap()@.life_key.first ==> state != LINK)
    &&& match state {
        EMPTY => {
            &&& out.full.is_none() && out.link.is_none()
            &&& !old_reader@.republished
            &&& out.empty matches Some(e)
                && e.registry() == registry.id()
                && e.ticket() == old_reader@.ticket
                && e.observed_from() == old_view
            &&& new_reader@ == old_reader@
            &&& new_rmeta == old_rmeta
        }
        FULL => {
            &&& out.link.is_none() && out.empty.is_none()
            &&& out.full matches Some(hf)
            &&& hf.valid_for(shared, registry.id(), slots, new_reader, new_view, need_loan)
            &&& hf.front.ticket == spsc_front_ticket(old_reader)
            &&& hf.front.index as int == spsc_front_ticket(old_reader) % (slots.len() as int)
            &&& new_reader@.ticket == spsc_front_ticket(old_reader) + 1
            &&& new_view.contains(new_reader@.seen)
            &&& new_rmeta == old_rmeta
            &&& match old_held {
                Some(prev) => {
                    &&& hf.front.claim == prev.front.claim
                    &&& S::spsc_readable_item(hf.front.readable) == S::spsc_readable_item(prev.front.readable)
                }
                None => true,
            }
        }
        LINK => {
            &&& !shared.is_bounded()
            &&& old_held.is_none()
            &&& !old_reader@.republished
            &&& out.full.is_none() && out.empty.is_none()
            &&& out.link matches Some(obs)
            &&& old_rmeta matches Some(orm)
            &&& new_rmeta matches Some(nrm)
            &&& nrm.id() == orm.id()
            &&& nrm@.last_head == orm@.last_head
            &&& obs.valid_for::<T>(
                shared, slots, old_reader@.ticket, orm@.generation, orm@.share_id,
                orm@.marker_claim, new_reader, nrm, new_view,
            )
        }
        _ => false,
    }
}

pub(in crate::queues) open spec fn spsc_take_ready<T, S: SpscSlotSpec<T>>(
    slot: &S,
    shared: &SpscShared<S>,
    registry: &SpscRegistry,
    reader: PhysicalReader,
    rmeta: Option<SpscReaderToken<S>>,
    instance: Option<SpscTicketInstance>,
    held: SpscHeldFront<T, S>,
    view: ThreadView,
    slots: Seq<S>,
) -> bool {
    &&& spsc_consumer_env(slot, shared, registry, reader, rmeta, instance, view, slots, held.front.ticket)
    &&& (!shared.is_bounded() ==> (rmeta matches Some(rm) && rm@.taken_vacancy.is_none()))
    &&& held.valid_for(shared, registry.id(), slots, reader, view, false)
    &&& held.word_loan.is_none()
}

pub(in crate::queues) open spec fn spsc_take_poll_done<T, S: SpscSlotSpec<T>>(
    shared: &SpscShared<S>,
    old_reader: PhysicalReader,
    new_reader: PhysicalReader,
    old_rmeta: Option<SpscReaderToken<S>>,
    new_rmeta: Option<SpscReaderToken<S>>,
    held: SpscHeldFront<T, S>,
    old_view: ThreadView,
    new_view: ThreadView,
    item: T,
    claim: SpscClaimed<S>,
) -> bool {
    &&& item == S::spsc_readable_item(held.front.readable)
    &&& item == S::item(claim.record().payload)
    &&& claim == held.front.claim
    &&& new_view.contains(old_view)
    &&& new_reader.id() == old_reader.id()
    &&& new_reader@.ticket == old_reader@.ticket
    &&& new_reader@.published == old_reader@.published
    &&& !new_reader@.claimed() && !new_reader@.taken && !new_reader@.republished
    &&& !new_reader@.parked && !new_reader@.front_parked
    &&& new_reader@.seen == new_view
    &&& if shared.is_bounded() {
        !new_reader@.loaned() && new_rmeta.is_none()
    } else {
        &&& new_reader@.loan_floor == old_reader@.loan_floor
        &&& old_rmeta matches Some(orm)
        &&& new_rmeta matches Some(nrm)
        &&& nrm.id() == orm.id()
        &&& nrm@ == orm@
    }
}

pub(in crate::queues) open spec fn spsc_take_transfer_done<T, S: SpscSlotSpec<T>>(
    shared: &SpscShared<S>,
    registry: &SpscRegistry,
    slots: Seq<S>,
    old_reader: PhysicalReader,
    new_reader: PhysicalReader,
    old_rmeta: Option<SpscReaderToken<S>>,
    new_rmeta: Option<SpscReaderToken<S>>,
    held: SpscHeldFront<T, S>,
    old_view: ThreadView,
    new_view: ThreadView,
    item: T,
    taken: SpscTakenSlot<T, S>,
) -> bool {
    &&& item == S::spsc_readable_item(held.front.readable)
    &&& item == S::item(taken.claim.record().payload)
    &&& taken.claim == held.front.claim
    &&& taken.ticket == held.front.ticket
    &&& taken.index == held.front.index
    &&& taken.valid_for(shared, registry.id(), slots, new_reader, new_rmeta, new_view)
    &&& new_view.contains(old_view)
    &&& new_reader.id() == old_reader.id()
    &&& new_reader@.ticket == old_reader@.ticket
    &&& new_reader@.published == old_reader@.published
    &&& !new_reader@.claimed() && new_reader@.taken && !new_reader@.parked && !new_reader@.front_parked
    &&& new_reader@.seen == new_view
    &&& if shared.is_bounded() {
        !new_reader@.loaned() && new_rmeta.is_none()
    } else {
        &&& new_reader@.loan_floor == old_reader@.loan_floor
        &&& old_rmeta matches Some(orm)
        &&& new_rmeta matches Some(nrm)
        &&& nrm.id() == orm.id()
        &&& nrm@ == (GrowingReaderMeta { taken_vacancy: Some(taken.vacancy), ..orm@ })
    }
}

pub(in crate::queues) open spec fn spsc_republish_ready<T, S: SpscSlotSpec<T>>(
    slot: &S,
    value: T,
    shared: &SpscShared<S>,
    registry: &SpscRegistry,
    reader: PhysicalReader,
    rmeta: Option<SpscReaderToken<S>>,
    instance: Option<SpscTicketInstance>,
    taken: SpscTakenSlot<T, S>,
    view: ThreadView,
    slots: Seq<S>,
) -> bool {
    &&& spsc_consumer_env(slot, shared, registry, reader, rmeta, instance, view, slots, taken.ticket)
    &&& taken.valid_for(shared, registry.id(), slots, reader, rmeta, view)
    &&& value == S::item(taken.claim.record().payload)
}

pub(in crate::queues) open spec fn spsc_republish_done<T, S: SpscSlotSpec<T>>(
    shared: &SpscShared<S>,
    old_reader: PhysicalReader,
    new_reader: PhysicalReader,
    old_rmeta: Option<SpscReaderToken<S>>,
    new_rmeta: Option<SpscReaderToken<S>>,
    old_view: ThreadView,
    new_view: ThreadView,
) -> bool {
    &&& new_view.contains(old_view)
    &&& new_reader.id() == old_reader.id()
    &&& new_reader@.ticket == old_reader@.ticket - 1
    &&& new_reader@.published == old_reader@.published
    &&& !new_reader@.claimed() && !new_reader@.taken && new_reader@.republished
    &&& !new_reader@.parked && !new_reader@.front_parked
    &&& new_reader@.seen == new_view
    &&& if shared.is_bounded() {
        !new_reader@.loaned() && new_rmeta.is_none()
    } else {
        &&& new_reader@.loan_floor == old_reader@.loan_floor
        &&& old_rmeta matches Some(orm)
        &&& new_rmeta matches Some(nrm)
        &&& nrm.id() == orm.id()
        &&& nrm@ == (GrowingReaderMeta { taken_vacancy: None, ..orm@ })
    }
}

/// Extracted bounded front cell context for clearing or republishing inside one invariant open.
pub(in crate::queues::chunk) type BoundedFrontCtx<R, E, V> = (
    WindowParts<R>,
    Cells<V>,
    Ghost<Map<usize, (int, FrontMessage<V>)>>,
    GhostVarAuth<ReaderProgress>,
    Ghost<LoanedCell<V>>,
    Map<usize, E>,
    GhostVarAuth<WriterProgress>,
    ParkedSlot,
    ActivePublications<R, V>,
    Ghost<(nat, ThreadView)>,
    Ghost<LiveParts<R, E, V>>,
);

#[verifier::opaque]
pub(in crate::queues::chunk) closed spec fn bounded_front_ctx_ready<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    ctx: BoundedFrontCtx<R, E, V>,
    prior_point: AtomicPointsTo<V>,
    reader: PhysicalReader,
) -> bool {
    let (words, cells, publication, authority, Ghost(loan), vacant, writer, parked, journal, empty, Ghost(orig)) = ctx;
    let idx = key.index(reader@.ticket - 1);
    let prior_cells = cells.insert(idx, (prior_point, empty));
    let prior_parts = (words, (prior_cells, (publication, ((authority, Ghost(loan)), vacant))));
    &&& reader.id() == key.reader
    &&& (reader@.claimed() || reader@.taken)
    &&& !reader@.parked && !reader@.loaned() && !reader@.front_parked
    &&& 0 <= idx < key.window.cells.len()
    &&& !cells.contains_key(idx)
    &&& orig == (prior_parts, (writer, (parked, journal)))
    &&& LiveInterval::inv(key, orig)
    &&& authority.id() == key.reader
    &&& authority@ == reader@
    &&& prior_point.loc() == key.window.cells[idx as int]
    &&& (reader@.claimed() ==> (key.claim_history)(prior_point) == reader@.claim.unwrap().history)
}

pub(super) proof fn bounded_restore_in_spsc<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked live: LiveParts<R, E, V>,
    tracked reader: &mut PhysicalReader,
    tracked loan: FrontWordLoan<V>,
) -> (tracked out: LiveParts<R, E, V>)
    requires
        LiveInterval::inv(key, live),
        old(reader).id() == key.reader,
        old(reader)@.claimed(),
        loan.matches(*old(reader)),
        old(reader)@.loan_floor == Some(loan.cell().1@),
        (key.claim_history)(loan.cell().0) == old(reader)@.claim.unwrap().history,
        forall |a: AtomicPointsTo<V>, b: AtomicPointsTo<V>|
            #![trigger (key.claim_history)(a), (key.claim_history)(b)]
            (key.claim_history)(a) == (key.claim_history)(b) ==> a == b,
    ensures
        LiveInterval::inv(key, out),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress { loan_floor: None, ..old(reader)@ }),
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    live.0.1.1.1.0.0.agree(reader);
    let (index, entry) = live.0.1.1.1.0.1@.unwrap();
    let window = Window::from_parts(live.0.0);
    assert(window.first() == reader@.ticket);
    assert(index == key.index(reader@.ticket - 1));
    assert((key.claim_history)(entry.0) == reader@.claim.unwrap().history);
    assert((key.claim_history)(loan.cell().0) == reader@.claim.unwrap().history);
    assert(entry.0 == loan.cell().0);
    assert(entry.1@ == loan.cell().1@);
    assert(entry.1 == loan.cell().1);
    restore(key, live, reader, loan)
}

pub(super) proof fn bounded_borrow_front_word<'a, R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked live: &'a LiveParts<R, E, V>,
    tracked reader: &PhysicalReader,
) -> (tracked point: &'a AtomicPointsTo<V>)
    requires
        LiveInterval::inv(key, *live),
        reader.id() == key.reader,
        !reader@.taken && !reader@.parked && !reader@.loaned() && !reader@.front_parked,
    ensures
        ({
            let idx = key.index(spsc_front_ticket(*reader));
            &&& idx < key.window.cells.len()
            &&& live.0.1.0.contains_key(idx)
            &&& *point == live.0.1.0[idx].0
            &&& point.loc() == key.window.cells[idx as int]
            &&& (reader@.claimed() ==> (key.claim_history)(*point) == reader@.claim.unwrap().history)
        }),
{
    live_parts_valid(key, *live);
    physical_parts_valid(key, live.0);
    live.0.1.1.1.0.0.agree(reader);
    let idx = key.index(spsc_front_ticket(*reader));
    assert(idx < key.window.cells.len());
    if reader@.claimed() {
        let _full = claimed_front(key, live, reader);
    }
    &live.0.1.0.tracked_borrow(idx).0
}

pub(super) proof fn bounded_extract_front_word<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked spsc: SpscParts<R, E, V>,
    tracked reader: &PhysicalReader,
) -> (tracked out: (AtomicPointsTo<V>, BoundedFrontCtx<R, E, V>))
    requires
        SpscInterval::inv(SpscKey::Bounded(key), spsc),
        reader.id() == key.reader,
        reader@.claimed() || reader@.taken,
        !reader@.parked && !reader@.loaned() && !reader@.front_parked,
    ensures
        bounded_front_ctx_ready(key, out.1, out.0, *reader),
        out.0.loc() == key.window.cells[key.index(reader@.ticket - 1) as int],
        reader@.claimed() ==> (key.claim_history)(out.0) == reader@.claim.unwrap().history,
{
    reveal(bounded_front_ctx_ready);
    let tracked live = spsc_into_bounded(spsc, SpscKey::Bounded(key));
    let ghost orig = live;
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    live.0.1.1.1.0.0.agree(reader);
    let ghost idx = key.index(reader@.ticket - 1);
    assert(idx < key.window.cells.len());
    if reader@.claimed() {
        let _full = claimed_front(key, &live, reader);
    }
    let tracked ((words, (mut cells, (publication, ((authority, Ghost(loan)), vacant)))), (writer, (parked, journal))) = live;
    let tracked (point, empty) = cells.tracked_remove(idx);
    assert(cells.insert(idx, (point, empty)) =~= orig.0.1.0);
    (point, (words, cells, publication, authority, Ghost(loan), vacant, writer, parked, journal, empty, Ghost(orig)))
}

pub(super) proof fn bounded_finish_clear_ctx<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked ctx: BoundedFrontCtx<R, E, V>,
    tracked point: AtomicPointsTo<V>,
    prior_point: AtomicPointsTo<V>,
    tracked emptied: E,
    clear: StoreData,
    start: ThreadView,
    after: ThreadView,
    prev_stamp: nat,
    tracked reader: &mut PhysicalReader,
) -> (tracked out: SpscParts<R, E, V>)
    requires
        bounded_front_ctx_ready(key, ctx, prior_point, *old(reader)),
        old(reader)@.claimed(),
        start.contains(old(reader)@.seen),
        after.contains(start),
        clear.order == Ordering::Relaxed,
        sees_latest(prior_point, start, prev_stamp),
        start.contains(prior_point.hist().thread_view(old(reader)@.claim.unwrap().stamp)),
        store_relaxed(prior_point, point, start, after, key.vacancy, clear.timestamp, clear.message_view),
        (key.vacant)(key.index(old(reader)@.ticket - 1), emptied, after),
    ensures
        SpscInterval::inv(SpscKey::Bounded(key), out),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress { claim: None, seen: after, ..old(reader)@ }),
{
    reveal(bounded_front_ctx_ready);
    let tracked (words, mut cells, publication, authority, Ghost(loan), vacant, writer, parked, journal, empty, Ghost(orig)) = ctx;
    let ghost idx = key.index(reader@.ticket - 1);
    published_latest(prior_point, point, start, after, key.vacancy, prev_stamp, clear);
    cells.tracked_insert(idx, (point, empty));
    let tracked changed = ((words, (cells, (publication, ((authority, Ghost(loan)), vacant)))), (writer, (parked, journal)));
    assert(orig.0.1.0[idx].0 == prior_point);
    assert(changed.0.1.0[idx].0 == point);
    assert(changed.0.1.0 =~= orig.0.1.0.insert(idx, (point, orig.0.1.0[idx].1)));
    let tracked next = finish_clear_live(key, orig, changed, reader, clear, start, after, emptied);
    spsc_bounded(key, next)
}

pub(super) proof fn bounded_take_front_ctx<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked ctx: BoundedFrontCtx<R, E, V>,
    tracked point: AtomicPointsTo<V>,
    prior_point: AtomicPointsTo<V>,
    clear: StoreData,
    start: ThreadView,
    after: ThreadView,
    prev_stamp: nat,
    tracked reader: &mut PhysicalReader,
) -> (tracked out: SpscParts<R, E, V>)
    requires
        bounded_front_ctx_ready(key, ctx, prior_point, *old(reader)),
        old(reader)@.claimed(),
        start.contains(old(reader)@.seen),
        after.contains(start),
        clear.order == Ordering::Relaxed,
        sees_latest(prior_point, start, prev_stamp),
        start.contains(prior_point.hist().thread_view(old(reader)@.claim.unwrap().stamp)),
        store_relaxed(prior_point, point, start, after, key.vacancy, clear.timestamp, clear.message_view),
    ensures
        SpscInterval::inv(SpscKey::Bounded(key), out),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress { claim: None, taken: true, seen: after, ..old(reader)@ }),
{
    reveal(bounded_front_ctx_ready);
    let tracked (words, mut cells, publication, authority, Ghost(loan), vacant, writer, parked, journal, empty, Ghost(orig)) = ctx;
    let ghost idx = key.index(reader@.ticket - 1);
    published_latest(prior_point, point, start, after, key.vacancy, prev_stamp, clear);
    cells.tracked_insert(idx, (point, empty));
    let tracked changed = ((words, (cells, (publication, ((authority, Ghost(loan)), vacant)))), (writer, (parked, journal)));
    assert(orig.0.1.0[idx].0 == prior_point);
    assert(changed.0.1.0[idx].0 == point);
    assert(changed.0.1.0 =~= orig.0.1.0.insert(idx, (point, orig.0.1.0[idx].1)));
    let tracked next = take_front_live_spsc(key, orig, changed, reader, clear, start, after);
    spsc_bounded(key, next)
}

pub(in crate::queues::chunk) proof fn bounded_republish_front_ctx<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>,
    tracked ctx: BoundedFrontCtx<R, E, V>,
    tracked point: AtomicPointsTo<V>,
    prior_point: AtomicPointsTo<V>,
    tracked right: R,
    tracked claim: ClaimedPublication<R, V>,
    word: V,
    release: StoreData,
    start: ThreadView,
    after: ThreadView,
    tracked reader: &mut PhysicalReader,
) -> (tracked out: SpscParts<R, E, V>)
    requires
        bounded_front_ctx_ready(key, ctx, prior_point, *old(reader)),
        old(reader)@.taken,
        start.contains(old(reader)@.seen),
        after.contains(start),
        release.order == Ordering::Release,
        (key.payload)(word),
        word != key.vacancy,
        store_release(prior_point, point, start, after, word, release.timestamp, release.message_view),
        (key.records)(key.index(old(reader)@.ticket - 1), right, point,
            FrontMessage { stamp: release.timestamp, word, message: release.message_view }),
        Some(claim.registry()) == key.registry,
        claim.record().ticket == old(reader)@.ticket - 1,
        old(reader)@.seen.contains(claim.record().message.message),
        claim.ready(start),
        claim.record().cell == key.window.cells[key.index(old(reader)@.ticket - 1) as int],
        (key.same_item)(claim.record().payload, right),
    ensures
        SpscInterval::inv(SpscKey::Bounded(key), out),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.ticket - 1, taken: false, republished: true, seen: after, ..old(reader)@
        }),
{
    reveal(bounded_front_ctx_ready);
    let tracked (words, mut cells, publication, authority, Ghost(loan), vacant, writer, parked, journal, empty, Ghost(orig)) = ctx;
    let ghost idx = key.index(reader@.ticket - 1);
    cells.tracked_insert(idx, (point, empty));
    let tracked changed = ((words, (cells, (publication, ((authority, Ghost(loan)), vacant)))), (writer, (parked, journal)));
    assert(orig.0.1.0[idx].0 == prior_point);
    assert(changed.0.1.0[idx].0 == point);
    assert(changed.0.1.0 =~= orig.0.1.0.insert(idx, (point, orig.0.1.0[idx].1)));
    let tracked next = republish_taken_live_spsc(
        key, orig, changed, reader, right, claim, word, release, start, after,
    );
    spsc_bounded(key, next)
}

spec fn tagged_handoff_entry<T>(
    slots: Seq<TaggedSlot<T>>,
    i: usize,
    vacs: Map<usize, TaggedVacancy<T>>,
    pts: Map<usize, AtomicPointsTo<u8>>,
    empties: Map<usize, nat>,
    seen: ThreadView,
) -> bool {
    &&& i < slots.len()
    &&& vacs.contains_key(i)
    &&& pts.contains_key(i)
    &&& empties.contains_key(i)
    &&& tagged_vacancy(slots, i, vacs[i], seen)
    &&& pts[i].loc() == slots[i as int].state.loc()
    &&& seen_at(pts[i], seen, empties[i])
    &&& pts[i].hist().contains_timestamp(empties[i])
    &&& seen.contains(pts[i].hist().thread_view(empties[i]))
    &&& pts[i].covers_messages(empties[i], seen)
    &&& front_history(pts[i], empties[i], EMPTY, None)
}

/// Collects all non-LINK tagged slots from a `Handoff` into `Map<usize, TaggedVacantSlot<T>>`.
proof fn collect_tagged_handoff<T>(
    slots: Seq<TaggedSlot<T>>,
    link: usize,
    end: nat,
    tracked vacs: Map<usize, TaggedVacancy<T>>,
    tracked pts: Map<usize, AtomicPointsTo<u8>>,
    empties: Map<usize, nat>,
    tracked seen: ViewSeen,
) -> (tracked out: Map<usize, TaggedVacantSlot<T>>)
    requires
        link < slots.len(),
        end <= slots.len(),
        slots.len() <= usize::MAX,
        forall |i: usize| i < end && i != link ==>
            #[trigger] tagged_handoff_entry(slots, i, vacs, pts, empties, seen@),
    ensures
        forall |i: usize| #[trigger] out.contains_key(i) <==> (i < end && i != link),
        forall |i: usize| i < end && i != link ==>
            tagged_entry_vacant(slots[i as int], #[trigger] out[i], seen@),
    decreases end,
{
    if end == 0 {
        return Map::tracked_empty();
    }
    let i = (end - 1) as usize;
    if i == link {
        assert forall |j: usize| j < i && j != link implies
            #[trigger] tagged_handoff_entry(slots, j, vacs, pts, empties, seen@)
        by {
            assert(tagged_handoff_entry(slots, j, vacs, pts, empties, seen@));
        };
        return collect_tagged_handoff(slots, link, i as nat, vacs, pts, empties, seen);
    }
    assert(tagged_handoff_entry(slots, i, vacs, pts, empties, seen@));
    let ghost orig_vacs = vacs;
    let ghost orig_pts = pts;
    let tracked mut vacs = vacs;
    let tracked mut pts = pts;
    let tracked vac = vacs.tracked_remove(i);
    let tracked pt = pts.tracked_remove(i);
    assert forall |j: usize| j < i && j != link implies
        #[trigger] tagged_handoff_entry(slots, j, vacs, pts, empties, seen@)
    by {
        assert(tagged_handoff_entry(slots, j, orig_vacs, orig_pts, empties, seen@));
        assert(vacs[j] == orig_vacs[j]);
        assert(pts[j] == orig_pts[j]);
    };
    let tracked mut map = collect_tagged_handoff(slots, link, i as nat, vacs, pts, empties, seen);
    let tracked perm = take_tagged_vacancy(slots, i, vac, seen@, seen);
    prove_tagged_entry_vacant(slots[i as int], (perm, pt, Ghost((empties[i], seen@))), seen@);
    map.tracked_insert(i, (perm, pt, Ghost((empties[i], seen@))));
    map
}

/// Converts a tagged `Handoff` and LINK vacancy into `TaggedInitialization` (all slots but `link`),
/// the LINK slot's uninitialized payload cell, and the LINK slot's atomic tag word.
pub(super) proof fn tagged_handoff_to_but<T>(
    slots: Seq<TaggedSlot<T>>,
    link: usize,
    tracked handoff: Handoff<Option<TaggedRecord<T>>, TaggedVacancy<T>, u8>,
    tracked link_vac: TaggedVacancy<T>,
    tracked seen: ViewSeen,
) -> (tracked out: (TaggedInitialization<T>, TaggedLinkCell<T>, AtomicPointsTo<u8>))
    requires
        link < slots.len(),
        slots.len() <= usize::MAX,
        seen@.contains(handoff.consumer),
        seen@.contains(handoff.link_view),
        tagged_vacancy(slots, link, link_vac, handoff.link_view),
        forall |i: usize| #[trigger] handoff.rest.contains_key(i) <==> (i < slots.len() && i != link),
        forall |i: usize| #[trigger] handoff.rest.contains_key(i) ==>
            tagged_vacancy(slots, i, handoff.rest[i], handoff.consumer),
        forall |i: usize| #[trigger] handoff.points.contains_key(i) <==> i < slots.len(),
        forall |i: usize| #[trigger] handoff.empties.contains_key(i) <==> i < slots.len(),
        forall |i: usize| i < slots.len() ==> {
            &&& (#[trigger] handoff.points[i]).loc() == slots[i as int].state.loc()
            &&& seen_at(handoff.points[i], handoff.consumer, handoff.empties[i])
            &&& handoff.points[i].hist().contains_timestamp(handoff.empties[i])
            &&& handoff.consumer.contains(handoff.points[i].hist().thread_view(handoff.empties[i]))
            &&& handoff.points[i].covers_messages(handoff.empties[i], handoff.consumer)
            &&& front_history(
                handoff.points[i], handoff.empties[i], EMPTY,
                if i == link { Some(handoff.message) } else { None },
            )
        },
    ensures
        super::super::tagged_allocation::vacant_tagged_but(slots, out.0, link),
        out.0.1@ == seen@,
        out.1.id() == slots[link as int].value.id(),
        out.1.is_uninit(),
        out.2 == handoff.points[link],
{
    let ghost orig_pts = handoff.points;
    let tracked Handoff { rest, mut points, empties, .. } = handoff;
    let tracked tag = points.tracked_remove(link);
    assert forall |i: usize| i < slots.len() && i != link implies
        #[trigger] tagged_handoff_entry(slots, i, rest, points, empties, seen@)
    by {
        assert(rest.contains_key(i));
        assert(orig_pts.contains_key(i));
        assert(points.contains_key(i));
        assert(empties.contains_key(i));
        assert(points[i] == orig_pts[i]);
        super::super::tagged_allocation::tagged_vacancy_later(slots, i, rest[i], handoff.consumer, seen@);
        points[i].get_timestamp_monotonic(seen@, handoff.consumer);
        ThreadView::contains_trans(seen@, handoff.consumer, points[i].hist().thread_view(empties[i]));
        points[i].covers_later(empties[i], handoff.consumer, seen@);
    };
    let tracked map = collect_tagged_handoff(slots, link, slots.len(), rest, points, empties, seen);
    let tracked init = assemble_tagged_but(slots, map, seen, link);
    let tracked cell = take_tagged_vacancy(slots, link, link_vac, handoff.link_view, seen);
    (init, cell, tag)
}

/// Converts the non-LINK retired tagged slots from an MP chunk crossing into `TaggedInitialization`.
pub(super) proof fn tagged_mp_rest_to_but<T>(
    slots: Seq<TaggedSlot<T>>,
    link: usize,
    tracked rest: Map<usize, TaggedVacancy<T>>,
    tracked points: Map<usize, AtomicPointsTo<u8>>,
    empties: Map<usize, nat>,
    floor: ThreadView,
    tracked seen: ViewSeen,
) -> (tracked init: TaggedInitialization<T>)
    requires
        link < slots.len(),
        slots.len() <= usize::MAX,
        seen@.contains(floor),
        forall |i: usize| #[trigger] rest.contains_key(i) <==> (i < slots.len() && i != link),
        forall |i: usize| #[trigger] rest.contains_key(i) ==>
            tagged_vacancy(slots, i, rest[i], floor),
        forall |i: usize| #[trigger] points.contains_key(i) <==> (i < slots.len() && i != link),
        forall |i: usize| #[trigger] empties.contains_key(i) <==> i < slots.len(),
        forall |i: usize| i < slots.len() && i != link ==> {
            &&& (#[trigger] points[i]).loc() == slots[i as int].state.loc()
            &&& seen_at(points[i], floor, empties[i])
            &&& floor.contains(points[i].hist().thread_view(empties[i]))
            &&& points[i].covers_messages(empties[i], floor)
            &&& front_history(points[i], empties[i], EMPTY, None)
        },
    ensures
        super::super::tagged_allocation::vacant_tagged_but(slots, init, link),
        init.1@ == seen@,
{
    assert forall |i: usize| i < slots.len() && i != link implies
        #[trigger] tagged_handoff_entry(slots, i, rest, points, empties, seen@)
    by {
        assert(rest.contains_key(i));
        assert(points.contains_key(i));
        assert(empties.contains_key(i));
        super::super::tagged_allocation::tagged_vacancy_later(slots, i, rest[i], floor, seen@);
        points[i].get_timestamp_monotonic(seen@, floor);
        ThreadView::contains_trans(seen@, floor, points[i].hist().thread_view(empties[i]));
        points[i].covers_later(empties[i], floor, seen@);
    };
    let tracked map = collect_tagged_handoff(slots, link, slots.len(), rest, points, empties, seen);
    assemble_tagged_but(slots, map, seen, link)
}

spec fn compact_handoff_entry<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>,
    i: usize,
    pts: Map<usize, AtomicPointsTo<*mut u8>>,
    empties: Map<usize, nat>,
    seen: ThreadView,
) -> bool {
    &&& i < slots.len()
    &&& pts.contains_key(i)
    &&& empties.contains_key(i)
    &&& pts[i].loc() == slots[i as int].ptr.loc()
    &&& seen_at(pts[i], seen, empties[i])
    &&& pts[i].hist().contains_timestamp(empties[i])
    &&& seen.contains(pts[i].hist().thread_view(empties[i]))
    &&& pts[i].covers_messages(empties[i], seen)
    &&& front_history(pts[i], empties[i], ptr::null_mut::<u8>(), None)
}

/// Collects all non-LINK compact slots from a `Handoff` into `Map<usize, CompactVacantSlot>`.
proof fn collect_compact_handoff<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>,
    link: usize,
    end: nat,
    tracked pts: Map<usize, AtomicPointsTo<*mut u8>>,
    empties: Map<usize, nat>,
    tracked seen: ViewSeen,
) -> (tracked out: Map<usize, CompactVacantSlot>)
    requires
        link < slots.len(),
        end <= slots.len(),
        slots.len() <= usize::MAX,
        forall |i: usize| i < end && i != link ==>
            #[trigger] compact_handoff_entry(slots, i, pts, empties, seen@),
    ensures
        forall |i: usize| #[trigger] out.contains_key(i) <==> (i < end && i != link),
        forall |i: usize| i < end && i != link ==>
            compact_entry_vacant(slots[i as int], #[trigger] out[i], seen@),
    decreases end,
{
    if end == 0 {
        return Map::tracked_empty();
    }
    let i = (end - 1) as usize;
    if i == link {
        assert forall |j: usize| j < i && j != link implies
            #[trigger] compact_handoff_entry(slots, j, pts, empties, seen@)
        by {
            assert(compact_handoff_entry(slots, j, pts, empties, seen@));
        };
        return collect_compact_handoff(slots, link, i as nat, pts, empties, seen);
    }
    assert(compact_handoff_entry(slots, i, pts, empties, seen@));
    let ghost orig_pts = pts;
    let tracked mut pts = pts;
    let tracked pt = pts.tracked_remove(i);
    assert forall |j: usize| j < i && j != link implies
        #[trigger] compact_handoff_entry(slots, j, pts, empties, seen@)
    by {
        assert(compact_handoff_entry(slots, j, orig_pts, empties, seen@));
        assert(pts[j] == orig_pts[j]);
    };
    let tracked mut map = collect_compact_handoff(slots, link, i as nat, pts, empties, seen);
    prove_compact_entry_vacant(slots[i as int], (pt, Ghost((empties[i], seen@))), seen@);
    map.tracked_insert(i, (pt, Ghost((empties[i], seen@))));
    map
}

/// Converts a compact `Handoff` into `CompactInitialization` (all slots but `link`) and the LINK word.
pub(super) proof fn compact_handoff_to_but<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>,
    link: usize,
    tracked handoff: Handoff<Option<CompactRecord<T>>, (), *mut u8>,
    tracked seen: ViewSeen,
) -> (tracked out: (CompactInitialization, (), AtomicPointsTo<*mut u8>))
    requires
        link < slots.len(),
        slots.len() <= usize::MAX,
        seen@.contains(handoff.consumer),
        forall |i: usize| #[trigger] handoff.points.contains_key(i) <==> i < slots.len(),
        forall |i: usize| #[trigger] handoff.empties.contains_key(i) <==> i < slots.len(),
        forall |i: usize| i < slots.len() ==> {
            &&& (#[trigger] handoff.points[i]).loc() == slots[i as int].ptr.loc()
            &&& seen_at(handoff.points[i], handoff.consumer, handoff.empties[i])
            &&& handoff.points[i].hist().contains_timestamp(handoff.empties[i])
            &&& handoff.consumer.contains(handoff.points[i].hist().thread_view(handoff.empties[i]))
            &&& handoff.points[i].covers_messages(handoff.empties[i], handoff.consumer)
            &&& front_history(
                handoff.points[i], handoff.empties[i], ptr::null_mut::<u8>(),
                if i == link { Some(handoff.message) } else { None },
            )
        },
    ensures
        super::super::compact_allocation::vacant_compact_but(slots, out.0, link),
        out.0.1@ == seen@,
        out.2 == handoff.points[link],
{
    let ghost orig_pts = handoff.points;
    let tracked Handoff { mut points, empties, .. } = handoff;
    let tracked tag = points.tracked_remove(link);
    assert forall |i: usize| i < slots.len() && i != link implies
        #[trigger] compact_handoff_entry(slots, i, points, empties, seen@)
    by {
        assert(orig_pts.contains_key(i));
        assert(points.contains_key(i));
        assert(empties.contains_key(i));
        assert(points[i] == orig_pts[i]);
        points[i].get_timestamp_monotonic(seen@, handoff.consumer);
        ThreadView::contains_trans(seen@, handoff.consumer, points[i].hist().thread_view(empties[i]));
        points[i].covers_later(empties[i], handoff.consumer, seen@);
    };
    let tracked map = collect_compact_handoff(slots, link, slots.len(), points, empties, seen);
    let tracked init = assemble_compact_but(slots, map, seen, link);
    (init, (), tag)
}

/// Converts the non-LINK retired compact slots from an MP chunk crossing into `CompactInitialization`.
pub(super) proof fn compact_mp_rest_to_but<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>,
    link: usize,
    tracked points: Map<usize, AtomicPointsTo<*mut u8>>,
    empties: Map<usize, nat>,
    floor: ThreadView,
    tracked seen: ViewSeen,
) -> (tracked init: CompactInitialization)
    requires
        link < slots.len(),
        slots.len() <= usize::MAX,
        seen@.contains(floor),
        forall |i: usize| #[trigger] points.contains_key(i) <==> (i < slots.len() && i != link),
        forall |i: usize| #[trigger] empties.contains_key(i) <==> i < slots.len(),
        forall |i: usize| i < slots.len() && i != link ==> {
            &&& (#[trigger] points[i]).loc() == slots[i as int].ptr.loc()
            &&& seen_at(points[i], floor, empties[i])
            &&& floor.contains(points[i].hist().thread_view(empties[i]))
            &&& points[i].covers_messages(empties[i], floor)
            &&& front_history(points[i], empties[i], ptr::null_mut::<u8>(), None)
        },
    ensures
        super::super::compact_allocation::vacant_compact_but(slots, init, link),
        init.1@ == seen@,
{
    assert forall |i: usize| i < slots.len() && i != link implies
        #[trigger] compact_handoff_entry(slots, i, points, empties, seen@)
    by {
        assert(points.contains_key(i));
        assert(empties.contains_key(i));
        points[i].get_timestamp_monotonic(seen@, floor);
        ThreadView::contains_trans(seen@, floor, points[i].hist().thread_view(empties[i]));
        points[i].covers_later(empties[i], floor, seen@);
    };
    let tracked map = collect_compact_handoff(slots, link, slots.len(), points, empties, seen);
    assemble_compact_but(slots, map, seen, link)
}

pub(in crate::queues::chunk) type GrowingFrontCtx<R, E, V> = (
    GrowingSpscParts<R, E, V>,
    Life<Option<R>, E, V>,
    GhostVar<LifeReader<Option<R>, E>>,
    Ghost<LifeParts<Option<R>, E, V>>,
    Ghost<Life<Option<R>, E, V>>,
);

/// Unified proof-mode read context extracted from `SpscParts` before one exec atomic load.
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub(in crate::queues::chunk) tracked struct SpscReadCtx<R: Objective, E: Objective, V> {
    pub tracked bounded: Option<LiveParts<R, E, V>>,
    pub tracked growing: Option<GrowingFrontCtx<R, E, V>>,
}

/// Unified proof-mode write context extracted from `SpscParts` before one exec atomic store.
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub(in crate::queues::chunk) tracked struct SpscWriteCtx<R: Objective, E: Objective, V> {
    pub tracked bounded: Option<(BoundedFrontCtx<R, E, V>, Ghost<AtomicPointsTo<V>>)>,
    pub tracked growing: Option<GrowingFrontCtx<R, E, V>>,
}

pub(in crate::queues::chunk) open spec fn spsc_read_ctx_valid<R: Objective, E: Objective, V>(
    skey: SpscKey<R, E, V>,
    ctx: SpscReadCtx<R, E, V>,
    reader: PhysicalReader,
    rmeta: Option<GrowingReaderMeta<R, E, V>>,
    instance: Option<SpscTicketInstance>,
) -> bool {
    match skey {
        SpscKey::Bounded(bkey) => {
            &&& ctx.growing.is_none()
            &&& ctx.bounded matches Some(live)
            &&& LiveInterval::inv(bkey, live)
            &&& reader.id() == bkey.reader
            &&& !reader@.taken && !reader@.parked && !reader@.loaned() && !reader@.front_parked
        }
        SpscKey::Growing(gkey) => {
            &&& ctx.bounded.is_none()
            &&& ctx.growing matches Some((parts, rl, rl_reader, before_rl_parts, before_rl))
            &&& rmeta matches Some(rm)
            &&& instance == Some(rm.instance)
            &&& reader.id() == gkey.reader
            &&& reader@.loan_floor matches Some((tag, _)) && tag == 0
            &&& !reader@.taken && !reader@.parked && !reader@.front_parked
            &&& !parts.lives.contains_key(rm.generation)
            &&& Life::from_parts(before_rl_parts@) == before_rl@
            &&& rl == before_rl@
            &&& rl.valid()
            &&& rl.loaned_word.is_none()
            &&& rl.key == rm.life_key
            &&& rl.key.empty == gkey.vacancy
            &&& rl.key.full == gkey.payload
            &&& rl.key.link == gkey.link
            &&& rl.instance == rm.instance
            &&& rl_reader.id() == rl.key.reader
            &&& rl_reader@ == rl.reader@
            &&& rl.consumed == spsc_front_ticket(reader)
            &&& (rl.hold() is Loaned) == reader@.claimed()
            &&& (rl.hold() is Free) == !reader@.claimed()
            &&& rl.frozen matches Some(fr) ==> rl.key.first < fr
            &&& reader@.seen.contains(rl.floor)
            &&& rl.points.contains_key(rl.key.index(rl.consumed))
            &&& rl.points[rl.key.index(rl.consumed)].loc() == rl.key.cells[rl.key.index(rl.consumed) as int]
            &&& (reader@.claimed() ==>
                (gkey.claim_history)(rl.points[rl.key.index(rl.consumed)]) == reader@.claim.unwrap().history)
            &&& growing_spsc_valid(gkey, GrowingSpscParts {
                lives: parts.lives.insert(
                    rm.generation,
                    (before_rl_parts@, (Ghost((rm.instance, rm.share_id, rm.marker_claim)), rl_reader)),
                ),
                ..parts
            })
        }
    }
}

pub(in crate::queues::chunk) proof fn open_spsc_read<R: Objective, E: Objective, V>(
    skey: SpscKey<R, E, V>,
    tracked spsc: SpscParts<R, E, V>,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: Option<&GrowingReaderToken<R, E, V>>,
    tracked instance: Option<SpscTicketInstance>,
    tracked word_loan: Option<SpscFrontWordLoan<V>>,
    claim_history: spec_fn(AtomicPointsTo<V>) -> ClaimedHistory,
) -> (tracked ctx: SpscReadCtx<R, E, V>)
    requires
        SpscInterval::inv(skey, spsc),
        old(reader).id() == skey.reader(),
        !old(reader)@.taken && !old(reader)@.parked && !old(reader)@.front_parked,
        forall |a: AtomicPointsTo<V>, b: AtomicPointsTo<V>|
            #![trigger claim_history(a), claim_history(b)]
            claim_history(a) == claim_history(b) ==> a == b,
        match skey {
            SpscKey::Bounded(bkey) => {
                &&& bkey.claim_history == claim_history
                &&& match word_loan {
                    None => !old(reader)@.loaned(),
                    Some(SpscFrontWordLoan { bounded: Some(loan), growing: None }) => {
                        &&& old(reader)@.claimed()
                        &&& loan.matches(*old(reader))
                        &&& old(reader)@.loan_floor == Some(loan.cell().1@)
                        &&& claim_history(loan.cell().0) == old(reader)@.claim.unwrap().history
                    }
                    Some(_) => false,
                }
            }
            SpscKey::Growing(gkey) => {
                &&& gkey.claim_history == claim_history
                &&& rmeta matches Some(rm)
                &&& rm.id() == gkey.reader_meta
                &&& instance == Some(rm@.instance)
                &&& match word_loan {
                    None => old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
                    Some(SpscFrontWordLoan { bounded: None, growing: Some(pt) }) => {
                        &&& old(reader)@.claimed()
                        &&& old(reader)@.loan_floor matches Some((tag, _)) && tag == 2
                        &&& claim_history(pt) == old(reader)@.claim.unwrap().history
                    }
                    Some(_) => false,
                }
            }
        },
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@.ticket == old(reader)@.ticket,
        final(reader)@.published == old(reader)@.published,
        final(reader)@.claim == old(reader)@.claim,
        final(reader)@.seen == old(reader)@.seen,
        final(reader)@.parked == old(reader)@.parked,
        final(reader)@.taken == old(reader)@.taken,
        final(reader)@.republished == old(reader)@.republished,
        final(reader)@.front_parked == old(reader)@.front_parked,
        word_loan.is_none() ==> final(reader)@.loan_floor == old(reader)@.loan_floor,
        spsc_read_ctx_valid(
            skey, ctx, *final(reader),
            match rmeta { Some(rm) => Some(rm@), None => None },
            instance,
        ),
{
    match skey {
        SpscKey::Bounded(bkey) => {
            let tracked mut live = spsc_into_bounded(spsc, skey);
            if word_loan.is_some() {
                let tracked wl = word_loan.tracked_unwrap();
                let tracked loan = wl.bounded.tracked_unwrap();
                live = bounded_restore_in_spsc(bkey, live, reader, loan);
            }
            SpscReadCtx { bounded: Some(live), growing: None }
        }
        SpscKey::Growing(gkey) => {
            let tracked mut parts = spsc_into_growing(spsc, skey);
            let tracked rm = rmeta.tracked_unwrap();
            let tracked inst = instance.tracked_unwrap();
            if word_loan.is_some() {
                let tracked wl = word_loan.tracked_unwrap();
                let tracked pt = wl.growing.tracked_unwrap();
                parts = growing_restore_front_word(gkey, parts, inst.clone(), reader, rm, pt);
            }
            let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) =
                growing_open_front_life(gkey, parts, inst, reader, rm);
            let ghost idx = rl.key.index(rl.consumed);
            rl.key.index_is_mod(rl.consumed);
            rl.slot_words(idx);
            SpscReadCtx {
                bounded: None,
                growing: Some((parts, rl, rl_reader, before_rl_parts, before_rl)),
            }
        }
    }
}

pub(in crate::queues::chunk) proof fn borrow_spsc_read_point<'a, R: Objective, E: Objective, V>(
    skey: SpscKey<R, E, V>,
    tracked ctx: &'a SpscReadCtx<R, E, V>,
    tracked reader: &PhysicalReader,
    rmeta: Option<GrowingReaderMeta<R, E, V>>,
    instance: Option<SpscTicketInstance>,
) -> (tracked point: &'a AtomicPointsTo<V>)
    requires
        spsc_read_ctx_valid(skey, *ctx, *reader, rmeta, instance),
    ensures
        match skey {
            SpscKey::Bounded(bkey) => {
                let live = ctx.bounded.unwrap();
                let idx = bkey.index(spsc_front_ticket(*reader));
                &&& idx < bkey.window.cells.len()
                &&& live.0.1.0.contains_key(idx)
                &&& *point == live.0.1.0[idx].0
                &&& point.loc() == bkey.window.cells[idx as int]
                &&& (reader@.claimed() ==> (bkey.claim_history)(*point) == reader@.claim.unwrap().history)
            }
            SpscKey::Growing(gkey) => {
                let (_, rl, _, _, before_rl) = ctx.growing.unwrap();
                let idx = rl.key.index(rl.consumed);
                &&& idx < rl.key.cells.len()
                &&& *point == rl.points[idx]
                &&& *point == before_rl@.points[idx]
                &&& point.loc() == rl.key.cells[idx as int]
                &&& (reader@.claimed() ==> (gkey.claim_history)(*point) == reader@.claim.unwrap().history)
            }
        },
{
    if ctx.bounded.is_some() {
        let tracked live = ctx.bounded.tracked_borrow();
        let ghost bkey = match skey {
            SpscKey::Bounded(k) => k,
            SpscKey::Growing(_) => { assert(false); arbitrary() }
        };
        bounded_borrow_front_word(bkey, live, reader)
    } else {
        let tracked g = ctx.growing.tracked_borrow();
        let ghost idx = g.1.key.index(g.1.consumed);
        g.1.key.index_is_mod(g.1.consumed);
        g.1.slot_words(idx);
        g.1.points.tracked_borrow(idx)
    }
}

#[verifier::spinoff_prover]
pub(in crate::queues::chunk) proof fn close_spsc_reobserve<R: Objective, E: Objective, V>(
    skey: SpscKey<R, E, V>,
    tracked ctx: SpscReadCtx<R, E, V>,
    tracked reader: &PhysicalReader,
    tracked rmeta: Option<&GrowingReaderToken<R, E, V>>,
    instance: Option<SpscTicketInstance>,
) -> (tracked spsc: SpscParts<R, E, V>)
    requires
        reader@.claimed(),
        spsc_read_ctx_valid(
            skey, ctx, *reader,
            match rmeta { Some(rm) => Some(rm@), None => None },
            instance,
        ),
        match skey {
            SpscKey::Bounded(_) => true,
            SpscKey::Growing(gkey) => rmeta matches Some(rm) && rm.id() == gkey.reader_meta,
        },
    ensures
        SpscInterval::inv(skey, spsc),
{
    if ctx.bounded.is_some() {
        let tracked live = ctx.bounded.tracked_unwrap();
        let ghost bkey = match skey {
            SpscKey::Bounded(k) => k,
            SpscKey::Growing(_) => { assert(false); arbitrary() }
        };
        spsc_bounded(bkey, live)
    } else {
        let tracked (parts, rl, rl_reader, before_rl_parts, _before_rl) = ctx.growing.tracked_unwrap();
        let ghost gkey = match skey {
            SpscKey::Growing(k) => k,
            SpscKey::Bounded(_) => { assert(false); arbitrary() }
        };
        let tracked rm = rmeta.tracked_unwrap();
        let tracked next = growing_reobserve_front(
            gkey, parts, rl, rl_reader, before_rl_parts@, reader, rm,
        );
        spsc_growing(gkey, next)
    }
}

pub(in crate::queues::chunk) proof fn extract_spsc_front_word<R: Objective, E: Objective, V>(
    skey: SpscKey<R, E, V>,
    tracked spsc: SpscParts<R, E, V>,
    tracked reader: &PhysicalReader,
    tracked rmeta: Option<&GrowingReaderToken<R, E, V>>,
    tracked instance: Option<SpscTicketInstance>,
) -> (tracked out: (AtomicPointsTo<V>, SpscWriteCtx<R, E, V>))
    requires
        SpscInterval::inv(skey, spsc),
        reader.id() == skey.reader(),
        reader@.claimed() || reader@.taken,
        !reader@.parked && !reader@.front_parked,
        match skey {
            SpscKey::Bounded(_) => !reader@.loaned(),
            SpscKey::Growing(gkey) => {
                &&& reader@.loan_floor matches Some((tag, _)) && tag == 0
                &&& rmeta matches Some(rm)
                &&& rm.id() == gkey.reader_meta
                &&& instance == Some(rm@.instance)
            }
        },
    ensures
        match skey {
            SpscKey::Bounded(bkey) => {
                &&& out.1.growing.is_none()
                &&& out.1.bounded matches Some((ctx, prior_point))
                &&& prior_point@ == out.0
                &&& bounded_front_ctx_ready(bkey, ctx, prior_point@, *reader)
                &&& out.0.loc() == bkey.window.cells[bkey.index(reader@.ticket - 1) as int]
                &&& (reader@.claimed() ==> (bkey.claim_history)(out.0) == reader@.claim.unwrap().history)
            }
            SpscKey::Growing(gkey) => {
                let rm = rmeta.unwrap();
                &&& out.1.bounded.is_none()
                &&& out.1.growing matches Some((parts, rl, rl_reader, before_rl_parts, before_rl))
                &&& !parts.lives.contains_key(rm@.generation)
                &&& Life::from_parts(before_rl_parts@) == before_rl@
                &&& before_rl@.valid()
                &&& before_rl@.loaned_word.is_none()
                &&& before_rl@.key == rm@.life_key
                &&& before_rl@.instance == rm@.instance
                &&& before_rl@.consumed == reader@.ticket - 1
                &&& rl_reader.id() == before_rl@.key.reader
                &&& rl_reader@ == before_rl@.reader@
                &&& rl.without_word(before_rl@, before_rl@.key.index(before_rl@.consumed))
                &&& out.0 == before_rl@.points[before_rl@.key.index(before_rl@.consumed)]
                &&& out.0.loc() == before_rl@.key.cells[before_rl@.key.index(before_rl@.consumed) as int]
                &&& (reader@.claimed() ==> (gkey.claim_history)(out.0) == reader@.claim.unwrap().history)
                &&& growing_spsc_valid(gkey, GrowingSpscParts {
                    lives: parts.lives.insert(
                        rm@.generation,
                        (before_rl_parts@, (Ghost((rm@.instance, rm@.share_id, rm@.marker_claim)), rl_reader)),
                    ),
                    ..parts
                })
            }
        },
{
    match skey {
        SpscKey::Bounded(bkey) => {
            let tracked (point, ctx) = bounded_extract_front_word(bkey, spsc, reader);
            let ghost prior_point = point;
            (point, SpscWriteCtx { bounded: Some((ctx, Ghost(prior_point))), growing: None })
        }
        SpscKey::Growing(gkey) => {
            let tracked rm = rmeta.tracked_unwrap();
            let tracked inst = instance.tracked_unwrap();
            let tracked parts = spsc_into_growing(spsc, skey);
            let tracked (point, parts, rl, rl_reader, before_rl_parts, before_rl) =
                growing_extract_front_word(gkey, parts, inst, reader, rm);
            (
                point,
                SpscWriteCtx {
                    bounded: None,
                    growing: Some((parts, rl, rl_reader, before_rl_parts, before_rl)),
                },
            )
        }
    }
}

#[verifier::spinoff_prover]
proof fn close_spsc_retire_growing<R: Objective, E: Objective, V>(
    gkey: crate::queues::verus::growing_spsc::GrowingSpscKey<R, V>,
    tracked taken_spsc: SpscParts<R, E, V>,
    tracked inst: SpscTicketInstance,
    tracked reader: &mut PhysicalReader,
    tracked rm: &mut GrowingReaderToken<R, E, V>,
    tracked taken_vac: E,
) -> (tracked spsc: SpscParts<R, E, V>)
    requires
        SpscInterval::inv(SpscKey::Growing(gkey), taken_spsc),
        old(reader).id() == gkey.reader,
        old(rm).id() == gkey.reader_meta,
        inst == old(rm)@.instance,
        old(reader)@.loan_floor matches Some((tag, _)) && tag == 0,
        old(reader)@.taken,
        !old(reader)@.claimed() && !old(reader)@.republished && !old(reader)@.parked && !old(reader)@.front_parked,
        old(rm)@.taken_vacancy == Some(taken_vac),
        old(rm)@.pending_handoff.is_none(),
    ensures
        SpscInterval::inv(SpscKey::Growing(gkey), spsc),
        final(reader).id() == old(reader).id(),
        final(reader)@.ticket == old(reader)@.ticket,
        final(reader)@.published == old(reader)@.published,
        !final(reader)@.claimed() && !final(reader)@.taken && !final(reader)@.republished,
        !final(reader)@.parked && !final(reader)@.front_parked,
        final(reader)@.seen == old(reader)@.seen,
        final(reader)@.loan_floor == old(reader)@.loan_floor,
        final(rm).id() == old(rm).id(),
        final(rm)@ == (GrowingReaderMeta { taken_vacancy: None, ..old(rm)@ }),
{
    let tracked taken_parts = spsc_into_growing(taken_spsc, SpscKey::Growing(gkey));
    let tracked retired_parts = growing_retire_front(
        gkey, taken_parts, inst, reader, rm, taken_vac,
    );
    spsc_growing(gkey, retired_parts)
}

#[verifier::spinoff_prover]
pub(in crate::queues::chunk) proof fn close_spsc_take_poll<R: Objective, E: Objective, V>(
    skey: SpscKey<R, E, V>,
    tracked ctx: SpscWriteCtx<R, E, V>,
    tracked point: AtomicPointsTo<V>,
    tracked vac: E,
    clear: StoreData,
    start: ThreadView,
    after: ThreadView,
    prev_stamp: nat,
    front_seen: ThreadView,
    front_point: AtomicPointsTo<V>,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut Option<GrowingReaderToken<R, E, V>>,
    tracked instance: Option<SpscTicketInstance>,
) -> (tracked spsc: SpscParts<R, E, V>)
    requires
        old(reader).id() == skey.reader(),
        old(reader)@.claimed(),
        !old(reader)@.taken && !old(reader)@.republished && !old(reader)@.parked && !old(reader)@.front_parked,
        start.contains(old(reader)@.seen),
        start.contains(front_seen),
        after.contains(start),
        clear.order == Ordering::Relaxed,
        sees_latest(front_point, front_seen, prev_stamp),
        prev_stamp == old(reader)@.claim.unwrap().stamp,
        front_seen.contains(front_point.hist().thread_view(prev_stamp)),
        match skey {
            SpscKey::Bounded(bkey) => {
                &&& ctx.growing.is_none()
                &&& ctx.bounded matches Some((bctx, prior_point))
                &&& prior_point@ == front_point
                &&& !old(reader)@.loaned()
                &&& old(rmeta).is_none()
                &&& bounded_front_ctx_ready(bkey, bctx, prior_point@, *old(reader))
                &&& store_relaxed(prior_point@, point, start, after, bkey.vacancy, clear.timestamp, clear.message_view)
                &&& (bkey.vacant)(bkey.index(old(reader)@.ticket - 1), vac, after)
            }
            SpscKey::Growing(gkey) => {
                &&& ctx.bounded.is_none()
                &&& ctx.growing matches Some((parts, rl, rl_reader, before_rl_parts, before_rl))
                &&& old(reader)@.loan_floor matches Some((tag, _)) && tag == 0
                &&& *old(rmeta) matches Some(rm)
                &&& rm.id() == gkey.reader_meta
                &&& rm@.pending_handoff.is_none()
                &&& rm@.taken_vacancy.is_none()
                &&& instance == Some(rm@.instance)
                &&& !parts.lives.contains_key(rm@.generation)
                &&& Life::from_parts(before_rl_parts@) == before_rl@
                &&& before_rl@.valid()
                &&& before_rl@.loaned_word.is_none()
                &&& before_rl@.key == rm@.life_key
                &&& before_rl@.instance == rm@.instance
                &&& before_rl@.consumed == old(reader)@.ticket - 1
                &&& rl_reader.id() == before_rl@.key.reader
                &&& rl_reader@ == before_rl@.reader@
                &&& rl.without_word(before_rl@, before_rl@.key.index(before_rl@.consumed))
                &&& before_rl@.points[before_rl@.key.index(before_rl@.consumed)] == front_point
                &&& store_relaxed(
                    front_point, point, start, after, gkey.vacancy, clear.timestamp, clear.message_view,
                )
                &&& (before_rl@.key.vacant)(before_rl@.key.index(before_rl@.consumed), vac, after)
                &&& growing_spsc_valid(gkey, GrowingSpscParts {
                    lives: parts.lives.insert(
                        rm@.generation,
                        (before_rl_parts@, (Ghost((rm@.instance, rm@.share_id, rm@.marker_claim)), rl_reader)),
                    ),
                    ..parts
                })
            }
        },
    ensures
        SpscInterval::inv(skey, spsc),
        final(reader).id() == old(reader).id(),
        final(reader)@.ticket == old(reader)@.ticket,
        final(reader)@.published == old(reader)@.published,
        !final(reader)@.claimed() && !final(reader)@.taken && !final(reader)@.republished,
        !final(reader)@.parked && !final(reader)@.front_parked,
        final(reader)@.seen == after,
        skey.is_bounded() ==> !final(reader)@.loaned() && final(rmeta).is_none(),
        !skey.is_bounded() ==> {
            &&& final(reader)@.loan_floor == old(reader)@.loan_floor
            &&& *old(rmeta) matches Some(orm)
            &&& *final(rmeta) matches Some(nrm)
            &&& nrm.id() == orm.id()
            &&& nrm@ == orm@
        },
{
    if ctx.bounded.is_some() {
        let tracked (bctx, prior_point) = ctx.bounded.tracked_unwrap();
        let ghost bkey = match skey {
            SpscKey::Bounded(k) => k,
            SpscKey::Growing(_) => { assert(false); arbitrary() }
        };
        prior_point@.get_timestamp_monotonic(start, front_seen);
        ThreadView::contains_trans(start, front_seen, front_point.hist().thread_view(prev_stamp));
        bounded_finish_clear_ctx(
            bkey, bctx, point, prior_point@, vac, clear, start, after, prev_stamp, reader,
        )
    } else {
        let ghost gkey = match skey {
            SpscKey::Growing(k) => k,
            SpscKey::Bounded(_) => { assert(false); arbitrary() }
        };
        let tracked (taken_spsc, taken_vac) = close_spsc_take_transfer(
            skey, ctx, point, vac, clear, start, after, prev_stamp, front_seen, front_point,
            reader, rmeta,
        );
        let tracked rm = rmeta.tracked_borrow_mut();
        close_spsc_retire_growing(
            gkey, taken_spsc, instance.tracked_unwrap(), reader, rm, taken_vac,
        )
    }
}

#[verifier::spinoff_prover]
pub(in crate::queues::chunk) proof fn close_spsc_take_transfer<R: Objective, E: Objective, V>(
    skey: SpscKey<R, E, V>,
    tracked ctx: SpscWriteCtx<R, E, V>,
    tracked point: AtomicPointsTo<V>,
    tracked vac: E,
    clear: StoreData,
    start: ThreadView,
    after: ThreadView,
    prev_stamp: nat,
    front_seen: ThreadView,
    front_point: AtomicPointsTo<V>,
    tracked reader: &mut PhysicalReader,
    tracked rmeta: &mut Option<GrowingReaderToken<R, E, V>>,
) -> (tracked out: (SpscParts<R, E, V>, E))
    requires
        old(reader).id() == skey.reader(),
        old(reader)@.claimed(),
        !old(reader)@.taken && !old(reader)@.republished && !old(reader)@.parked && !old(reader)@.front_parked,
        start.contains(old(reader)@.seen),
        start.contains(front_seen),
        after.contains(start),
        clear.order == Ordering::Relaxed,
        sees_latest(front_point, front_seen, prev_stamp),
        prev_stamp == old(reader)@.claim.unwrap().stamp,
        front_seen.contains(front_point.hist().thread_view(prev_stamp)),
        match skey {
            SpscKey::Bounded(bkey) => {
                &&& ctx.growing.is_none()
                &&& ctx.bounded matches Some((bctx, prior_point))
                &&& prior_point@ == front_point
                &&& !old(reader)@.loaned()
                &&& old(rmeta).is_none()
                &&& bounded_front_ctx_ready(bkey, bctx, prior_point@, *old(reader))
                &&& store_relaxed(prior_point@, point, start, after, bkey.vacancy, clear.timestamp, clear.message_view)
            }
            SpscKey::Growing(gkey) => {
                &&& ctx.bounded.is_none()
                &&& ctx.growing matches Some((parts, rl, rl_reader, before_rl_parts, before_rl))
                &&& old(reader)@.loan_floor matches Some((tag, _)) && tag == 0
                &&& *old(rmeta) matches Some(rm)
                &&& rm.id() == gkey.reader_meta
                &&& !parts.lives.contains_key(rm@.generation)
                &&& Life::from_parts(before_rl_parts@) == before_rl@
                &&& before_rl@.valid()
                &&& before_rl@.loaned_word.is_none()
                &&& before_rl@.key == rm@.life_key
                &&& before_rl@.instance == rm@.instance
                &&& before_rl@.consumed == old(reader)@.ticket - 1
                &&& rl_reader.id() == before_rl@.key.reader
                &&& rl_reader@ == before_rl@.reader@
                &&& rl.without_word(before_rl@, before_rl@.key.index(before_rl@.consumed))
                &&& before_rl@.points[before_rl@.key.index(before_rl@.consumed)] == front_point
                &&& store_relaxed(
                    front_point, point, start, after, gkey.vacancy, clear.timestamp, clear.message_view,
                )
                &&& (before_rl@.key.vacant)(before_rl@.key.index(before_rl@.consumed), vac, after)
                &&& growing_spsc_valid(gkey, GrowingSpscParts {
                    lives: parts.lives.insert(
                        rm@.generation,
                        (before_rl_parts@, (Ghost((rm@.instance, rm@.share_id, rm@.marker_claim)), rl_reader)),
                    ),
                    ..parts
                })
            }
        },
    ensures
        SpscInterval::inv(skey, out.0),
        out.1 == vac,
        final(reader).id() == old(reader).id(),
        final(reader)@.ticket == old(reader)@.ticket,
        final(reader)@.published == old(reader)@.published,
        !final(reader)@.claimed() && final(reader)@.taken && !final(reader)@.republished,
        !final(reader)@.parked && !final(reader)@.front_parked,
        final(reader)@.seen == after,
        skey.is_bounded() ==> !final(reader)@.loaned() && final(rmeta).is_none(),
        !skey.is_bounded() ==> {
            &&& final(reader)@.loan_floor == old(reader)@.loan_floor
            &&& *old(rmeta) matches Some(orm)
            &&& *final(rmeta) matches Some(nrm)
            &&& nrm.id() == orm.id()
            &&& nrm@ == (GrowingReaderMeta { taken_vacancy: Some(vac), ..orm@ })
        },
{
    if ctx.bounded.is_some() {
        let tracked (bctx, prior_point) = ctx.bounded.tracked_unwrap();
        let ghost bkey = match skey {
            SpscKey::Bounded(k) => k,
            SpscKey::Growing(_) => { assert(false); arbitrary() }
        };
        prior_point@.get_timestamp_monotonic(start, front_seen);
        ThreadView::contains_trans(start, front_seen, front_point.hist().thread_view(prev_stamp));
        let tracked spsc = bounded_take_front_ctx(
            bkey, bctx, point, prior_point@, clear, start, after, prev_stamp, reader,
        );
        (spsc, vac)
    } else {
        let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) = ctx.growing.tracked_unwrap();
        let ghost gkey = match skey {
            SpscKey::Growing(k) => k,
            SpscKey::Bounded(_) => { assert(false); arbitrary() }
        };
        let tracked rm = rmeta.tracked_borrow_mut();
        let tracked (taken_parts, taken_vac) = growing_take_front(
            gkey, parts, rl, rl_reader, before_rl_parts@, before_rl@,
            vac, point, clear, start, after, after, reader, rm,
        );
        (spsc_growing(gkey, taken_parts), taken_vac)
    }
}

} // verus!
