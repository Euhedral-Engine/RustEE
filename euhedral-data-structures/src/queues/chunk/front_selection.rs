// verus: proven
//! The slot-state Acquire for the original bounded consumer cursor.

use super::link_clear::LinkWord;
use super::{CompactPointer, PointerSlot, TaggedSlot};
#[cfg(verus_keep_ghost)]
use super::{EMPTY, FULL};
use crate::queues::queue_utils::compact_slot_state;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;

use super::boxed_storage::{CompactReadParts, TaggedReadParts, TaggedVacancy};
pub(in crate::queues) use super::boxed_storage::{SelectionInvariant, SlotObservation};
#[cfg(verus_keep_ghost)]
use super::compact_allocation::compact_payload_word;
#[cfg(verus_keep_ghost)]
use super::tagged_allocation::tagged_payload_word;
use crate::queues::consumer_reader::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{PhysicalKey, ReaderProgress};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::{Objective, ViewSeen};

#[cfg(verus_keep_ghost)]
pub(super) mod proof;

verus! {

/// Only the queue can invoke the sealed adapter directly.
pub struct SelectionKey(());

pub(in crate::queues) open spec fn selection_completed<S: FrontWord>(
    cell: CellId, shared: &SelectionInvariant<S>, prior: ReaderProgress, reader: PhysicalReader,
    start: ThreadView, after: ThreadView, state: u8, evidence: SlotObservation<S>,
) -> bool {
    let read = evidence.1@;
    let key = shared.constant();
    &&& read.at(cell, prior.ticket, key.index(prior.ticket), key.vacancy, start, after)
    &&& read.follows_vacancy_floor(prior.seen)
    &&& state == if read.publication.is_some() { FULL } else { EMPTY }
    &&& evidence.0.is_some() == read.publication.is_some()
    &&& evidence.2.is_some() == read.publication.is_some()
    &&& evidence.2 matches Some(claim) ==> {
        &&& Some(claim.registry()) == key.registry
        &&& claim.record().ticket == read.ticket
        &&& claim.record().cell == read.point.loc()
        &&& claim.record().message == read.publication.unwrap()
        &&& claim.record().payload == evidence.0.unwrap()
        &&& (key.records)(read.index, evidence.0.unwrap(), read.point, read.publication.unwrap())
    }
    &&& reader.id() == key.reader
    &&& reader@.published == prior.published
    &&& reader@.seen == prior.seen
    &&& !reader@.parked &&& !reader@.loaned()
    &&& after.contains(start)
    &&& if state == EMPTY {
        reader@ == prior
    } else {
        &&& reader@.ticket == prior.ticket + 1
        &&& reader@.claim matches Some(claim)
            && claim.slot == read.point.loc() && claim.stamp == read.read.timestamp
            && claim.history == (key.claim_history)(read.point)
    }
}

pub(in crate::queues) closed spec fn selection_key_matches<S: FrontWord>(
    shared: &SelectionInvariant<S>,
) -> bool {
    S::matches_key(shared.constant())
}

pub(in crate::queues) open spec fn selection_ready<S: FrontWord>(
    slot: &S, shared: &SelectionInvariant<S>, reader: PhysicalReader, view: ThreadView,
) -> bool {
    let key = shared.constant();
    &&& selection_key_matches::<S>(shared)
    &&& reader.id() == key.reader
    &&& reader@.at_published_head() &&& !reader@.parked
    &&& view.contains(reader@.seen)
    &&& key.index(reader@.ticket) < key.window.cells.len()
    &&& slot.link_location() == key.window.cells[key.index(reader@.ticket) as int]
}

pub(in crate::queues) trait FrontWord: LinkWord {
    type Record: Objective;
    type Vacancy: Objective;

    spec fn matches_key(key: PhysicalKey<Self::Record, Self::Vacancy, Self::MarkerWord>) -> bool;
}

pub(in crate::queues) trait FrontSelection: FrontWord {
    fn select_front(
        slot: &Self, key: SelectionKey,
        Tracked(shared): Tracked<&SelectionInvariant<Self>>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (result: (u8, Tracked<SlotObservation<Self>>))
        requires selection_ready(slot, shared, *old(reader), old(view)@),
        ensures selection_completed::<Self>(slot.link_location(), shared, old(reader)@, *final(reader),
            old(view)@, final(view)@, result.0, result.1@),
        opens_invariants [shared.namespace()]
        no_unwind;
}

impl<T> FrontWord for TaggedSlot<T> {
    type Record = TaggedReadParts<T>;
    type Vacancy = TaggedVacancy<T>;

    closed spec fn matches_key(key: PhysicalKey<Self::Record, Self::Vacancy, Self::MarkerWord>) -> bool {
        key.vacancy == EMPTY && key.payload == tagged_payload_word()
    }
}

impl<T: CompactPointer> FrontWord for PointerSlot<T> {
    type Record = CompactReadParts<T>;
    type Vacancy = ();

    closed spec fn matches_key(key: PhysicalKey<Self::Record, Self::Vacancy, Self::MarkerWord>) -> bool {
        key.vacancy == core::ptr::null_mut::<u8>() && key.payload == compact_payload_word()
    }
}

} // verus!

#[verus_verify]
impl<T> FrontSelection for TaggedSlot<T> {
    #[inline(always)]
    fn select_front(
        slot: &Self,
        _key: SelectionKey,
        _shared: Tracked<&SelectionInvariant<Self>>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
    ) -> (u8, Tracked<SlotObservation<Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked owned;
            let ghost read;
            let tracked claim;
        }
        proof_decl! { super::link_clear::expose_tagged_link_words(slot, EMPTY); }
        let raw = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => (Tracked(owned), Ghost(read), Tracked(claim)) }
            slot.state
                .claim_bounded::<TaggedReadParts<T>, TaggedVacancy<T>>()
        };
        verus_exec_expr! { (raw, Tracked((owned, Ghost(read), claim))) }
    }
}

#[verus_verify]
impl<T: CompactPointer> FrontSelection for PointerSlot<T> {
    #[inline(always)]
    fn select_front(
        slot: &Self,
        _key: SelectionKey,
        _shared: Tracked<&SelectionInvariant<Self>>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
    ) -> (u8, Tracked<SlotObservation<Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked owned;
            let ghost read;
            let tracked claim;
        }
        proof_decl! { super::link_clear::expose_compact_link_words(slot, core::ptr::null_mut()); }
        let raw = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => (Tracked(owned), Ghost(read), Tracked(claim)) }
            slot.ptr.claim_bounded::<CompactReadParts<T>, ()>()
        };
        let state = compact_slot_state(raw.addr());
        verus_exec_expr! { (state, Tracked((owned, Ghost(read), claim))) }
    }
}

/// Observes the slot once. The verified caller supplies the exact bounded current reader.
#[verus_verify]
#[inline(always)]
#[verus_spec(state =>
    with Tracked(shared): Tracked<&SelectionInvariant<S>>, Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(view): Tracked<&mut ViewSeen> -> observed: Tracked<SlotObservation<S>>
    requires selection_ready(slot, shared, *old(reader), old(view)@),
    ensures selection_completed::<S>(slot.link_location(), shared, old(reader)@, *final(reader), old(view)@, final(view)@, state, observed@),
    opens_invariants [shared.namespace()]
    no_unwind
)]
pub(in crate::queues) fn observe<S: FrontSelection>(slot: &S) -> u8 {
    let (state, _observation) = verus_exec_expr! {
        S::select_front(slot, SelectionKey(()), Tracked(shared), Tracked(reader), Tracked(view))
    };
    proof_with! { |= _observation }
    state
}
