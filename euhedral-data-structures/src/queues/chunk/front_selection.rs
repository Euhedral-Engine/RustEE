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
pub(in crate::queues) use super::boxed_storage::{
    PriorFront, RetainedPoint, SelectionInvariant, SlotObservation,
};
#[cfg(verus_keep_ghost)]
use super::compact_allocation::compact_payload_word;
#[cfg(verus_keep_ghost)]
use super::tagged_allocation::tagged_payload_word;
use super::trusted_drop::{CompactReadable, TaggedReadable};
use crate::queues::consumer_reader::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::physical::physical_cells;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{FrontClaim, PhysicalKey, ReaderProgress};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::{Objective, ViewSeen};

#[cfg(verus_keep_ghost)]
pub(super) mod proof;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use proof::Marker;

verus! {

/// Only the queue can invoke the sealed adapter directly.
pub struct SelectionKey(());

pub(in crate::queues) open spec fn selection_completed<S: FrontWord>(
    cell: CellId, shared: &SelectionInvariant<S>, previous: PriorFront<S>, prior: ReaderProgress,
    reader: PhysicalReader, start: ThreadView, after: ThreadView, state: u8, evidence: SlotObservation<S>,
) -> bool {
    let read = evidence.1@;
    let key = shared.constant();
    &&& read.at(cell, prior.published, key.index(prior.published), key.vacancy, start, after)
    &&& read.follows_vacancy_floor(prior.seen)
    &&& state == if read.publication.is_some() { FULL } else { EMPTY }
    &&& read.publication.is_some() ==> (key.payload)(read.word)
    &&& evidence.0.is_some() == (previous.is_none() && read.publication.is_some())
    &&& evidence.2.is_some() == (previous.is_none() && read.publication.is_some())
    &&& evidence.2 matches Some(claim) ==> {
        &&& Some(claim.registry()) == key.registry
        &&& claim.record().ticket == read.ticket
        &&& claim.record().cell == read.point.loc()
        &&& claim.ready(read.publication.unwrap().message)
        &&& claim.record().message == read.publication.unwrap()
        &&& claim.record().payload == evidence.0.unwrap()
        &&& (key.records)(read.index, evidence.0.unwrap(), read.point, read.publication.unwrap())
    }
    &&& reader.id() == key.reader
    &&& reader@.published == prior.published
    &&& reader@.seen == prior.seen
    &&& !reader@.parked
    &&& !reader@.taken
    &&& reader@.republished == prior.republished
    &&& reader@.front_parked == prior.front_parked
    &&& after.contains(start)
    &&& match previous {
        None => {
            &&& !reader@.loaned()
            &&& if state == EMPTY {
                reader@ == prior
            } else {
                &&& reader@.ticket == prior.ticket + 1
                &&& reader@.claim matches Some(claim)
                    && claim.slot == read.point.loc() && claim.stamp == read.read.timestamp
                    && claim.history == (key.claim_history)(read.point)
            }
        },
        Some(front) => {
            &&& state == FULL
            &&& reader@ == prior
            &&& read.point == front.point
            &&& read.publication == front.publication
            &&& read.read.timestamp == front.read.timestamp
            &&& read.read.message_view == front.read.message_view
        },
    }
}

pub(in crate::queues) closed spec fn selection_key_matches<S: FrontWord>(
    shared: &SelectionInvariant<S>,
) -> bool {
    shared.is_bounded() && S::matches_key(shared.constant())
}

pub(in crate::queues) proof fn expose_selection_key_bounded<S: FrontWord>(
    shared: &SelectionInvariant<S>,
)
    requires selection_key_matches::<S>(shared),
    ensures shared.is_bounded(),
{}

/// The reader either sits at the published head or holds the same front it already observed.
pub(in crate::queues) open spec fn front_repeat_ready<S: FrontWord>(
    key: PhysicalKey<S::Record, S::Vacancy, S::MarkerWord>, cell: CellId, reader: PhysicalReader,
    view: ThreadView, retained: RetainedPoint<'_, S>, previous: PriorFront<S>,
) -> bool {
    &&& previous.is_some() == retained.is_some()
    &&& match previous {
        None => reader@.at_published_head() && !reader@.republished && !reader@.front_parked,
        Some(prior) => {
            &&& S::retains_front()
            &&& reader@.loaned()
            &&& reader@.claim == Some(FrontClaim {
                slot: cell, stamp: prior.read.timestamp, history: (key.claim_history)(prior.point),
            })
            &&& prior.at(cell, reader@.published, key.index(reader@.published), key.vacancy, prior.before, prior.after)
            &&& prior.publication.is_some()
            &&& prior.follows_vacancy_floor(reader@.seen)
            &&& *retained.unwrap() == prior.point
            &&& view.contains(prior.after)
            &&& (key.payload)(prior.word)
        },
    }
}

pub(in crate::queues) open spec fn selection_ready<S: FrontWord>(
    slot: &S, shared: &SelectionInvariant<S>, reader: PhysicalReader, view: ThreadView,
    retained: RetainedPoint<'_, S>, previous: PriorFront<S>,
) -> bool {
    let key = shared.constant();
    &&& selection_key_matches::<S>(shared)
    &&& reader.id() == key.reader
    &&& !reader@.parked
    &&& view.contains(reader@.seen)
    &&& key.index(reader@.published) < key.window.cells.len()
    &&& slot.link_location() == key.window.cells[key.index(reader@.published) as int]
    &&& front_repeat_ready::<S>(key, slot.link_location(), reader, view, retained, previous)
}

pub(in crate::queues) trait FrontWord: LinkWord {
    type Record: Objective;
    type Vacancy: Objective;
    type FrontReadable;

    spec fn matches_key(key: PhysicalKey<Self::Record, Self::Vacancy, Self::MarkerWord>) -> bool;

    /// Whether a receiver can hold the selected front across repeated selections.
    spec fn retains_front() -> bool;
}

pub(in crate::queues) trait FrontSelection: FrontWord {
    fn select_front<'a>(
        slot: &Self, key: SelectionKey,
        Tracked(shared): Tracked<&SelectionInvariant<Self>>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(retained): Tracked<RetainedPoint<'a, Self>>, Ghost(previous): Ghost<PriorFront<Self>>,
    ) -> (result: (u8, Tracked<SlotObservation<Self>>))
        requires selection_ready(slot, shared, *old(reader), old(view)@, retained, previous),
        ensures selection_completed::<Self>(slot.link_location(), shared, previous, old(reader)@, *final(reader),
            old(view)@, final(view)@, result.0, result.1@),
        opens_invariants [shared.namespace()]
        no_unwind;
}

impl<T> FrontWord for TaggedSlot<T> {
    type Record = TaggedReadParts<T>;
    type Vacancy = TaggedVacancy<T>;
    type FrontReadable = TaggedReadable<T>;

    closed spec fn matches_key(key: PhysicalKey<Self::Record, Self::Vacancy, Self::MarkerWord>) -> bool {
        key.vacancy == EMPTY && key.payload == tagged_payload_word()
    }

    closed spec fn retains_front() -> bool { false }
}

impl<T: CompactPointer> FrontWord for PointerSlot<T> {
    type Record = CompactReadParts<T>;
    type Vacancy = ();
    type FrontReadable = CompactReadable<T>;

    closed spec fn matches_key(key: PhysicalKey<Self::Record, Self::Vacancy, Self::MarkerWord>) -> bool {
        key.vacancy == core::ptr::null_mut::<u8>() && key.payload == compact_payload_word()
    }

    closed spec fn retains_front() -> bool { true }
}

/// A compact receiver can hold the selected front across repeated selections. A repeated peek is
/// the one client of the retained-front arm of `front_repeat_ready`.
pub(in crate::queues) proof fn compact_retains_front<T: CompactPointer>()
    ensures <PointerSlot<T> as FrontWord>::retains_front(),
{}

/// The compact protocol's shared key is the key its slot selection expects, and its window
/// cells are the selected slots' own words.
pub(in crate::queues) proof fn compact_selection_facts<T: CompactPointer>(
    shared: &SelectionInvariant<PointerSlot<T>>, slots: Seq<PointerSlot<T>>,
)
    requires
        shared.is_bounded(),
        shared.constant().vacancy == core::ptr::null_mut::<u8>(),
        shared.constant().payload == compact_payload_word(),
        shared.constant().window.cells == physical_cells(slots, |slot: PointerSlot<T>| slot.bounded_word()),
    ensures
        selection_key_matches::<PointerSlot<T>>(shared),
        shared.constant().window.cells == physical_cells(slots, |slot: PointerSlot<T>| slot.link_location()),
{
    assert forall |i: int| 0 <= i < slots.len()
        implies #[trigger] slots[i].link_location() == slots[i].bounded_word() by {
        slots[i].bounded_word_is_tag();
        super::link_clear::expose_compact_link_words(&slots[i], core::ptr::null_mut());
    };
    assert(physical_cells(slots, |slot: PointerSlot<T>| slot.link_location())
        =~= physical_cells(slots, |slot: PointerSlot<T>| slot.bounded_word()));
}

/// The tagged protocol's shared key is the key its slot selection expects, and its window
/// cells are the selected slots' own words.
pub(in crate::queues) proof fn tagged_selection_facts<T>(
    shared: &SelectionInvariant<TaggedSlot<T>>, slots: Seq<TaggedSlot<T>>,
)
    requires
        shared.is_bounded(),
        shared.constant().vacancy == EMPTY,
        shared.constant().payload == tagged_payload_word(),
        shared.constant().window.cells == physical_cells(slots, |slot: TaggedSlot<T>| slot.bounded_word()),
    ensures
        selection_key_matches::<TaggedSlot<T>>(shared),
        shared.constant().window.cells == physical_cells(slots, |slot: TaggedSlot<T>| slot.link_location()),
{
    assert forall |i: int| 0 <= i < slots.len()
        implies #[trigger] slots[i].link_location() == slots[i].bounded_word() by {
        slots[i].bounded_word_is_tag();
        super::link_clear::expose_tagged_link_words(&slots[i], EMPTY);
    };
    assert(physical_cells(slots, |slot: TaggedSlot<T>| slot.link_location())
        =~= physical_cells(slots, |slot: TaggedSlot<T>| slot.bounded_word()));
}

} // verus!

#[verus_verify]
impl<T> FrontSelection for TaggedSlot<T> {
    #[inline(always)]
    fn select_front<'a>(
        slot: &Self,
        _key: SelectionKey,
        _shared: Tracked<&SelectionInvariant<Self>>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
        _retained: Tracked<RetainedPoint<'a, Self>>,
        _previous: Ghost<PriorFront<Self>>,
    ) -> (u8, Tracked<SlotObservation<Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked retained = _retained.get();
            let ghost previous = _previous@;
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
    fn select_front<'a>(
        slot: &Self,
        _key: SelectionKey,
        _shared: Tracked<&SelectionInvariant<Self>>,
        _reader: Tracked<&mut PhysicalReader>,
        _view: Tracked<&mut ViewSeen>,
        _retained: Tracked<RetainedPoint<'a, Self>>,
        _previous: Ghost<PriorFront<Self>>,
    ) -> (u8, Tracked<SlotObservation<Self>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked retained = _retained.get();
            let ghost previous = _previous@;
            let tracked owned;
            let ghost read;
            let tracked claim;
        }
        proof_decl! { super::link_clear::expose_compact_link_words(slot, core::ptr::null_mut()); }
        let raw = {
            proof_with! {
                Tracked(shared), Tracked(reader), Tracked(view), Tracked(retained), Ghost(previous)
                    => (Tracked(owned), Ghost(read), Tracked(claim))
            }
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
        Tracked(view): Tracked<&mut ViewSeen>, Tracked(retained): Tracked<RetainedPoint<'_, S>>,
        Ghost(previous): Ghost<PriorFront<S>> -> observed: Tracked<SlotObservation<S>>
    requires selection_ready(slot, shared, *old(reader), old(view)@, retained, previous),
    ensures selection_completed::<S>(slot.link_location(), shared, previous, old(reader)@, *final(reader),
        old(view)@, final(view)@, state, observed@),
    opens_invariants [shared.namespace()]
    no_unwind
)]
pub(in crate::queues) fn observe<S: FrontSelection>(slot: &S) -> u8 {
    let (state, _observation) = verus_exec_expr! {
        S::select_front(slot, SelectionKey(()), Tracked(shared), Tracked(reader), Tracked(view),
            Tracked(retained), Ghost(previous))
    };
    proof_with! { |= _observation }
    state
}
