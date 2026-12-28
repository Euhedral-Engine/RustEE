// verus: proven
//! Objective custody of the physical tagged slot publication.

use super::{EMPTY, FULL, Ordering, PublishedValue, ReadableValue, StoreData, TaggedSlot};
use crate::queues::chunk::retirement::packet::TaggedTerminal;
use crate::queues::chunk::retirement::packet::{prepare_complete, tagged_key};
use crate::queues::chunk::retirement::sealed::SlotRetirement;
use crate::queues::chunk::retirement::slots::pack_tagged;
use crate::queues::chunk::tagged_allocation::{self, TaggedInitialization, tagged_vacancy};
use crate::queues::consumer_reader::{ClaimedHistory, FrontClaim};
use crate::queues::core::Core;
use crate::queues::core::assembly::activation::BoundedStart;
use crate::queues::core::assembly::activation::physical::physical_cells;
use crate::queues::sp_access::verus::EntryCache;
use crate::queues::sp_access::verus::HeadFloor;
use crate::queues::verus::bounded_physical::live::{
    PhysicalWriter, WriterProgress, live_parts_valid, unpark_reader,
};
use crate::queues::verus::bounded_physical::parked::ParkedReceipt;
use crate::queues::verus::bounded_physical::physical_parts_valid;
use crate::queues::verus::bounded_physical::publications::{ActivePublications, active_matches};
use crate::queues::verus::bounded_physical::{PhysicalInterval, PhysicalParts};
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, PhysicalKey, PhysicalReader, ReaderProgress,
};
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
use crate::queues::verus::front_history::{FrontMessage, front_history};
use crate::queues::verus::publication_registry::PublicationInstance;
use crate::queues::verus::publication_registry::{EnqueuedPublication, stored_agrees_with};
use crate::queues::verus::sp_credit::sees_latest;
use crate::queues::verus::spsc_front_park::{
    BoundedFrontPark, ParkedFrontEntry, new_bounded_front_park, spsc_front_park_namespace,
};
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use vstd::cell::CellId;
use vstd::cell::pcell_maybe_uninit::PointsTo;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

#[verifier::reject_recursive_types(T)]
pub tracked struct TaggedBoundedState<T> {
    ghost values: Seq<TaggedSlot<T>>,
    tracked slots: PhysicalInvariant<PublicationParts<T>, Vacancy<T>, u8>,
    tracked registry: PublicationInstance,
    tracked front_park: BoundedFrontPark<ReadableValue<T>, PublicationParts<T>, u8>,
}

/// Validity of an unwrapped tagged front entry parked in namespace 24 (bounded or growing).
pub(in crate::queues) closed spec fn tagged_parked_front_valid<T>(
    slots: Seq<TaggedSlot<T>>,
    registry: InstanceId,
    fc: FrontClaim,
    pv: ThreadView,
    entry: ParkedFrontEntry<ReadableValue<T>, PublicationParts<T>, u8>,
) -> bool {
    &&& 0 <= entry.ticket
    &&& entry.index < slots.len()
    &&& entry.index as int == entry.ticket % slots.len() as int
    &&& entry.point.loc() == slots[entry.index as int].state.loc()
    &&& fc == (FrontClaim {
        slot: entry.point.loc(),
        stamp: entry.message.stamp,
        history: ClaimedHistory::Tag(Ghost(entry.point)),
    })
    &&& entry.claim.registry() == registry
    &&& entry.claim.record().ticket == entry.ticket
    &&& entry.claim.record().cell == entry.point.loc()
    &&& entry.claim.record().payload.0.value().value() == entry.readable.item()
    &&& (!entry.was_republished ==> entry.claim.record().message == entry.message)
    &&& entry.message.message.contains(entry.claim.record().message.message)
    &&& entry.claim.ready(entry.message.message)
    &&& entry.readable.matches(&slots[entry.index as int], entry.point)
    &&& entry.readable.receipt().timestamp == entry.message.stamp
    &&& entry.readable.receipt().message_view == entry.message.message
    &&& entry.message.word == FULL
    &&& front_history(entry.point, entry.empty_stamp, EMPTY, Some(entry.message))
    &&& sees_latest(entry.point, entry.seen, entry.message.stamp)
    &&& entry.seen.contains(entry.message.message)
    &&& pv.contains(entry.seen)
}

pub(in crate::queues::chunk) proof fn tagged_parked_front_valid_later<T>(
    slots: Seq<TaggedSlot<T>>,
    registry: InstanceId,
    fc: FrontClaim,
    earlier: ThreadView,
    later: ThreadView,
    entry: ParkedFrontEntry<ReadableValue<T>, PublicationParts<T>, u8>,
)
    requires
        tagged_parked_front_valid(slots, registry, fc, earlier, entry),
        later.contains(earlier),
    ensures
        tagged_parked_front_valid(slots, registry, fc, later, entry),
{
    ThreadView::contains_trans(later, earlier, entry.seen);
}

pub(in crate::queues::chunk) proof fn prove_tagged_parked_front<T>(
    slots: Seq<TaggedSlot<T>>,
    registry: InstanceId,
    fc: FrontClaim,
    pv: ThreadView,
    entry: ParkedFrontEntry<ReadableValue<T>, PublicationParts<T>, u8>,
)
    requires
        0 <= entry.ticket,
        entry.index < slots.len(),
        entry.index as int == entry.ticket % slots.len() as int,
        entry.point.loc() == slots[entry.index as int].state.loc(),
        fc == (FrontClaim {
            slot: entry.point.loc(),
            stamp: entry.message.stamp,
            history: ClaimedHistory::Tag(Ghost(entry.point)),
        }),
        entry.claim.registry() == registry,
        entry.claim.record().ticket == entry.ticket,
        entry.claim.record().cell == entry.point.loc(),
        entry.claim.record().payload.0.value().value() == entry.readable.item(),
        (!entry.was_republished ==> entry.claim.record().message == entry.message),
        entry.message.message.contains(entry.claim.record().message.message),
        entry.claim.ready(entry.message.message),
        entry.readable.matches(&slots[entry.index as int], entry.point),
        entry.readable.receipt().timestamp == entry.message.stamp,
        entry.readable.receipt().message_view == entry.message.message,
        entry.message.word == FULL,
        front_history(entry.point, entry.empty_stamp, EMPTY, Some(entry.message)),
        sees_latest(entry.point, entry.seen, entry.message.stamp),
        entry.seen.contains(entry.message.message),
        pv.contains(entry.seen),
    ensures
        tagged_parked_front_valid(slots, registry, fc, pv, entry),
{}

pub(in crate::queues::chunk) proof fn tagged_parked_front_facts<T>(
    slots: Seq<TaggedSlot<T>>,
    registry: InstanceId,
    fc: FrontClaim,
    pv: ThreadView,
    entry: ParkedFrontEntry<ReadableValue<T>, PublicationParts<T>, u8>,
)
    requires
        tagged_parked_front_valid(slots, registry, fc, pv, entry),
    ensures
        0 <= entry.ticket,
        entry.index < slots.len(),
        entry.index as int == entry.ticket % slots.len() as int,
        entry.point.loc() == slots[entry.index as int].state.loc(),
        fc == (FrontClaim {
            slot: entry.point.loc(),
            stamp: entry.message.stamp,
            history: ClaimedHistory::Tag(Ghost(entry.point)),
        }),
        entry.claim.registry() == registry,
        entry.claim.record().ticket == entry.ticket,
        entry.claim.record().cell == entry.point.loc(),
        entry.claim.record().payload.0.value().value() == entry.readable.item(),
        (!entry.was_republished ==> entry.claim.record().message == entry.message),
        entry.message.message.contains(entry.claim.record().message.message),
        entry.claim.ready(entry.message.message),
        entry.readable.matches(&slots[entry.index as int], entry.point),
        entry.readable.receipt().timestamp == entry.message.stamp,
        entry.readable.receipt().message_view == entry.message.message,
        entry.message.word == FULL,
        front_history(entry.point, entry.empty_stamp, EMPTY, Some(entry.message)),
        sees_latest(entry.point, entry.seen, entry.message.stamp),
        entry.seen.contains(entry.message.message),
        pv.contains(entry.seen),
{}



pub(in crate::queues::chunk) type PublicationParts<T> = (ViewAt<PointsTo<T>>, Ghost<(StoreData, CellId)>);
pub(in crate::queues::chunk) type TaggedCell<T> = ViewAt<PointsTo<T>>;
pub(in crate::queues::chunk) type Vacancy<T> = TaggedCell<T>;

pub(in crate::queues::chunk) closed spec fn records<T>(
    slots: Seq<TaggedSlot<T>>, index: usize, parts: PublicationParts<T>, point: AtomicPointsTo<u8>, message: FrontMessage<u8>,
) -> bool {
    let (receipt, tag) = parts.1@;
    &&& index < slots.len()
    &&& slots[index as int].state.loc() == point.loc()
    &&& slots[index as int].value.id() == parts.0.value().id()
    &&& parts.0.value().is_init()
    &&& tag == point.loc()
    &&& receipt.order == Ordering::Release
    &&& message.word == FULL
    &&& point.hist().get(message.stamp) == Some((FULL, message.message))
    &&& receipt.timestamp == message.stamp
    &&& receipt.message_view == message.message
    &&& message.message.contains(parts.0.thread_view())
}

impl<T> PublishedValue<T> {
    pub(in crate::queues::chunk) closed spec fn physical_parts(self) -> PublicationParts<T> {
        (self.value, Ghost((self.release, self.tag)))
    }

    pub(in crate::queues::chunk) proof fn pack_physical(tracked self) -> (tracked parts: PublicationParts<T>)
        ensures parts == self.physical_parts(),
    {
        (self.value, Ghost((self.release, self.tag)))
    }

    pub(in crate::queues::chunk) proof fn unpack_physical(tracked parts: PublicationParts<T>) -> (tracked published: Self)
        ensures published.physical_parts() == parts,
    {
        PublishedValue { value: parts.0, release: parts.1@.0, tag: parts.1@.1 }
    }

    pub(in crate::queues::chunk) proof fn unpack_recorded(
        slots: Seq<TaggedSlot<T>>, index: usize, tracked parts: PublicationParts<T>,
        point: AtomicPointsTo<u8>, message: FrontMessage<u8>,
    ) -> (tracked published: Self)
        requires records(slots, index, parts, point, message),
        ensures
            published.physical_parts() == parts,
            published.matches(&slots[index as int], point),
            parts.0.value().id() == slots[index as int].value.id(),
            message.message.contains(parts.0.thread_view()),
            parts.1@.1 == point.loc(),
            parts.1@.0.timestamp == message.stamp, parts.1@.0.message_view == message.message,
            published.receipt().timestamp == message.stamp,
            published.required_view() == message.message,
            published.item() == parts.0.value().value(),
    {
        Self::unpack_physical(parts)
    }

    pub(in crate::queues::chunk) proof fn access_recorded(
        tracked self,
        slot: &TaggedSlot<T>,
        tag: AtomicPointsTo<u8>,
        tracked view: ViewSeen,
    ) -> (tracked readable: ReadableValue<T>)
        requires
            self.matches(slot, tag),
            view@.contains(self.required_view()),
        ensures
            readable.matches(slot, tag),
            readable.matches_slot(slot),
            readable.matches_parts(slot, self.physical_parts()),
            readable.item() == self.item(),
            readable.receipt() == self.receipt(),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        ReadableValue { value: self.value.into_inner(view), release: self.release, tag: self.tag }
    }

    pub(in crate::queues::chunk) proof fn pack_recorded(
        tracked self, slots: Seq<TaggedSlot<T>>, index: usize, point: AtomicPointsTo<u8>,
    ) -> (tracked parts: PublicationParts<T>)
        requires index < slots.len(), self.matches(&slots[index as int], point),
        ensures
            parts == self.physical_parts(),
            parts.0.value().is_init(),
            parts.0.value().value() == self.item(),
            parts.0.thread_view() == self.staged_view(),
            parts.1@ == (self.receipt(), point.loc()),
            self.receipt().order == Ordering::Release,
            records(slots, index, parts, point, FrontMessage {
                stamp: self.receipt().timestamp, word: FULL, message: self.required_view(),
            }),
    {
        self.pack_physical()
    }
}


impl<T> ReadableValue<T> {
    pub(in crate::queues::chunk) closed spec fn matches_parts(
        &self,
        slot: &TaggedSlot<T>,
        parts: PublicationParts<T>,
    ) -> bool {
        &&& self.matches_slot(slot)
        &&& self.value == parts.0.value()
        &&& self.release == parts.1@.0
        &&& self.tag == parts.1@.1
        &&& slot.state.loc() == self.tag
    }

    pub(in crate::queues::chunk) proof fn rebind_from_parts(
        &self,
        slots: Seq<TaggedSlot<T>>,
        index: usize,
        parts: PublicationParts<T>,
        point: AtomicPointsTo<u8>,
        message: FrontMessage<u8>,
    )
        requires
            index < slots.len(),
            self.matches_parts(&slots[index as int], parts),
            records(slots, index, parts, point, message),
        ensures
            self.matches(&slots[index as int], point),
            self.matches_slot(&slots[index as int]),
            self.item() == parts.0.value().value(),
            self.receipt().timestamp == message.stamp,
            self.receipt().message_view == message.message,
            message.word == FULL,
    {}
}

pub(in crate::queues::chunk) proof fn tagged_records_message<T>(
    slots: Seq<TaggedSlot<T>>,
    index: usize,
    parts: PublicationParts<T>,
    point: AtomicPointsTo<u8>,
    message: FrontMessage<u8>,
)
    requires
        records(slots, index, parts, point, message),
    ensures
        message.word == FULL,
        message.stamp == parts.1@.0.timestamp,
        message.message == parts.1@.0.message_view,
{}

impl<T> TaggedBoundedState<T> {
    pub(in crate::queues) closed spec fn slot_values(&self) -> Seq<TaggedSlot<T>> {
        self.values
    }

    pub(in crate::queues) closed spec fn reader_id(&self) -> vstd::resource::Loc {
        self.slots.constant().reader
    }

    pub(in crate::queues) closed spec fn writer_id(&self) -> vstd::resource::Loc {
        self.slots.constant().writer
    }

    /// The identity of the parking custody every parking receipt of this protocol agrees with.
    pub(in crate::queues) closed spec fn reader_parking_id(&self) -> vstd::resource::Loc {
        self.slots.constant().parking
    }

    pub(in crate::queues) closed spec fn initial_view(&self) -> ThreadView {
        self.slots.constant().initial
    }

    pub(in crate::queues) closed spec fn namespace(&self) -> int { self.slots.namespace() }

    pub(in crate::queues) closed spec fn shared_key(&self) -> PhysicalKey<PublicationParts<T>, Vacancy<T>, u8> {
        self.slots.constant()
    }

    pub(in crate::queues) closed spec fn has_typed_custody(&self) -> bool {
        let data = self.slot_values();
        let key = self.shared_key();
        &&& key.records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<u8>, message: FrontMessage<u8>|
            records(data, i, right, point, message))
        &&& key.vacant == (|i: usize, right: Vacancy<T>, seen: ThreadView| tagged_vacancy(data, i, right, seen))
        &&& key.same_item == (|a: PublicationParts<T>, b: PublicationParts<T>| a.0.value().value() == b.0.value().value())
    }

    pub(in crate::queues) closed spec fn registry_id(&self) -> InstanceId { self.registry.id() }

    pub(in crate::queues) closed spec fn window_key(&self) -> BoundedKey {
        self.shared_key().window
    }

    pub(in crate::queues) open spec fn matches_core(&self, core: &Core<T, TaggedSlot<T>>) -> bool {
        &&& core.retains_slot_values(self.slot_values())
        &&& self.matches_physical_slots()
        &&& self.window_key().matches_core(core)
    }

    pub(in crate::queues) closed spec fn matches_physical_slots(&self) -> bool {
        let key = self.shared_key();
        &&& self.slots.is_bounded()
        &&& self.has_typed_custody()
        &&& key.registry == Some(self.registry.id())
        &&& self.front_park.namespace() == spsc_front_park_namespace()
        &&& self.front_park.constant().park_token == key.front_park
        &&& self.front_park.constant().entry_valid == (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<ReadableValue<T>, PublicationParts<T>, u8>|
            tagged_parked_front_valid(self.slot_values(), self.registry.id(), fc, pv, entry))
        &&& key.window.cells == physical_cells(self.slot_values(), |slot: TaggedSlot<T>| slot.bounded_word())
        &&& key.vacancy == crate::queues::queue_utils::EMPTY
        &&& key.payload == crate::queues::chunk::tagged_allocation::tagged_payload_word()
        &&& key.claim_history == (|point: AtomicPointsTo<u8>| crate::queues::consumer_reader::ClaimedHistory::Tag(Ghost(point)))
    }

    pub(in crate::queues::chunk) proof fn borrow_front_park<'a>(
        tracked &'a self,
    ) -> (tracked park: &'a BoundedFrontPark<ReadableValue<T>, PublicationParts<T>, u8>)
        requires self.matches_physical_slots(),
        ensures
            park.namespace() == spsc_front_park_namespace(),
            park.constant().park_token == self.shared_key().front_park,
            park.constant().entry_valid == (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<ReadableValue<T>, PublicationParts<T>, u8>|
                tagged_parked_front_valid(self.slot_values(), self.registry_id(), fc, pv, entry)),
    {
        &self.front_park
    }

    /// Takes the slot state out of the shared invariant at quiescence. The reader is the parked one, taken back
    /// for the holder of its parking receipt, or else the unparked one the caller withdrew from the consumer flag;
    /// exactly one of the two is given.
    pub(in crate::queues::chunk) proof fn quiesce(
        tracked self, tracked writer: PhysicalWriter, tracked reader: Option<PhysicalReader>,
        tracked receipt: Option<ParkedReceipt>,
    ) -> (tracked out: TaggedQuiescent<T>)
        requires
            self.matches_physical_slots(),
            writer.id() == self.writer_id(),
            !writer@.reserved,
            reader matches Some(r) ==> r.id() == self.reader_id() && !r@.claimed() && !r@.taken && !r@.parked && !r@.front_parked,
            receipt matches Some(c) ==> {
                &&& reader.is_none()
                &&& c.id() == self.reader_parking_id()
                &&& c.mark() matches Some(m) && m.reader == self.reader_id() && !m.progress.claimed() && !m.progress.taken && !m.progress.front_parked
            },
            receipt.is_none() ==> reader.is_some(),
        ensures
            out.valid(),
            out.slot_values() == self.slot_values(),
            out.registry_id() == self.registry_id(),
            out.key() == self.shared_key(),
            out.writer_seen() == writer@.seen,
            out.reader_seen() == (match receipt {
                Some(c) => c.mark().unwrap().progress.seen,
                None => reader.unwrap()@.seen,
            }),
            out.end() == writer@.end,
            out.first() == (match receipt {
                Some(c) => c.mark().unwrap().progress.ticket,
                None => reader.unwrap()@.ticket,
            }),
        opens_invariants [self.namespace()]
    {
        let ghost key = self.shared_key();
        let ghost values = self.values;
        let tracked live = self.slots.into_inner();
        live_parts_valid(key, live);
        let tracked (live, reader) = if receipt.is_some() {
            let tracked (live, parked) = unpark_reader(key, live, receipt.tracked_unwrap());
            (live, Some(parked))
        } else {
            (live, reader)
        };
        live_parts_valid(key, live);
        let tracked (parts, (authority, (_parked, journal))) = live;
        authority.agree(&writer);
        physical_parts_valid(key, parts);
        assert(reader.is_some());
        parts.1.1.1.0.0.agree(reader.tracked_borrow());
        let ghost writer_seen = writer@.seen;
        TaggedQuiescent { key, values, writer_seen, parts, reader, journal }
    }

    pub(in crate::queues::chunk) proof fn publication_instance(tracked &self)
        -> (tracked registry: &PublicationInstance)
        requires self.matches_physical_slots(),
        ensures Some(registry.id()) == self.shared_key().registry,
    {
        &self.registry
    }

    pub(in crate::queues::chunk) proof fn borrow_slots<'a>(
        tracked &'a self, core: &Core<T, TaggedSlot<T>>,
    ) -> (tracked shared: &'a PhysicalInvariant<PublicationParts<T>, Vacancy<T>, u8>)
        requires self.matches_core(core),
        ensures
            core.retains_slot_values(self.slot_values()),
            shared.is_bounded(),
            shared.constant() == self.shared_key(),
            shared.constant().window == self.window_key(),
            shared.namespace() == self.namespace(),
            shared.constant().window.matches_core(core),
            shared.constant().window.cells == physical_cells(self.slot_values(),
                |slot: TaggedSlot<T>| slot.bounded_word()),
            shared.constant().vacancy == crate::queues::queue_utils::EMPTY,
            shared.constant().payload == crate::queues::chunk::tagged_allocation::tagged_payload_word(),
            shared.constant().claim_history == (|point: AtomicPointsTo<u8>| crate::queues::consumer_reader::ClaimedHistory::Tag(Ghost(point))),
            shared.constant().reader == self.reader_id(),
            shared.constant().writer == self.writer_id(),
            shared.constant().parking == self.reader_parking_id(),
            shared.constant().initial == self.initial_view(),
            shared.constant().records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<u8>, message: FrontMessage<u8>|
                records(self.slot_values(), i, right, point, message)),
            shared.constant().vacant == (|i: usize, right: Vacancy<T>, seen: ThreadView|
                tagged_vacancy(self.slot_values(), i, right, seen)),
            shared.constant().same_item == (|a: PublicationParts<T>, b: PublicationParts<T>|
                a.0.value().value() == b.0.value().value()),
    {
        &self.slots
    }

    /// Recover the queue's physical interval after the last borrow ends.
    pub(in crate::queues::chunk) proof fn into_slots(tracked self)
        -> (tracked out: PhysicalInvariant<PublicationParts<T>, Vacancy<T>, u8>)
        requires self.matches_physical_slots(),
        ensures out.is_bounded(), out.constant() == self.shared_key(), out.namespace() == self.namespace(),
    {
        self.slots
    }

    pub(in crate::queues::chunk) proof fn borrow_slots_physical<'a>(
        tracked &'a self,
    ) -> (tracked shared: &'a PhysicalInvariant<PublicationParts<T>, Vacancy<T>, u8>)
        requires self.matches_physical_slots(),
        ensures
            shared.is_bounded(),
            shared.constant() == self.shared_key(),
            shared.constant().window == self.window_key(),
            shared.namespace() == self.namespace(),
            shared.constant().window.cells == physical_cells(self.slot_values(),
                |slot: TaggedSlot<T>| slot.bounded_word()),
            shared.constant().vacancy == crate::queues::queue_utils::EMPTY,
            shared.constant().payload == crate::queues::chunk::tagged_allocation::tagged_payload_word(),
            shared.constant().claim_history == (|point: AtomicPointsTo<u8>| crate::queues::consumer_reader::ClaimedHistory::Tag(Ghost(point))),
            shared.constant().reader == self.reader_id(),
            shared.constant().registry == Some(self.registry_id()),
            shared.constant().writer == self.writer_id(),
            shared.constant().parking == self.reader_parking_id(),
            shared.constant().initial == self.initial_view(),
            shared.constant().records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<u8>, message: FrontMessage<u8>|
                records(self.slot_values(), i, right, point, message)),
            shared.constant().vacant == (|i: usize, right: Vacancy<T>, seen: ThreadView|
                tagged_vacancy(self.slot_values(), i, right, seen)),
            shared.constant().same_item == (|a: PublicationParts<T>, b: PublicationParts<T>|
                a.0.value().value() == b.0.value().value()),
    {
        &self.slots
    }

    pub(in crate::queues::chunk) proof fn start_slots(
        values: Seq<TaggedSlot<T>>, key: BoundedKey, namespace: int, floor: HeadFloor, tracked seen: ViewSeen,
        tracked allocation_seen: ViewSeen, tracked init: TaggedInitialization<T>, tracked window: Window<()>,
    ) -> (tracked out: (Self, PhysicalReader, ViewSeen, PhysicalWriter))
        requires
            tagged_allocation::initialized_tagged(values, init.0, init.1@),
            values.len() == key.cells.len(), values.len() <= usize::MAX,
            forall |i: usize| i < values.len() ==> #[trigger] values[i as int].bounded_word() == key.cells[i as int],
            window.is_initial(key, floor, seen@),
        ensures
            out.0.slot_values() == values, out.0.window_key() == key, out.0.namespace() == namespace,
            out.0.reader_id() == out.1.id(), out.0.writer_id() == out.3.id(),
            out.0.initial_view() == out.2@, out.0.matches_physical_slots(),
            out.2@.contains(seen@), out.2@.contains(allocation_seen@),
            out.1@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: out.2@, taken: false, republished: false, front_parked: false }),
            out.3@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen: seen@, floor, pending_refresh: None, initial: out.2@, park_token: None }),
    {
        assert(key.cells =~= physical_cells(values, |slot: TaggedSlot<T>| slot.bounded_word()));
        let tracked concrete = window.initial_for::<PublicationParts<T>>(key, floor, seen@);
        let tracked (slots, reader, initial, writer, registry, front_auth) = tagged_allocation::install_physical_with_front(
            values, key, namespace, |i, data, point, message| records(values, i, data, point, message),
            |a: PublicationParts<T>, b: PublicationParts<T>| a.0.value().value() == b.0.value().value(),
            init, concrete, floor, seen, allocation_seen);
        let ghost reg_id = registry.id();
        let tracked front_park = new_bounded_front_park(
            front_auth,
            |fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<ReadableValue<T>, PublicationParts<T>, u8>|
                tagged_parked_front_valid(values, reg_id, fc, pv, entry),
        );
        assert(slots.constant().records == (|i: usize, right: PublicationParts<T>,
            point: AtomicPointsTo<u8>, message: FrontMessage<u8>| records(values, i, right, point, message)));
        assert(slots.constant().vacant == (|i: usize, right: Vacancy<T>, view: ThreadView| tagged_vacancy(values, i, right, view)));
        assert(slots.constant().same_item == (|a: PublicationParts<T>, b: PublicationParts<T>| a.0.value().value() == b.0.value().value()));
        let tracked state = Self { values, slots, registry, front_park };
        assert(state.has_typed_custody());
        (state, reader, initial, writer)
    }

    pub(in crate::queues) proof fn activate(
        core: &Core<T, TaggedSlot<T>>, capacity: u64, namespace: int,
        tracked start: BoundedStart<T, TaggedSlot<T>>,
    ) -> (tracked out: (Self, PhysicalReader, EntryCache, ViewSeen, ViewSeen, ViewSeen, PhysicalWriter))
        requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
        ensures
            out.0.matches_core(core), out.0.reader_id() == out.1.id(),
            out.0.initial_view() == out.5@,
            out.0.writer_id() == out.6.id(),
            out.6@.end == 0, !out.6@.reserved, out.6@.seen == out.3@, out.6@.floor == out.2.origin(),
            out.6@.tickets.valid(), out.6@.tickets.visible(out.3@),
            out.6@.tickets.positions().tail == 0,
            out.6@.tickets.positions().epoch == 2 * capacity,
            out.6@.pending_refresh.is_none(), out.6@.floor.position == 0,
            out.6@.tickets.positions().window == 2 * capacity,
            out.2.current_for(out.6@.tickets),
            out.6@.tickets.epoch_word().loc() == core.epoch_counter().loc(),

            out.1@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: out.5@, taken: false, republished: false, front_parked: false }),
            core.initial_allocation_view() == Some(out.4@),
            out.2 == start.entry_cache(),
    {
        let tracked (protocol, actors, reader) = core.build_bounded_protocol(capacity, namespace, start);
        crate::queues::chunk::empty_slots::tagged_bounded_slots_match(protocol, actors.binding@.slot_values(), actors.key@,
            namespace, actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        (protocol, reader, actors.entry, actors.words_seen, actors.allocation_seen, actors.slots_seen, actors.writer)
    }
}

pub(in crate::queues) proof fn check_initial_activation<T>(
    core: &Core<T, TaggedSlot<T>>, capacity: u64, tracked start: BoundedStart<T, TaggedSlot<T>>,
)
    requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
{
    let tracked (state, ..) = TaggedBoundedState::activate(core, capacity, 0, start);
    assert(state.matches_core(core));
    assert(state.has_typed_custody());
}

} // verus!

verus! {

/// The slot state of a quiescent bounded queue: every cell a publication or a vacancy, with no reservation.
/// A publication the queue accepted, as the registry recorded it.
#[verifier::reject_recursive_types(T)]
pub tracked struct TaggedOffer<T> {
    tracked publication: EnqueuedPublication<PublicationParts<T>, u8>,
}

impl<T> TaggedOffer<T> {
    /// Wraps the publication a producer was handed when its push was accepted.
    pub(in crate::queues::chunk) proof fn new(tracked publication: EnqueuedPublication<PublicationParts<T>, u8>)
        -> (tracked out: Self)
        ensures
            out.registry() == publication.registry(), out.ticket() == publication.record().ticket,
            out.item() == publication.record().payload.0.value().value(),
    {
        Self { publication }
    }

    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.publication.registry() }

    pub(in crate::queues) closed spec fn ticket(&self) -> int { self.publication.record().ticket }

    pub(in crate::queues) closed spec fn item(&self) -> T { self.publication.record().payload.0.value().value() }
}

#[verifier::reject_recursive_types(T)]
pub tracked struct TaggedQuiescent<T> {
    ghost key: PhysicalKey<PublicationParts<T>, Vacancy<T>, u8>,
    ghost values: Seq<TaggedSlot<T>>,
    ghost writer_seen: ThreadView,
    tracked parts: PhysicalParts<PublicationParts<T>, Vacancy<T>, u8>,
    tracked reader: Option<PhysicalReader>,
    tracked journal: ActivePublications<PublicationParts<T>, u8>,
}

impl<T> TaggedQuiescent<T> {
    pub(in crate::queues::chunk) closed spec fn slot_values(&self) -> Seq<TaggedSlot<T>> { self.values }

    pub(in crate::queues::chunk) closed spec fn key(&self) -> PhysicalKey<PublicationParts<T>, Vacancy<T>, u8> { self.key }

    /// The view of the producer's last publication, which covers the Release view of every remaining publication.
    pub(in crate::queues::chunk) closed spec fn writer_seen(&self) -> ThreadView { self.writer_seen }

    /// The view the reader carries, present exactly when the state is valid.
    pub(in crate::queues::chunk) closed spec fn reader_seen(&self) -> ThreadView {
        self.reader.unwrap()@.seen
    }

    pub(in crate::queues::chunk) closed spec fn first(&self) -> int { Window::from_parts(self.parts.0).first() }

    pub(in crate::queues::chunk) closed spec fn end(&self) -> int { Window::from_parts(self.parts.0).end() }

    /// The item of every remaining publication, by ticket: the payload each right of the window holds.
    pub(in crate::queues::chunk) closed spec fn items(&self) -> Map<int, T> {
        let rights = Window::from_parts(self.parts.0).rights;
        Map::new(rights.dom(), |t: int| rights[t].0.0.value().value())
    }

    /// The registry the publications of this queue were offered under.
    pub(in crate::queues::chunk) closed spec fn registry_id(&self) -> InstanceId { self.key.registry.unwrap() }

    /// A publication offered under this registry at a ticket still in the queue is the item kept for that ticket.
    pub(in crate::queues::chunk) proof fn offered_is_item(tracked &self, tracked offer: &TaggedOffer<T>)
        requires
            self.valid(), offer.registry() == self.registry_id(),
            self.first() <= offer.ticket() < self.end(),
        ensures
            self.items().contains_key(offer.ticket()),
            self.items()[offer.ticket()] == offer.item(),
    {
        let ghost t = offer.ticket();
        physical_parts_valid(self.key, self.parts);
        let ghost window = Window::from_parts(self.parts.0);
        assert(window.rights.contains_key(t));
        let tracked stored = self.journal.1.tracked_borrow(t);
        assert(stored.1.0@.ticket == t);
        stored_agrees_with(stored, &offer.publication);
    }

    pub(in crate::queues::chunk) closed spec fn valid(&self) -> bool {
        &&& tagged_key(self.values, self.key)
        &&& PhysicalInterval::inv(self.key, self.parts)
        &&& Window::from_parts(self.parts.0).reservation().is_none()
        &&& self.reader matches Some(r) && r.id() == self.key.reader && !r@.claimed() && !r@.taken && !r@.front_parked
            && r@.seen.contains(self.key.initial)
        &&& self.key.same_item == (|a: PublicationParts<T>, b: PublicationParts<T>| a.0.value().value() == b.0.value().value())
        &&& self.key.registry is Some
        &&& active_matches(self.key, Window::from_parts(self.parts.0), self.parts.1.1.0@, self.journal,
            self.key.registry.unwrap())
        &&& forall |i: usize| #[trigger] self.parts.1.1.0@.contains_key(i)
            ==> self.writer_seen.contains(self.parts.1.1.0@[i].1.message)
                || self.reader.unwrap()@.seen.contains(self.parts.1.1.0@[i].1.message)
    }

    /// The final receiving view covers the allocation's initialization, the reader's clear history and the Release
    /// view of every remaining publication, and the reader is present.
    pub(in crate::queues::chunk) closed spec fn covered_by(&self, seen: ThreadView) -> bool {
        &&& self.reader matches Some(r) && seen.contains(r@.seen)
        &&& seen.contains(self.key.initial)
        &&& forall |i: usize| #[trigger] self.parts.1.1.0@.contains_key(i)
            ==> seen.contains(self.parts.1.1.0@[i].1.message)
    }

    /// A view that covers the producer's last publication and the reader's view covers all of the above.
    pub(in crate::queues::chunk) proof fn covered_from_views(&self, seen: ThreadView)
        requires self.valid(), seen.contains(self.writer_seen()), seen.contains(self.reader_seen()),
        ensures self.covered_by(seen),
    {
        assert forall |i: usize| #[trigger] self.parts.1.1.0@.contains_key(i)
            implies seen.contains(self.parts.1.1.0@[i].1.message) by {
            if self.writer_seen.contains(self.parts.1.1.0@[i].1.message) {
                ThreadView::contains_trans(seen, self.writer_seen, self.parts.1.1.0@[i].1.message);
            } else {
                ThreadView::contains_trans(seen, self.reader_seen(), self.parts.1.1.0@[i].1.message);
            }
        }
        ThreadView::contains_trans(seen, self.reader.unwrap()@.seen, self.key.initial);
    }

    /// The remaining publications are exactly the tickets of the window.
    pub(in crate::queues::chunk) proof fn items_cover_window(&self)
        requires self.valid(),
        ensures forall |t: int| #[trigger] self.items().contains_key(t) <==> self.first() <= t < self.end(),
    {
        physical_parts_valid(self.key, self.parts);
    }

    /// The terminal packet the scan consumes, built from the quiescent state and the final view.
    pub(in crate::queues::chunk) proof fn into_terminal(tracked self, seen: ThreadView) -> (tracked out: TaggedTerminal<T>)
        requires self.valid(), self.covered_by(seen),
        ensures
            TaggedSlot::<T>::suffix(self.slot_values(), out, 0, seen),
            TaggedSlot::<T>::items(out) == self.items(),
    {
        let ghost items = self.items();
        let tracked TaggedQuiescent { key, values, writer_seen, parts, reader, journal } = self;
        let ghost rights = Window::from_parts(parts.0).rights;
        let tracked state = prepare_complete(key, parts, reader.tracked_unwrap(), seen);
        assert(key.window.cells.len() == values.len());
        assert(key.window.cells.len() <= usize::MAX);
        let tracked out = pack_tagged(values, key, state, seen);
        assert(TaggedSlot::<T>::items(out) =~= items);
        out
    }
}

} // verus!
