// verus: proven
//! Objective custody of the physical compact slot publication.

use super::held_front::{Claim, HeldCompactFront, RestoredCompactFront};
use super::parked_front::canonical::{
    CompactParking, agree_receipts, initialize, parking_namespace,
};
use super::parking_receipt::ParkingReceipt;
use super::{
    CompactLease, CompactPointer, CompactPublication, CompactRead, LINK_ADDRESS, Ordering,
    PointerSlot,
};
use crate::queues::chunk::compact_allocation::{self, CompactInitialization};
use crate::queues::chunk::retirement::packet::{
    CompactHeld, CompactTerminal, compact_key, prepare_complete, prepare_complete_claimed,
};
use crate::queues::chunk::retirement::sealed::SlotRetirement;
use crate::queues::chunk::retirement::slots::pack_compact;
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
use crate::queues::verus::bounded_physical::{
    PhysicalInterval, PhysicalInvariant, PhysicalKey, PhysicalParts, PhysicalReader, ReaderProgress,
};
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
use crate::queues::verus::front_history::{FrontMessage, FrontRead, front_history};
use crate::queues::verus::publication_registry::PublicationInstance;
use crate::queues::verus::publication_registry::{EnqueuedPublication, stored_agrees_with};
use crate::queues::verus::sp_credit::sees_latest;
use crate::queues::verus::spsc_front_park::{
    BoundedFrontPark, ParkedFrontEntry, new_bounded_front_park, spsc_front_park_namespace,
};
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::{PeekPublication, StoreData, store_release};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use std::ptr;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

verus! {

#[verifier::reject_recursive_types(T)]
pub tracked struct CompactBoundedState<T: CompactPointer> {
    ghost values: Seq<PointerSlot<T>>,
    tracked slots: PhysicalInvariant<PublicationParts<T>, (), *mut u8>,
    tracked registry: PublicationInstance,
    tracked parking: CompactParking<T>,
    tracked parking_start: Option<ParkingReceipt>,
    tracked front_park: BoundedFrontPark<CompactRead<T>, PublicationParts<T>, *mut u8>,
}

/// Validity of an unwrapped compact front entry parked in namespace 24 (bounded or growing).
pub(in crate::queues) closed spec fn compact_parked_front_valid<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>,
    registry: InstanceId,
    fc: FrontClaim,
    pv: ThreadView,
    entry: ParkedFrontEntry<CompactRead<T>, PublicationParts<T>, *mut u8>,
) -> bool {
    &&& 0 <= entry.ticket
    &&& entry.index < slots.len()
    &&& entry.index as int == entry.ticket % slots.len() as int
    &&& entry.point.loc() == slots[entry.index as int].ptr.loc()
    &&& fc == (FrontClaim {
        slot: entry.point.loc(),
        stamp: entry.message.stamp,
        history: ClaimedHistory::Pointer(Ghost(entry.point)),
    })
    &&& entry.claim.registry() == registry
    &&& entry.claim.record().ticket == entry.ticket
    &&& entry.claim.record().cell == entry.point.loc()
    &&& packed_item(entry.claim.record().payload) == entry.readable.item()
    &&& (!entry.was_republished ==> entry.claim.record().message == entry.message)
    &&& entry.message.message.contains(entry.claim.record().message.message)
    &&& entry.claim.ready(entry.message.message)
    &&& entry.readable.matches(&slots[entry.index as int], entry.point)
    &&& entry.readable.stamp() == entry.message.stamp
    &&& entry.readable.raw() == entry.message.word
    &&& entry.readable.required_view() == entry.message.message
    &&& entry.message.word.addr() != 0 && entry.message.word.addr() != LINK_ADDRESS
    &&& front_history(entry.point, entry.empty_stamp, ptr::null_mut::<u8>(), Some(entry.message))
    &&& sees_latest(entry.point, entry.seen, entry.message.stamp)
    &&& entry.seen.contains(entry.message.message)
    &&& entry.point.covers_messages(entry.message.stamp, entry.seen)
    &&& pv.contains(entry.seen)
}

pub(in crate::queues::chunk) proof fn compact_parked_front_valid_later<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>,
    registry: InstanceId,
    fc: FrontClaim,
    earlier: ThreadView,
    later: ThreadView,
    entry: ParkedFrontEntry<CompactRead<T>, PublicationParts<T>, *mut u8>,
)
    requires
        compact_parked_front_valid(slots, registry, fc, earlier, entry),
        later.contains(earlier),
    ensures
        compact_parked_front_valid(slots, registry, fc, later, entry),
{
    ThreadView::contains_trans(later, earlier, entry.seen);
}

pub(in crate::queues::chunk) proof fn prove_compact_parked_front<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>,
    registry: InstanceId,
    fc: FrontClaim,
    pv: ThreadView,
    entry: ParkedFrontEntry<CompactRead<T>, PublicationParts<T>, *mut u8>,
)
    requires
        0 <= entry.ticket,
        entry.index < slots.len(),
        entry.index as int == entry.ticket % slots.len() as int,
        entry.point.loc() == slots[entry.index as int].ptr.loc(),
        fc == (FrontClaim {
            slot: entry.point.loc(),
            stamp: entry.message.stamp,
            history: ClaimedHistory::Pointer(Ghost(entry.point)),
        }),
        entry.claim.registry() == registry,
        entry.claim.record().ticket == entry.ticket,
        entry.claim.record().cell == entry.point.loc(),
        packed_item(entry.claim.record().payload) == entry.readable.item(),
        (!entry.was_republished ==> entry.claim.record().message == entry.message),
        entry.message.message.contains(entry.claim.record().message.message),
        entry.claim.ready(entry.message.message),
        entry.readable.matches(&slots[entry.index as int], entry.point),
        entry.readable.stamp() == entry.message.stamp,
        entry.readable.raw() == entry.message.word,
        entry.readable.required_view() == entry.message.message,
        entry.message.word.addr() != 0 && entry.message.word.addr() != LINK_ADDRESS,
        front_history(entry.point, entry.empty_stamp, ptr::null_mut::<u8>(), Some(entry.message)),
        sees_latest(entry.point, entry.seen, entry.message.stamp),
        entry.seen.contains(entry.message.message),
        entry.point.covers_messages(entry.message.stamp, entry.seen),
        pv.contains(entry.seen),
    ensures
        compact_parked_front_valid(slots, registry, fc, pv, entry),
{}

pub(in crate::queues::chunk) proof fn compact_parked_front_facts<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>,
    registry: InstanceId,
    fc: FrontClaim,
    pv: ThreadView,
    entry: ParkedFrontEntry<CompactRead<T>, PublicationParts<T>, *mut u8>,
)
    requires
        compact_parked_front_valid(slots, registry, fc, pv, entry),
    ensures
        0 <= entry.ticket,
        entry.index < slots.len(),
        entry.index as int == entry.ticket % slots.len() as int,
        entry.point.loc() == slots[entry.index as int].ptr.loc(),
        fc == (FrontClaim {
            slot: entry.point.loc(),
            stamp: entry.message.stamp,
            history: ClaimedHistory::Pointer(Ghost(entry.point)),
        }),
        entry.claim.registry() == registry,
        entry.claim.record().ticket == entry.ticket,
        entry.claim.record().cell == entry.point.loc(),
        packed_item(entry.claim.record().payload) == entry.readable.item(),
        (!entry.was_republished ==> entry.claim.record().message == entry.message),
        entry.message.message.contains(entry.claim.record().message.message),
        entry.claim.ready(entry.message.message),
        entry.readable.matches(&slots[entry.index as int], entry.point),
        entry.readable.stamp() == entry.message.stamp,
        entry.readable.raw() == entry.message.word,
        entry.readable.required_view() == entry.message.message,
        entry.message.word.addr() != 0 && entry.message.word.addr() != LINK_ADDRESS,
        front_history(entry.point, entry.empty_stamp, ptr::null_mut::<u8>(), Some(entry.message)),
        sees_latest(entry.point, entry.seen, entry.message.stamp),
        entry.seen.contains(entry.message.message),
        entry.point.covers_messages(entry.message.stamp, entry.seen),
        pv.contains(entry.seen),
{}



/// The reader's lease remains under its receiving view until the scan reaches its cell.
pub(in crate::queues::chunk) type HeldPublication<T> =
    (ViewAt<CompactRead<T>>, Claim<T>, Ghost<FrontRead<*mut u8>>);

pub(in crate::queues::chunk) type PublicationParts<T> = (ViewAt<CompactLease<T>>, Ghost<PeekPublication>);

pub(in crate::queues::chunk) closed spec fn packed_item<T>(parts: PublicationParts<T>) -> T {
    parts.0.value().value()
}

pub(in crate::queues::chunk) closed spec fn records<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, index: usize, parts: PublicationParts<T>, point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>,
) -> bool {
    let write = parts.1@;
    &&& index < slots.len()
    &&& slots[index as int].ptr.loc() == point.loc()
    &&& write.recorded_by(point)
    &&& write.value() == parts.0.value().pointer()
    &&& message.word == write.value()
    &&& message.word.addr() != 0 && message.word.addr() != LINK_ADDRESS
    &&& message.stamp == write.timestamp()
    &&& message.message == write.message_view()
    &&& message.message.contains(parts.0.thread_view())
    &&& parts.0.thread_view().contains(parts.0.value().initialized_at())
}

/// Exact pointer-word history of a completed bounded publication.
pub(in crate::queues) ghost struct CompactHistory {
    pub message: FrontMessage<*mut u8>,
    pub before: AtomicPointsTo<*mut u8>,
    pub after: AtomicPointsTo<*mut u8>,
    pub empty: nat,
    pub seen_before: ThreadView,
    pub release: StoreData,
}

/// History and private payload record for the same slot publication.
#[verifier::reject_recursive_types(T)]
pub ghost struct CompactCommit<T> {
    pub(in crate::queues::chunk) history: CompactHistory,
    pub(in crate::queues::chunk) payload: PublicationParts<T>,
}

impl<T: CompactPointer> CompactCommit<T> {
    pub(in crate::queues) closed spec fn history(self) -> CompactHistory { self.history }

    pub(in crate::queues) closed spec fn item(self) -> T { packed_item(self.payload) }

    pub(in crate::queues::chunk) proof fn item_matches_record(self)
        ensures self.item() == packed_item(self.payload),
    {}

    pub(in crate::queues) closed spec fn raw(self) -> *mut u8 { self.payload.1@.value() }

    pub(in crate::queues) closed spec fn holds_publication(self, slots: Seq<PointerSlot<T>>, index: usize) -> bool {
        records(slots, index, self.payload, self.history.after, self.history.message)
            && self.payload.1@.receipt() == self.history.release
    }

    pub(in crate::queues) open spec fn appends(
        self, slots: Seq<PointerSlot<T>>, index: usize, item: T, start: ThreadView, seen: ThreadView,
    ) -> bool {
        let history = self.history();
        &&& index < slots.len()
        &&& history.before.loc() == slots[index as int].bounded_word()
        &&& history.after.loc() == slots[index as int].bounded_word()
        &&& history.before.hist().get_value(history.empty) == Some(ptr::null_mut::<u8>())
        &&& sees_latest(history.before, history.seen_before, history.empty)
        &&& history.empty < history.release.timestamp
        &&& history.seen_before.contains(start)
        &&& history.release.order == Ordering::Release
        &&& self.item() == item
        &&& self.raw() == history.message.word
        &&& self.raw().addr() != 0 && self.raw().addr() != LINK_ADDRESS
        &&& history.message.stamp == history.release.timestamp
        &&& history.message.message == history.release.message_view
        &&& self.holds_publication(slots, index)
        &&& sees_latest(history.after, seen, history.release.timestamp)
        &&& store_release(history.before, history.after, history.seen_before, seen,
            self.raw(), history.release.timestamp, history.release.message_view)
    }

    /// Projects the stored record without transferring the slot's lease.
    pub(in crate::queues::chunk) proof fn bind_record(self, slots: Seq<PointerSlot<T>>, index: usize)
        requires
            records(slots, index, self.payload, self.history.after, self.history.message),
            self.payload.1@.receipt() == self.history.release,
        ensures
            self.history() == self.history,
            self.item() == packed_item(self.payload),
            self.raw() == self.history.message.word,
            self.raw().addr() != 0 && self.raw().addr() != LINK_ADDRESS,
            self.holds_publication(slots, index),
    {}
}

impl<T: CompactPointer> CompactPublication<T> {
    pub(in crate::queues::chunk) closed spec fn physical_parts(self) -> PublicationParts<T> {
        (self.lease, Ghost(self.write))
    }

    pub(in crate::queues::chunk) proof fn pack_physical(tracked self) -> (tracked parts: PublicationParts<T>)
        ensures parts == self.physical_parts(),
    {
        (self.lease, Ghost(self.write))
    }

    pub(in crate::queues::chunk) proof fn unpack_physical(tracked parts: PublicationParts<T>) -> (tracked published: Self)
        ensures published.physical_parts() == parts,
    {
        CompactPublication { lease: parts.0, write: PeekPublication::from_metadata(parts.1) }
    }

    pub(in crate::queues::chunk) proof fn unpack_recorded(
        slots: Seq<PointerSlot<T>>, index: usize, tracked parts: PublicationParts<T>,
        point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>,
    ) -> (tracked published: Self)
        requires records(slots, index, parts, point, message),
        ensures
            published.physical_parts() == parts,
            published.matches(&slots[index as int], point),
            parts.1@.value() == message.word,
            parts.1@.timestamp() == message.stamp, parts.1@.message_view() == message.message,
            published.receipt().timestamp == message.stamp,
            published.required_view() == message.message,
            published.item() == packed_item(parts),
            published.raw() == message.word,
    {
        Self::unpack_physical(parts)
    }

    pub(in crate::queues::chunk) proof fn access_recorded(
        tracked self,
        slot: &PointerSlot<T>,
        point: AtomicPointsTo<*mut u8>,
        tracked seen: ViewSeen,
    ) -> (tracked readable: CompactRead<T>)
        requires
            self.matches(slot, point),
            seen@.contains(self.required_view()),
        ensures
            readable.matches(slot, point),
            readable.matches_parts(slot, self.physical_parts()),
            readable.item() == self.item(),
            readable.raw() == self.raw(),
            readable.stamp() == self.stamp(),
            readable.required_view() == self.required_view(),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        let ghost staged = self.lease.thread_view();
        let tracked lease = self.lease.into_inner(seen);
        ThreadView::contains_trans(self.write.message_view(), staged, lease.initialized_at());
        CompactRead { lease, write: self.write }
    }

    /// What a recorded payload says about the published message.
    pub(in crate::queues::chunk) proof fn records_message(
        slots: Seq<PointerSlot<T>>, index: usize, parts: PublicationParts<T>,
        point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>,
    )
        requires records(slots, index, parts, point, message),
        ensures
            parts.1@.value() == message.word, parts.1@.timestamp() == message.stamp,
            parts.1@.message_view() == message.message,
    {}

    pub(in crate::queues::chunk) proof fn pack_recorded(
        tracked self, slots: Seq<PointerSlot<T>>, index: usize, point: AtomicPointsTo<*mut u8>,
    ) -> (tracked parts: PublicationParts<T>)
        requires index < slots.len(), self.matches(&slots[index as int], point),
        ensures
            parts == self.physical_parts(),
            parts.1@.receipt() == self.receipt(),
            packed_item(parts) == self.item(),
            self.receipt().order == Ordering::Release,
            records(slots, index, parts, point, FrontMessage {
                stamp: self.receipt().timestamp, word: self.raw(), message: self.required_view(),
            }),
    {
        self.write.recorded_message(point);
        self.pack_physical()
    }
}


impl<T: CompactPointer> CompactRead<T> {
    pub(in crate::queues::chunk) closed spec fn matches_parts(
        &self,
        _slot: &PointerSlot<T>,
        parts: PublicationParts<T>,
    ) -> bool {
        &&& self.lease == parts.0.value()
        &&& self.write == parts.1@
        &&& self.write.value() == self.lease.pointer()
        &&& self.write.message_view().contains(self.lease.initialized_at())
        &&& self.write.value().addr() != 0
        &&& self.write.value().addr() != LINK_ADDRESS
    }

    pub(in crate::queues::chunk) proof fn rebind_from_parts(
        &self,
        slots: Seq<PointerSlot<T>>,
        index: usize,
        parts: PublicationParts<T>,
        point: AtomicPointsTo<*mut u8>,
        message: FrontMessage<*mut u8>,
    )
        requires
            index < slots.len(),
            self.matches_parts(&slots[index as int], parts),
            records(slots, index, parts, point, message),
        ensures
            self.matches(&slots[index as int], point),
            self.item() == packed_item(parts),
            self.raw() == message.word,
            self.stamp() == message.stamp,
            self.required_view() == message.message,
    {}
}


impl<T: CompactPointer> CompactBoundedState<T> {
    pub(in crate::queues) closed spec fn slot_values(&self) -> Seq<PointerSlot<T>> {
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

    pub(in crate::queues) closed spec fn namespace(&self) -> int {
        self.slots.namespace()
    }

    pub(in crate::queues) closed spec fn initial_view(&self) -> ThreadView {
        self.slots.constant().initial
    }

    pub(in crate::queues::chunk) closed spec fn shared_key(&self) -> PhysicalKey<PublicationParts<T>, (), *mut u8> {
        self.slots.constant()
    }

    pub(in crate::queues) closed spec fn has_typed_custody(&self) -> bool {
        let data = self.slot_values();
        let key = self.shared_key();
        &&& key.records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>|
            records(data, i, right, point, message))
        &&& key.vacant == (|_i: usize, _right: (), _seen: ThreadView| true)
        &&& key.same_item == (|a: PublicationParts<T>, b: PublicationParts<T>| packed_item(a) == packed_item(b))
    }

    pub(in crate::queues) closed spec fn registry_id(&self) -> vstd::tokens::InstanceId {
        self.registry.id()
    }

    pub(in crate::queues) closed spec fn window_key(&self) -> BoundedKey {
        self.shared_key().window
    }

    pub(in crate::queues) closed spec fn matches_physical_slots(&self) -> bool {
        let key = self.shared_key();
        &&& self.slots.is_bounded()
        &&& self.has_typed_custody()
        &&& key.registry == Some(self.registry.id())
        &&& key.window.cells == physical_cells(self.slot_values(), |slot: PointerSlot<T>| slot.bounded_word())
        &&& self.parking.constant().0 == key && self.parking.constant().2@ == self.slot_values()
        &&& self.parking.namespace() == parking_namespace()
        &&& self.parking_start matches Some(start) ==> start.id() == self.parking_identity() && start.mark().is_none()
        &&& self.front_park.namespace() == spsc_front_park_namespace()
        &&& self.front_park.constant().park_token == key.front_park
        &&& self.front_park.constant().entry_valid == (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<CompactRead<T>, PublicationParts<T>, *mut u8>|
            compact_parked_front_valid(self.slot_values(), self.registry.id(), fc, pv, entry))
        &&& key.vacancy == ptr::null_mut::<u8>()
        &&& key.payload == crate::queues::chunk::compact_allocation::compact_payload_word()
        &&& key.claim_history == (|point: AtomicPointsTo<*mut u8>| crate::queues::consumer_reader::ClaimedHistory::Pointer(Ghost(point)))
    }

    pub(in crate::queues) open spec fn matches_core(&self, core: &Core<T, PointerSlot<T>>) -> bool {
        &&& core.retains_slot_values(self.slot_values())
        &&& self.matches_physical_slots()
        &&& self.window_key().matches_core(core)
    }

    pub(in crate::queues::chunk) closed spec fn held_valid(
        &self, reader: PhysicalReader, held: HeldPublication<T>,
    ) -> bool {
        let (read, claim, history) = held;
        let index = self.shared_key().index(reader@.published);
        &&& !reader@.loaned()
        &&& index < self.slot_values().len()
        &&& HeldCompactFront::claim_facts(read.value(), claim, &self.slot_values()[index as int], reader, history@.point)
        &&& read.thread_view().contains(reader@.seen)
        &&& Some(claim.registry()) == self.shared_key().registry
    }

    /// Keep the registry claim available for comparison. Only the scan opens the readable lease.
    pub(super) proof fn retain_for_scan(
        tracked &self, reader: PhysicalReader, tracked front: RestoredCompactFront<T>, tracked seen: ViewSeen,
    ) -> (tracked out: (HeldPublication<T>, ViewSeen))
        requires
            ({
                let index = self.shared_key().index(reader@.published);
                &&& index < self.slot_values().len()
                &&& front.keeps(&self.slot_values()[index as int], self, reader)
            }),
            front.visible(seen@), Some(front.registry()) == self.shared_key().registry,
            seen@.contains(reader@.seen),
        ensures
            self.held_valid(reader, out.0),
            out.1@.contains(seen@), out.0.0.thread_view() == out.1@,
    {
        let ghost index = self.shared_key().index(reader@.published);
        let tracked (read, claim, history) =
            front.into_parts(&self.slot_values()[index as int], self, reader, seen@);
        let tracked (read, received) = ViewAt::new_incl(read, seen);
        ThreadView::contains_trans(received@, seen@, reader@.seen);
        ((read, claim, history), received)
    }

    /// Takes the slot state out of the shared invariant at quiescence. The reader is the parked one, taken back
    /// for the holder of its parking receipt, or else the unparked one the caller withdrew from the consumer flag;
    /// exactly one of the two is given.
    pub(in crate::queues::chunk) proof fn quiesce(
        tracked self, tracked writer: PhysicalWriter, tracked reader: Option<PhysicalReader>,
        tracked receipt: Option<ParkedReceipt>, tracked held: Option<HeldPublication<T>>,
    ) -> (tracked out: CompactQuiescent<T>)
        requires
            self.matches_physical_slots(),
            writer.id() == self.writer_id(),
            !writer@.reserved,
            reader matches Some(r) ==> r.id() == self.reader_id() && !r@.taken && r@.claimed() == held.is_some() && !r@.parked && !r@.front_parked,
            held matches Some(h) ==> reader.is_some() && self.held_valid(reader.unwrap(), h),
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
                None => if held.is_some() { held.unwrap().0.thread_view() } else { reader.unwrap()@.seen },
            }),
            out.end() == writer@.end,
            out.first() == (match receipt {
                Some(c) => c.mark().unwrap().progress.ticket,
                None => reader.unwrap()@.ticket - if held.is_some() { 1int } else { 0int },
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
        CompactQuiescent { key, values, writer_seen, parts, reader, journal, held }
    }

    pub(in crate::queues::chunk) proof fn registry_matches_key(&self)
        requires self.matches_physical_slots(),
        ensures self.shared_key().registry == Some(self.registry_id()),
            self.window_key() == self.shared_key().window,
    {}

    pub(in crate::queues::chunk) proof fn publication_instance(tracked &self)
        -> (tracked registry: &PublicationInstance)
        requires self.matches_physical_slots(),
        ensures Some(registry.id()) == self.shared_key().registry,
    {
        &self.registry
    }

    pub(in crate::queues::chunk) proof fn borrow_slots<'a>(
        tracked &'a self, core: &Core<T, PointerSlot<T>>,
    ) -> (tracked shared: &'a PhysicalInvariant<PublicationParts<T>, (), *mut u8>)
        requires self.matches_core(core),
        ensures
            core.retains_slot_values(self.slot_values()),
            shared.is_bounded(),
            shared.constant() == self.shared_key(),
            shared.constant().window == self.window_key(),
            shared.constant().window.matches_core(core),
            shared.namespace() == self.namespace(),
            shared.constant().window.cells == physical_cells(self.slot_values(),
                |slot: PointerSlot<T>| slot.bounded_word()),
            shared.constant().vacancy == ptr::null_mut::<u8>(),
            shared.constant().payload == crate::queues::chunk::compact_allocation::compact_payload_word(),
            shared.constant().claim_history == (|point: AtomicPointsTo<*mut u8>| crate::queues::consumer_reader::ClaimedHistory::Pointer(Ghost(point))),
            shared.constant().reader == self.reader_id(),
            shared.constant().registry == Some(self.registry_id()),
            shared.constant().writer == self.writer_id(),
            shared.constant().parking == self.reader_parking_id(),
            shared.constant().initial == self.initial_view(),
            shared.constant().records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>|
                records(self.slot_values(), i, right, point, message)),
            shared.constant().vacant == (|_i: usize, _right: (), _seen: ThreadView| true),
            shared.constant().same_item == (|a: PublicationParts<T>, b: PublicationParts<T>| packed_item(a) == packed_item(b)),
    {
        &self.slots
    }

    /// Recover the queue's physical interval after the last borrow ends.
    pub(in crate::queues::chunk) proof fn into_slots(tracked self)
        -> (tracked out: PhysicalInvariant<PublicationParts<T>, (), *mut u8>)
        requires self.matches_physical_slots(),
        ensures out.is_bounded(), out.constant() == self.shared_key(), out.namespace() == self.namespace(),
    {
        self.slots
    }

    /// The slots' shared custody of a protocol that matches its physical slots, without a core.
    pub(in crate::queues::chunk) proof fn borrow_slots_physical<'a>(
        tracked &'a self,
    ) -> (tracked shared: &'a PhysicalInvariant<PublicationParts<T>, (), *mut u8>)
        requires self.matches_physical_slots(),
        ensures
            shared.is_bounded(),
            shared.constant() == self.shared_key(),
            shared.constant().window == self.window_key(),
            shared.namespace() == self.namespace(),
            shared.constant().window.cells == physical_cells(self.slot_values(),
                |slot: PointerSlot<T>| slot.bounded_word()),
            shared.constant().vacancy == ptr::null_mut::<u8>(),
            shared.constant().payload == crate::queues::chunk::compact_allocation::compact_payload_word(),
            shared.constant().claim_history == (|point: AtomicPointsTo<*mut u8>| crate::queues::consumer_reader::ClaimedHistory::Pointer(Ghost(point))),
            shared.constant().reader == self.reader_id(),
            shared.constant().registry == Some(self.registry_id()),
            shared.constant().writer == self.writer_id(),
            shared.constant().parking == self.reader_parking_id(),
            shared.constant().initial == self.initial_view(),
            shared.constant().records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>|
                records(self.slot_values(), i, right, point, message)),
            shared.constant().vacant == (|_i: usize, _right: (), _seen: ThreadView| true),
            shared.constant().same_item == (|a: PublicationParts<T>, b: PublicationParts<T>| packed_item(a) == packed_item(b)),
    {
        &self.slots
    }

    /// The parking custody of a protocol that matches its physical slots, without a core.
    pub(in crate::queues::chunk) proof fn borrow_parking_physical<'a>(
        tracked &'a self,
    ) -> (tracked parking: &'a CompactParking<T>)
        requires self.matches_physical_slots(),
        ensures
            parking.constant() == (self.shared_key(), self.parking_identity(), Ghost(self.slot_values())),
            parking.namespace() == parking_namespace(),
    {
        &self.parking
    }

    pub(in crate::queues::chunk) proof fn borrow_front_park<'a>(
        tracked &'a self,
    ) -> (tracked park: &'a BoundedFrontPark<CompactRead<T>, PublicationParts<T>, *mut u8>)
        requires self.matches_physical_slots(),
        ensures
            park.namespace() == spsc_front_park_namespace(),
            park.constant().park_token == self.shared_key().front_park,
            park.constant().entry_valid == (|fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<CompactRead<T>, PublicationParts<T>, *mut u8>|
                compact_parked_front_valid(self.slot_values(), self.registry_id(), fc, pv, entry)),
    {
        &self.front_park
    }

    pub(in crate::queues) closed spec fn parking_identity(&self) -> Loc {
        self.parking.constant().1
    }

    pub(in crate::queues::chunk) proof fn borrow_parking<'a>(
        tracked &'a self, core: &Core<T, PointerSlot<T>>,
    ) -> (tracked parking: &'a CompactParking<T>)
        requires
            !core.without_bounded_protocol(), *self == core.compact_bounded_protocol(),
            self.matches_core(core),
        ensures
            parking.constant() == (self.shared_key(), self.parking_identity(), Ghost(self.slot_values())),
            parking.namespace() == parking_namespace(),
    {
        &self.parking
    }

    pub(in crate::queues) closed spec fn has_parking_start(&self) -> bool {
        self.parking_start.is_some()
    }

    pub(in crate::queues) proof fn agrees_with_idle_start(
        tracked &self, tracked credit: OpenInvariantCredit, tracked receipt: &ParkingReceipt,
    )
        requires self.has_parking_start(), self.matches_physical_slots(), receipt.id() == self.parking_identity(),
        ensures receipt.mark().is_none(),
        opens_invariants [parking_namespace()]
    {
        let tracked idle = self.parking_start.tracked_borrow();
        agree_receipts(&self.parking, credit, idle, receipt);
    }

    pub(in crate::queues) proof fn take_parking_start(tracked &mut self)
        -> (tracked ready: ParkingReceipt)
        requires old(self).has_parking_start(), old(self).matches_physical_slots(),
        ensures
            ready.id() == final(self).parking_identity(), ready.mark().is_none(),
            final(self).parking_identity() == old(self).parking_identity(),
            !final(self).has_parking_start(), final(self).matches_physical_slots(),
            final(self).slot_values() == old(self).slot_values(),
            final(self).window_key() == old(self).window_key(),
            final(self).reader_id() == old(self).reader_id(),
            final(self).writer_id() == old(self).writer_id(),
            final(self).initial_view() == old(self).initial_view(),
            final(self).namespace() == old(self).namespace(),
    {
        self.parking_start.tracked_take()
    }

    pub(in crate::queues::chunk) proof fn start_slots(
        values: Seq<PointerSlot<T>>, key: BoundedKey, namespace: int, floor: HeadFloor, tracked seen: ViewSeen,
        tracked allocation_seen: ViewSeen, tracked init: CompactInitialization, tracked window: Window<()>,
    ) -> (tracked out: (Self, PhysicalReader, ViewSeen, PhysicalWriter))
        requires
            compact_allocation::initialized_compact(values, init.0, init.1@),
            values.len() == key.cells.len(), values.len() <= usize::MAX,
            forall |i: usize| i < values.len() ==> #[trigger] values[i as int].bounded_word() == key.cells[i as int],
            window.is_initial(key, floor, seen@),
        ensures
            out.0.slot_values() == values, out.0.window_key() == key, out.0.namespace() == namespace,
            out.0.reader_id() == out.1.id(), out.0.writer_id() == out.3.id(),
            out.0.initial_view() == out.2@, out.0.matches_physical_slots(),
            out.0.has_parking_start(), out.2@.contains(seen@), out.2@.contains(allocation_seen@),
            out.1@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: out.2@, taken: false, republished: false, front_parked: false }),
            out.3@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen: seen@, floor, pending_refresh: None, initial: out.2@, park_token: None }),
    {
        assert(key.cells =~= physical_cells(values, |slot: PointerSlot<T>| slot.bounded_word()));
        let tracked concrete = window.initial_for::<PublicationParts<T>>(key, floor, seen@);
        let tracked (prepared, reader, initial, writer, registry, front_auth) = compact_allocation::prepare_physical_with_front(
            values, key, |i, data, point, message| records(values, i, data, point, message),
            |a: PublicationParts<T>, b: PublicationParts<T>| packed_item(a) == packed_item(b),
            init, concrete, floor, seen, allocation_seen);
        let ghost reg_id = registry.id();
        let tracked front_park = new_bounded_front_park(
            front_auth,
            |fc: FrontClaim, pv: ThreadView, entry: ParkedFrontEntry<CompactRead<T>, PublicationParts<T>, *mut u8>|
                compact_parked_front_valid(values, reg_id, fc, pv, entry),
        );
        assert(prepared.key().records == (|i: usize, right: PublicationParts<T>,
            point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>| records(values, i, right, point, message)));
        assert(prepared.key().vacant == (|_i: usize, _right: (), _view: ThreadView| true));
        assert(prepared.key().same_item == (|a: PublicationParts<T>, b: PublicationParts<T>| packed_item(a) == packed_item(b)));
        let tracked (parking, parking_start) = initialize(prepared.key(), values);
        let tracked slots = prepared.install(namespace);
        let tracked state = Self { values, slots, registry, parking, parking_start: Some(parking_start), front_park };
        assert(state.has_typed_custody());
        (state, reader, initial, writer)
    }

    pub(in crate::queues) proof fn activate(
        core: &Core<T, PointerSlot<T>>, capacity: u64, namespace: int,
        tracked start: BoundedStart<T, PointerSlot<T>>,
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
        crate::queues::chunk::empty_slots::compact_bounded_slots_match(protocol, actors.binding@.slot_values(), actors.key@,
            namespace, actors.reader.id(), actors.writer.id(), actors.slots_seen@);
        (protocol, reader, actors.entry, actors.words_seen, actors.allocation_seen, actors.slots_seen, actors.writer)
    }
}

pub(in crate::queues) proof fn check_initial_activation<T: CompactPointer>(
    core: &Core<T, PointerSlot<T>>, capacity: u64, tracked start: BoundedStart<T, PointerSlot<T>>,
)
    requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
{
    let tracked (state, ..) = CompactBoundedState::activate(core, capacity, 0, start);
    assert(state.matches_core(core));
    assert(state.has_typed_custody());
}

} // verus!

verus! {

/// A publication the queue accepted, as the registry recorded it.
#[verifier::reject_recursive_types(T)]
pub tracked struct CompactOffer<T: CompactPointer> {
    tracked publication: EnqueuedPublication<PublicationParts<T>, *mut u8>,
}

impl<T: CompactPointer> CompactOffer<T> {
    /// Wraps the publication a producer was handed when its push was accepted.
    pub(in crate::queues::chunk) proof fn new(tracked publication: EnqueuedPublication<PublicationParts<T>, *mut u8>)
        -> (tracked out: Self)
        ensures
            out.registry() == publication.registry(), out.ticket() == publication.record().ticket,
            out.item() == packed_item(publication.record().payload),
    {
        Self { publication }
    }

    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.publication.registry() }

    pub(in crate::queues) closed spec fn ticket(&self) -> int { self.publication.record().ticket }

    pub(in crate::queues) closed spec fn item(&self) -> T { packed_item(self.publication.record().payload) }
}

/// The slot state of a quiescent bounded queue: every cell a publication or a vacancy, with no reservation.
#[verifier::reject_recursive_types(T)]
pub tracked struct CompactQuiescent<T: CompactPointer> {
    ghost key: PhysicalKey<PublicationParts<T>, (), *mut u8>,
    ghost values: Seq<PointerSlot<T>>,
    ghost writer_seen: ThreadView,
    tracked parts: PhysicalParts<PublicationParts<T>, (), *mut u8>,
    tracked reader: Option<PhysicalReader>,
    tracked journal: ActivePublications<PublicationParts<T>, *mut u8>,
    tracked held: Option<HeldPublication<T>>,
}

impl<T: CompactPointer> CompactQuiescent<T> {
    pub(in crate::queues::chunk) closed spec fn slot_values(&self) -> Seq<PointerSlot<T>> { self.values }

    pub(in crate::queues::chunk) closed spec fn key(&self) -> PhysicalKey<PublicationParts<T>, (), *mut u8> { self.key }

    /// The view of the producer's last publication, which covers the Release view of every remaining publication.
    pub(in crate::queues::chunk) closed spec fn writer_seen(&self) -> ThreadView { self.writer_seen }

    /// The view the reader carries, present exactly when the state is valid.
    pub(in crate::queues::chunk) closed spec fn reader_seen(&self) -> ThreadView {
        if self.held.is_some() { self.held.unwrap().0.thread_view() } else { self.reader.unwrap()@.seen }
    }

    pub(in crate::queues::chunk) closed spec fn first(&self) -> int {
        Window::from_parts(self.parts.0).first() - if self.held.is_some() { 1int } else { 0int }
    }

    pub(in crate::queues::chunk) closed spec fn end(&self) -> int { Window::from_parts(self.parts.0).end() }

    /// The window retains the unclaimed items. A reader that peeked still holds the preceding ticket.
    pub(in crate::queues::chunk) closed spec fn items(&self) -> Map<int, T> {
        let rights = Window::from_parts(self.parts.0).rights;
        let items = Map::new(rights.dom(), |t: int| packed_item(rights[t].0));
        match self.held {
            Some((read, _, _)) => items.insert(self.first(), read.value().item()),
            None => items,
        }
    }

    /// The registry the publications of this queue were offered under.
    pub(in crate::queues::chunk) closed spec fn registry_id(&self) -> InstanceId { self.key.registry.unwrap() }

    /// A publication offered under this registry at a ticket still in the queue is the item kept for that ticket.
    pub(in crate::queues::chunk) proof fn offered_is_item(tracked &self, tracked offer: &CompactOffer<T>)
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
        if self.held.is_some() && t == self.first() {
            let tracked held = self.held.tracked_borrow();
            held.1.agrees_with(&offer.publication);
        } else {
            assert(window.rights.contains_key(t));
            let tracked stored = self.journal.1.tracked_borrow(t);
            assert(stored.1.0@.ticket == t);
            stored_agrees_with(stored, &offer.publication);
        }
    }

    pub(in crate::queues::chunk) closed spec fn valid(&self) -> bool {
        &&& compact_key(self.values, self.key)
        &&& PhysicalInterval::inv(self.key, self.parts)
        &&& Window::from_parts(self.parts.0).reservation().is_none()
        &&& self.reader matches Some(r) && {
            &&& r.id() == self.key.reader
            &&& !r@.taken
            &&& !r@.front_parked
            &&& r@.seen.contains(self.key.initial)
            &&& r@.ticket == Window::from_parts(self.parts.0).first()
            &&& r@.claimed() == self.held.is_some()
            &&& self.held matches Some((read, claim, history)) ==> {
                let index = self.key.index(r@.published);
                &&& !r@.loaned()
                &&& claim.registry() == self.registry_id()
                &&& self.key.claim_history == (|point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point)))
                &&& index < self.values.len()
                &&& read.thread_view().contains(r@.seen)
                &&& HeldCompactFront::claim_facts(read.value(), claim, &self.values[index as int], r, history@.point)
            }
        }
        &&& self.key.same_item == (|a: PublicationParts<T>, b: PublicationParts<T>| packed_item(a) == packed_item(b))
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
        &&& self.held matches Some((read, _, _)) ==> seen.contains(read.thread_view())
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
                if self.held.is_some() {
                    ThreadView::contains_trans(seen, self.reader_seen(), self.reader.unwrap()@.seen);
                }
                ThreadView::contains_trans(seen, self.reader.unwrap()@.seen, self.parts.1.1.0@[i].1.message);
            }
        }
        if self.held.is_some() {
            ThreadView::contains_trans(seen, self.reader_seen(), self.reader.unwrap()@.seen);
        }
        ThreadView::contains_trans(seen, self.reader.unwrap()@.seen, self.key.initial);
    }

    /// The remaining publications form a single interval, including the claimed ticket when present.
    pub(in crate::queues::chunk) proof fn items_cover_window(&self)
        requires self.valid(),
        ensures forall |t: int| #[trigger] self.items().contains_key(t) <==> self.first() <= t < self.end(),
    {
        physical_parts_valid(self.key, self.parts);
    }

    /// The terminal packet the scan consumes, built from the quiescent state and the final view.
    pub(in crate::queues::chunk) proof fn into_terminal(tracked self, seen: ThreadView) -> (tracked out: CompactTerminal<T>)
        requires self.valid(), self.covered_by(seen),
        ensures
            PointerSlot::<T>::suffix(self.slot_values(), out, 0, seen),
            PointerSlot::<T>::items(out) == self.items(),
    {
        let ghost items = self.items();
        let tracked CompactQuiescent { key, values, writer_seen, parts, reader, journal, held } = self;
        let tracked reader = reader.tracked_unwrap();
        let tracked out = if held.is_some() {
            let tracked (read, claim, history) = held.tracked_unwrap();
            let ghost ticket = reader@.published;
            let ghost index = key.index(ticket);
            let tracked state = prepare_complete_claimed(key, parts, reader, seen);
            let ghost publication = state.3@.0[index].1;
            assert(state.0[index].0 == history@.point);
            assert(state.0[index].0.hist().is_max_timestamp(publication.stamp));
            assert(read.value().stamp() == publication.stamp);
            pack_compact(values, key, state, seen, Some(CompactHeld { ticket, read }))
        } else {
            let tracked state = prepare_complete(key, parts, reader, seen);
            pack_compact(values, key, state, seen, None)
        };
        assert(PointerSlot::<T>::items(out) =~= items);
        out
    }
}

} // verus!
