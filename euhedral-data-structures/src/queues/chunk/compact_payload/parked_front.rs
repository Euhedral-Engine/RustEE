// verus: proven
//! Keeps the readable compact value and its original publication together across a role handback.

pub(in crate::queues) mod canonical;

use super::parking_receipt::ParkingReceipt;
use super::physical::{PublicationParts, packed_item};
use super::{CompactBoundedState, CompactPointer, CompactRead, PointerSlot};
use crate::queues::core::Core;
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::front_loan::shared::{
    FrontCustody, SharedFront, retain_received_view,
};
use crate::queues::verus::bounded_physical::live::retain_front_view;
use crate::queues::verus::bounded_physical::{
    ClaimedHistory, FrontClaim, PhysicalKey, PhysicalReader, ReaderProgress,
};
use crate::queues::verus::publication_registry::{ClaimedPublication, Publication};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_thread_view_axioms;

type Live<T> = SharedFront<PublicationParts<T>, (), *mut u8>;
type Key<T> = (PhysicalKey<PublicationParts<T>, (), *mut u8>, Loc);
type Claim<T> = ClaimedPublication<PublicationParts<T>, *mut u8>;
type StoredMetadata<T> = (Key<T>, FirstChunkBinding<T, PointerSlot<T>>, FrontClaim, Loc, nat);
pub(super) type StoredFront<T> = (ViewAt<(Claim<T>, CompactRead<T>)>, Ghost<StoredMetadata<T>>);

#[verifier::reject_recursive_types(T)]
pub(in crate::queues::chunk) tracked struct ParkedCompactFront<T: CompactPointer> {
    tracked held: ViewAt<(Claim<T>, CompactRead<T>)>,
    ghost key: Key<T>,
    startup: Ghost<FirstChunkBinding<T, PointerSlot<T>>>,
    ghost front: FrontClaim,
    ghost flag: Loc,
    ghost issued: nat,
}

impl<T: CompactPointer> ParkedCompactFront<T> {
    pub(super) closed spec fn from_stored(stored: StoredFront<T>) -> Self {
        let (key, startup, front, flag, issued) = stored.1@;
        Self { held: stored.0, key, startup: Ghost(startup), front, flag, issued }
    }

    pub(super) proof fn into_storage(tracked self) -> (tracked stored: StoredFront<T>)
        ensures Self::from_stored(stored) == self,
    {
        (self.held, Ghost((self.key, self.startup@, self.front, self.flag, self.issued)))
    }

    pub(super) proof fn from_storage(tracked stored: StoredFront<T>) -> (tracked owned: Self)
        ensures owned == Self::from_stored(stored),
    {
        let (key, startup, front, flag, issued) = stored.1@;
        Self { held: stored.0, key, startup: Ghost(startup), front, flag, issued }
    }

    pub(in crate::queues::chunk) closed spec fn required_view(&self) -> ThreadView { self.held.thread_view() }
    pub(in crate::queues::chunk) closed spec fn publication(&self) -> Publication<PublicationParts<T>, *mut u8> {
        self.held.value().0.record()
    }
    pub(in crate::queues::chunk) closed spec fn registry(&self) -> InstanceId { self.held.value().0.registry() }
    pub(in crate::queues::chunk) closed spec fn readable(&self) -> CompactRead<T> { self.held.value().1 }
    pub(in crate::queues::chunk) closed spec fn issued(&self) -> nat { self.issued }
    pub(in crate::queues::chunk) closed spec fn startup(&self) -> FirstChunkBinding<T, PointerSlot<T>> { self.startup@ }

    pub(in crate::queues::chunk) closed spec fn readable_at(
        &self, slots: Seq<PointerSlot<T>>, point: AtomicPointsTo<*mut u8>,
    ) -> bool {
        let record = self.publication();
        let key = self.key.0;
        let index = key.index(record.ticket);
        let readable = self.readable();
        &&& index < slots.len() && index < key.window.cells.len()
        &&& self.front.history == ClaimedHistory::Pointer(Ghost(point))
        &&& self.front.slot == record.cell && record.cell == key.window.cells[index as int]
        &&& self.front.stamp == record.message.stamp
        &&& Some(self.registry()) == key.registry
        &&& readable.matches(&slots[index as int], point)
        &&& readable.item() == packed_item(record.payload)
        &&& readable.raw() == record.message.word
        &&& readable.stamp() == record.message.stamp
        &&& readable.required_view() == record.message.message
        &&& self.required_view().contains(readable.required_view())
        &&& sees_latest(point, self.required_view(), readable.stamp())
    }

    pub(super) closed spec fn retains_readable(&self, slots: Seq<PointerSlot<T>>) -> bool {
        self.front.history matches ClaimedHistory::Pointer(word)
            && self.readable_at(slots, word@)
    }

    pub(in crate::queues::chunk) proof fn park_current(
        core: &Core<T, PointerSlot<T>>, point: AtomicPointsTo<*mut u8>,
        tracked protocol: &CompactBoundedState<T>,
        tracked view_credit: OpenInvariantCredit, tracked store_credit: OpenInvariantCredit,
        tracked reader: &mut PhysicalReader, tracked receipt: &mut ParkingReceipt,
        tracked role: &RoleRight, tracked seen: ViewSeen,
        tracked claim: Claim<T>, tracked readable: CompactRead<T>,
    ) -> (tracked received: ViewSeen)
        requires
            !core.without_bounded_protocol(), *protocol == core.compact_bounded_protocol(),
            protocol.matches_core(core),
            old(receipt).id() == protocol.parking_identity(), old(receipt).mark().is_none(),
            role.matches(&core.role_fields().consumer_flag()), role.reader_id() == Some(old(reader).id()),
            core.reader_enrolled(old(reader).id()), old(reader).id() == protocol.reader_id(),
            Some(claim.registry()) == protocol.shared_key().registry,
            claim.record().ticket == old(reader)@.ticket - 1,
            ({
                let key = protocol.shared_key();
                let slots = protocol.slot_values();
                let index = key.index(claim.record().ticket);
                &&& index < slots.len() && index < key.window.cells.len()
                &&& readable.matches(&slots[index as int], point)
                &&& old(reader)@.claim matches Some(front) && {
                    &&& front.history == ClaimedHistory::Pointer(Ghost(point))
                    &&& front.slot == key.window.cells[index as int] && front.slot == claim.record().cell
                    &&& front.stamp == claim.record().message.stamp
                }
            }),
            readable.stamp() == claim.record().message.stamp,
            readable.raw() == claim.record().message.word,
            readable.item() == packed_item(claim.record().payload),
            readable.required_view() == claim.record().message.message,
            seen@.contains(old(reader)@.seen), seen@.contains(role.required_view()),
            seen@.contains(readable.required_view()), sees_latest(point, seen@, readable.stamp()),
        ensures
            final(receipt).id() == protocol.parking_identity(),
            final(receipt).matches_reader(*final(reader), core.role_fields().consumer_flag().id()),
            final(receipt).mark().unwrap().stamp == role.stamp(),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress { seen: received@, ..old(reader)@ }),
            received@.contains(seen@),
        opens_invariants [protocol.namespace(), canonical::parking_namespace()]
    {
        let tracked shared = protocol.borrow_slots(core);
        let tracked parking = protocol.borrow_parking(core);
        let key = shared.constant();
        let startup = core.binding_for_slots(protocol.slot_values());
        let flag = core.role_fields().consumer_flag().id();
        let front = reader@.claim.unwrap();
        let tracked (held, received) = ViewAt::new_incl((claim, readable), seen);
        ThreadView::contains_trans(received@, seen@, reader@.seen);
        ThreadView::contains_trans(received@, seen@, readable.required_view());
        point.get_timestamp_monotonic(received@, seen@);
        open_atomic_invariant_in_proof!(view_credit => shared.inner() => live => {
            live = retain_front_view(key, live, reader, &received);
        });
        let tracked packet = Self { held, key: (key, receipt.id()), startup: Ghost(startup), front, flag, issued: role.stamp() };
        assert(packet.readable_at(protocol.slot_values(), point));
        canonical::store(parking, store_credit, receipt, packet);
        received
    }

    pub(in crate::queues::chunk) proof fn resume_current(
        core: &Core<T, PointerSlot<T>>, tracked protocol: &CompactBoundedState<T>,
        tracked credit: OpenInvariantCredit, tracked reader: &PhysicalReader,
        tracked receipt: &mut ParkingReceipt, tracked role: &RoleRight, tracked seen: ViewSeen,
    ) -> (tracked recovered: (Claim<T>, CompactRead<T>, Ghost<AtomicPointsTo<*mut u8>>))
        requires
            !core.without_bounded_protocol(), *protocol == core.compact_bounded_protocol(),
            protocol.matches_core(core),
            old(receipt).id() == protocol.parking_identity(),
            old(receipt).matches_reader(*reader, core.role_fields().consumer_flag().id()),
            role.matches(&core.role_fields().consumer_flag()), role.reader_id() == Some(reader.id()),
            old(receipt).mark().unwrap().stamp < role.stamp(),
            seen@.contains(reader@.seen), seen@.contains(role.required_view()),
        ensures
            final(receipt).id() == old(receipt).id(), final(receipt).mark().is_none(),
            ({
                let (claim, readable, Ghost(point)) = recovered;
                let ticket = reader@.ticket - 1;
                let index = protocol.shared_key().index(ticket);
                let slot = protocol.slot_values()[index as int];
                &&& index < protocol.slot_values().len()
                &&& index < protocol.shared_key().window.cells.len()
                &&& reader@.claim.unwrap().slot == protocol.shared_key().window.cells[index as int]
                &&& Some(claim.registry()) == protocol.shared_key().registry
                &&& claim.record().ticket == ticket
                &&& reader@.claim.unwrap().history == ClaimedHistory::Pointer(Ghost(point))
                &&& claim.record().cell == reader@.claim.unwrap().slot
                &&& claim.record().message.stamp == reader@.claim.unwrap().stamp
                &&& readable.matches(&slot, point)
                &&& readable.item() == packed_item(claim.record().payload)
                &&& readable.raw() == claim.record().message.word
                &&& readable.stamp() == claim.record().message.stamp
                &&& readable.required_view() == claim.record().message.message
                &&& sees_latest(point, seen@, readable.stamp())
                &&& seen@.contains(readable.required_view())
            }),
        opens_invariants [canonical::parking_namespace()]
    {
        let tracked parking = protocol.borrow_parking(core);
        let tracked front = canonical::take(parking, credit, receipt);
        let point = match front.front.history {
            ClaimedHistory::Pointer(word) => word@,
            _ => { assert(false); arbitrary() },
        };
        assert(front.readable_at(protocol.slot_values(), point));
        point.get_timestamp_monotonic(seen@, front.required_view());
        ThreadView::contains_trans(seen@, front.required_view(), front.readable().required_view());
        let tracked (claim, readable) = front.held.into_inner(seen);
        (claim, readable, Ghost(point))
    }

    pub(in crate::queues::chunk) closed spec fn matches(
        &self, core: &Core<T, PointerSlot<T>>, key: Key<T>, reader: PhysicalReader,
    ) -> bool {
        &&& self.key == key && key.0.window.matches_core(core)
        &&& self.flag == core.role_fields().consumer_flag().id()
        &&& core.retains_first_chunk(self.startup@.pointer(), self.startup@.slot_values())
        &&& reader.id() == key.0.reader && core.reader_enrolled(reader.id())
        &&& self.publication().ticket + 1 == reader@.ticket
        &&& reader@.claim == Some(self.front)
        &&& self.front.slot == self.publication().cell
        &&& self.front.stamp == self.publication().message.stamp
    }

    pub(in crate::queues::chunk) proof fn park(
        core: &Core<T, PointerSlot<T>>, slot: &PointerSlot<T>,
        startup: FirstChunkBinding<T, PointerSlot<T>>, point: AtomicPointsTo<*mut u8>,
        tracked shared: &Live<T>, tracked credit: OpenInvariantCredit,
        tracked reader: &mut PhysicalReader, tracked custody: &FrontCustody<*mut u8>,
        tracked role: &RoleRight, tracked seen: ViewSeen, tracked claim: Claim<T>,
        tracked readable: CompactRead<T>,
    ) -> (tracked result: (Self, ViewSeen))
        requires
            core.retains_first_chunk(startup.pointer(), startup.slot_values()),
            shared.constant().0.window.matches_core(core),
            role.matches(&core.role_fields().consumer_flag()), role.reader_id() == Some(old(reader).id()),
            core.reader_enrolled(old(reader).id()), old(reader).id() == shared.constant().0.reader,
            custody.id() == shared.constant().1, custody@.is_none(),
            Some(claim.registry()) == shared.constant().0.registry,
            claim.record().ticket == old(reader)@.ticket - 1,
            ({
                let key = shared.constant().0;
                let index = key.index(claim.record().ticket);
                &&& index < startup.slot_values().len() && index < key.window.cells.len()
                &&& *slot == startup.slot_values()[index as int]
                &&& slot.bounded_word() == key.window.cells[index as int]
                &&& old(reader)@.claim matches Some(front) && {
                    &&& front.history == ClaimedHistory::Pointer(Ghost(point))
                    &&& front.slot == slot.bounded_word() && front.slot == claim.record().cell
                    &&& front.stamp == claim.record().message.stamp
                }
            }),
            readable.matches(slot, point), readable.stamp() == claim.record().message.stamp,
            readable.raw() == claim.record().message.word, readable.item() == packed_item(claim.record().payload),
            readable.required_view() == claim.record().message.message,
            seen@.contains(old(reader)@.seen), seen@.contains(role.required_view()),
            seen@.contains(readable.required_view()), sees_latest(point, seen@, readable.stamp()),
        ensures
            result.0.matches(core, shared.constant(), *final(reader)),
            result.0.startup() == startup, result.0.issued() == role.stamp(),
            result.0.publication() == claim.record(), result.0.registry() == claim.registry(),
            result.0.readable() == readable, result.0.required_view() == result.1@,
            result.1@.contains(seen@),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress { seen: result.1@, ..old(reader)@ }),
        opens_invariants [shared.namespace()]
    {
        let tracked (held, received) = ViewAt::new_incl((claim, readable), seen);
        ThreadView::contains_trans(received@, seen@, reader@.seen);
        retain_received_view(shared, credit, reader, custody, &received);
        (Self {
            held, key: shared.constant(), startup: Ghost(startup),
            front: reader@.claim.unwrap(), flag: core.role_fields().consumer_flag().id(), issued: role.stamp(),
        }, received)
    }

    pub(in crate::queues::chunk) proof fn resume(
        tracked self, core: &Core<T, PointerSlot<T>>,
        tracked shared: &Live<T>, tracked reader: &PhysicalReader,
        tracked role: &RoleRight, tracked seen: ViewSeen,
    ) -> (tracked result: (Claim<T>, CompactRead<T>))
        requires
            self.matches(core, shared.constant(), *reader),
            role.matches(&core.role_fields().consumer_flag()), role.reader_id() == Some(reader.id()),
            self.issued() < role.stamp(), reader@.seen == self.required_view(),
            seen@.contains(role.required_view()), seen@.contains(self.required_view()),
        ensures
            result.0.record() == self.publication(), result.0.registry() == self.registry(),
            result.1 == self.readable(),
    {
        self.held.into_inner(seen)
    }
}

} // verus!
