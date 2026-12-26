// verus: proven
//! Keeps the readable compact value and its original publication together across a role handback.

pub(in crate::queues) mod canonical;

use super::held_front::{HeldCompactFront, RestoredCompactFront};
use super::parking_receipt::ParkingReceipt;
use super::physical::{PublicationParts, packed_item};
use super::{CompactBoundedState, CompactPointer, CompactRead, PointerSlot};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::live::retain_front_view;
use crate::queues::verus::bounded_physical::{
    ClaimedHistory, FrontClaim, PhysicalKey, PhysicalReader, ReaderProgress,
};
use crate::queues::verus::front_history::FrontRead;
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

type Key<T> = (PhysicalKey<PublicationParts<T>, (), *mut u8>, Loc);
type Claim<T> = ClaimedPublication<PublicationParts<T>, *mut u8>;
type StoredMetadata<T> = (Key<T>, FrontClaim, Loc, nat, FrontRead<*mut u8>);
pub(super) type StoredFront<T> = (ViewAt<(Claim<T>, CompactRead<T>)>, Ghost<StoredMetadata<T>>);

#[verifier::reject_recursive_types(T)]
pub(in crate::queues::chunk) tracked struct ParkedCompactFront<T: CompactPointer> {
    tracked held: ViewAt<(Claim<T>, CompactRead<T>)>,
    ghost key: Key<T>,
    ghost front: FrontClaim,
    ghost flag: Loc,
    ghost issued: nat,
    ghost read: FrontRead<*mut u8>,
}

impl<T: CompactPointer> ParkedCompactFront<T> {
    pub(super) closed spec fn from_stored(stored: StoredFront<T>) -> Self {
        let (key, front, flag, issued, read) = stored.1@;
        Self { held: stored.0, key, front, flag, issued, read }
    }

    pub(super) proof fn into_storage(tracked self) -> (tracked stored: StoredFront<T>)
        ensures Self::from_stored(stored) == self,
    {
        (self.held, Ghost((self.key, self.front, self.flag, self.issued, self.read)))
    }

    pub(super) proof fn from_storage(tracked stored: StoredFront<T>) -> (tracked owned: Self)
        ensures owned == Self::from_stored(stored),
    {
        let (key, front, flag, issued, read) = stored.1@;
        Self { held: stored.0, key, front, flag, issued, read }
    }

    pub(in crate::queues::chunk) closed spec fn required_view(&self) -> ThreadView { self.held.thread_view() }
    pub(in crate::queues::chunk) closed spec fn publication(&self) -> Publication<PublicationParts<T>, *mut u8> {
        self.held.value().0.record()
    }
    pub(in crate::queues::chunk) closed spec fn registry(&self) -> InstanceId { self.held.value().0.registry() }
    pub(in crate::queues::chunk) closed spec fn readable(&self) -> CompactRead<T> { self.held.value().1 }
    pub(in crate::queues::chunk) closed spec fn issued(&self) -> nat { self.issued }

    pub(in crate::queues::chunk) closed spec fn claim(&self) -> Claim<T> { self.held.value().0 }

    /// What the parked packet keeps of the front: the facts a restored front states, with the
    /// reader named by the ticket, the claim and the view the packet was parked at.
    pub(in crate::queues::chunk) closed spec fn readable_at(
        &self, slots: Seq<PointerSlot<T>>, point: AtomicPointsTo<*mut u8>,
    ) -> bool {
        let record = self.publication();
        let key = self.key.0;
        let index = key.index(record.ticket);
        let readable = self.readable();
        &&& index < slots.len() && index < key.window.cells.len()
        &&& Some(self.registry()) == key.registry
        &&& HeldCompactFront::claim_at(readable, self.claim(), &slots[index as int], record.ticket, Some(self.front), point)
        &&& HeldCompactFront::kept_at(
            key, slots, self.read, point, self.claim(), record.ticket, Some(self.front), self.required_view(),
        )
        &&& self.required_view().contains(readable.required_view())
        &&& self.required_view().contains(self.read.after)
        &&& sees_latest(point, self.required_view(), readable.stamp())
    }

    pub(super) closed spec fn retains_readable(&self, slots: Seq<PointerSlot<T>>) -> bool {
        self.front.history matches ClaimedHistory::Pointer(word)
            && self.readable_at(slots, word@)
    }

    /// Parks the front of a role's reader.
    pub(in crate::queues::chunk) proof fn park_current(
        core: &Core<T, PointerSlot<T>>,
        tracked protocol: &CompactBoundedState<T>,
        tracked view_credit: OpenInvariantCredit, tracked store_credit: OpenInvariantCredit,
        tracked reader: &mut PhysicalReader, tracked receipt: &mut ParkingReceipt,
        tracked role: &RoleRight, tracked seen: ViewSeen, tracked front: RestoredCompactFront<T>,
    ) -> (tracked received: ViewSeen)
        requires
            !core.without_bounded_protocol(), *protocol == core.compact_bounded_protocol(),
            protocol.matches_core(core),
            old(receipt).id() == protocol.parking_identity(), old(receipt).mark().is_none(),
            role.matches(&core.role_fields().consumer_flag()), role.reader_id() == Some(old(reader).id()),
            old(reader).id() == protocol.reader_id(),
            ({
                let index = protocol.shared_key().index(old(reader)@.published);
                &&& index < protocol.slot_values().len()
                &&& front.keeps(&protocol.slot_values()[index as int], protocol, *old(reader))
            }),
            front.visible(seen@), Some(front.registry()) == protocol.shared_key().registry,
            seen@.contains(old(reader)@.seen), seen@.contains(role.required_view()),
        ensures
            final(receipt).id() == protocol.parking_identity(),
            final(receipt).matches_reader(*final(reader), core.role_fields().consumer_flag().id()),
            final(receipt).mark().unwrap().stamp == role.stamp(),
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress { seen: received@, ..old(reader)@ }),
            received@.contains(seen@),
        opens_invariants [protocol.namespace(), canonical::parking_namespace()]
    {
        Self::park_current_in(
            protocol, view_credit, store_credit, reader, receipt,
            core.role_fields().consumer_flag().id(), role.stamp(), seen, front,
        )
    }

    /// Parks the front of a reader at the flag and stamp of its role, with no core: the protocol
    /// alone holds the shared custody and the parking custody.
    pub(in crate::queues::chunk) proof fn park_current_in(
        tracked protocol: &CompactBoundedState<T>,
        tracked view_credit: OpenInvariantCredit, tracked store_credit: OpenInvariantCredit,
        tracked reader: &mut PhysicalReader, tracked receipt: &mut ParkingReceipt,
        flag: Loc, stamp: nat, tracked seen: ViewSeen, tracked front: RestoredCompactFront<T>,
    ) -> (tracked received: ViewSeen)
        requires
            protocol.matches_physical_slots(),
            old(receipt).id() == protocol.parking_identity(), old(receipt).mark().is_none(),
            old(reader).id() == protocol.reader_id(),
            ({
                let index = protocol.shared_key().index(old(reader)@.published);
                &&& index < protocol.slot_values().len()
                &&& front.keeps(&protocol.slot_values()[index as int], protocol, *old(reader))
            }),
            front.visible(seen@), Some(front.registry()) == protocol.shared_key().registry,
            seen@.contains(old(reader)@.seen),
        ensures
            final(receipt).id() == protocol.parking_identity(),
            final(receipt).matches_reader(*final(reader), flag),
            final(receipt).mark().unwrap().stamp == stamp,
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress { seen: received@, ..old(reader)@ }),
            received@.contains(seen@),
        opens_invariants [protocol.namespace(), canonical::parking_namespace()]
    {
        let tracked shared = protocol.borrow_slots_physical();
        let tracked parking = protocol.borrow_parking_physical();
        let key = shared.constant();
        let ghost slots = protocol.slot_values();
        let ghost slot = slots[key.index(reader@.published) as int];
        let ghost point = front.read().point;
        let ghost kept = reader@;
        let tracked (readable, claim, Ghost(read)) = front.into_parts(&slot, protocol, *reader, seen@);
        let ghost front_claim = reader@.claim.unwrap();
        let tracked (held, received) = ViewAt::new_incl((claim, readable), seen);
        ThreadView::contains_trans(received@, seen@, reader@.seen);
        ThreadView::contains_trans(received@, seen@, readable.required_view());
        ThreadView::contains_trans(received@, seen@, read.after);
        point.get_timestamp_monotonic(received@, seen@);
        point.get_timestamp_monotonic(received@, kept.seen);
        open_atomic_invariant_in_proof!(view_credit => shared.objective().inner() => spsc => {
            let tracked live = crate::queues::verus::growing_spsc::spsc_into_bounded(spsc, shared.spsc_key());
            spsc = crate::queues::verus::growing_spsc::spsc_bounded(key, retain_front_view(key, live, reader, &received));
        });
        let tracked packet = Self {
            held, key: (key, receipt.id()), front: front_claim, flag,
            issued: stamp, read,
        };
        assert(packet.readable_at(slots, point));
        canonical::store(parking, store_credit, receipt, packet);
        received
    }

    /// The front the reader parked, restored for the reissued role. The receipt names the reader's
    /// ticket, claim and view, and the packet kept the facts a restored front states.
    pub(in crate::queues::chunk) proof fn resume_current(
        core: &Core<T, PointerSlot<T>>, tracked protocol: &CompactBoundedState<T>,
        tracked credit: OpenInvariantCredit, tracked reader: &PhysicalReader,
        tracked receipt: &mut ParkingReceipt, tracked role: &RoleRight, tracked seen: ViewSeen,
    ) -> (tracked restored: RestoredCompactFront<T>)
        requires
            !core.without_bounded_protocol(), *protocol == core.compact_bounded_protocol(),
            protocol.matches_core(core),
            old(receipt).id() == protocol.parking_identity(),
            old(receipt).matches_reader(*reader, core.role_fields().consumer_flag().id()),
            !reader@.loaned(),
            role.matches(&core.role_fields().consumer_flag()), role.reader_id() == Some(reader.id()),
            old(receipt).mark().unwrap().stamp <= role.stamp(),
            seen@.contains(reader@.seen), seen@.contains(role.required_view()),
        ensures
            final(receipt).id() == old(receipt).id(), final(receipt).mark().is_none(),
            ({
                let index = protocol.shared_key().index(reader@.published);
                &&& index < protocol.slot_values().len()
                &&& restored.keeps(&protocol.slot_values()[index as int], protocol, *reader)
            }),
            restored.visible(seen@), Some(restored.registry()) == protocol.shared_key().registry,
            restored.ticket() == reader@.published,
        opens_invariants [canonical::parking_namespace()]
    {
        Self::retire_current(core, protocol, credit, reader, receipt, seen)
    }

    /// Same as `retire_current`, using `protocol.matches_physical_slots()` without a `Core` reference.
    pub(in crate::queues::chunk) proof fn retire_current_physical(
        tracked protocol: &CompactBoundedState<T>,
        flag: Loc,
        tracked credit: OpenInvariantCredit,
        tracked reader: &PhysicalReader,
        tracked receipt: &mut ParkingReceipt,
        tracked seen: ViewSeen,
    ) -> (tracked restored: RestoredCompactFront<T>)
        requires
            protocol.matches_physical_slots(),
            old(receipt).id() == protocol.parking_identity(),
            old(receipt).matches_reader(*reader, flag),
            !reader@.loaned(),
            seen@.contains(reader@.seen),
        ensures
            final(receipt).id() == old(receipt).id(), final(receipt).mark().is_none(),
            ({
                let index = protocol.shared_key().index(reader@.published);
                &&& index < protocol.slot_values().len()
                &&& restored.keeps(&protocol.slot_values()[index as int], protocol, *reader)
            }),
            restored.visible(seen@), Some(restored.registry()) == protocol.shared_key().registry,
            restored.ticket() == reader@.published,
        opens_invariants [canonical::parking_namespace()]
    {
        let tracked parking = protocol.borrow_parking_physical();
        let tracked front = canonical::take(parking, credit, receipt);
        let point = match front.front.history {
            ClaimedHistory::Pointer(word) => word@,
            _ => { assert(false); arbitrary() },
        };
        let ghost slots = protocol.slot_values();
        let ghost index = protocol.shared_key().index(reader@.published);
        assert(front.readable_at(slots, point));
        point.get_timestamp_monotonic(seen@, front.required_view());
        ThreadView::contains_trans(seen@, front.required_view(), front.readable().required_view());
        ThreadView::contains_trans(seen@, front.required_view(), front.read.after);
        let ghost read = front.read;
        let tracked (claim, readable) = front.held.into_inner(seen);
        RestoredCompactFront::rebuild(readable, claim, read, &slots[index as int], protocol, *reader, seen@)
    }

    /// The front a parked reader still claims, for a queue that ends with the reader parked: the
    /// same steps as the resume, with no role. The caller's view contains what the reader saw when it
    /// parked, which is where the free flag's last write left it. The front names the reader's
    /// ticket (the cell is ticket `published`), the registry and the claim of that ticket's
    /// publication, so `agrees_with` ties it to the enqueued item; the readable right is kept in it.
    pub(in crate::queues::chunk) proof fn retire_current(
        core: &Core<T, PointerSlot<T>>, tracked protocol: &CompactBoundedState<T>,
        tracked credit: OpenInvariantCredit, tracked reader: &PhysicalReader,
        tracked receipt: &mut ParkingReceipt, tracked seen: ViewSeen,
    ) -> (tracked restored: RestoredCompactFront<T>)
        requires
            !core.without_bounded_protocol(), *protocol == core.compact_bounded_protocol(),
            protocol.matches_core(core),
            old(receipt).id() == protocol.parking_identity(),
            old(receipt).matches_reader(*reader, core.role_fields().consumer_flag().id()),
            !reader@.loaned(),
            seen@.contains(reader@.seen),
        ensures
            final(receipt).id() == old(receipt).id(), final(receipt).mark().is_none(),
            ({
                let index = protocol.shared_key().index(reader@.published);
                &&& index < protocol.slot_values().len()
                &&& restored.keeps(&protocol.slot_values()[index as int], protocol, *reader)
            }),
            restored.visible(seen@), Some(restored.registry()) == protocol.shared_key().registry,
            restored.ticket() == reader@.published,
        opens_invariants [canonical::parking_namespace()]
    {
        Self::retire_current_physical(
            protocol, core.role_fields().consumer_flag().id(), credit, reader, receipt, seen,
        )
    }

    /// Gives a held front back for good: the front returns to the shared custody and the claimed
    /// reader is parked with it at the flag and stamp of the role, so the next holder of the role
    /// takes the same front again.
    pub(in crate::queues::chunk) proof fn park_held(
        tracked protocol: &CompactBoundedState<T>,
        tracked view_credit: OpenInvariantCredit, tracked store_credit: OpenInvariantCredit,
        tracked restore_credit: OpenInvariantCredit,
        flag: Loc, stamp: nat, tracked lease: ReaderLease, tracked front: HeldCompactFront<T>,
        tracked seen: ViewSeen,
    ) -> (tracked out: (ReaderLease, ViewSeen))
        requires
            front.held_ready_at(protocol, lease.physical(), seen@),
            lease.held_parkable(flag, stamp, Some(protocol.parking_identity())),
            seen@.contains(lease.required_view()),
        ensures
            out.0.parked_ready(flag, stamp), out.0.same_lease(&lease),
            out.1@.contains(seen@), out.1@.contains(out.0.required_view()),
        opens_invariants any
    {
        lease.held_parkable_is(flag, stamp, Some(protocol.parking_identity()));
        front.held_ready_parts(protocol, lease.physical(), seen@);
        protocol.registry_matches_key();
        let tracked shared = protocol.borrow_slots_physical();
        let ghost parking = lease.parking_id();
        let ghost before = lease;
        let tracked (Ghost(head), mut reader, idle) = lease.into_held(flag, stamp);
        let tracked mut receipt = idle.tracked_unwrap();
        let ghost slot = protocol.slot_values()[protocol.shared_key().index(reader@.published) as int];
        let tracked restored = front.restore(shared, restore_credit, &mut reader, &slot, protocol, seen@);
        let tracked received = Self::park_current_in(
            protocol, view_credit, store_credit, &mut reader, &mut receipt, flag, stamp, seen, restored,
        );
        let tracked next = ReaderLease::bind(head, flag, stamp, parking, reader).with_parking(receipt);
        next.parked_ready_is(flag, stamp);
        next.same_lease_is(&before);
        (next, received)
    }
}

} // verus!
