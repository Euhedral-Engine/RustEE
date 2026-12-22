// verus: proven
//! Keeps the readable compact value and its original publication together across a role handback.

use super::physical::{PublicationParts, packed_item};
use super::{CompactPointer, CompactRead, PointerSlot};
use crate::queues::core::Core;
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::front_loan::shared::{
    FrontCustody, SharedFront, retain_received_view,
};
use crate::queues::verus::bounded_physical::{
    ClaimedHistory, FrontClaim, PhysicalKey, PhysicalReader, ReaderProgress,
};
use crate::queues::verus::publication_registry::{ClaimedPublication, Publication};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_thread_view_axioms;

type Live<T> = SharedFront<PublicationParts<T>, (), *mut u8>;
type Key<T> = (PhysicalKey<PublicationParts<T>, (), *mut u8>, Loc);
type Claim<T> = ClaimedPublication<PublicationParts<T>, *mut u8>;

#[verifier::reject_recursive_types(T)]
pub(in crate::queues::chunk) tracked struct ParkedCompactFront<T: CompactPointer> {
    tracked held: ViewAt<(Claim<T>, CompactRead<T>)>,
    ghost key: Key<T>,
    ghost startup: FirstChunkBinding<T, PointerSlot<T>>,
    ghost front: FrontClaim,
    ghost flag: Loc,
    ghost issued: nat,
}

impl<T: CompactPointer> ParkedCompactFront<T> {
    pub(in crate::queues::chunk) closed spec fn required_view(&self) -> ThreadView { self.held.thread_view() }
    pub(in crate::queues::chunk) closed spec fn publication(&self) -> Publication<PublicationParts<T>, *mut u8> {
        self.held.value().0.record()
    }
    pub(in crate::queues::chunk) closed spec fn registry(&self) -> InstanceId { self.held.value().0.registry() }
    pub(in crate::queues::chunk) closed spec fn readable(&self) -> CompactRead<T> { self.held.value().1 }
    pub(in crate::queues::chunk) closed spec fn issued(&self) -> nat { self.issued }
    pub(in crate::queues::chunk) closed spec fn startup(&self) -> FirstChunkBinding<T, PointerSlot<T>> { self.startup }

    pub(in crate::queues::chunk) closed spec fn matches(
        &self, core: &Core<T, PointerSlot<T>>, key: Key<T>, reader: PhysicalReader,
    ) -> bool {
        &&& self.key == key && key.0.window.matches_core(core)
        &&& self.flag == core.role_fields().consumer_flag().id()
        &&& core.retains_first_chunk(self.startup.pointer(), self.startup.slot_values())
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
            held, key: shared.constant(), startup,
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
