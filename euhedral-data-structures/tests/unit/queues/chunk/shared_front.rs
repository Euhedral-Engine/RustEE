// verus: proven
//! Exercises the native compact borrow while the live word invariant is closed.

use crate::queues::chunk::compact_payload::CompactRead;
use crate::queues::chunk::compact_payload::physical::{PublicationParts, packed_item};
use crate::queues::chunk::{CompactPointer, PointerSlot};
use crate::queues::core::Core;
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::front_loan::shared::{
    FrontCustody, SharedFront, borrow_front, return_front,
};
use crate::queues::verus::bounded_physical::{ClaimedHistory, PhysicalReader};
use crate::queues::verus::publication_registry::{ClaimedPublication, EnqueuedPublication};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ViewSeen;
use std::sync::Arc;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

type Live<T> = SharedFront<PublicationParts<T>, (), *mut u8>;
type Claim<T> = ClaimedPublication<PublicationParts<T>, *mut u8>;
type Enqueue<T> = EnqueuedPublication<PublicationParts<T>, *mut u8>;

}

#[verus_verify]
#[verus_spec(
    with Ghost(binding): Ghost<FirstChunkBinding<T, PointerSlot<T>>>,
        Ghost(point): Ghost<AtomicPointsTo<*mut u8>>,
        Tracked(shared): Tracked<&Live<T>>, Tracked(custody): Tracked<&mut FrontCustody<*mut u8>>,
        Tracked(reader): Tracked<&PhysicalReader>, Tracked(role): Tracked<&RoleRight>,
        Tracked(readable): Tracked<&CompactRead<T>>, Tracked(seen): Tracked<&ViewSeen>,
        Tracked(claim): Tracked<&Claim<T>>, Tracked(enqueue): Tracked<&Enqueue<T>>,
        Tracked(checkout): Tracked<OpenInvariantCredit>, Tracked(handback): Tracked<OpenInvariantCredit>
    requires
        owner.retains_first_chunk(binding.pointer(), binding.slot_values()),
        shared.constant().0.window.matches_core(&**owner),
        shared.constant().0.claim_history == |word: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(word)),
        role.matches(&owner.role_fields().consumer_flag()),
        role.reader_id() == Some(reader.id()) && owner.reader_enrolled(reader.id()),
        seen@.contains(role.required_view()), seen@.contains(reader@.seen),
        reader.id() == shared.constant().0.reader, reader@.claimed(),
        ({
            let key = shared.constant().0;
            let index = key.index(reader@.ticket - 1);
            &&& index < binding.slot_values().len() && index < key.window.cells.len()
            &&& *slot == binding.slot_values()[index as int]
            &&& slot.bounded_word() == key.window.cells[index as int]
            &&& reader@.claim.unwrap().history == ClaimedHistory::Pointer(Ghost(point))
            &&& reader@.claim.unwrap().slot == slot.bounded_word()
            &&& reader@.claim.unwrap().stamp == claim.record().message.stamp
        }),
        old(custody).id() == shared.constant().1, old(custody)@.is_none(),
        Some(claim.registry()) == shared.constant().0.registry, claim.registry() == enqueue.registry(),
        claim.record().ticket == reader@.ticket - 1, enqueue.record().ticket == claim.record().ticket,
        readable.matches(slot, point), readable.stamp() == claim.record().message.stamp,
        readable.item() == packed_item(claim.record().payload),
        sees_latest(point, seen@, readable.stamp()), seen@.contains(readable.required_view()),
    ensures final(custody).id() == old(custody).id(), final(custody)@.is_none(),
    opens_invariants [shared.namespace()]
    no_unwind
)]
fn the_arc_owned_slot_can_be_borrowed_while_its_invariant_is_closed<T: CompactPointer>(
    owner: &Arc<Core<T, PointerSlot<T>>>,
    slot: &PointerSlot<T>,
) {
    proof_decl! {
        let tracked loan = borrow_front(shared, checkout, reader, custody);
        claim.agrees_with(enqueue);
        assert(loan.cell().0 == point);
    }
    {
        proof_decl! { let tracked permitted = loan.borrow_point(); }
        let item = {
            proof_with! { Tracked(readable), Tracked(permitted), Tracked(seen) }
            slot.peek_payload()
        };
        proof! { assert(*item == packed_item(enqueue.record().payload)); }
    }
    proof! { return_front(shared, handback, reader, custody, loan); }
}
