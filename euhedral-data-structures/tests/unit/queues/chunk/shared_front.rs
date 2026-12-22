// verus: proven
//! Exercises the native compact borrow while the live word invariant is closed.

use crate::queues::chunk::compact_payload::CompactRead;
use crate::queues::chunk::compact_payload::physical::{PublicationParts, packed_item};
use crate::queues::chunk::{Chunk, CompactPointer, PointerSlot};
use crate::queues::core::Core;
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::front_loan::{restore_current, withdraw_current};
use crate::queues::verus::bounded_physical::{ClaimedHistory, PhysicalReader};
use crate::queues::verus::publication_registry::{ClaimedPublication, EnqueuedPublication};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use std::sync::Arc;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Claim<T> = ClaimedPublication<PublicationParts<T>, *mut u8>;
type Enqueue<T> = EnqueuedPublication<PublicationParts<T>, *mut u8>;

}

#[verus_verify]
#[verus_spec(
    with Ghost(binding): Ghost<FirstChunkBinding<T, PointerSlot<T>>>,
        Ghost(point): Ghost<AtomicPointsTo<*mut u8>>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(role): Tracked<&RoleRight>,
        Tracked(readable): Tracked<&CompactRead<T>>, Tracked(seen): Tracked<&mut ViewSeen>,
        Tracked(claim): Tracked<&Claim<T>>, Tracked(enqueue): Tracked<&Enqueue<T>>,
        Tracked(checkout): Tracked<OpenInvariantCredit>, Tracked(handback): Tracked<OpenInvariantCredit>
    requires
        owner.retains_first_chunk(binding.pointer(), binding.slot_values()),
        binding.slot_values().len() == owner.ring_layout().slots(),
        owner.initial_allocation_view() matches Some(initial) && old(seen)@.contains(initial),
        !owner.without_bounded_protocol(), owner.compact_bounded_protocol().matches_core(&**owner),
        owner.compact_bounded_protocol().shared_key().window.matches_core(&**owner),
        owner.compact_bounded_protocol().shared_key().claim_history == |word: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(word)),
        role.matches(&owner.role_fields().consumer_flag()),
        role.reader_id() == Some(old(reader).id()) && owner.reader_enrolled(old(reader).id()),
        old(seen)@.contains(role.required_view()), old(seen)@.contains(old(reader)@.seen),
        old(reader).id() == owner.compact_bounded_protocol().shared_key().reader, old(reader)@.claimed(), !old(reader)@.loaned(), !old(reader)@.parked,
        old(reader)@.published + 1 == old(reader)@.ticket,
        ({
            let key = owner.compact_bounded_protocol().shared_key();
            let index = key.index(old(reader)@.ticket - 1);
            &&& index < binding.slot_values().len() && index < key.window.cells.len()
            &&& ({
                let slot = binding.slot_values()[index as int];
                &&& slot.bounded_word() == key.window.cells[index as int]
                &&& readable.matches(&slot, point)
                &&& old(reader)@.claim.unwrap().slot == slot.bounded_word()
            })
            &&& old(reader)@.claim.unwrap().history == ClaimedHistory::Pointer(Ghost(point))
            &&& old(reader)@.claim.unwrap().stamp == claim.record().message.stamp
        }),
        Some(claim.registry()) == owner.compact_bounded_protocol().shared_key().registry, claim.registry() == enqueue.registry(),
        claim.record().ticket == old(reader)@.ticket - 1, enqueue.record().ticket == claim.record().ticket,
        readable.stamp() == claim.record().message.stamp,
        readable.item() == packed_item(claim.record().payload),
        sees_latest(point, old(seen)@, readable.stamp()), old(seen)@.contains(readable.required_view()),
    ensures final(reader).id() == old(reader).id(), final(reader)@ == old(reader)@,
        final(seen)@.contains(old(seen)@),
    opens_invariants any
)]
fn the_arc_owned_slot_can_be_borrowed_while_its_invariant_is_closed<T: CompactPointer>(
    owner: &Arc<Core<T, PointerSlot<T>>>,
) {
    let _protocol = verus_exec_expr! { owner.borrow_compact_bounded_protocol() };
    proof_decl! {
        let tracked shared = _protocol.get().borrow_slots(&**owner);
        let ghost initial_seen = seen@;
        let tracked loan = withdraw_current(shared, checkout, reader);
        claim.agrees_with(enqueue);
        assert(loan.cell().0 == point);
    }
    proof_decl! { let ghost sample; }
    // SAFETY: The enrolled consumer owns the original stationary bounded head.
    let (slot, head) = unsafe {
        proof_with! { Ghost(binding), Tracked(shared), Tracked(role), Tracked(&*reader), Tracked(&mut *seen)
        => (_, Ghost(sample)) }
        owner.bounded_front_slot::<PublicationParts<T>, (), *mut u8>()
    };
    proof_decl! {
        assert(sample.ticket == reader@.ticket - 1);
        assert(sample.word == head);
        let tracked permitted = loan.borrow_point();
        slot.bounded_word_is_tag();
        assert(slot.ptr.loc() == permitted.loc());
        let ghost before_acquire = seen@;
        permitted.get_timestamp_monotonic(seen@, initial_seen);
        assert(sees_latest(*permitted, seen@, readable.stamp()));
        let ghost acquire;
    }
    let observed = {
        proof_with! { Tracked(permitted), Tracked(&mut *seen), Tracked(None) => (_, Ghost(acquire)) }
        slot.ptr.observe_link::<Chunk<T, PointerSlot<T>>>()
    };
    proof! {
        assert(acquire.timestamp == readable.stamp());
        assert(observed == loan.message().word);
        assert(seen@.contains(before_acquire));
        permitted.get_timestamp_monotonic(seen@, before_acquire);
    }
    {
        let item = {
            proof_with! { Tracked(readable), Tracked(permitted), Tracked(&*seen) }
            slot.peek_payload()
        };
        proof! { assert(*item == packed_item(enqueue.record().payload)); }
    }
    proof! {
        assert forall |word: AtomicPointsTo<*mut u8>| #[trigger] (shared.constant().claim_history)(word)
            == reader@.claim.unwrap().history implies word == loan.cell().0 by {
            assert(ClaimedHistory::Pointer(Ghost(word)) == ClaimedHistory::Pointer(Ghost(point)));
        };
        restore_current(shared, handback, reader, loan);
    }
}
