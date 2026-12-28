// verus: proven
//! Exercises the native compact borrow while the live word invariant is closed.

use crate::queues::chunk::compact_payload::CompactPublication;
use crate::queues::chunk::compact_payload::physical::{
    CompactHistory, PublicationParts, packed_item,
};
use crate::queues::chunk::{Chunk, CompactPointer, PointerSlot};
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::front_loan::{restore_current, withdraw_current};
use crate::queues::verus::bounded_physical::{ClaimedHistory, PhysicalReader};
use crate::queues::verus::front_history::read_after_publication;
use crate::queues::verus::publication_registry::EnqueuedPublication;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history, store_release};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::sync::Arc;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Enqueue<T> = EnqueuedPublication<PublicationParts<T>, *mut u8>;

}

#[verus_verify]
#[verus_spec(
    with Ghost(published): Ghost<CompactHistory>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(role): Tracked<&RoleRight>,
        Tracked(seen): Tracked<&mut ViewSeen>, Tracked(enqueue): Tracked<&Enqueue<T>>,
        Tracked(checkout): Tracked<OpenInvariantCredit>, Tracked(handback): Tracked<OpenInvariantCredit>
    requires
        owner.initial_allocation_view() matches Some(initial) && old(seen)@.contains(initial),
        !owner.without_bounded_protocol(), owner.compact_bounded_protocol().matches_core(&**owner),
        role.matches(&owner.role_fields().consumer_flag()),
        role.reader_id() == Some(old(reader).id()) && owner.reader_enrolled(old(reader).id()),
        old(seen)@.contains(role.required_view()), old(seen)@.contains(old(reader)@.seen),
        old(reader).id() == owner.compact_bounded_protocol().shared_key().reader,
        old(reader)@.at_published_head(), !old(reader)@.republished, !old(reader)@.front_parked, !old(reader)@.parked,
        ({
            let key = owner.compact_bounded_protocol().shared_key();
            let index = key.index(old(reader)@.ticket);
            &&& index < key.window.cells.len()
            &&& published.after.loc() == key.window.cells[index as int]
        }),
        Some(enqueue.registry()) == owner.compact_bounded_protocol().shared_key().registry,
        enqueue.record().ticket == old(reader)@.ticket,
        published.seen_before.contains(old(reader)@.seen),
        old(seen)@.contains(published.release.message_view),
        store_release(published.before, published.after, published.seen_before,
            published.release.message_view, published.message.word,
            published.release.timestamp, published.release.message_view),
    ensures final(reader).id() == old(reader).id(),
        final(reader)@.ticket == old(reader)@.ticket + 1,
        final(reader)@.published == old(reader)@.published, !final(reader)@.loaned(),
        final(seen)@.contains(old(seen)@),
    opens_invariants any
)]
fn the_arc_owned_slot_can_be_borrowed_while_its_invariant_is_closed<T: CompactPointer>(
    owner: &Arc<Core<T, PointerSlot<T>>>,
) {
    let _protocol = verus_exec_expr! { owner.borrow_compact_bounded_protocol() };
    proof_decl! {
        let tracked protocol = _protocol.get();
        let tracked shared = protocol.borrow_slots(&**owner);
        let ghost binding = owner.binding_for_slots(protocol.slot_values());
        let ghost index = shared.constant().index(reader@.ticket);
        let ghost reader_seen = reader@.seen;
        let ghost before_head = seen@;
    }
    // SAFETY: The enrolled consumer owns the original stationary bounded head.
    let (original_slot, _) = unsafe {
        proof_with! { Ghost(binding), Tracked(shared), Tracked(role), Tracked(&*reader), Tracked(&mut *seen) => (_, _) }
        owner.bounded_front_slot::<PublicationParts<T>, (), *mut u8>()
    };
    proof_decl! {
        original_slot.bounded_word_is_tag();
        let ghost before_claim = seen@;
        let tracked packed;
        let tracked claimed;
        let ghost first;
    }
    let original_word = {
        proof_with! { Tracked(shared), Tracked(reader), Tracked(&mut *seen), Tracked(None), Ghost(None)
        => (Tracked(packed), Ghost(first), Tracked(claimed)) }
        original_slot.ptr.claim_bounded::<PublicationParts<T>, ()>()
    };
    proof_decl! {
        ThreadView::contains_trans(before_claim, before_head, published.release.message_view);
        read_after_publication(first, shared.constant().vacancy, published.before, published.after,
            published.seen_before, published.release, reader_seen);
        assert(first.publication.is_some());
        let tracked packed = packed.tracked_unwrap();
        let tracked claim = claimed.tracked_unwrap();
        claim.agrees_with(enqueue);
        assert(claim.record().cell == first.point.loc());
        assert(claim.record().cell == original_slot.bounded_word());
        assert(claim.record().message == first.publication.unwrap());
        assert(original_word == enqueue.record().message.word);
        assert(first.read.message_view == enqueue.record().message.message);

        assert(protocol.slot_values()[index as int].bounded_word() == first.point.loc());
        assert(*original_slot == protocol.slot_values()[index as int]);
        let tracked publication = CompactPublication::unpack_recorded(
            protocol.slot_values(), index, packed, first.point, first.publication.unwrap());
        let tracked readable = publication.access(original_slot, first.point, *seen);
        assert(readable.raw() == enqueue.record().message.word);
        assert(readable.required_view() == enqueue.record().message.message);
        let ghost initial_seen = seen@;
        first.point.get_timestamp_monotonic(seen@, first.before);
        assert(sees_latest(first.point, seen@, readable.stamp()));
        let ghost claimed_reader = reader@;
        let tracked loan = withdraw_current(shared, checkout, reader);
        assert(loan.cell().0 == first.point);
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
        assert(*slot == *original_slot);
        assert(slot.bounded_word() == enqueue.record().cell);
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
        assert(observed == original_word);
        assert(observed == enqueue.record().message.word);
        assert(acquire.timestamp == enqueue.record().message.stamp);
        assert(acquire.message_view == enqueue.record().message.message);
        assert(seen@.contains(before_acquire));
        permitted.get_timestamp_monotonic(seen@, before_acquire);
        ThreadView::contains_trans(seen@, before_acquire, initial_seen);
        permitted.covers_later(readable.stamp(), first.after, seen@);
    }
    {
        // SAFETY: The consumer handoff covers the previous clear.
        // The acquired item and word remain on loan during this borrow.
        let item = unsafe {
            proof_with! { Tracked(&readable), Tracked(permitted), Tracked(&*seen) }
            slot.peek_payload()
        };
        proof! { assert(*item == packed_item(enqueue.record().payload)); }
    }
    proof! {
        assert forall |word: AtomicPointsTo<*mut u8>| #[trigger] (shared.constant().claim_history)(word)
            == reader@.claim.unwrap().history implies word == loan.cell().0 by {
            assert(ClaimedHistory::Pointer(Ghost(word)) == ClaimedHistory::Pointer(Ghost(first.point)));
        };
        restore_current(shared, handback, reader, loan);
        assert(reader@ == claimed_reader);
    }
}
