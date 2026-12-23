// verus: proven
//! A real Release and Acquire hand back the compact front and its publication view.

use crate::queues::chunk::compact_payload::parked_front::ParkedCompactFront;
use crate::queues::chunk::compact_payload::physical::{PublicationParts, packed_item};
use crate::queues::chunk::{CompactPointer, PointerSlot};
use crate::queues::consumer_reader::ReaderLease;
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::publication_registry::EnqueuedPublication;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use std::sync::Arc;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(take): Tracked<OpenInvariantCredit>,
        Tracked(repack): Tracked<(OpenInvariantCredit, OpenInvariantCredit)>,
        Tracked(right): Tracked<RoleRight>, Tracked(lease): Tracked<ReaderLease>,
        Tracked(enqueued): Tracked<&EnqueuedPublication<PublicationParts<T>, *mut u8>>
    requires
        !owner.without_bounded_protocol(),
        owner.compact_bounded_protocol().matches_core(&**owner),
        owner.reader_enrolled(owner.compact_bounded_protocol().reader_id()),
        owner.reader_parking_id() == Some(owner.compact_bounded_protocol().parking_identity()),
        owner.role_fields().consumer_flag().ready(),
        owner.role_fields().consumer_flag().covers_startup(old(view)@),
        right.matches(&owner.role_fields().consumer_flag()),
        right.reader_id() == Some(lease.physical().id()),
        lease.matches(owner.role_fields().consumer_flag().id(), right.stamp()),
        lease.head() == owner.head_counter().loc(),
        lease.ready_to_return(), lease.parking_id() == right.parking_id(),
        lease.parking_receipt().is_some(),
        old(view)@.contains(lease.required_view()),
        old(view)@.contains(right.required_view()),
)]
fn the_real_checkout_recovers_the_matching_parked_publication<T: CompactPointer>(
    owner: &Arc<Core<T, PointerSlot<T>>>,
) {
    let flag = owner.role_flags().consumer();
    let enrollment = owner.reader_enrollment();
    let original = verus_exec_expr! { owner.borrow_compact_bounded_protocol() };
    proof_decl! {
        let ghost before_release = view@;
        let ghost _release;
        let tracked _flag_released;
    }
    {
        proof_with! { Tracked(right), Tracked(&mut *view), Tracked(Some(lease)), Tracked(None) => (Ghost(_release), Tracked(_flag_released)) }
        flag.release()
    }
    proof_decl! {
        if flag.initial_reader_view().is_some() {
            ThreadView::contains_trans(view@, before_release, flag.initial_reader_view().unwrap());
        }
        let tracked right;
        let ghost observed;
        let tracked lease;
        let tracked _writer;
        let tracked _refusal;
    }
    let acquired = {
        proof_with! { Tracked(&mut *view), Tracked(None), enrollment => (Tracked(right), Ghost(observed), Tracked(lease), Tracked(_writer), Tracked(_refusal)) }
        flag.try_take()
    };

    if acquired {
        proof_decl! {
            let tracked fresh = right.tracked_unwrap();
            let tracked lease = lease.tracked_unwrap();
            let tracked state = original.get();
            let tracked returned = if lease.parking_receipt().is_some() && lease.parking_receipt().unwrap().mark().is_some() {
                let ghost prior = lease.parking_receipt().unwrap();
                let tracked (Ghost(head), mut reader, mut receipt) = lease.into_reissued(flag.id(), fresh.stamp());
                let ghost claim = reader@.claim.unwrap();
                assert(observed.0.load_message_view.contains(reader@.seen));
                let tracked (publication, readable, Ghost(point)) =
                    ParkedCompactFront::resume_current(&**owner, state, take, &reader, &mut receipt, &fresh, *view);
                let ghost index = state.shared_key().index(publication.record().ticket);
                let ghost slot = state.slot_values()[index as int];
                assert(readable.matches(&slot, point));
                assert(readable.stamp() == claim.stamp);
                assert(sees_latest(point, view@, readable.stamp()));
                if publication.registry() == enqueued.registry() && publication.record().ticket == enqueued.record().ticket {
                    publication.agrees_with(enqueued);
                    assert(readable.item() == packed_item(enqueued.record().payload));
                    assert(readable.raw() == enqueued.record().message.word);
                    assert(readable.stamp() == enqueued.record().message.stamp);
                }
                let tracked (view_credit, park_credit) = repack;
                let ghost before_park = view@;
                *view = ParkedCompactFront::park_current(&**owner, point, state, view_credit, park_credit,
                    &mut reader, &mut receipt, &fresh, *view, publication, readable);
                ThreadView::contains_trans(view@, before_park, fresh.required_view());
                ThreadView::contains_refl(view@);
                let tracked lease = ReaderLease::bind(head, flag.id(), fresh.stamp(), Some(prior.id()), reader);
                lease.with_parking(receipt)
            } else {
                lease
            };
            assert(flag.reader_role());
            assert(returned.matches(flag.id(), fresh.stamp()));
            assert(returned.ready_to_return());
            assert(returned.parking_id() == fresh.parking_id());
            assert(flag.reader_head() == Some(returned.head()));
            assert(view@.contains(returned.required_view()));
            let ghost _released;
            let tracked _flag_released;
        }
        proof_with! { Tracked(fresh), Tracked(&mut *view), Tracked(Some(returned)), Tracked(None) => (Ghost(_released), Tracked(_flag_released)) }
        flag.release();
    }
}
