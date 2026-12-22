// verus: proven
//! Publishes the actual resize LINK and keeps the predecessor's vacancy floor.

use crate::queues::chunk::slot_link::ByteTag;
use crate::queues::chunk::successor::verus::{LinkPublication, StagedLink};
use crate::queues::queue_utils::{EMPTY, LINK};
use crate::queues::sp_access::verus::ResizeClaim;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
#[verus_spec(
    with Tracked(claim): Tracked<&mut ResizeClaim>, Tracked(staged): Tracked<StagedLink<T>>,
        Tracked(next): Tracked<&AtomicPointsTo<*mut T>>, Tracked(tag): Tracked<&mut AtomicPointsTo<u8>>,
        Tracked(view): Tracked<&mut ViewSeen>, Ghost(vacant): Ghost<nat>
        -> written: Tracked<LinkPublication<T, u8>>
    requires
        old(claim).installed().is_some(), old(claim).linked().is_none(),
        old(claim).boundary_slot(*old(tag), vacant),
        staged.source().is_none(), staged.write().activation.is_none(),
        staged.write().slot == old(claim).sample().link_slot,
        staged.write().cell.loc() == old(claim).sample().successor_cell,
        staged.write().cell.matches(*next),
        slot.loc() == old(tag).loc(),
        old(view)@.contains(staged.write().cell.stored_at()),
        old(view)@.contains(old(claim).installed().unwrap().1),
        sees_latest(*old(tag), old(view)@, vacant),
        old(view)@.contains(old(tag).hist().thread_view(vacant)),
        old(tag).hist().get_value(vacant) == Some(EMPTY),
    ensures
        final(claim).sample() == old(claim).sample(),
        final(claim).head() == old(claim).head(),
        final(claim).freeze() == old(claim).freeze(),
        final(claim).installed() == old(claim).installed(),
        final(claim).linked() == Some(written@.receipt()),
        final(claim).boundary_slot(*final(tag), vacant),
        final(tag).loc() == old(tag).loc(),
        written@.successor() == staged.write(),
        written@.marker() == LINK,
        written@.recorded_by(*final(tag)),
        written@.receipt().message_view.contains(final(claim).installed().unwrap().1),
    opens_invariants none
    no_unwind
)]
pub(super) fn publish_resize_link<T>(slot: &ByteTag) {
    proof_decl! {
        let ghost prior = *claim;
        let ghost before = *tag;
        let ghost incoming = view@;
        let tracked publication;
    }
    {
        proof_with! { Tracked(tag), Tracked(view), Tracked(staged), Tracked(next), Ghost(vacant) => (Tracked(publication), _) }
        slot.publish_link::<T>();
    }
    proof! {
        let write = publication.receipt();
        ThreadView::contains_strict_contains(write.message_view, incoming);
        ThreadView::contains_trans(write.message_view, incoming, claim.installed().unwrap().1);
        claim.record_link(&publication, *tag);
        claim.preserve_boundary_slot_on_link(prior, before, *tag, vacant, incoming, view@, write);
    }
    proof_with! { |= Tracked(publication) }
    ()
}
