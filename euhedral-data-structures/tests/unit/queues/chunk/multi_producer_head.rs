// verus: proven
//! The native LINK and head operations transfer knowledge of a resize install.

use crate::queues::chunk::slot_link::ByteTag;
use crate::queues::chunk::successor::verus::StagedLink;
use crate::queues::queue_utils::{EMPTY, INCREMENT, LINK};
use crate::queues::sp_access::QueueWord;
use crate::queues::sp_access::verus::{
    EntryRight, HeadCursor, HeadFloor, HeadRight, MpEpochHistory, ResizeClaim,
};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

mod pre_crossing;
mod traversal;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
#[verus_spec(crossed =>
    with Tracked(claim): Tracked<&mut ResizeClaim>, Tracked(staged): Tracked<StagedLink<T>>,
        Tracked(next): Tracked<&AtomicPointsTo<*mut T>>, Tracked(link): Tracked<&mut AtomicPointsTo<u8>>,
        Tracked(head): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
        Tracked(entry): Tracked<&EntryRight>, Tracked(resizer): Tracked<&mut ViewSeen>,
        Tracked(consumer): Tracked<&mut ViewSeen>, Ghost(vacant): Ghost<nat>
        -> boundary: Ghost<Option<HeadFloor>>
    requires
        old(claim).installed().is_some(), old(claim).linked().is_none(),
        staged.source().is_none(), staged.write().activation.is_none(),
        staged.write().slot == old(claim).sample().link_slot,
        staged.write().cell.loc() == old(claim).sample().successor_cell,
        staged.write().cell.matches(*next),
        tag.loc() == old(link).loc(), tag.loc() == staged.write().slot,
        old(resizer)@.contains(staged.write().cell.stored_at()),
        old(resizer)@.contains(old(claim).installed().unwrap().1),
        sees_latest(*old(link), old(resizer)@, vacant),
        old(resizer)@.contains(old(link).hist().thread_view(vacant)),
        old(link).hist().get_value(vacant) == Some(EMPTY),
        sees_latest(*old(link), old(consumer)@, vacant),
        word.loc() == old(head).word().loc(), word.loc() == old(claim).head(),
        old(cursor).current_for(*old(head)), old(cursor).at(ticket), !old(cursor).position().pending,
        old(cursor).position().logical() == old(claim).sample().logical_tail,
        entry.valid(), entry.owner().is_some() ==> entry.owner() == Some(word.loc()),
        old(cursor).position().logical() == entry.start(),
        sees_latest(old(head).word(), old(consumer)@, old(head).tip()),
    ensures
        crossed == boundary@.is_some(),
        final(claim).sample() == old(claim).sample(),
        final(claim).installed() == old(claim).installed(),
        final(claim).linked().is_some(),
        boundary@ matches Some(floor) ==> {
            &&& final(claim).head_carries_install(*final(head), floor)
            &&& floor.stamp == final(head).tip()
            &&& floor.seen == final(consumer)@
        },
    opens_invariants none
    no_unwind
)]
fn crossing_link_publishes_a_head_with_the_install<T>(
    tag: &ByteTag,
    word: &QueueWord,
    ticket: i64,
) -> bool {
    proof_decl! {
        let ghost prior_link = *link;
        let ghost before_link = resizer@;
        let tracked publication;
    }
    {
        proof_with! { Tracked(link), Tracked(resizer), Tracked(staged), Tracked(next), Ghost(vacant) =>
        (Tracked(publication), _) }
        tag.publish_link::<T>();
    }
    proof_decl! {
        let ghost write = publication.receipt();
        assert(write.message_view.contains_strict(before_link));
        ThreadView::contains_strict_contains(write.message_view, before_link);
        ThreadView::contains_trans(write.message_view, before_link, claim.installed().unwrap().1);
        claim.record_link(&publication, *link);
        let ghost before_acquire = consumer@;
        link.get_timestamp_loc(prior_link, before_acquire);
        let tracked handoff;
        let ghost read;
    }
    let tag_value = {
        proof_with! { Tracked(&*link), Tracked(consumer), Tracked(Some(&publication)) =>
        (Tracked(handoff), Ghost(read)) }
        tag.observe_link::<T>()
    };
    proof_decl! { let ghost saved; }
    let crossed = if tag_value == LINK {
        proof_decl! {
            if read.timestamp != write.timestamp {
                assert(prior_link.hist().get_value(read.timestamp) == Some(LINK));
                assert(read.timestamp <= vacant);
                assert(vacant <= read.timestamp);
            }
            assert(handoff.is_some());
            let tracked acquired = handoff.tracked_unwrap();
            head.word().get_timestamp_monotonic(consumer@, before_acquire);
            let ghost before_boundary = consumer@;
            let ghost prior_head = *head;
            let tracked boundary;
            let ghost head_write;
        }
        {
            proof_with! { Tracked(head), Tracked(consumer), Tracked(cursor), Tracked(entry) =>
            (Tracked(boundary), Ghost(head_write)) }
            word.publish_boundary(ticket);
        }
        proof! {
            claim.record_boundary_head(&publication, &acquired, prior_head, *head, &boundary, before_boundary, head_write, ticket);
        }
        proof! { saved = Some(boundary.floor()); }
        true
    } else {
        proof! { saved = None; }
        false
    };
    proof_with! { |= Ghost(saved) }
    crossed
}

#[verus_verify]
#[verus_spec(
    with Tracked(claim): Tracked<&ResizeClaim>, Tracked(head): Tracked<&mut HeadRight>,
        Tracked(consumer): Tracked<&mut ViewSeen>, Tracked(producer): Tracked<&mut ViewSeen>,
        Tracked(epoch): Tracked<&AtomicPointsTo<i64>>, Tracked(epochs): Tracked<&MpEpochHistory>,
        Ghost(boundary): Ghost<HeadFloor>, Ghost(expect): Ghost<i64>
        -> observation: Ghost<(nat, int)>
    requires
        claim.head_carries_install(*old(head), boundary), word.loc() == old(head).word().loc(),
        sees_latest(old(head).word(), old(consumer)@, old(head).tip()),
        old(consumer)@.contains(old(head).word().hist().thread_view(old(head).tip())),
        epoch.loc() == claim.sample().epoch, epochs.valid(*epoch),
        epochs.installed() == claim.installed().unwrap().0.timestamp,
        epoch.get_timestamp(claim.installed().unwrap().1) matches Some(floor)
            && epochs.installed() <= floor,
    ensures
        claim.head_carries_install(*final(head), boundary),
        final(head).positions()[final(head).tip()] > claim.sample().logical_tail,
        observation@.0 == final(head).tip() ==> observation@.1 > claim.sample().logical_tail,
        observation@.1 <= claim.sample().logical_tail || epochs.sees_install(*epoch, final(producer)@),
        observation@.1 > claim.sample().logical_tail ==> epochs.renewal_fits(
            *epoch, final(producer)@, expect, observation@.1 + claim.sample().window),
    opens_invariants none
    no_unwind
)]
fn a_producer_acquiring_the_later_head_can_only_renew_after_the_install(word: &QueueWord) {
    proof_decl! {
        let tracked mut cursor;
        let ghost before = consumer@;
        let ghost prior = *head;
    }
    let ticket = {
        proof_with! { Tracked(&*head), Tracked(consumer), Ghost(1) => (Tracked(cursor), _) }
        word.sc_load_head()
    };
    let advanced = {
        proof_with! { Tracked(&mut cursor) }
        QueueWord::sc_advance::<false>(ticket)
    };
    proof_decl! {
        let ghost before_release = consumer@;
        let ghost published;
        assert(INCREMENT == 2) by (compute);
        assert(prior.word().hist().contains_timestamp(boundary.stamp));
        assert(prior.word().hist().contains_timestamp(prior.tip()));
        assert(prior.positions()[boundary.stamp] <= prior.positions()[prior.tip()]);
        ThreadView::contains_trans(before_release, before, prior.word().hist().thread_view(prior.tip()));
    }
    {
        proof_with! { Tracked(head), Tracked(consumer), Tracked(cursor) => Ghost(published) }
        word.sc_publish_head(advanced);
    }
    proof_decl! {
        claim.carry_install_over_head_release(prior, *head, boundary, before_release, published.0, published.1, advanced);
        let tracked point = head.borrow_word();
        let ghost observed;
    }
    let _sample = {
        proof_with! { Tracked(point), Tracked(producer) => (Ghost(observed), _) }
        word.mp_observe()
    };
    proof_decl! {
        claim.observed_head_bounds_renewal(*head, Some(boundary), observed, producer@);
        let ghost stamp = observed.observation().stamp;
        let ghost logical = head.positions()[stamp];
        if logical > claim.sample().logical_tail {
            claim.observed_install_floor(*epoch, producer@);
            epochs.renewal_after_install_fits(*epoch, producer@, expect, logical + claim.sample().window);
        }
    }
    proof_with! { |= Ghost((stamp, logical)) }
    ()
}
