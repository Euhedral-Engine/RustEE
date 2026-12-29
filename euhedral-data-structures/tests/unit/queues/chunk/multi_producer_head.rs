// verus: proven
//! The native LINK and head operations transfer knowledge of a resize install.

use crate::queues::queue_utils::INCREMENT;
use crate::queues::sp_access::QueueWord;
use crate::queues::sp_access::verus::{HeadFloor, HeadRight, MpEpochHistory, ResizeClaim};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

mod pre_crossing;
mod publication;
mod traversal;

verus! {
broadcast use group_view_history;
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
