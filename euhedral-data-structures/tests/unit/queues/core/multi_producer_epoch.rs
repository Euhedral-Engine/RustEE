// verus: proven
//! A delayed renewal can share a resize's logical grant at a different write stamp.

use crate::queues::chunk::Chunk;
use crate::queues::core_config::Config;
use crate::queues::queue_utils::{INCREMENT, RESIZING, rounded_power_of_two};
use crate::queues::sp_access::QueueWord;
use crate::queues::sp_access::verus::ResizeSample;
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents, sees_latest};
use euhedral_weak_memory::atomic_weak::{group_view_history, update_fail};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use std::sync::atomic::Ordering;
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
fn a_delayed_renewal_preserves_the_installed_logical_epoch() {
    let config = Config::new(2);
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        assert(config.credit_window() == 2);
        assert(INCREMENT == 2) by (compute);
        assert(0i64 & RESIZING == 0) by (compute);
        assert(2i64 & RESIZING == 0) by (compute);
        let tracked mut entry;
        let tracked entry_seen;
    }
    let old_chunk = {
        proof_with! { => (Tracked(entry), Tracked(entry_seen), _, _, _, _) }
        Chunk::<u64>::new(2)
    };
    proof_decl! {
        ThreadView::contains_refl(entry_seen@);
        let tracked tickets;
        let tracked mut head;
        let tracked mut seen;
    }
    let (tail_word, head_word, epoch_word) = {
        proof_with! { Tracked(&mut entry), Tracked(entry_seen) => (Tracked(tickets), Tracked(head), _, Tracked(seen)) }
        QueueWord::new_tickets(&config)
    };

    proof_decl! {
        let ghost initial = tickets.positions();
        let tracked (mut tail, mut epoch, Ghost(words), mut progress, mut epochs) = tickets.into_mp();
        let ghost first_tail;
        let ghost first_epoch;
    }
    let first = {
        proof_with! { Tracked(&tail), Tracked(&mut seen) => (Ghost(first_tail), _) }
        tail_word.mp_observe()
    };
    let initial_limit = {
        proof_with! { Tracked(&epoch), Tracked(&mut seen) => (Ghost(first_epoch), _) }
        epoch_word.mp_observe()
    };
    proof_decl! {
        assert(first == 0 && initial_limit == 2);
        assert(first_tail.observation().stamp == initial.tail_stamp);
        assert(first_epoch.observation().stamp == initial.epoch_stamp);
        assert(represents(0, 0) && represents(2, 2));
        let ghost claim_event;
    }
    let claim = {
        proof_with! { Tracked(&mut tail), Tracked(&epoch), Tracked(&mut progress), Tracked(&epochs), Tracked(&mut seen),
        Ghost(first_tail), Ghost(first_epoch), Ghost(words), Ghost((0int, 2int)), Ghost(INCREMENT) => (_, Ghost(claim_event)) }
        tail_word.mp_claim::<true>(first, INCREMENT)
    };
    proof_decl! {
        assert(claim == Ok(0));
        let ghost occupied = claim_event.load_timestamp + 1;
        assert(sees_latest(tail, seen@, occupied));
        let ghost sampled_tail;
        let ghost sampled_epoch;
    }
    let current = {
        proof_with! { Tracked(&tail), Tracked(&mut seen) => (Ghost(sampled_tail), _) }
        tail_word.mp_observe()
    };
    let exhausted = {
        proof_with! { Tracked(&epoch), Tracked(&mut seen) => (Ghost(sampled_epoch), _) }
        epoch_word.mp_observe()
    };
    proof_decl! {
        assert(current == 2 && exhausted == current);
        assert(sampled_tail.observation().stamp == occupied);
        assert(sampled_epoch.observation().stamp == initial.epoch_stamp);
        let tracked mut resize_seen = seen;
        let tracked mut consumer_seen = seen;
        let ghost prior_head;
        let tracked sampled_head_word = head.borrow_word();
    }
    let resize_head = {
        proof_with! { Tracked(sampled_head_word), Tracked(&mut resize_seen) => (Ghost(prior_head), _) }
        head_word.mp_observe()
    };
    proof_decl! {
        assert(resize_head == 0);
        assert(head.positions()[prior_head.observation().stamp] == 0);
        let tracked mut cursor;
    }
    let old_head = {
        proof_with! { Tracked(&head), Tracked(&mut consumer_seen), Ghost(1) => (Tracked(cursor), _) }
        head_word.sc_load_head()
    };
    let next_head = {
        proof_with! { Tracked(&mut cursor) }
        QueueWord::sc_advance::<false>(old_head)
    };
    proof_decl! { let ghost head_release; }
    {
        proof_with! { Tracked(&mut head), Tracked(&mut consumer_seen), Tracked(cursor) => Ghost(head_release) }
        head_word.sc_publish_head(next_head);
    }
    proof_decl! { let ghost observed_head; let tracked sampled_head_word = head.borrow_word(); }
    let renew_head = {
        proof_with! { Tracked(sampled_head_word), Tracked(&mut seen) => (Ghost(observed_head), _) }
        head_word.mp_observe()
    };
    if renew_head != next_head {
        proof! { assert(renew_head == 0); }
        return;
    }

    proof_decl! {
        assert(next_head == 2);
        assert(observed_head.observation().stamp == head_release.0.stamp);
        assert(head.positions()[observed_head.observation().stamp] == 2);
        let ghost resize_sample = ResizeSample {
            tail: words.tail(), epoch: words.epoch(),
            tail_stamp: sampled_tail.observation().stamp,
            epoch_stamp: sampled_epoch.observation().stamp,
            ticket: current, logical_tail: 2, window: 2,
            link_slot: old_chunk.physical_slot(1).1, successor_cell: old_chunk.successor_location(),
        };
        let tracked frozen;
    }
    let freeze = {
        proof_with! { Tracked(&mut tail), Tracked(&epoch), Tracked(&mut progress), Tracked(&epochs),
        Tracked(&mut resize_seen), Ghost(sampled_tail), Ghost(sampled_epoch), Ghost(resize_sample),
        Ghost(config), Ghost(words) => (Tracked(frozen), _) }
        tail_word.mp_freeze(current)
    };
    proof_decl! {
        assert(freeze == Ok(2));
        let tracked mut resize = frozen.tracked_unwrap();
        let ghost old_epoch = epoch;
        let ghost old_epochs = epochs;
        assert(old_epochs.sees_install(old_epoch, seen@));
        assert(old_epochs.sees_install(old_epoch, resize_seen@));
        let ghost installed;
    }
    {
        proof_with! { Tracked(&mut resize), Tracked(&mut epoch), Tracked(&mut epochs), Tracked(&tail),
        Tracked(&mut resize_seen) => Ghost(installed) }
        epoch_word.mp_install_epoch(current, 2);
    }

    proof_decl! {
        assert(installed.order == Ordering::Release);
        assert(epoch.hist().get_value(installed.timestamp) == Some(4));
        resize.observed_head_bounds_renewal(head, None, observed_head, seen@);
        let ghost logical_head = head.positions()[observed_head.observation().stamp];
        epochs.renewal_across_install_fits(old_epochs, old_epoch, epoch, &resize, sampled_epoch, seen@, logical_head);
        assert(epochs.before_recurrence(sampled_epoch.observation().stamp));
        assert(0 <= 2int - 2int < TICKET_PERIOD);
        let ghost before_renewal = epoch;
        let ghost before_epochs = epochs;
        let ghost renewal_seen = seen@;
        let ghost renewal;
        let ghost credit;
    }
    let (grant, result) = {
        proof_with! { Tracked(&mut epoch), Tracked(&mut epochs), Tracked(&mut seen),
        Ghost(sampled_tail), Ghost(sampled_epoch), Ghost(observed_head), Ghost(head), Ghost(words),
        Ghost((2int, 2int)) => (Ghost(credit), Ghost(renewal)) }
        epoch_word.mp_renew_epoch(exhausted, renew_head, 2)
    };
    proof! {
        assert(grant == 4);
        assert(epochs.installed() == installed.timestamp);
        assert(epochs.tip() == installed.timestamp);
        assert(epochs.positions()[installed.timestamp] == 4);
        if result.is_ok() {
            assert(renewal.load_timestamp == sampled_epoch.observation().stamp);
            assert(renewal.load_timestamp + 1 < installed.timestamp);
            assert(epochs.positions()[renewal.load_timestamp] == 2);
            assert(epochs.positions()[renewal.load_timestamp + 1] == 4);
            assert(credit.unwrap().observation().stamp == renewal.load_timestamp + 1);
            assert(credit.unwrap().recorded(epoch, seen@));

            // Another producer can still hold the original observation when this CAS wins.
            assert(epochs.before_recurrence(sampled_epoch.observation().stamp));
            epochs.preserve_renewal_after_competing_cas(
                before_epochs, before_renewal, epoch, sampled_epoch, renewal_seen, renewal, 4, 4,
            );
            assert(sampled_epoch.recorded(epoch, renewal_seen));
            assert(epochs.renewal_fits(epoch, renewal_seen, exhausted, 4));
        } else {
            assert(result == Err(4));
            assert(renewal.load_timestamp == installed.timestamp);
            assert(epoch == before_renewal);
            assert(update_fail(before_renewal, epoch, renewal_seen, seen@, 4, Ordering::Relaxed, renewal));
        }
    }
}

mod induction;
