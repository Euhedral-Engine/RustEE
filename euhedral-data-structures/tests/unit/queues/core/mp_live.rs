// verus: proven
//! Checked live multi-producer schedules covering multi-generation resize, paused older-generation
//! publication, bounded refusal, head release, renewable cycle budget, and global FIFO ordering
//! across both `TaggedSlot` and `PointerSlot`.

use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::returned::{Payload, publication_id, stored};
use crate::queues::core::assembly::mp_reserve::published_pos;
use crate::queues::queue::role_types::MpFillReceipt;
use crate::queues::queue_utils::{INCREMENT, MAX_SIZE, RESIZING, rounded_power_of_two};
use crate::queues::sp_access::verus::multi_producer::cycle_budget::budget_split;
use crate::queues::sp_access::verus::multi_producer::live::{
    LiveLease, advance_observer_with_head, enter_observer_from_zero, leave_observer,
    slide_cycle_floor, start_live_growing,
};
use crate::queues::sp_access::verus::producer_state_valid;
use crate::queues::verus::sp_credit::represents;
use crate::queues::{Multi, Queue};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

/// Unbounded multi-producer `offer` and `fill` across peer clones and chunk growth for any
/// `SlotStorage<T>` (`TaggedSlot<T>` and `PointerSlot<T>`).
#[verus_verify]
#[verus_spec(
    requires old(batch)@.len() == 4,
)]
fn unbounded_offer_and_fill_grow_across_generations_with_peer_observer<T, S: SlotStorage<T>>(
    first: T,
    batch: &mut Vec<T>,
) {
    proof_decl! {
        let tracked start;
        let ghost incoming = batch@;
        let ghost before_batch = *batch;
    }
    let (queue, producer, _consumer) = {
        proof_with! { => (_, _, Tracked(start)) }
        Queue::<T, Multi, Multi, S>::new_with_handles(2)
    };
    let peer = producer.clone();
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked (session, mut budget, obs, _head, mut view) =
            queue.start_live_mp_growing(0, 2, start, 100, 200);
        session.bind_producer(&queue, &producer);
        session.bind_cloned_producer(&producer, &peer);
        let tracked peer_obs = session.enter_peer_observer(
            create_open_invariant_credit(),
            &obs,
            view@,
        );
        let tracked mut peer_budget = budget.split_for(&session, 100);
        let tracked mut peer_view = view;
        let tracked offer_receipt;
        let tracked fill_receipt;
    }
    let offer_res = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view)
            => Tracked(offer_receipt)
        }
        producer.offer(first)
    };
    let moved = {
        proof_with! {
            Tracked(&session), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut peer_view)
            => Tracked(fill_receipt)
        }
        peer.fill(batch)
    };
    proof! {
        assert(offer_res == Ok::<(), T>(()));
        assert(offer_receipt.accepted());
        assert(session.published_offer(&offer_receipt, first));
        assert(moved == 4);
        assert(batch@.len() == 0);
        assert(MpFillReceipt::<T, S>::preserves_capacity(before_batch, *batch));
        assert(session.published_fill_at(&fill_receipt, 0, incoming[0]));
        assert(session.published_fill_at(&fill_receipt, 1, incoming[1]));
        assert(session.published_fill_at(&fill_receipt, 2, incoming[2]));
        assert(session.published_fill_at(&fill_receipt, 3, incoming[3]));
        assert(fill_receipt.slot_position(0) < fill_receipt.slot_position(1));
        assert(fill_receipt.slot_position(1) < fill_receipt.slot_position(2));
        assert(fill_receipt.slot_position(2) < fill_receipt.slot_position(3));
    }
}

/// Bounded multi-producer `offer` and `fill` return untouched `Err(item)` on refusal and retain
/// the exact unconsumed suffix with unchanged capacity for any `SlotStorage<T>`.
#[verus_verify]
#[verus_spec(
    requires old(items)@.len() == 3,
)]
fn bounded_offer_and_fill_preserve_item_and_suffix_on_refusal<T, S: SlotStorage<T>>(
    item: T,
    items: &mut Vec<T>,
) {
    proof_decl! {
        assert(2 < MAX_SIZE) by (compute);
        let tracked start;
        let ghost incoming = items@;
        let ghost before_items = *items;
    }
    let (queue, producer, consumer) = {
        proof_with! { => (_, _, Tracked(start)) }
        Queue::<T, Multi, Multi, S>::bounded_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, obs, _head, mut view) =
            queue.start_live_mp_bounded_with_handles(2, start, &consumer, 100, 200);
        session.bind_producer(&queue, &producer);
        let ghost pre_offer_budget = budget.remaining();
        let tracked offer_receipt;
        let tracked fill_receipt;
    }
    let offer_res = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view)
            => Tracked(offer_receipt)
        }
        producer.offer(item)
    };
    proof! {
        match &offer_res {
            Ok(()) => {
                assert(offer_receipt.accepted());
                assert(session.published_offer(&offer_receipt, item));
                assert(budget.remaining() == pre_offer_budget - 2);
            },
            Err(back) => {
                assert(!offer_receipt.accepted());
                assert(*back == item);
                assert(budget.remaining() == pre_offer_budget);
            },
        }
    }
    let moved = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view)
            => Tracked(fill_receipt)
        }
        producer.fill(items)
    };
    proof! {
        assert(0 <= moved <= 3);
        assert(items@ == incoming.skip(moved as int));
        assert(MpFillReceipt::<T, S>::preserves_capacity(before_items, *items));
        if moved >= 1 {
            assert(session.published_fill_at(&fill_receipt, 0, incoming[0]));
        }
        if moved >= 2 {
            assert(session.published_fill_at(&fill_receipt, 1, incoming[1]));
            assert(fill_receipt.slot_position(0) < fill_receipt.slot_position(1));
        }
    }
}

/// A paused older-generation winner still publishes into generation `g` AFTER a peer performs
/// consumer head release (`mp_publish_head_shared`), sliding-floor budget replenishment
/// (`advance_observer_with_head` + `slide_cycle_floor`), and a multi-item `mp_fill` that grows
/// across chunks into newer generations, generic over `SlotStorage<T>` (`TaggedSlot` and `PointerSlot`).
#[verus_verify(spinoff_prover)]
#[verus_spec(
    requires old(peer_items)@.len() == 4,
)]
fn paused_older_generation_winner_publishes_after_peer_growth<T, S: SlotStorage<T>>(
    first_item: T,
    peer_items: &mut Vec<T>,
) {
    proof_decl! { let tracked start; }
    let (queue, writer, _consumer_handle) = {
        proof_with! { => (_, _, Tracked(start)) }
        Queue::<T, Multi, Multi, S>::new_with_handles(2)
    };
    let other = writer.clone();
    proof_decl! {
        Multi::permits_shared_ownership();
        queue.bind_growing(0, start);
        queue.producer_origin(&writer);
        writer.shared_origin(&other);
        assert(other.arc() == writer.arc());
    }
    let core = {
        proof_with! { Ghost(0), Tracked(&start) }
        writer.growing_core()
    };
    let peer = {
        proof_with! { Ghost(0), Tracked(&start) }
        other.growing_core()
    };
    proof_decl! {
        let tracked first = start.slots;
        let tracked cursors = start.owner;
        let tracked permissions = start.words;
        let tracked recycler = start.recycler;
        let ghost first_slots_len = core.ring_layout().slots();
        core.first_slot_custody(first);
        let tracked (
            (tail, epoch, Ghost(words), progress, epochs),
            (lease, _front, chunk_word, successor, Ghost(successor_stamp)),
            ledger, head, _entry, seen,
        ) = core.start_mp(first, permissions, cursors);
        let tracked (ring, take, _give, recycler_seen) = recycler;
        let tracked (binding, slots) = first;
        let ghost original = lease;
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        assert(INCREMENT == 2 && RESIZING == 1) by (compute);
        assert(0i64 & RESIZING == 0) by (compute);
        let ghost pre_rec = seen@;
        producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, pre_rec);
        let tracked seen = seen.join(recycler_seen);
        let ghost pre_vac = seen@;
        let tracked vac_seen = S::vacancy_seen(&slots);
        let tracked mut seen = seen.join(vac_seen);
        let ghost post_vac = seen@;
        S::initial_vacancies(original.chunk_value().slot_values(), slots);
        let tracked (life, consumer, reader, Ghost(key)) =
            S::begin_vacant_life::<LiveLease<T, S>>(
                original.chunk_value().slot_values(), slots, (Some(lease), Ghost(original)), 0, &mut seen,
            );
        life.reader.agree(&reader);
        ThreadView::contains_trans(seen@, post_vac, pre_vac);
        ThreadView::contains_trans(seen@, pre_vac, pre_rec);
        ThreadView::contains_trans(seen@, pre_rec, ledger.base());
        ThreadView::contains_trans(seen@, pre_vac, take@.view);
        tail.get_timestamp_monotonic(seen@, pre_rec);
        epoch.get_timestamp_monotonic(seen@, pre_rec);
        head.word().get_timestamp_monotonic(seen@, pre_rec);
        chunk_word.get_timestamp_monotonic(seen@, pre_rec);
        successor.get_timestamp_monotonic(seen@, pre_rec);
        let ghost generation = ledger.generation_at(progress.tip());
        let tracked (shared, mut budget, obs, mut consumer_tok, mut witness) = start_live_growing(
            words, core.tail_chunk_loc(), 2, generation, binding@.pointer(),
            original.chunk_value().slot_values(), ring, 200, 100, false, false,
            tail, progress, epoch, epochs, head, chunk_word, ledger, take,
            successor, successor_stamp, key, (Some(original), Ghost(original)), consumer.id(), life, seen,
        );
        let ghost start_seen = seen@;
        let ghost init_life = life;
        let tracked peer_obs = enter_observer_from_zero(&shared, create_open_invariant_credit(), &obs, seen@);
        let tracked mut peer_budget = budget_split(&mut budget, 100);
        let tracked mut peer_seen = seen;
        let tracked sample_a_opt;
    }

    // Producer A claims one slot in generation `g` and pauses BEFORE publishing `first_item`.
    let read_a = {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(None), Tracked(&witness), Tracked(&mut seen) => Tracked(sample_a_opt) }
        core.mp_sample()
    };
    let Some((tail_a, limit_a, chunk_a)) = read_a else {
        return;
    };
    if tail_a == limit_a {
        return;
    }
    proof_decl! {
        let ghost after_sample_a = seen@;
        let tracked sample_a = sample_a_opt.tracked_unwrap();
        let tracked batch_a_opt;
        let tracked end_a_opt;
    }
    let claim_a = {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness),
        Tracked(sample_a), Tracked(&mut seen) => (Tracked(batch_a_opt), Tracked(end_a_opt), _) }
        core.mp_try_claim::<true>(tail_a, limit_a, chunk_a, INCREMENT)
    };
    let Some((claimed_chunk_a, claimed_tail_a, _count_a)) = claim_a else {
        return;
    };
    proof_decl! {
        let tracked batch_a = batch_a_opt.tracked_unwrap();
        let tracked end_a = end_a_opt.tracked_unwrap();
        let ghost pos_a = batch_a.0.interval().2 / 2;
        let ghost gen_a = batch_a.1@;
        let tracked head_b_read;
    }

    // Consumer publishes a same-position head release covered by `end_a` (`head_append_keeps_same_position`)
    // and producer B advances its observer floor + replenishes cycle budget via `slide_cycle_floor`.
    let head_b_val = {
        proof_with! { Tracked(&shared), Tracked(&peer_obs), Tracked(&witness), Tracked(&mut peer_seen) => Tracked(head_b_read) }
        peer.head_word().mp_read_head::<T, S>()
    };
    let _ = head_b_val;
    proof_decl! {
        let tracked mut cons_seen = seen;
        ThreadView::contains_trans(cons_seen@, after_sample_a, start_seen);
        ThreadView::contains_trans(cons_seen@, start_seen, key.initial);
        assert(represents(0i64, 0int));
        assert forall |i: usize| i < shared.constant().slots
            && #[trigger] consumer_tok@.gen_vacated.contains_key(i)
            && 2 * consumer_tok@.gen_vacated[i].ticket < 0
            implies cons_seen@.contains(consumer_tok@.gen_vacated[i].seen) by {
            assert(init_life.empties.contains_key(i));
            assert(init_life.floor == start_seen);
            assert(start_seen.contains(init_life.vacated[i].seen));
            ThreadView::contains_trans(cons_seen@, start_seen, consumer_tok@.gen_vacated[i].seen);
        };
    }
    {
        proof_with! { Tracked(&shared), Tracked(&mut consumer_tok), Tracked(&end_a), Ghost(0int),
        Tracked(&mut witness), Tracked(&mut cons_seen) => _ }
        core.head_word().mp_publish_head_shared::<T, S>(0i64);
    }
    proof_decl! {
        let tracked peer_obs = advance_observer_with_head(
            &shared, create_open_invariant_credit(), peer_obs, head_b_read, peer_seen@,
        );
        let tracked extra = slide_cycle_floor(&shared, create_open_invariant_credit(), 0);
        peer_budget.join(extra);
        let ghost peer_incoming = peer_items@;
        let tracked peer_receipts;
    }

    // Producer B fills 4 items into a 2-slot growing queue (forcing resize into newer generations)
    // while Producer A is STILL paused holding its generation-`g` batch.
    let moved_b = unsafe {
        proof_with! { Tracked(&shared), Tracked(Some(&ring)), Tracked(&peer_obs),
        Tracked(&mut peer_budget), Tracked(&mut witness), Tracked(&mut peer_seen)
        => Tracked(peer_receipts) }
        peer.mp_fill(peer_items)
    };
    proof_decl! {
        let tracked sent_a;
    }
    // THEN paused Producer A publishes its earlier generation-`g` item into the retained generation!
    let res_a = unsafe {
        proof_with! { Tracked(&shared), Tracked(batch_a), Tracked(&mut seen) => Tracked(sent_a) }
        core.mp_publish_offer(claimed_chunk_a, claimed_tail_a, first_item)
    };
    proof! {
        assert(moved_b == 4 && peer_items@.len() == 0);
        assert(first_slots_len == 2);
        assert(peer_receipts.contains_key(0) && peer_receipts.contains_key(3));
        assert(published_pos(peer_receipts[0]) < published_pos(peer_receipts[3]));
        assert(stored(peer_receipts[0], published_pos(peer_receipts[0])).1 == peer_incoming[0]);
        assert(stored(peer_receipts[3], published_pos(peer_receipts[3])).1 == peer_incoming[3]);
        assert(res_a == Ok::<(), T>(()));
        assert(publication_id(sent_a) == (batch_a.0, gen_a, 0int));
        assert(published_pos(sent_a) == pos_a);
        assert(stored(sent_a, pos_a).1 == first_item);
        leave_observer(&shared, create_open_invariant_credit(), peer_obs);
    }
}
