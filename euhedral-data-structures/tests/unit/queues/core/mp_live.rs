// verus: proven
//! Checked live multi-producer schedules covering multi-generation resize, paused older-generation
//! publication, bounded refusal, consumer slot consumption, frozen-`LINK` generation crossing,
//! positive head release and cycle-floor replenishment, and second-round bounded ring reuse
//! across both `TaggedSlot` and `PointerSlot`.

use crate::queues::chunk::mp_consume::LiveConsume;
use crate::queues::chunk::retirement_chain::withdraw_chain;
use crate::queues::chunk::retirement_generation::{
    FinalSlot, complete_entry, entry, final_access, next_generation, tip,
};
use crate::queues::chunk::returned::{Published, publication_id, stored};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
use crate::queues::core::assembly::mp_reserve::published_pos;
use crate::queues::queue::role_types::MpFillReceipt;
use crate::queues::queue_utils::{
    INCREMENT, MAX_SIZE, RESIZING, rounded_power_of_two, rounded_slots,
};
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, budget_count, budget_id, budget_join, budget_split, obs_floor, obs_weight,
};
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor, CycleObserver, LiveLease, LiveShared, LiveWitness, advance_observer_with_head,
    all_gen_fixed_map, enter_peer_observer, gen_entry_valid, gen_entry_valid_fields,
    leave_observer, live_inv, mp_entry_right_monotonic, reclaim_observer_share,
    slide_cycle_floor_sole, start_live_bounded, start_live_growing, tail_read_budget_upper_bound,
    witness_id,
};
use crate::queues::sp_access::verus::multi_producer::observations::{self, PubReceipt};
use crate::queues::sp_access::verus::producer_state_valid;
use crate::queues::verus::sp_credit::{
    TICKET_PERIOD, exact_wrapping_credit, represents, sees_latest,
};
use crate::queues::{Multi, Queue};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};

/// End the live invariant before the first offer. The real constructor
/// supplies one allocation, all its slots and the consumer's cursor.
#[verifier::spinoff_prover]
proof fn fresh_final_owner<T, S: FinalSlot<T>>(
    tracked shared: LiveShared<T, S>, tracked cursor: ConsumerCursor<T, S>,
    tracked witness: LiveWitness<T, S>, tracked seen: ViewSeen,
)
    requires
        !shared.constant().words.bounded(),
        !shared.constant().cursor_only,
        shared.constant().consumer_cursor_ready(cursor, seen@),
        cursor.head_tok@.gen_stamp == shared.constant().first_gen,
        cursor.head_tok@.gen_consumed == 0,
        shared.constant().observer == witness_id(witness),
        witness matches Some(w) && {
            let key = shared.constant();
            let s = w@;
            &&& s.active_gen == key.first_gen
            &&& s.tails.tip() == key.first_tail_stamp
            &&& s.tail.hist().contains_timestamp(s.tails.tip())
            &&& s.tail.hist().value(s.tails.tip()) & RESIZING == 0
            &&& seen@.contains(s.tail.hist().thread_view(s.tails.tip()))
            &&& seen@.contains(s.active_life.floor)
            &&& s.active_life.end == 0 && s.active_life.consumed == 0
            &&& s.active_life.frozen.is_none()
        },
    opens_invariants [shared.namespace()]
{
    let key = shared.constant();
    let tracked state = shared.into_state();
    reveal(complete_entry);
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    state.auth.tracked_borrow().agree(witness.tracked_borrow());
    state.consumer_auth.agree(&cursor.head_tok);
    let g = key.first_gen;
    let s = witness.unwrap()@;
    assert(state.snapshot(key) == s);
    assert(tip(state) == g);
    assert(state.generations.contains_key(g));
    assert(gen_entry_valid(key, state, g));
    let e = entry(state, g);
    assert(e.link_handoff.is_none());
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, &cursor.gen_receipt,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    assert(e.fixed@ == cursor.gen_receipt.1@.1);
    assert(s.active_life.valid());
    assert(s.active_life.loaned_word.is_none());
    assert(s.active_life.records.dom().is_empty()) by {
        assert forall |p: int| #[trigger] s.active_life.records.contains_key(p) implies false by {
            assert(s.active_life.marks.contains_key(p));
        };
    };
    assert forall |j: nat| #[trigger] state.generations.contains_key(j) && g <= j implies j == g by {
        assert(gen_entry_valid(key, state, j));
    };
    assert(final_access(key, state, seen@));
    let ghost prior = state;
    let tracked (head, suffix, Ghost(order)) = withdraw_chain(key, state, cursor, seen);
    assert(order.len() >= 1 && suffix.2@[0] == g);
    assert(complete_entry(prior, g, (
        suffix.0[0], suffix.1[0].0, Ghost(next_generation(prior, g)),
    ), seen@));
    assert(next_generation(prior, g).is_none());
    assert(order.len() == 1);
    assert(order[0] == *head.value());
    assert(suffix.0[0].0.chunk_value() == e.fixed@.owner.1@.chunk_value());
    assert(S::items(suffix.1[0].0).dom().is_empty());
    assert(suffix.0[0].1.hist().value(suffix.0[0].2@) == std::ptr::null_mut::<Chunk<T, S>>());
}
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
        proof_with! { Ghost(false) => (_, _, Tracked(start), _) }
        Queue::<T, Multi, Multi, S>::new_with_handles(2)
    };
    let peer = producer.clone();
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        let tracked (session, mut budget, obs, _head, mut view) =
            queue.start_live_mp_growing(0, start);
        session.bind_producer(&queue, &producer);
        session.bind_cloned_producer(&producer, &peer);
        let tracked (obs, peer_obs) = session.enter_peer_observer(
            create_open_invariant_credit(),
            obs,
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
            Tracked(&session), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut peer_view), Tracked(None)
            => Tracked(fill_receipt)
        }
        peer.fill(batch)
    };
    proof! {
        assert(offer_res == Ok::<(), T>(()));
        assert(offer_receipt.accepted());
        assert(session.published_offer(&offer_receipt, first));
        assert(0 <= offer_receipt.slot_position());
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
        session.fill_publication(&fill_receipt, 3, incoming[3]);
        assert(peer_view@.contains(fill_receipt.publication_at(3)));
        assert(fill_receipt.publication_at(3).contains(fill_receipt.started_at()));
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
        proof_with! { Ghost(false) => (_, _, Tracked(start), _) }
        Queue::<T, Multi, Multi, S>::bounded_with_handles(2)
    };
    proof_decl! {
        let tracked (session, mut budget, obs, head, mut view) =
            queue.start_live_mp_bounded_with_handles(2, start, &consumer);
        session.bind_producer(&queue, &producer);
        let ghost pre_offer_budget = budget.remaining();
        let ghost before = view@;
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
    proof_decl! {
        session.consumer_head_ready_monotonic(&head, before, view@);
        if offer_res.is_err() {
            session.offer_refusal_bound(
                create_open_invariant_credit(), &head, &budget, &offer_receipt, &obs, view@,
            );
            assert(false);
        }
        assert(offer_res.is_ok());
        assert(offer_receipt.accepted());
        assert(session.published_offer(&offer_receipt, item));
        assert(budget.remaining() == pre_offer_budget - 2);
        let ghost offered = view@;
    }
    let moved = {
        proof_with! {
            Tracked(&session), Tracked(&obs), Tracked(&mut budget), Tracked(&mut view), Tracked(None)
            => Tracked(fill_receipt)
        }
        producer.fill(items)
    };
    proof! {
        session.consumer_head_ready_monotonic(&head, offered, view@);
        if moved < 3 {
            session.fill_refusal_bound(
                create_open_invariant_credit(), &head, &budget, &fill_receipt, &obs, view@,
            );
            let ghost samples = fill_receipt.full_observation().unwrap();
            assert(samples.0 - samples.1 == 4);
        }
        assert(1 <= moved <= 3);
        assert(items@ == incoming.skip(moved as int));
        assert(MpFillReceipt::<T, S>::preserves_capacity(before_items, *items));
        if moved > 0 {
            let ghost last = moved - 1;
            session.fill_publication(&fill_receipt, last, incoming[last]);
            assert(view@.contains(fill_receipt.publication_at(last)));
            assert(fill_receipt.publication_at(last).contains(fill_receipt.started_at()));
        }
        if moved >= 1 {
            assert(session.published_fill_at(&fill_receipt, 0, incoming[0]));
        }
        if moved >= 2 {
            assert(session.published_fill_at(&fill_receipt, 1, incoming[1]));
            assert(fill_receipt.slot_position(0) < fill_receipt.slot_position(1));
        }
    }
}

/// A paused older-generation winner still publishes into generation `g` AFTER a peer runs a
/// multi-item `mp_fill` that grows across chunks into newer generations, generic over `SlotStorage<T>`.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    requires old(peer_items)@.len() == 4,
)]
fn paused_older_generation_winner_publishes_after_peer_growth<T, S: SlotStorage<T>>(
    first_item: T,
    peer_items: &mut Vec<T>,
) {
    proof_decl! {
        crate::queues::verus::chunk_reuse::capacity_limit();
        let tracked start;
    }
    let raw_core = {
        proof_with! { Ghost(true), Ghost(false), Ghost(false), Ghost(false) => (_, _, _, _, _, _, Tracked(start), _, _, _) }
        Core::<T, S>::new_growing(2, 0, false, false)
    };
    let core = &raw_core;
    let peer = &raw_core;
    proof_decl! {
        let tracked detached = start.detached.tracked_unwrap();
        let tracked first = detached.slots;
        let tracked cursors = detached.owner;
        let tracked permissions = detached.words;
        let tracked recycler = detached.recycler;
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
        ThreadView::contains_trans(seen@, pre_rec, original.initialized_at());
        ThreadView::contains_trans(seen@, pre_rec, tail.hist().thread_view(progress.tip()));
        ThreadView::contains_trans(seen@, pre_rec, head.word().hist().thread_view(head.tip()));
        ThreadView::contains_trans(seen@, pre_vac, take@.view);
        tail.get_timestamp_monotonic(seen@, pre_rec);
        epoch.get_timestamp_monotonic(seen@, pre_rec);
        head.word().get_timestamp_monotonic(seen@, pre_rec);
        chunk_word.get_timestamp_monotonic(seen@, pre_rec);
        successor.get_timestamp_monotonic(seen@, pre_rec);
        let ghost generation = ledger.generation_at(progress.tip());
        let tracked (shared, mut budget, obs, _floor_tok, _consumer_tok, _first_gen_rcpt, mut witness) =
            start_live_growing(
                words, core.tail_chunk_loc(), 2, generation, binding@.pointer(),
                original.chunk_value().slot_values(), ring@, 200, 100, false, false,
                tail, progress, epoch, epochs, head, chunk_word, ledger, take,
                successor, successor_stamp, key, (Some(original), Ghost(original)), consumer.id(), life, seen,
            );
        let tracked (obs, peer_obs) = enter_peer_observer(&shared, create_open_invariant_credit(), obs, seen@);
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
        let tracked sample_a = sample_a_opt.tracked_unwrap();
        let tracked batch_a_opt;
        let ghost claim_a_start = seen@;
    }
    let claim_a = {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness),
        Tracked(sample_a), Tracked(&mut seen), Ghost(claim_a_start) => (Tracked(batch_a_opt), _, _, _) }
        core.mp_try_claim::<true>(tail_a, limit_a, chunk_a, INCREMENT)
    };
    let Some((claimed_chunk_a, claimed_tail_a, _count_a)) = claim_a else {
        return;
    };
    proof_decl! {
        let tracked batch_a = batch_a_opt.tracked_unwrap();
        let ghost pos_a = batch_a.0.interval().2 / 2;
        let ghost gen_a = batch_a.1@;
        let ghost peer_incoming = peer_items@;
        let tracked peer_receipts;
    }

    // Producer B fills 4 items into a 2-slot growing queue (forcing resize into newer generations)
    // while Producer A is STILL paused holding its generation-`g` batch.
    let moved_b = unsafe {
        proof_with! { Tracked(&shared), Tracked(Some(ring.borrow())), Tracked(&peer_obs), Tracked(None),
        Tracked(&mut peer_budget), Tracked(&mut witness), Tracked(&mut peer_seen)
        => (Tracked(peer_receipts), _, _, _) }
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
        let tracked retired = leave_observer(&shared, create_open_invariant_credit(), peer_obs);
        let tracked _restored = reclaim_observer_share(&shared, create_open_invariant_credit(), obs, retired, seen@);
    }
}

/// Helper: consumes one published slot (under `pub_hint`) and publishes `head += 2` unconditionally.
#[verus_verify(spinoff_prover)]
#[verus_spec(item =>
    with Tracked(shared): Tracked<&LiveShared<T, S>>,
        Tracked(cursor): Tracked<&mut ConsumerCursor<T, S>>,
        Tracked(pr): Tracked<&PubReceipt<T>>,
        Tracked(obs): Tracked<&CycleObserver>,
        Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
        Tracked(view): Tracked<&mut ViewSeen>
        -> head_read: Tracked<crate::queues::sp_access::verus::multi_producer::live::HeadRead>
    requires
        core.live_publication_ready(shared),
        shared.constant().observer == witness_id(*old(witness)),
        shared.constant().words.bounded() ==> {
            &&& core.retains_first_chunk(shared.constant().first_pointer, shared.constant().first_slots)
            &&& core.bounded_lease() == shared.constant().bounded_lease.unwrap()
            &&& old(cursor).gen_receipt.1@.1.pointer == shared.constant().first_pointer
            &&& old(cursor).gen_receipt.1@.1.owner.1@ == core.bounded_lease()
            &&& old(cursor).gen_receipt.1@.1.owner.0.is_none()
        },
        !shared.constant().words.bounded() ==> {
            &&& old(cursor).head_chunk matches Some(hc) && hc.id() == core.head_chunk_id()
            &&& old(cursor).gen_receipt.1@.1.owner.0 == Some(old(cursor).gen_receipt.1@.1.owner.1@)
        },
        old(cursor).gen_receipt.1@.1.owner.1@.binds(old(cursor).gen_receipt.1@.1.pointer),
        old(cursor).gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == shared.constant().slots,
        old(cursor).gen_receipt.1@.1.key.slots() == shared.constant().slots,
        shared.constant().consumer_cursor_ready(*old(cursor), old(view)@),
        old(cursor).head_tok@.head_pos == 2 * old(cursor).head_tok@.gen_consumed,
        shared.constant().words.bounded() || old(cursor).head_tok@.gen_stamp == pr.1@.1,
        observations::pub_issued(*pr, shared.constant().pub_log),
        pr.1@.0 == old(cursor).head_tok@.gen_consumed,
        old(view)@.contains(pr.1@.4),
        shared.constant().observer_ready(*obs, old(view)@),
        obs_floor(obs.token) <= 2 * old(cursor).head_tok@.gen_consumed,
    ensures
        item == pr.1@.3,
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(view)@.contains(old(view)@),
        shared.constant().consumer_cursor_ready(*final(cursor), final(view)@),
        shared.constant().observer_ready(*obs, final(view)@),
        final(cursor).head_tok@.gen_consumed == old(cursor).head_tok@.gen_consumed + 1,
        final(cursor).head_tok@.head_pos == old(cursor).head_tok@.head_pos + 2,
        final(cursor).head_tok@.head_view == final(view)@,
        final(cursor).head_tok@.gen_stamp == old(cursor).head_tok@.gen_stamp,
        final(cursor).gen_receipt == old(cursor).gen_receipt,
        final(cursor).head_chunk.is_some() == old(cursor).head_chunk.is_some(),
        !shared.constant().words.bounded() ==> final(cursor).head_chunk.unwrap().id() == core.head_chunk_id(),
        shared.constant().head_read_ok(head_read@, *obs),
        head_read@.1@.1 == final(cursor).head_tok@.head_pos,
        head_read@.1@.0.observation().seen == final(view)@,
        old(witness).is_some() ==> {
            &&& final(witness).unwrap()@.tails == old(witness).unwrap()@.tails
            &&& final(witness).unwrap()@.tail == old(witness).unwrap()@.tail
            &&& final(witness).unwrap()@.epochs == old(witness).unwrap()@.epochs
            &&& final(witness).unwrap()@.epoch == old(witness).unwrap()@.epoch
            &&& final(witness).unwrap()@.head.positions()[final(witness).unwrap()@.head.tip()] == final(cursor).head_tok@.head_pos
            &&& sees_latest(final(witness).unwrap()@.head.word(), final(view)@, final(witness).unwrap()@.head.tip())
        },
)]
fn consume_hinted_and_publish_head<T, S: LiveConsume<T>>(core: &Core<T, S>) -> T {
    proof_decl! {
        let ghost start_view = view@;
        let ghost key = shared.constant();
        assert(INCREMENT == 2) by (compute);
    }
    let pos_ticket = {
        proof_with! { Tracked(shared), Tracked(&cursor.head_tok), Tracked(&mut *view) }
        core.head_word().mp_read_own_head::<T, S>()
    };
    proof_decl! {
        let ghost after_own = view@;
        ThreadView::contains_trans(after_own, start_view, key.base);
        ThreadView::contains_trans(after_own, start_view, cursor.head_tok@.head_view);
        ThreadView::contains_trans(after_own, start_view, cursor.head_tok@.gen_cover_view);
        ThreadView::contains_trans(after_own, start_view, cursor.reader@.floor);
        ThreadView::contains_trans(after_own, start_view, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
        if !key.words.bounded() {
            mp_entry_right_monotonic(
                cursor.entry.unwrap(), cursor.gen_receipt.1@.1, key.words.head(), start_view, after_own,
            );
            ThreadView::contains_trans(after_own, start_view, cursor.give.unwrap()@.view);
        }
        ThreadView::contains_trans(after_own, start_view, pr.1@.4);
        if obs.anchor.is_some() {
            ThreadView::contains_trans(after_own, start_view, obs.anchor.unwrap().1@.0.observation().seen);
        }
        assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            after_own.contains(cursor.head_tok@.gen_vacated[i].seen) by {
            ThreadView::contains_trans(after_own, start_view, cursor.head_tok@.gen_vacated[i].seen);
        };
    }
    // SAFETY: Caller owns the sole consumer cursor.
    let step = unsafe {
        proof_with! { Tracked(shared), Tracked(&mut *cursor), Tracked(Some((pr, obs))), Tracked(&mut *view) }
        core.mp_consume_slot_shared(pos_ticket)
    };
    let item = step.item.unwrap();
    let next_head = pos_ticket.wrapping_add(INCREMENT);
    proof_decl! {
        let ghost before_pub = view@;
        let ghost new_pos = 2 * cursor.head_tok@.gen_consumed;
        exact_wrapping_credit(pos_ticket, pos_ticket, INCREMENT, old(cursor).head_tok@.head_pos, old(cursor).head_tok@.head_pos);
        let tracked hr;
    }
    {
        proof_with! {
            Tracked(shared), Tracked(&mut cursor.head_tok), Ghost(new_pos), Tracked(&mut *witness), Tracked(&mut *view)
            => (Tracked(hr), _)
        }
        core.head_word().mp_publish_head_shared::<T, S>(next_head);
    }
    proof_decl! {
        let ghost after_pub = view@;
        ThreadView::contains_trans(after_pub, before_pub, after_own);
        ThreadView::contains_trans(after_pub, after_own, start_view);
        ThreadView::contains_trans(after_pub, start_view, key.base);
        ThreadView::contains_trans(after_pub, before_pub, cursor.head_tok@.gen_cover_view);
        ThreadView::contains_trans(after_pub, before_pub, cursor.reader@.floor);
        ThreadView::contains_trans(after_pub, before_pub, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
        if !key.words.bounded() {
            mp_entry_right_monotonic(
                cursor.entry.unwrap(), cursor.gen_receipt.1@.1, key.words.head(), before_pub, after_pub,
            );
            ThreadView::contains_trans(after_pub, before_pub, cursor.give.unwrap()@.view);
        }
        if obs.anchor.is_some() {
            ThreadView::contains_trans(after_pub, start_view, obs.anchor.unwrap().1@.0.observation().seen);
        }
        assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            after_pub.contains(cursor.head_tok@.gen_vacated[i].seen) by {
            ThreadView::contains_trans(after_pub, before_pub, cursor.head_tok@.gen_vacated[i].seen);
        };
    }
    proof_with! { |= Tracked(hr) }
    item
}

/// Growing `LiveShared` end-to-end proof: publishes across chunk growth, consumes slot 0,
/// publishes `head_pos = 2 > 0`, slides `cycle_floor` with exact replenishment `extra.count() == 2 > 0`,
/// joins `extra` into `budget`, crosses the frozen `LINK` generation boundary (`g0 -> g1`),
/// consumes slot 1 in `g1`, publishes `head_pos = 4`, and slides `cycle_floor` again (`+2 > 0`).
#[verus_verify(spinoff_prover)]
fn growing_live_frozen_link_crossing_and_positive_floor_slide<
    T,
    S: LiveConsume<T> + FinalSlot<T>,
>(
    x0: T,
    x1: T,
    finish_at_creation: bool,
) {
    proof_decl! {
        crate::queues::verus::chunk_reuse::capacity_limit();
        let tracked start;
    }
    let raw_core = {
        proof_with! { Ghost(true), Ghost(false), Ghost(false), Ghost(false) => (_, _, _, _, _, _, Tracked(start), _, _, _) }
        Core::<T, S>::new_growing(2, 0, false, false)
    };
    let core = &raw_core;
    proof_decl! {
        let tracked detached = start.detached.tracked_unwrap();
        let tracked first = detached.slots;
        let tracked cursors = detached.owner;
        let tracked permissions = detached.words;
        let tracked (entry_right, _) = detached.entry;
        let tracked recycler = detached.recycler;
        let ghost words_view = permissions.snapshot().3;
        core.first_slot_custody(first);
        let tracked (
            (tail, epoch, Ghost(words), progress, epochs),
            (lease, front, chunk_word, successor, Ghost(successor_stamp)),
            ledger, head, entry, seen,
        ) = core.start_mp(first, permissions, cursors);
        let tracked (ring, take, give, recycler_seen) = recycler;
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
        let tracked (life, consumer_share, reader, Ghost(key)) =
            S::begin_vacant_life::<LiveLease<T, S>>(
                original.chunk_value().slot_values(), slots, (Some(lease), Ghost(original)), 0, &mut seen,
            );
        ThreadView::contains_trans(seen@, post_vac, pre_vac);
        ThreadView::contains_trans(seen@, pre_vac, pre_rec);
        ThreadView::contains_trans(seen@, pre_rec, words_view);
        ThreadView::contains_trans(seen@, words_view, entry_right.reset_seen());
        entry_right.word().get_timestamp_monotonic(seen@, entry_right.reset_seen());
        ThreadView::contains_trans(seen@, pre_rec, ledger.base());
        ThreadView::contains_trans(seen@, pre_rec, original.initialized_at());
        ThreadView::contains_trans(seen@, pre_rec, tail.hist().thread_view(progress.tip()));
        ThreadView::contains_trans(seen@, pre_rec, head.word().hist().thread_view(head.tip()));
        ThreadView::contains_trans(seen@, pre_vac, take@.view);
        ThreadView::contains_trans(seen@, pre_vac, give@.view);
        tail.get_timestamp_monotonic(seen@, pre_rec);
        epoch.get_timestamp_monotonic(seen@, pre_rec);
        head.word().get_timestamp_monotonic(seen@, pre_rec);
        chunk_word.get_timestamp_monotonic(seen@, pre_rec);
        successor.get_timestamp_monotonic(seen@, pre_rec);
        assert forall |i: usize| i < 2usize && #[trigger] life.vacated.contains_key(i) implies
            seen@.contains(life.vacated[i].seen) by {
            life.slot_words(i);
        };
        let ghost g0 = ledger.generation_at(progress.tip());
        let tracked (shared, mut budget, mut obs, mut floor_tok, consumer_tok, first_gen_rcpt, mut witness) =
            start_live_growing(
                words, core.tail_chunk_loc(), 2, g0, binding@.pointer(),
                original.chunk_value().slot_values(), ring@, 200, 100, finish_at_creation, false,
                tail, progress, epoch, epochs, head, chunk_word, ledger, take,
                successor, successor_stamp, key, (Some(original), Ghost(original)), consumer_share.id(), life, seen,
            );
        let tracked mut cursor = ConsumerCursor {
            expected: None, vacancy: None,
            head_tok: consumer_tok,
            share: Some(consumer_share),
            reader,
            entry: Some(entry_right),
            give: Some(give),
            head_chunk: Some(front),
            gen_receipt: first_gen_rcpt,
        };
        let ghost init_seen = seen@;
        let tracked ev0_opt;
        let tracked er0_opt;
    }

    if finish_at_creation {
        proof! { fresh_final_owner(shared, cursor, witness, seen); }
        return;
    }

    // Offer 0: occupies slot 0 in generation `g0`.
    let r0 = unsafe {
        proof_with! {
            Tracked(&shared), Tracked(Some(ring.borrow())), Tracked(&obs),
            Tracked(&mut budget), Tracked(&mut witness), Tracked(&mut seen)
            => (Tracked(ev0_opt), _, Tracked(er0_opt), _)
        }
        core.mp_offer(x0)
    };
    proof_decl! {
        assert(r0 == Ok::<(), T>(()));
        let tracked ev0 = ev0_opt.tracked_unwrap();
        let tracked er0 = er0_opt.tracked_unwrap();
        let ghost after_o0 = seen@;
        tail_read_budget_upper_bound(&shared, create_open_invariant_credit(), &floor_tok, &budget, &er0);
        assert(published_pos(ev0) == 0);
        let tracked ev1_opt;
        let tracked sb1_opt;
        let tracked er1_opt;
    }

    // Offer 1: fills the 2-slot chunk (window = 2), forcing resize from `g0` to `g1` and freezing slot 1 as `LINK`.
    let r1 = unsafe {
        proof_with! {
            Tracked(&shared), Tracked(Some(ring.borrow())), Tracked(&obs),
            Tracked(&mut budget), Tracked(&mut witness), Tracked(&mut seen)
            => (Tracked(ev1_opt), Tracked(sb1_opt), Tracked(er1_opt), _)
        }
        core.mp_offer(x1)
    };
    proof_decl! {
        assert(r1 == Ok::<(), T>(()));
        let tracked ev1 = ev1_opt.tracked_unwrap();
        let tracked sb1 = sb1_opt.tracked_unwrap();
        let tracked er1 = er1_opt.tracked_unwrap();
        let ghost after_o1 = seen@;
        ThreadView::contains_trans(after_o1, after_o0, init_seen);
        ThreadView::contains_trans(after_o1, after_o0, shared.constant().base);
        ThreadView::contains_trans(after_o1, after_o0, cursor.head_tok@.head_view);
        ThreadView::contains_trans(after_o1, after_o0, cursor.head_tok@.gen_cover_view);
        ThreadView::contains_trans(after_o1, after_o0, cursor.reader@.floor);
        ThreadView::contains_trans(after_o1, after_o0, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
        mp_entry_right_monotonic(
            cursor.entry.unwrap(), cursor.gen_receipt.1@.1, shared.constant().words.head(), init_seen, after_o1,
        );
        ThreadView::contains_trans(after_o1, init_seen, cursor.give.unwrap()@.view);
        assert forall |i: usize| i < 2usize && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            after_o1.contains(cursor.head_tok@.gen_vacated[i].seen) by {
            ThreadView::contains_trans(after_o1, after_o0, cursor.head_tok@.gen_vacated[i].seen);
        };
        ThreadView::contains_trans(after_o1, after_o0, ev0.auth.0.1@.4);
        crate::queues::sp_access::verus::multi_producer::live::fifo_order_positions(
            &shared, create_open_invariant_credit(), &er0, &sb1, 0, published_pos(ev1),
        );
        tail_read_budget_upper_bound(&shared, create_open_invariant_credit(), &floor_tok, &budget, &er1);
        assert(published_pos(ev1) == 1);
    }

    // Step 1: Consume position 0 (`g0` cannot be frozen at 0 because `g0.first == 0 < fr`), yielding `Item(x0)`.
    let pos0_ticket = {
        proof_with! { Tracked(&shared), Tracked(&cursor.head_tok), Tracked(&mut seen) }
        core.head_word().mp_read_own_head::<T, S>()
    };
    proof_decl! {
        let ghost pre_c0 = seen@;
        ThreadView::contains_trans(pre_c0, after_o1, shared.constant().base);
        ThreadView::contains_trans(pre_c0, after_o1, cursor.head_tok@.head_view);
        ThreadView::contains_trans(pre_c0, after_o1, cursor.head_tok@.gen_cover_view);
        ThreadView::contains_trans(pre_c0, after_o1, cursor.reader@.floor);
        ThreadView::contains_trans(pre_c0, after_o1, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
        mp_entry_right_monotonic(
            cursor.entry.unwrap(), cursor.gen_receipt.1@.1, shared.constant().words.head(), after_o1, pre_c0,
        );
        ThreadView::contains_trans(pre_c0, after_o1, cursor.give.unwrap()@.view);
        ThreadView::contains_trans(pre_c0, after_o1, ev0.auth.0.1@.4);
        ThreadView::contains_trans(pre_c0, after_o1, ev1.auth.0.1@.4);
        assert forall |i: usize| i < 2usize && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            pre_c0.contains(cursor.head_tok@.gen_vacated[i].seen) by {
            ThreadView::contains_trans(pre_c0, after_o1, cursor.head_tok@.gen_vacated[i].seen);
        };
    }
    let step0 = unsafe {
        proof_with! { Tracked(&shared), Tracked(&mut cursor), Tracked(Some((&ev0.auth.0, &obs))), Tracked(&mut seen) }
        core.mp_consume_slot_shared(pos0_ticket)
    };
    // Because `g0.first == 0`, `g0` can never freeze at `0`, so `step0` is unconditionally `Item(x0)` or `Crossed`?
    // Wait: if `step0` ever crossed, `g0 < g1` with `g1.first == 0`, impossible since `g0.first < fr == g1.first`!
    // Check `step0`:
    let step0 = if step0.crossed {
        proof_decl! {
            ThreadView::contains_trans(seen@, pre_c0, ev0.auth.0.1@.4);
            ThreadView::contains_trans(seen@, pre_c0, shared.constant().base);
        }
        unsafe {
            proof_with! { Tracked(&shared), Tracked(&mut cursor), Tracked(Some((&ev0.auth.0, &obs))), Tracked(&mut seen) }
            core.mp_consume_slot_shared(pos0_ticket)
        }
    } else {
        step0
    };
    let v0 = step0.item.unwrap();
    let head_ticket_2 = pos0_ticket.wrapping_add(INCREMENT);
    proof_decl! {
        assert(v0 == x0);
        assert(cursor.head_tok@.gen_consumed == 1);
        assert(head_ticket_2 & RESIZING == 0) by (bit_vector)
            requires head_ticket_2 == vstd::wrapping::i64_specs::wrapping_add(pos0_ticket, INCREMENT),
                pos0_ticket & RESIZING == 0, INCREMENT == 2, RESIZING == 1;
        exact_wrapping_credit(pos0_ticket, pos0_ticket, INCREMENT, 0, 0);
        let ghost pre_pub2 = seen@;
        let tracked hr2;
    }
    {
        proof_with! {
            Tracked(&shared), Tracked(&mut cursor.head_tok), Ghost(2int), Tracked(&mut witness), Tracked(&mut seen)
            => (Tracked(hr2), _)
        }
        core.head_word()
            .mp_publish_head_shared::<T, S>(head_ticket_2);
    }
    proof_decl! {
        let ghost post_pub2 = seen@;
        ThreadView::contains_trans(post_pub2, pre_pub2, pre_c0);
        ThreadView::contains_trans(post_pub2, pre_c0, shared.constant().base);
        ThreadView::contains_trans(post_pub2, pre_c0, ev1.auth.0.1@.4);
        ThreadView::contains_trans(post_pub2, pre_pub2, cursor.head_tok@.gen_cover_view);
        ThreadView::contains_trans(post_pub2, pre_pub2, cursor.reader@.floor);
        ThreadView::contains_trans(post_pub2, pre_pub2, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
        mp_entry_right_monotonic(
            cursor.entry.unwrap(), cursor.gen_receipt.1@.1, shared.constant().words.head(), pre_pub2, post_pub2,
        );
        ThreadView::contains_trans(post_pub2, pre_pub2, cursor.give.unwrap()@.view);
        assert forall |i: usize| i < 2usize && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            post_pub2.contains(cursor.head_tok@.gen_vacated[i].seen) by {
            ThreadView::contains_trans(post_pub2, pre_pub2, cursor.head_tok@.gen_vacated[i].seen);
        };
        obs = advance_observer_with_head(&shared, create_open_invariant_credit(), obs, hr2, seen@);
        assert(obs_floor(obs.token) == 2);
        let ghost pre_budget = budget_count(budget);
        let tracked extra = slide_cycle_floor_sole(&shared, create_open_invariant_credit(), &mut obs, &mut floor_tok, 2, seen@);
        assert(budget_count(extra) == 2 && budget_count(extra) > 0);
        budget_join(&mut budget, extra);
        assert(budget_count(budget) == pre_budget + 2);
    }

    // Step 2: Position 1 is in generation `g1 > g0` (since chunk 0 has only 2 slots, window = 2,
    // and offer 1 ran while head was 0, forcing a resize at tail = 2).
    // Calling `mp_consume_slot_shared` at `pos = 1` crosses `LINK` (`g0 -> g1`) and then consumes `x1`!
    let step1_a = unsafe {
        proof_with! { Tracked(&shared), Tracked(&mut cursor), Tracked(Some((&ev1.auth.0, &obs))), Tracked(&mut seen) }
        core.mp_consume_slot_shared(head_ticket_2)
    };
    let step1_final = if step1_a.crossed {
        proof_decl! {
            let ghost after_cross = seen@;
            ThreadView::contains_trans(after_cross, post_pub2, shared.constant().base);
            ThreadView::contains_trans(after_cross, post_pub2, ev1.auth.0.1@.4);
            ThreadView::contains_trans(after_cross, post_pub2, obs.anchor.unwrap().1@.0.observation().seen);
        }
        unsafe {
            proof_with! { Tracked(&shared), Tracked(&mut cursor), Tracked(Some((&ev1.auth.0, &obs))), Tracked(&mut seen) }
            core.mp_consume_slot_shared(head_ticket_2)
        }
    } else {
        step1_a
    };
    let v1 = step1_final.item.unwrap();
    let head_ticket_4 = head_ticket_2.wrapping_add(INCREMENT);
    proof_decl! {
        assert(v1 == x1);
        assert(cursor.head_tok@.gen_consumed == 2);
        exact_wrapping_credit(head_ticket_2, head_ticket_2, INCREMENT, 2, 2);
        let ghost pre_pub4 = seen@;
        let tracked hr4;
    }
    {
        proof_with! {
            Tracked(&shared), Tracked(&mut cursor.head_tok), Ghost(4int), Tracked(&mut witness), Tracked(&mut seen)
            => (Tracked(hr4), _)
        }
        core.head_word()
            .mp_publish_head_shared::<T, S>(head_ticket_4);
    }
    proof! {
        ThreadView::contains_trans(seen@, pre_pub4, post_pub2);
        ThreadView::contains_trans(seen@, post_pub2, shared.constant().base);
        ThreadView::contains_trans(seen@, post_pub2, obs.anchor.unwrap().1@.0.observation().seen);
        obs = advance_observer_with_head(&shared, create_open_invariant_credit(), obs, hr4, seen@);
        let tracked extra2 = slide_cycle_floor_sole(&shared, create_open_invariant_credit(), &mut obs, &mut floor_tok, 4, seen@);
        assert(budget_count(extra2) == 2 && budget_count(extra2) > 0);
        budget_join(&mut budget, extra2);
        assert(cursor.head_tok@.head_pos == 4);
        assert(floor_tok@ == 4);
    }
}

/// Helper: deterministic serial bounded offer of 1 slot when `tail < epoch`.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with Tracked(shared): Tracked<&LiveShared<T, S>>,
        Tracked(obs): Tracked<&CycleObserver>,
        Tracked(budget): Tracked<&mut CycleBudgetTok>,
        Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
        Tracked(view): Tracked<&mut ViewSeen>
        -> sent: Tracked<Published<S, Chunk<T, S>>>
    requires
        core.live_mp_ready(shared, None),
        shared.constant().words.bounded(),
        shared.constant().observer == witness_id(*old(witness)),
        shared.constant().cursor_only,
        old(witness).is_some(),
        shared.constant().observer_ready(*obs, old(view)@),
        budget_id(*old(budget)) == shared.constant().cycle.id(),
        budget_count(*old(budget)) >= INCREMENT as nat,
        ({
            let w = old(witness).unwrap()@;
            let tp = w.tails.positions()[w.tails.tip()];
            let ep = w.epochs.positions()[w.epochs.tip()];
            &&& sees_latest(w.tail, old(view)@, w.tails.tip())
            &&& w.tail.hist().value(w.tails.tip()) & RESIZING == 0
            &&& sees_latest(w.epoch, old(view)@, w.epochs.tip())
            &&& tp < ep
            &&& tp % 2 == 0
            &&& ep - tp < TICKET_PERIOD
        }),
    ensures
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(witness).is_some(),
        final(view)@.contains(old(view)@),
        shared.constant().observer_ready(*obs, final(view)@),
        budget_id(*final(budget)) == shared.constant().cycle.id(),
        budget_count(*final(budget)) == budget_count(*old(budget)) - INCREMENT as nat,
        ({
            let w0 = old(witness).unwrap()@;
            let w1 = final(witness).unwrap()@;
            let p = w0.tails.positions()[w0.tails.tip()] / 2;
            &&& w1.tails.positions()[w1.tails.tip()] == w0.tails.positions()[w0.tails.tip()] + 2
            &&& w1.tail.hist().value(w1.tails.tip()) & RESIZING == 0
            &&& w1.epochs == w0.epochs && w1.epoch == w0.epoch
            &&& w1.head == w0.head
            &&& sees_latest(w1.tail, final(view)@, w1.tails.tip())
            &&& sees_latest(w1.epoch, final(view)@, w1.epochs.tip())
            &&& observations::pub_issued(sent@.auth.0, shared.constant().pub_log)
            &&& sent@.auth.0.1@.0 == p
            &&& sent@.auth.0.1@.3 == item
            &&& sent@.auth.0.1@.4 == final(view)@
        }),
)]
fn serial_bounded_offer_one<T, S: SlotStorage<T>>(core: &Core<T, S>, item: T) {
    proof_decl! {
        let ghost start_view = view@;
        assert(INCREMENT == 2 && RESIZING == 1) by (compute);
        let tracked sample_opt;
    }
    let sampled = {
        proof_with! { Tracked(shared), Tracked(obs), Tracked(None), Tracked(&*witness), Tracked(&mut *view) => Tracked(sample_opt) }
        core.mp_sample()
    };
    let (tail, limit, chunk) = sampled.unwrap();
    proof_decl! {
        let tracked sample = sample_opt.tracked_unwrap();
        let ghost w0 = witness.unwrap()@;
        assert(sample.tail.1@.1 == w0.tails.positions()[w0.tails.tip()]);
        assert(sample.epoch.1@.1 == w0.epochs.positions()[w0.epochs.tip()]);
        assert(tail != limit) by {
            if tail == limit {
                crate::queues::verus::ticket_period::same_position_before_recurrence(
                    tail, sample.tail.1@.1, sample.epoch.1@.1,
                );
            }
        };
        w0.tail.get_timestamp_monotonic(view@, start_view);
        assert(tail & RESIZING == 0);
        assert(vstd::wrapping::i64_specs::wrapping_add(tail, INCREMENT) & RESIZING == 0) by (bit_vector)
            requires tail & RESIZING == 0, INCREMENT == 2, RESIZING == 1;
        let tracked batch_opt;
    }
    let claim = {
        proof_with! { Tracked(shared), Tracked(obs), Tracked(&mut *budget), Tracked(&mut *witness),
        Tracked(sample), Tracked(&mut *view), Ghost(start_view) => (Tracked(batch_opt), _, _, _) }
        core.mp_try_claim::<true>(tail, limit, chunk, INCREMENT)
    };
    let (claimed_chunk, claimed_tail, _count) = claim.unwrap();
    proof_decl! {
        let ghost after_claim = view@;
        let tracked batch = batch_opt.tracked_unwrap();
        let tracked sent;
    }
    let _res = unsafe {
        proof_with! { Tracked(shared), Tracked(batch), Tracked(&mut *view) => Tracked(sent) }
        core.mp_publish_offer(claimed_chunk, claimed_tail, item)
    };
    proof_decl! {
        ThreadView::contains_trans(view@, after_claim, start_view);
        ThreadView::contains_trans(view@, after_claim, shared.constant().base);
        if obs.anchor.is_some() {
            ThreadView::contains_trans(view@, after_claim, obs.anchor.unwrap().1@.0.observation().seen);
        }
        witness.unwrap()@.tail.get_timestamp_monotonic(view@, after_claim);
        witness.unwrap()@.epoch.get_timestamp_monotonic(view@, start_view);
    }
    proof_with! { |= Tracked(sent) }
    ()
}

/// Helper: deterministic serial bounded epoch renewal when `tail == epoch == head`.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with Tracked(shared): Tracked<&LiveShared<T, S>>,
        Tracked(obs): Tracked<&CycleObserver>,
        Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
        Tracked(view): Tracked<&mut ViewSeen>
    requires
        core.live_mp_ready(shared, None),
        shared.constant().words.bounded(),
        shared.constant().observer == witness_id(*old(witness)),
        shared.constant().cursor_only,
        old(witness).is_some(),
        shared.constant().observer_ready(*obs, old(view)@),
        window == shared.constant().words.window(),
        ({
            let w = old(witness).unwrap()@;
            let tp = w.tails.positions()[w.tails.tip()];
            let ep = w.epochs.positions()[w.epochs.tip()];
            let hp = w.head.positions()[w.head.tip()];
            &&& sees_latest(w.tail, old(view)@, w.tails.tip())
            &&& w.tail.hist().value(w.tails.tip()) & RESIZING == 0
            &&& sees_latest(w.epoch, old(view)@, w.epochs.tip())
            &&& sees_latest(w.head.word(), old(view)@, w.head.tip())
            &&& tp == ep && hp == tp
        }),
    ensures
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(witness).is_some(),
        final(view)@.contains(old(view)@),
        shared.constant().observer_ready(*obs, final(view)@),
        ({
            let w0 = old(witness).unwrap()@;
            let w1 = final(witness).unwrap()@;
            &&& w1.tails == w0.tails && w1.tail == w0.tail
            &&& w1.head == w0.head
            &&& w1.epochs.positions()[w1.epochs.tip()] == w0.head.positions()[w0.head.tip()] + shared.constant().words.window()
            &&& sees_latest(w1.tail, final(view)@, w1.tails.tip())
            &&& sees_latest(w1.epoch, final(view)@, w1.epochs.tip())
        }),
)]
fn serial_bounded_renew_epoch<T, S: SlotStorage<T>>(core: &Core<T, S>, window: i64) {
    proof_decl! {
        let ghost start_view = view@;
        let tracked sample_opt;
        let tracked head_read;
    }
    let sampled = {
        proof_with! { Tracked(shared), Tracked(obs), Tracked(None), Tracked(&*witness), Tracked(&mut *view) => Tracked(sample_opt) }
        core.mp_sample()
    };
    let (tail, epoch, _chunk) = sampled.unwrap();
    let head = {
        proof_with! { Tracked(shared), Tracked(obs), Tracked(&*witness), Tracked(&mut *view) => Tracked(head_read) }
        core.head_word().mp_read_head::<T, S>()
    };
    proof_decl! {
        let tracked sample = sample_opt.tracked_unwrap();
        let ghost w0 = witness.unwrap()@;
        assert(sample.tail.1@.1 == w0.tails.positions()[w0.tails.tip()]);
        assert(sample.epoch.1@.1 == w0.epochs.positions()[w0.epochs.tip()]);
        assert(head_read.1@.1 == w0.head.positions()[w0.head.tip()]);
        crate::queues::verus::sp_credit::one_ticket_per_position(tail, epoch, sample.tail.1@.1);
        crate::queues::verus::sp_credit::one_ticket_per_position(tail, head, sample.tail.1@.1);
        assert(tail == epoch && tail == head);
        assert(crate::queues::verus::ticket_period::unsigned_ticket_distance(epoch, head) == 0u64) by {
            assert((epoch as u64).wrapping_sub(head as u64) == 0u64) by (bit_vector)
                requires epoch == head;
        };
        w0.epoch.get_timestamp_monotonic(view@, start_view);
        let tracked _renewed;
    }
    let (_next, res) = {
        proof_with! { Tracked(shared), Tracked(obs), Tracked(&mut *witness),
        Tracked(&sample), Tracked(&head_read), Tracked(&mut *view) => (Tracked(_renewed), _) }
        core.epoch_word()
            .mp_renew_shared::<T, S>(epoch, head, window)
    };
    proof! {
        assert(res.is_ok());
        witness.unwrap()@.tail.get_timestamp_monotonic(view@, start_view);
    }
}

/// Bounded `LiveShared` end-to-end proof from `start_live_bounded` (`capacity = 2`, `slots = 4`, `window = 4`):
/// offers items 0..1, consumes and publishes `head > 0`, slides `cycle_floor` with exact replenishment
/// `extra.count() == 2 > 0`, joins `extra` into `budget`, renews `epoch` across multiple windows,
/// wraps the stationary 4-slot ring into its second round (`position = 4 == slots`, `life.end = 5 > slots`),
/// and consumes the round-2 item back out.
#[verus_verify(spinoff_prover)]
fn bounded_live_second_round_ring_wrap_and_positive_floor_slide<T, S: LiveConsume<T>>(
    x0: T,
    x1: T,
    x2: T,
    x3: T,
    x4: T,
) {
    proof_decl! {
        assert(3 < MAX_SIZE) by (compute);
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        lemma_pow2_unfold(2);
        assert(pow2(2) == 4);
        assert(rounded_slots(3) == 4) by {
            let width = (64 - vstd::std_specs::bits::u64_leading_zeros(2u64)) as u32;
            crate::queues::verus::queue_utils::rounding_exponent(2u64, width);
            if width > 2 {
                if width - 1 > 2 {
                    vstd::arithmetic::power2::lemma_pow2_strictly_increases(2, (width - 1) as nat);
                }
                assert(false);
            }
            assert(width == 2);
        };
        let tracked bounded_start;
    }
    let raw_core = {
        proof_with! { Ghost(false) => (_, _, _, _, Tracked(bounded_start), _, _) }
        Core::<T, S>::bounded(2, false, false)
    };
    let core_ref = &raw_core;
    proof_decl! {
        let ghost core = *core_ref;
        let tracked (
            first_slots,
            (tail, epoch, Ghost(words), progress, epochs),
            ledger, head, entry, mut seen,
        ) = core.start_bounded_mp(2, bounded_start);
        core.first_slot_custody(first_slots);
        let tracked (binding, slots_init) = first_slots;
        let ghost original = core.bounded_lease();
        let ghost pre_life = seen@;
        assert(INCREMENT == 2 && RESIZING == 1) by (compute);
        assert(0i64 & RESIZING == 0) by (compute);
        producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, pre_life);
        let tracked vac_seen = S::vacancy_seen(&slots_init);
        let tracked mut seen = seen.join(vac_seen);
        let ghost post_vac = seen@;
        S::initial_vacancies(original.chunk_value().slot_values(), slots_init);
        let tracked (life, consumer_share, reader, Ghost(key)) =
            S::begin_vacant_life::<LiveLease<T, S>>(
                original.chunk_value().slot_values(), slots_init, (None, Ghost(original)), 0, &mut seen,
            );
        ThreadView::contains_trans(seen@, post_vac, pre_life);
        ThreadView::contains_trans(seen@, pre_life, ledger.base());
        ThreadView::contains_trans(seen@, pre_life, original.initialized_at());
        ThreadView::contains_trans(seen@, pre_life, tail.hist().thread_view(progress.tip()));
        ThreadView::contains_trans(seen@, pre_life, head.word().hist().thread_view(head.tip()));
        tail.get_timestamp_monotonic(seen@, pre_life);
        epoch.get_timestamp_monotonic(seen@, pre_life);
        head.word().get_timestamp_monotonic(seen@, pre_life);
        core.bounded_tail_word().get_timestamp_monotonic(seen@, pre_life);
        assert forall |i: usize| i < 4usize && #[trigger] life.vacated.contains_key(i) implies
            seen@.contains(life.vacated[i].seen) by {
            life.slot_words(i);
        };
        let ghost g0 = core.bounded_tail_stamp();
        let tracked (shared, mut budget, mut obs, mut floor_tok, consumer_tok, first_gen_rcpt, mut witness) =
            start_live_bounded(
                words, core.tail_chunk_loc(), 4, g0, binding@.pointer(),
                original.chunk_value().slot_values(), core.bounded_tail_word(),
                200, 100, true, true,
                tail, progress, epoch, epochs, head, ledger,
                key, (None, Ghost(original)), consumer_share.id(), life, seen,
            );
        let tracked mut cursor = ConsumerCursor {
            expected: None, vacancy: None,
            head_tok: consumer_tok,
            share: Some(consumer_share),
            reader,
            entry: None,
            give: None,
            head_chunk: None,
            gen_receipt: first_gen_rcpt,
        };
        let tracked ev0;
        let tracked ev1;
        let tracked ev2;
        let tracked ev3;
        let tracked ev4;
        let tracked hr0;
        let tracked hr1;
        let tracked hr2;
        let tracked hr3;
        let tracked hr4;
    }
    // Round 1, slots 0 and 1 (tail: 0 -> 2 -> 4, epoch = 4).
    {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness), Tracked(&mut seen) => Tracked(ev0) }
        serial_bounded_offer_one(core_ref, x0);
    }
    {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness), Tracked(&mut seen) => Tracked(ev1) }
        serial_bounded_offer_one(core_ref, x1);
    }
    // Consume slot 0 -> head_pos = 2 > 0, slide floor 0 -> 2 (`extra.count() == 2 > 0`), join budget!
    proof! {
        let ghost v = seen@;
        ThreadView::contains_trans(v, ev0.auth.0.1@.4, shared.constant().base);
        ThreadView::contains_trans(v, ev0.auth.0.1@.4, cursor.head_tok@.head_view);
        ThreadView::contains_trans(v, ev0.auth.0.1@.4, cursor.head_tok@.gen_cover_view);
        ThreadView::contains_trans(v, ev0.auth.0.1@.4, cursor.reader@.floor);
        ThreadView::contains_trans(v, ev0.auth.0.1@.4, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
        assert forall |i: usize| i < 4usize && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            v.contains(cursor.head_tok@.gen_vacated[i].seen) by {
            ThreadView::contains_trans(v, ev0.auth.0.1@.4, cursor.head_tok@.gen_vacated[i].seen);
        };
    }
    let c0 = {
        proof_with! { Tracked(&shared), Tracked(&mut cursor), Tracked(&ev0.auth.0), Tracked(&obs), Tracked(&mut witness), Tracked(&mut seen) => Tracked(hr0) }
        consume_hinted_and_publish_head(core_ref)
    };
    proof! {
        assert(c0 == x0);
        assert(cursor.head_tok@.head_pos == 2);
        obs = advance_observer_with_head(&shared, create_open_invariant_credit(), obs, hr0, seen@);
        assert(obs_floor(obs.token) == 2);
        let ghost b_before = budget_count(budget);
        let tracked extra = slide_cycle_floor_sole(&shared, create_open_invariant_credit(), &mut obs, &mut floor_tok, 2, seen@);
        assert(budget_count(extra) == 2 && budget_count(extra) > 0);
        budget_join(&mut budget, extra);
        assert(budget_count(budget) == b_before + 2);
        ThreadView::contains_trans(seen@, hr0.1@.0.observation().seen, ev1.auth.0.1@.4);
    }
    // Consume slot 1 -> head_pos = 4, then renew epoch 4 -> 8!
    let c1 = {
        proof_with! { Tracked(&shared), Tracked(&mut cursor), Tracked(&ev1.auth.0), Tracked(&obs), Tracked(&mut witness), Tracked(&mut seen) => Tracked(hr1) }
        consume_hinted_and_publish_head(core_ref)
    };
    proof! {
        assert(c1 == x1);
        assert(cursor.head_tok@.head_pos == 4);
        witness.unwrap()@.tail.get_timestamp_monotonic(seen@, ev1.auth.0.1@.4);
        witness.unwrap()@.epoch.get_timestamp_monotonic(seen@, ev1.auth.0.1@.4);
    }
    {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut witness), Tracked(&mut seen) }
        serial_bounded_renew_epoch(core_ref, 4i64);
    }
    // Round 1, slots 2 and 3 (tail: 4 -> 6 -> 8, epoch = 8).
    {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness), Tracked(&mut seen) => Tracked(ev2) }
        serial_bounded_offer_one(core_ref, x2);
    }
    {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness), Tracked(&mut seen) => Tracked(ev3) }
        serial_bounded_offer_one(core_ref, x3);
    }
    // Consume slots 2 and 3 -> head_pos = 8, renew epoch 8 -> 12!
    proof! {
        let ghost v = seen@;
        ThreadView::contains_trans(v, ev2.auth.0.1@.4, hr1.1@.0.observation().seen);
        ThreadView::contains_trans(v, hr1.1@.0.observation().seen, cursor.head_tok@.head_view);
        ThreadView::contains_trans(v, hr1.1@.0.observation().seen, cursor.head_tok@.gen_cover_view);
        ThreadView::contains_trans(v, hr1.1@.0.observation().seen, cursor.reader@.floor);
        ThreadView::contains_trans(v, hr1.1@.0.observation().seen, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
        assert forall |i: usize| i < 4usize && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            v.contains(cursor.head_tok@.gen_vacated[i].seen) by {
            ThreadView::contains_trans(v, hr1.1@.0.observation().seen, cursor.head_tok@.gen_vacated[i].seen);
        };
    }
    let c2 = {
        proof_with! { Tracked(&shared), Tracked(&mut cursor), Tracked(&ev2.auth.0), Tracked(&obs), Tracked(&mut witness), Tracked(&mut seen) => Tracked(hr2) }
        consume_hinted_and_publish_head(core_ref)
    };
    proof! {
        assert(c2 == x2);
        ThreadView::contains_trans(seen@, hr2.1@.0.observation().seen, ev3.auth.0.1@.4);
    }
    let c3 = {
        proof_with! { Tracked(&shared), Tracked(&mut cursor), Tracked(&ev3.auth.0), Tracked(&obs), Tracked(&mut witness), Tracked(&mut seen) => Tracked(hr3) }
        consume_hinted_and_publish_head(core_ref)
    };
    proof! {
        assert(c3 == x3);
        assert(cursor.head_tok@.head_pos == 8);
        witness.unwrap()@.tail.get_timestamp_monotonic(seen@, ev3.auth.0.1@.4);
        witness.unwrap()@.epoch.get_timestamp_monotonic(seen@, ev3.auth.0.1@.4);
    }
    {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut witness), Tracked(&mut seen) }
        serial_bounded_renew_epoch(core_ref, 4i64);
    }
    // Round 2, slot 0 (`position = 4 >= 4 == slots`, `tails[tip] = 10`, wrapping the 4-slot ring!).
    {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness), Tracked(&mut seen) => Tracked(ev4) }
        serial_bounded_offer_one(core_ref, x4);
    }
    proof! {
        assert(ev4.auth.0.1@.0 == 4);
        assert(witness.unwrap()@.tails.positions()[witness.unwrap()@.tails.tip()] == 10);
        let ghost v = seen@;
        ThreadView::contains_trans(v, hr3.1@.0.observation().seen, cursor.head_tok@.head_view);
        ThreadView::contains_trans(v, hr3.1@.0.observation().seen, cursor.head_tok@.gen_cover_view);
        ThreadView::contains_trans(v, hr3.1@.0.observation().seen, cursor.reader@.floor);
        ThreadView::contains_trans(v, hr3.1@.0.observation().seen, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
        assert forall |i: usize| i < 4usize && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            v.contains(cursor.head_tok@.gen_vacated[i].seen) by {
            ThreadView::contains_trans(v, hr3.1@.0.observation().seen, cursor.head_tok@.gen_vacated[i].seen);
        };
    }
    let c4 = {
        proof_with! { Tracked(&shared), Tracked(&mut cursor), Tracked(&ev4.auth.0), Tracked(&obs), Tracked(&mut witness), Tracked(&mut seen) => Tracked(hr4) }
        consume_hinted_and_publish_head(core_ref)
    };
    proof! {
        assert(c4 == x4);
        assert(cursor.head_tok@.gen_consumed == 5);
        assert(cursor.head_tok@.head_pos == 10);
        obs = advance_observer_with_head(&shared, create_open_invariant_credit(), obs, hr4, seen@);
        let tracked extra2 = slide_cycle_floor_sole(&shared, create_open_invariant_credit(), &mut obs, &mut floor_tok, 10, seen@);
        assert(budget_count(extra2) == 8 && budget_count(extra2) > 0);
        budget_join(&mut budget, extra2);
    }
}
