// verus: proven
//! A winning reservation holds the chunk of the generation it sampled, and a stale sampler
//! cannot win once another producer has moved the tail.

mod mp_live;

use crate::collections::vec_support::allocated_capacity;
use crate::queues::chunk::bounded_mp_types::QueueRead;
use crate::queues::chunk::empty_slots::tagged_initialized_is_vacant;
use crate::queues::chunk::raw_owner::DetachedChunk;
use crate::queues::chunk::returned::{Payload, publication_id, stored};
use crate::queues::chunk::{Chunk, SlotStorage, TaggedSlot};
use crate::queues::core::Core;
use crate::queues::queue_utils::{
    INCREMENT, MAX_SIZE, RESIZING, mp_fill_wanted, rounded_power_of_two,
};
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    budget_count, budget_id, budget_split,
};
use crate::queues::sp_access::verus::multi_producer::live::{
    LiveBatch, LiveShared, enter_peer_observer, start_live_growing,
};
use crate::queues::sp_access::verus::producer_state_valid;
use crate::queues::vec_prefix::VecPrefixDrain;
use crate::queues::verus::growing_physical::shares::remaining;
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents, sees_latest};
use crate::queues::{MpmcQueue, Multi};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify(spinoff_prover)]
fn a_cloned_bounded_consumer_can_clear_the_shared_pair() {
    proof! {
        Multi::permits_shared_ownership();
        assert(4 < MAX_SIZE) by (compute);
    }
    let (consumer, _producer, _access, _fresh) = {
        proof_with! { Ghost(false) => _ }
        MpmcQueue::<u64>::bounded_mp_pair(4, verus_exec_expr!(Ghost(1int)))
    };
    let alias = consumer.clone();
    proof_decl! {
        assert(consumer.shared_handle() && alias == consumer);
        assert(alias.permits_shared(None));
        let tracked receipt;
    }
    let cleared = {
        proof_with! { Tracked(None), Tracked(None), Tracked(None), Tracked(None) => (_, Tracked(receipt), _) }
        alias.clear()
    };
    proof! {
        receipt.expose(&alias, cleared);
        if !cleared {
            assert(receipt.refused_queue() == Some(alias.queue_id()));
            assert(!receipt.releases().contains_key(0usize));
            assert(!receipt.batches().contains_key(0usize));
        }
    }
}

/// The first consumer pauses after the claim, before reading the slot.
/// Its clone must lose and the release leaves the publication for the next clear.
#[verus_verify(spinoff_prover)]
fn a_busy_clear_leaves_the_visible_item_for_the_next_consumer() {
    proof_decl! {
        crate::queues::Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        assert(1 < MAX_SIZE) by (compute);
        let tracked mut view;
        let tracked initial;
        let tracked offered;
    }
    let (_queue, mut producer, consumer) = {
        proof_with! { Ghost(true) => (Tracked(view), _, _, Tracked(initial)) }
        crate::queues::SpmcQueue::<u64>::bounded_with_handles(1)
    };
    let alias = consumer.clone();
    let ok = {
        proof_with! { Tracked(&mut view) => Tracked(offered) }
        producer.offer(23u64)
    };
    proof_decl! {
        assert(ok.is_ok());
        assert(alias == consumer);
        let ghost published = view@;
        let tracked enq = offered.tracked_unwrap();
    }
    let taken = verus_exec_expr! {
        consumer.try_take_claim(Tracked(None), Tracked(view), Tracked(initial), Tracked(None))
    };
    proof_decl! {
        let tracked (acquired, Tracked(owner), _, Tracked(pass_in)) = taken;
        let tracked mut pass = pass_in;
        assert(acquired);
        let tracked right = owner.tracked_unwrap();
        let tracked loan = pass.tracked_borrow();
        consumer.expose_consumption(Some(loan));
        assert(alias.permits_shared(Some(loan)));
        let tracked refused;
    }
    let during = {
        proof_with! {
            Tracked(Some(loan)), Tracked(None), Tracked(None), Tracked(Some(&right.0))
                => (_, Tracked(refused), _)
        }
        alias.clear()
    };
    proof_decl! {
        assert(!during);
        refused.expose(&alias, during);
        assert(refused.refused_queue() == Some(consumer.queue_id()));
        assert(!refused.batches().contains_key(0usize));
        assert(!refused.releases().contains_key(0usize));
        let tracked mut released_at = right.1;
        let ghost acquired_at = right.1@;
    }
    let release = verus_exec_expr! {
        consumer.release_claim_right(Tracked(right), Tracked(&mut released_at), Tracked(&mut pass))
    };
    proof_decl! {
        let tracked released = release.get();
        assert(released.spsc_progress().unwrap().0 == 0);
        let tracked idle = crate::queues::consumer_claim::McIdle::after_release(
            pass.tracked_unwrap(), released_at, released,
        );
        consumer.expose_consumption(None);
        assert(alias.reserved_consumption(idle));
        let ghost start = released_at@;
        ThreadView::contains_trans(start, acquired_at, published);
        let tracked receipt;
        let tracked next;
    }
    let after = {
        proof_with! {
            Tracked(None), Tracked(Some((idle, released_at))), Tracked(None), Tracked(None)
                => (_, Tracked(receipt), Tracked(next))
        }
        alias.clear()
    };
    proof! {
        assert(after);
        receipt.expose(&alias, after);
        let tracked prefix = receipt.batch(0usize);
        assert(prefix.start == 0);
        ThreadView::contains_trans(prefix.before, start, published);
        prefix.cleared_visible_range(&alias, &producer, published, create_open_invariant_credit());
        assert(prefix.count == 1 && prefix.end == 1);
        let tracked item = prefix.single.tracked_borrow(0);
        item.agrees_with(&enq);
        assert(prefix.items[0] == 23u64 && prefix.after.contains(enq.published_view()));
        assert(next.unwrap().0.published() == 1);
    }
}

#[verus_verify(spinoff_prover)]
fn a_reserved_bounded_poll_reaches_the_vacant_front() {
    proof! {
        Multi::permits_shared_ownership();
        assert(4 < MAX_SIZE) by (compute);
    }
    proof_decl! { let tracked idle; }
    let (consumer, _producer, access, fresh) = {
        proof_with! { Ghost(true) => Tracked(idle) }
        MpmcQueue::<u64>::bounded_mp_pair(4, verus_exec_expr!(Ghost(1int)))
    };
    proof_decl! { let tracked mut current = ViewSeen::new(); }
    let result = verus_exec_expr! {
        consumer.poll_bounded_tagged(
            Tracked(access.borrow().borrow()), Tracked(QueueRead::Fresh(fresh.borrow())),
            Tracked(None), Tracked(&mut current), Tracked(idle),
        )
    };
    proof! {
        let tracked (item, Ghost(observed), Tracked(owned), Ghost(empty), Tracked(next)) = result;
        assert(item.is_none() && owned.is_none());
        assert(observed.is_some() && empty.is_some());
        assert(observed.unwrap().entered.head == 0);
        assert(empty.unwrap().position == 0);
        access.borrow().borrow().expose_key();
        access@@.expose_front_index(0);
        access@@.key().life_key.index_is_mod(0);
        assert(empty.unwrap().slot_index == 0);
        assert(access@@.witnesses_empty_front(empty.unwrap(), observed.unwrap().stopped));
        assert(next.is_some() && next.unwrap().published() == 0);
        assert(consumer.reserved_consumption(next.unwrap()));
    }
}

#[verus_verify]
fn a_winning_reservation_borrows_the_sampled_generations_chunk(serial: bool, fill: bool) {
    proof_decl! {
        crate::queues::verus::chunk_reuse::capacity_limit();
        let tracked start;
    }
    let raw_core = {
        proof_with! { Ghost(true), Ghost(false), Ghost(false), Ghost(false) => (_, _, _, _, _, _, Tracked(start), _, _, _) }
        Core::<u64, TaggedSlot<u64>>::new_growing(2, 0, false, false)
    };
    let core = &raw_core;
    let peer = &raw_core;
    proof_decl! {
        let tracked detached = start.detached.tracked_unwrap();
        let tracked first = detached.slots;
        let tracked cursors = detached.owner;
        let tracked permissions = detached.words;
        let tracked recycler = detached.recycler;
        let ghost config = core.configuration();
        core.first_slot_custody(first);
        let ghost initial = permissions.snapshot().0.positions();
        let tracked ((tail, epoch, Ghost(words), progress, epochs),
            (lease, _head_chunk, chunk_word, successor, Ghost(successor_stamp)), ledger, head, _entry, seen) =
            core.start_mp(first, permissions, cursors);
        let tracked (ring, take, _give, recycler_seen) = recycler;
        let tracked (Ghost(binding), slots) = first;
        let ghost original = lease;
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        assert(config.credit_window() == 2);
        assert(INCREMENT == 2) by (compute);
        assert(RESIZING == 1) by (compute);
        assert(0i64 & RESIZING == 0) by (compute);
        assert(2i64 & RESIZING == 0) by (compute);
        producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, seen@);
        let tracked mut seen = seen.join(slots.1).join(recycler_seen);
        let ghost pre_life_view = seen@;
        tagged_initialized_is_vacant(original.chunk_value().slot_values(), slots);
        let tracked (life, consumer, _reader, Ghost(key)) =
            TaggedSlot::<u64>::begin_vacant_life::<(Option<crate::queues::chunk::raw_owner::ChunkLease<u64, TaggedSlot<u64>>>, Ghost<crate::queues::chunk::raw_owner::ChunkLease<u64, TaggedSlot<u64>>>)>(
                original.chunk_value().slot_values(), slots, (Some(lease), Ghost(original)), 0, &mut seen,
            );
        ThreadView::contains_trans(seen@, pre_life_view, ledger.base());
        ThreadView::contains_trans(seen@, pre_life_view, take@.view);
        ThreadView::contains_trans(seen@, pre_life_view, tail.hist().thread_view(initial.tail_stamp));
        ThreadView::contains_trans(seen@, pre_life_view, head.word().hist().thread_view(head.tip()));
        tail.get_timestamp_monotonic(seen@, ledger.base());
        epoch.get_timestamp_monotonic(seen@, ledger.base());
        head.word().get_timestamp_monotonic(seen@, ledger.base());
        chunk_word.get_timestamp_monotonic(seen@, ledger.base());
        successor.get_timestamp_monotonic(seen@, ledger.base());
        let ghost generation = ledger.generation_at(initial.tail_stamp);
        let tracked (shared, mut budget, obs, _floor_tok, _consumer_tok, _first_gen_rcpt, mut witness) = start_live_growing(
            words, core.tail_chunk_loc(), 2, generation, binding.pointer(),
            original.chunk_value().slot_values(), ring@, 200, 100, serial, serial,
            tail, progress, epoch, epochs, head, chunk_word, ledger, take,
            successor, successor_stamp, key, (Some(original), Ghost(original)), consumer.id(), life, seen,
        );
        let tracked (obs, peer_obs) = enter_peer_observer(&shared, create_open_invariant_credit(), obs, seen@);
        let tracked mut peer_budget = budget_split(&mut budget, 100);
        let tracked mut stale_seen = seen;
        let tracked left;
        let tracked right_sample;
        assert(0i64 & RESIZING == 0) by (compute);
        if serial {
            assert(witness.unwrap()@.tail == tail);
            assert(sees_latest(tail, seen@, initial.tail_stamp));
            assert(sees_latest(tail, stale_seen@, initial.tail_stamp));
        }
    }
    let first_read = {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(None), Tracked(&witness), Tracked(&mut seen) => Tracked(left) }
        core.mp_sample()
    };
    let other_read = {
        proof_with! { Tracked(&shared), Tracked(&peer_obs), Tracked(None), Tracked(&witness), Tracked(&mut stale_seen) => Tracked(right_sample) }
        peer.mp_sample()
    };
    let (Some((first, initial_limit, sampled)), Some((other_first, other_limit, other_pointer))) =
        (first_read, other_read)
    else {
        proof! { assert(!serial); }
        return;
    };
    proof_decl! {
        let tracked left = left.tracked_unwrap();
        let tracked right_sample = right_sample.tracked_unwrap();
        if serial {
            assert(initial_limit == 2 && other_limit == 2);
            assert(other_pointer == sampled);
            assert(left.tail.1@.0.observation().stamp == initial.tail_stamp);
            assert(right_sample.tail.1@.0.observation().stamp == initial.tail_stamp);
            assert(first == 0 && other_first == 0);
        }
    }
    if first == initial_limit || other_first == other_limit {
        proof! { assert(!serial); }
        return;
    }
    proof_decl! {
        let tracked reservation;
        let ghost claim_event;
    }
    let mut input = verus_exec_expr! { vec![41u64, 41u64, 43u64] };
    let mut drain = VecPrefixDrain::new(&mut input);
    let wanted = mp_fill_wanted(drain.remaining());
    proof_decl! {
        let ghost claim_start = seen@;
    }
    let claim = if fill {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness),
        Tracked(left), Tracked(&mut seen), Ghost(claim_start) => (Tracked(reservation), _, _, Ghost(claim_event)) }
        core.mp_try_claim::<false>(first, initial_limit, sampled, wanted)
    } else {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness),
        Tracked(left), Tracked(&mut seen), Ghost(claim_start) => (Tracked(reservation), _, _, Ghost(claim_event)) }
        core.mp_try_claim::<true>(first, initial_limit, sampled, INCREMENT)
    };
    if !serial && claim.is_none() {
        proof! { assert(witness.is_none() && reservation.is_none()); }
        return;
    }
    let (claimed_pointer, claimed_ticket, claimed_count) = claim.unwrap();
    let reserved_items = {
        proof_with! { Ghost(3usize) }
        crate::queues::queue_utils::mp_fill_count(claimed_count)
    };
    proof_decl! {
        let tracked batch = reservation.tracked_unwrap();
        let ghost p0 = batch.0.interval().2 / 2;
        assert(batch.4.contains_key(p0));
        let ghost mark0 = batch.4[p0].0.right().mark.id();
        let tracked rejected;
    }
    proof_decl! {
        let ghost stale_start = stale_seen@;
    }
    // The peer tries the original ticket while the winner still holds the cell.
    let stale = {
        proof_with! { Tracked(&shared), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut witness),
        Tracked(right_sample), Tracked(&mut stale_seen), Ghost(stale_start) => (Tracked(rejected), _, _, _) }
        peer.mp_try_claim::<false>(other_first, other_limit, other_pointer, wanted)
    };
    if !serial {
        if stale.is_some() {
            proof! {
                let tracked (_, _, _, _, mut grants) = batch;
                let tracked (grant, _, _) = grants.tracked_remove(p0);
                let tracked (_, mut share) = grant.into_parts();
                let tracked other_batch = rejected.tracked_unwrap();
                let ghost q0 = other_batch.0.interval().2 / 2;
                if p0 == 0 && q0 == 0 && batch.2@.share_id == consumer.id() && other_batch.2@.share_id == consumer.id() {
                    let tracked (_, _, _, _, mut other_grants) = other_batch;
                    assert(other_grants.contains_key(q0));
                    assert(batch.2@.key.index(0) == 0 && other_batch.2@.key.index(0) == 0);
                    let tracked (other_grant, _, _) = other_grants.tracked_remove(q0);
                    let tracked (_, duplicate) = other_grant.into_parts();
                    reveal_with_fuel(remaining, 3);
                    share.combine(duplicate);
                    consumer.bounded();
                    share.bounded_with(&consumer);
                    assert(false);
                }
            }
            return;
        }
        proof_decl! {
            assert(witness.is_none() && stale.is_none() && rejected.is_none());
            assert(core.ring_layout().slots() == pow2(1));
        }
        if fill && reserved_items <= 3 {
            proof_decl! { let tracked receipts; }
            // SAFETY: The winning interval fits the vector and owns each reserved slot.
            unsafe {
                proof_with! { Tracked(&shared), Tracked(batch), Tracked(&mut seen) => Tracked(receipts) }
                core.mp_publish_batch(claimed_pointer, claimed_ticket, &mut drain, reserved_items);
            }
            proof! {
                assert(receipts.contains_key(0));
                assert(publication_id(receipts[0]) == (batch.0, batch.1@, 0int));
                assert(stored(receipts[0], p0) == (mark0, 41u64));
            }
            let _taken = drain.taken();
            drain.close();
            return;
        }
        if !fill {
            proof_decl! { let tracked sent; }
            // SAFETY: Only the successful reservation owns this slot, including through the Release.
            let result = unsafe {
                proof_with! { Tracked(&shared), Tracked(batch), Tracked(&mut seen) => Tracked(sent) }
                core.mp_publish_offer(claimed_pointer, claimed_ticket, 41u64)
            };
            proof! {
                assert(result == Ok::<(), u64>(()));
                assert(publication_id(sent) == (batch.0, batch.1@, 0int));
                assert(stored(sent, p0) == (mark0, 41u64));
            }
        }
        return;
    }
    // Serial path: peer resizes to a fresh generation while winner stays paused on generation 0,
    // then the paused winner still publishes into its original generation-0 slot.
    proof_decl! {
        assert(stale.is_none() && rejected.is_none());
        assert(reserved_items == 1 && claimed_ticket == 0 && claimed_count == INCREMENT);
        assert(p0 == 0);
        assert(2i64 & RESIZING == 0) by (compute);
        let tracked mut resize_seen = seen;
        assert(sees_latest(witness.unwrap()@.tail, resize_seen@, witness.unwrap()@.tails.tip()));
        let tracked exhausted_sample;
        let tracked head_read;
    }
    let exhausted_read = {
        proof_with! { Tracked(&shared), Tracked(&peer_obs), Tracked(None), Tracked(&witness), Tracked(&mut resize_seen) => Tracked(exhausted_sample) }
        peer.mp_sample()
    };
    let (current, exhausted, old_pointer) = exhausted_read.unwrap();
    let _head_val = {
        proof_with! { Tracked(&shared), Tracked(&peer_obs), Tracked(&witness), Tracked(&mut resize_seen) => Tracked(head_read) }
        peer.head_word().mp_read_head::<u64, TaggedSlot<u64>>()
    };
    proof_decl! {
        let tracked sample = exhausted_sample.tracked_unwrap();
        assert(current == 2 && exhausted == 2 && old_pointer == sampled);
        let tracked custody_opt;
        let ghost freeze_ev;
        let ghost freeze_start = resize_seen@;
    }
    let freeze = {
        proof_with! { Tracked(&shared), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut witness),
        Tracked(sample), Tracked(head_read), Tracked(&mut resize_seen), Ghost(freeze_start), Ghost(config)
        => (Tracked(custody_opt), Ghost(freeze_ev)) }
        peer.tail_word()
            .mp_freeze_shared::<u64, TaggedSlot<u64>>(current)
    };
    proof_decl! {
        assert(freeze == Ok(2i64));
        let tracked mut custody = custody_opt.tracked_unwrap();
        let tracked next_ready;
        let tracked next_lease;
        let ghost wrote;
    }
    let next_chunk = {
        proof_with! { => (_, _, _, _, _, _) }
        Chunk::<u64>::new(2)
    };
    let next_owner = {
        proof_with! { => Tracked(next_ready) }
        DetachedChunk::from_box(next_chunk)
    };
    let next_ptr = {
        proof_with! { => Tracked(next_lease) }
        next_owner.into_raw_parts()
    };
    proof_decl! {
        let ghost pre_join = resize_seen@;
        let tracked mut resize_seen = resize_seen.join(next_ready);
        ThreadView::contains_trans(resize_seen@, next_ready@, next_lease.initialized_at());
        ThreadView::contains_trans(resize_seen@, pre_join, shared.constant().base);
        ThreadView::contains_trans(resize_seen@, pre_join, custody.claim.freeze().store_message_view);
    }
    {
        proof_with! { Tracked(&shared), Tracked(&mut custody.phase), Tracked(&next_lease), Tracked(&custody.claim),
        Tracked(&mut witness), Tracked(&mut resize_seen) => Ghost(wrote) }
        peer.producer_cursor().mp_write_chunk(next_ptr);
    }
    proof_decl! {
        let tracked paused_sent;
    }
    // Paused winner STILL publishes into generation 0 (position 0, ticket 0) AFTER the tail
    // chunk pointer has already moved to `next_ptr` while the tail is frozen!
    // SAFETY: `LiveShared` retains prior generations so paused winners publish safely.
    let r0 = unsafe {
        proof_with! { Tracked(&shared), Tracked(batch), Tracked(&mut seen) => Tracked(paused_sent) }
        core.mp_publish_offer(claimed_pointer, claimed_ticket, 37u64)
    };
    proof! {
        assert(r0 == Ok::<(), u64>(()));
        assert(publication_id(paused_sent) == (batch.0, batch.1@, 0int));
        assert(stored(paused_sent, 0) == (mark0, 37u64));
    }
}

#[verus_verify(spinoff_prover)]
fn a_multi_entry_batch_publishes_each_reserved_occurrence_and_restores_the_suffix(split: bool) {
    proof_decl! {
        crate::queues::verus::chunk_reuse::capacity_limit();
        let tracked start;
    }
    let raw_core = {
        proof_with! { Ghost(true), Ghost(false), Ghost(false), Ghost(false) => (_, _, _, _, _, _, Tracked(start), _, _, _) }
        Core::<u64, TaggedSlot<u64>>::new_growing(4, 0, false, false)
    };
    let core = &raw_core;
    let peer = &raw_core;
    proof_decl! {
        let tracked detached = start.detached.tracked_unwrap();
        let tracked first = detached.slots;
        let tracked cursors = detached.owner;
        let tracked permissions = detached.words;
        let tracked recycler = detached.recycler;
        let ghost config = core.configuration();
        core.first_slot_custody(first);
        let ghost initial = permissions.snapshot().0.positions();
        let tracked ((tail, epoch, Ghost(words), progress, epochs),
            (lease, _head_chunk, chunk_word, successor, Ghost(successor_stamp)),
            ledger, head, _entry, seen) = core.start_mp(first, permissions, cursors);
        let tracked (ring, take, _give, recycler_seen) = recycler;
        let tracked (Ghost(binding), slots) = first;
        let ghost original = lease;
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        lemma_pow2_unfold(2);
        assert(pow2(2) == 4);
        rounded_power_of_two(4, 2);
        assert(config.credit_window() == 6);
        assert(INCREMENT == 2) by (compute);
        assert(RESIZING == 1) by (compute);
        assert(0i64 & RESIZING == 0) by (compute);
        assert(4i64 & RESIZING == 0) by (compute);
        assert(6i64 & RESIZING == 0) by (compute);
        producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, seen@);
        let tracked mut seen = seen.join(slots.1).join(recycler_seen);
        let ghost pre_life_view = seen@;
        tagged_initialized_is_vacant(original.chunk_value().slot_values(), slots);
        let tracked (life, consumer, _reader, Ghost(key)) =
            TaggedSlot::<u64>::begin_vacant_life::<(Option<crate::queues::chunk::raw_owner::ChunkLease<u64, TaggedSlot<u64>>>, Ghost<crate::queues::chunk::raw_owner::ChunkLease<u64, TaggedSlot<u64>>>)>(
                original.chunk_value().slot_values(), slots, (Some(lease), Ghost(original)), 0, &mut seen,
            );
        ThreadView::contains_trans(seen@, pre_life_view, ledger.base());
        ThreadView::contains_trans(seen@, pre_life_view, take@.view);
        ThreadView::contains_trans(seen@, pre_life_view, tail.hist().thread_view(initial.tail_stamp));
        ThreadView::contains_trans(seen@, pre_life_view, head.word().hist().thread_view(head.tip()));
        tail.get_timestamp_monotonic(seen@, ledger.base());
        epoch.get_timestamp_monotonic(seen@, ledger.base());
        head.word().get_timestamp_monotonic(seen@, ledger.base());
        chunk_word.get_timestamp_monotonic(seen@, ledger.base());
        successor.get_timestamp_monotonic(seen@, ledger.base());
        let ghost generation = ledger.generation_at(initial.tail_stamp);
        let tracked (shared, mut budget, obs, _floor_tok, _consumer_tok, _first_gen_rcpt, mut witness) = start_live_growing(
            words, core.tail_chunk_loc(), 4, generation, binding.pointer(),
            original.chunk_value().slot_values(), ring@, 200, 100, true, true,
            tail, progress, epoch, epochs, head, chunk_word, ledger, take,
            successor, successor_stamp, key, (Some(original), Ghost(original)), consumer.id(), life, seen,
        );
        let tracked (obs, peer_obs) = enter_peer_observer(&shared, create_open_invariant_credit(), obs, seen@);
        let tracked mut peer_budget = budget_split(&mut budget, 100);
        let tracked mut stale_seen = seen;
        let tracked left;
        let tracked peer_sample;
        assert(0i64 & RESIZING == 0) by (compute);
        assert(witness.unwrap()@.tail == tail);
        assert(sees_latest(tail, seen@, initial.tail_stamp));
        assert(sees_latest(tail, stale_seen@, initial.tail_stamp));
    }
    let first_read = {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(None), Tracked(&witness), Tracked(&mut seen) => Tracked(left) }
        core.mp_sample()
    };
    let other_read = {
        proof_with! { Tracked(&shared), Tracked(&peer_obs), Tracked(None), Tracked(&witness), Tracked(&mut stale_seen) => Tracked(peer_sample) }
        peer.mp_sample()
    };
    let (first, initial_limit, sampled) = first_read.unwrap();
    let (other_first, other_limit, other_pointer) = other_read.unwrap();
    let mut input = verus_exec_expr! { vec![41u64, 41u64, 43u64, 41u64, 47u64] };
    proof_decl! {
        let ghost initial_cap = allocated_capacity(input);
        let tracked left = left.tracked_unwrap();
        let tracked peer_sample = peer_sample.tracked_unwrap();
        assert(first == 0 && initial_limit == 6 && other_first == 0 && other_limit == 6);
        assert(other_pointer == sampled);
    }
    let mut drain = VecPrefixDrain::new(&mut input);
    if !split {
        let wanted = mp_fill_wanted(drain.remaining());
        proof_decl! {
            assert(wanted == 10);
            let tracked granted;
            let tracked rejected;
            let ghost claim_start = seen@;
            let ghost stale_start = stale_seen@;
        }
        let reservation = {
            proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness),
            Tracked(left), Tracked(&mut seen), Ghost(claim_start) => (Tracked(granted), _, _, _) }
            core.mp_try_claim::<false>(first, initial_limit, sampled, wanted)
        };
        let (chunk, tail, count) = reservation.unwrap();
        let count = {
            proof_with! { Ghost(5usize) }
            crate::queues::queue_utils::mp_fill_count(count)
        };
        let stale = {
            proof_with! { Tracked(&shared), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut witness),
            Tracked(peer_sample), Tracked(&mut stale_seen), Ghost(stale_start) => (Tracked(rejected), _, _, _) }
            peer.mp_try_claim::<false>(other_first, other_limit, other_pointer, wanted)
        };
        proof_decl! {
            assert(stale.is_none() && rejected.is_none());
            assert(count == 3 && tail == 0 && chunk == sampled);
            let tracked rights = granted.tracked_unwrap();
            let ghost mark0 = rights.4[0].0.right().mark.id();
            let ghost mark1 = rights.4[1].0.right().mark.id();
            let ghost mark2 = rights.4[2].0.right().mark.id();
            assert(core.ring_layout().slots() == pow2(2));
            let tracked receipts;
        }
        // SAFETY: All three positions belong to this producer in the sampled chunk.
        unsafe {
            proof_with! { Tracked(&shared), Tracked(rights), Tracked(&mut seen) => Tracked(receipts) }
            core.mp_publish_batch(chunk, tail, &mut drain, count);
        }
        proof! {
            assert(receipts.contains_key(0) && receipts.contains_key(1) && receipts.contains_key(2));
            assert(!receipts.contains_key(3) && !receipts.contains_key(4));
            assert(publication_id(receipts[0]) == (rights.0, rights.1@, 0int));
            assert(publication_id(receipts[1]) == (rights.0, rights.1@, 1int));
            assert(publication_id(receipts[2]) == (rights.0, rights.1@, 2int));
            assert(stored(receipts[0], 0) == (mark0, 41u64));
            assert(stored(receipts[1], 1) == (mark1, 41u64));
            assert(stored(receipts[2], 2) == (mark2, 43u64));
            assert(receipts[0] != receipts[1]);
        }
        let taken = drain.taken();
        drain.close();
        proof! {
            assert(taken == 3);
            assert(input@ =~= seq![41u64, 47u64]);
            assert(allocated_capacity(input) == initial_cap);
        }
        return;
    }

    // Two consecutive reservations on the same VecPrefixDrain compose across cursor 0 -> 2 -> 3.
    let wanted1 = mp_fill_wanted(2);
    proof_decl! {
        assert(wanted1 == 4);
        let tracked granted1;
        let tracked rejected;
        let ghost claim1_start = seen@;
        let ghost stale1_start = stale_seen@;
    }
    let first_claim = {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness),
        Tracked(left), Tracked(&mut seen), Ghost(claim1_start) => (Tracked(granted1), _, _, _) }
        core.mp_try_claim::<false>(first, initial_limit, sampled, wanted1)
    };
    let (chunk1, tail1, raw_count1) = first_claim.unwrap();
    let count1 = {
        proof_with! { Ghost(5usize) }
        crate::queues::queue_utils::mp_fill_count(raw_count1)
    };
    let stale = {
        proof_with! { Tracked(&shared), Tracked(&peer_obs), Tracked(&mut peer_budget), Tracked(&mut witness),
        Tracked(peer_sample), Tracked(&mut stale_seen), Ghost(stale1_start) => (Tracked(rejected), _, _, _) }
        peer.mp_try_claim::<false>(other_first, other_limit, other_pointer, wanted1)
    };
    proof_decl! {
        assert(stale.is_none() && rejected.is_none());
        assert(count1 == 2 && tail1 == 0 && chunk1 == sampled);
        let tracked rights1 = granted1.tracked_unwrap();
        let ghost mark0 = rights1.4[0].0.right().mark.id();
        let ghost mark1 = rights1.4[1].0.right().mark.id();
        let ghost after_claim1 = seen@;
        assert(core.ring_layout().slots() == pow2(2));
        let tracked receipts1;
    }
    // SAFETY: The first two positions belong to this producer in the sampled chunk.
    unsafe {
        proof_with! { Tracked(&shared), Tracked(rights1), Tracked(&mut seen) => Tracked(receipts1) }
        core.mp_publish_batch(chunk1, tail1, &mut drain, count1);
    }
    proof_decl! {
        assert(receipts1.contains_key(0) && receipts1.contains_key(1));
        assert(!receipts1.contains_key(2) && !receipts1.contains_key(3) && !receipts1.contains_key(4));
        assert(publication_id(receipts1[0]) == (rights1.0, rights1.1@, 0int));
        assert(publication_id(receipts1[1]) == (rights1.0, rights1.1@, 1int));
        assert(stored(receipts1[0], 0) == (mark0, 41u64));
        assert(stored(receipts1[1], 1) == (mark1, 41u64));
        assert(receipts1[0] != receipts1[1]);
        ThreadView::contains_trans(seen@, after_claim1, shared.constant().base);
        witness.unwrap()@.tail.get_timestamp_monotonic(seen@, after_claim1);
        assert(4i64 & RESIZING == 0) by (compute);
        assert(sees_latest(witness.unwrap()@.tail, seen@, witness.unwrap()@.tails.tip()));
        let tracked second_sample;
    }
    let second_read = {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(None), Tracked(&witness), Tracked(&mut seen) => Tracked(second_sample) }
        core.mp_sample()
    };
    let (second, second_limit, sampled2) = second_read.unwrap();
    let wanted2 = mp_fill_wanted(drain.remaining());
    proof_decl! {
        let tracked second_sample = second_sample.tracked_unwrap();
        assert(second == 4 && second_limit == 6 && sampled2 == sampled);
        assert(wanted2 == 6);
        let tracked granted2;
        let ghost claim2_start = seen@;
    }
    let second_claim = {
        proof_with! { Tracked(&shared), Tracked(&obs), Tracked(&mut budget), Tracked(&mut witness),
        Tracked(second_sample), Tracked(&mut seen), Ghost(claim2_start) => (Tracked(granted2), _, _, _) }
        core.mp_try_claim::<false>(second, second_limit, sampled2, wanted2)
    };
    let (chunk2, tail2, raw_count2) = second_claim.unwrap();
    let count2 = {
        proof_with! { Ghost(3usize) }
        crate::queues::queue_utils::mp_fill_count(raw_count2)
    };
    proof_decl! {
        assert(count2 == 1 && tail2 == 4 && chunk2 == sampled);
        let tracked rights2 = granted2.tracked_unwrap();
        let ghost mark2 = rights2.4[2].0.right().mark.id();
        let tracked receipts2;
    }
    // SAFETY: The remaining position belongs to the second reservation on the same drain.
    unsafe {
        proof_with! { Tracked(&shared), Tracked(rights2), Tracked(&mut seen) => Tracked(receipts2) }
        core.mp_publish_batch(chunk2, tail2, &mut drain, count2);
    }
    proof! {
        assert(!receipts2.contains_key(0) && !receipts2.contains_key(1));
        assert(receipts2.contains_key(2) && !receipts2.contains_key(3) && !receipts2.contains_key(4));
        assert(publication_id(receipts2[2]) == (rights2.0, rights2.1@, 0int));
        assert(stored(receipts2[2], 2) == (mark2, 43u64));
        assert(rights1.0 != rights2.0);
        assert(publication_id(receipts1[0]) == (rights1.0, rights1.1@, 0int));
        assert(publication_id(receipts1[1]) == (rights1.0, rights1.1@, 1int));
    }
    let taken = drain.taken();
    drain.close();
    proof! {
        assert(taken == 3);
        assert(input@ =~= seq![41u64, 47u64]);
        assert(allocated_capacity(input) == initial_cap);
    }
}

#[verus_verify]
#[verus_spec(
    with Tracked(shared): Tracked<&LiveShared<T, S>>,
        Tracked(batch): Tracked<LiveBatch<T, S>>,
        Tracked(seen): Tracked<&mut ViewSeen>
    requires
        core.live_publication_ready(shared),
        shared.constant().batch_ok(batch, chunk, batch.0.interval().2, 6, old(seen)@),
        shared.constant().words.bounded() ==> core.has_bounded_chunk() && core.bounded_lease() == batch.2@.owner.1@,
        represents((i64::MAX - 1) as i64, batch.0.interval().2),
        old(items)@.len() == 4,
    ensures
        final(items)@ =~= seq![old(items)@[3]],
        allocated_capacity(*final(items)) == allocated_capacity(*old(items)),
        final(seen)@.contains(old(seen)@),
)]
fn a_generic_batch_publishes_across_signed_ticket_wrap<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    chunk: *mut Chunk<T, S>,
    items: &mut Vec<T>,
) {
    let tail = i64::MAX - 1;
    let mut drain = VecPrefixDrain::new(items);
    proof_decl! {
        let ghost first = batch.0.interval().2 / 2;
        let ghost mark0 = batch.4[first].0.right().mark.id();
        let ghost mark1 = batch.4[first + 1].0.right().mark.id();
        let ghost mark2 = batch.4[first + 2].0.right().mark.id();
        let ghost initial = drain.incoming();
        let tracked receipts;
    }
    // SAFETY: The caller grants three consecutive slots starting at the signed wrap boundary.
    unsafe {
        proof_with! { Tracked(shared), Tracked(batch), Tracked(&mut *seen) => Tracked(receipts) }
        core.mp_publish_batch(chunk, tail, &mut drain, 3);
    }
    proof! {
        assert(receipts.contains_key(0) && receipts.contains_key(1) && receipts.contains_key(2));
        assert(!receipts.contains_key(3));
        assert(publication_id(receipts[0]) == (batch.0, batch.1@, 0int));
        assert(publication_id(receipts[1]) == (batch.0, batch.1@, 1int));
        assert(publication_id(receipts[2]) == (batch.0, batch.1@, 2int));
        assert(stored(receipts[0], first) == (mark0, initial[0]));
        assert(stored(receipts[1], first + 1) == (mark1, initial[1]));
        assert(stored(receipts[2], first + 2) == (mark2, initial[2]));
        assert(receipts[0] != receipts[1] && receipts[1] != receipts[2]);
    }
    let taken = drain.taken();
    drain.close();
    proof! {
        assert(taken == 3);
    }
}
