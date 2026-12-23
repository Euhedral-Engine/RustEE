// verus: proven
//! A winning reservation holds the chunk of the generation it sampled, and a stale sampler
//! cannot win once another producer has moved the tail.

use crate::queues::chunk::empty_slots::tagged_initialization_matches;
use crate::queues::chunk::linked_handoff::claimed;
use crate::queues::chunk::raw_owner::{DetachedChunk, borrow_raw};
use crate::queues::chunk::{Chunk, TaggedSlot};
use crate::queues::queue_utils::{FULL, INCREMENT, RESIZING, rounded_power_of_two};
use crate::queues::sp_access::verus::multi_producer::shared::Window;
use crate::queues::sp_access::verus::{ResizeSample, producer_state_valid};
use crate::queues::verus::growing_physical::life::PosState;
use crate::queues::verus::growing_physical::shares::{guarded_key, remaining};
use crate::queues::verus::sp_credit::{represents, sees_latest};
use crate::queues::{MpmcQueue, Multi};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
fn a_winning_reservation_borrows_the_sampled_generations_chunk(independent: bool, serial: bool) {
    proof_decl! { let tracked start; }
    let queue = {
        proof_with! { => Tracked(start) }
        MpmcQueue::<u64>::new(2)
    };
    let writer = queue.producer();
    let other = writer.clone();
    let consumer_handle = queue.consumer();
    proof_decl! {
        Multi::permits_shared_ownership();
        queue.bind_growing(0, start);
        queue.producer_origin(&writer);
        queue.consumer_origin(&consumer_handle);
        writer.shared_origin(&other);
        assert(other.arc() == writer.arc());
        assert(writer.arc() == consumer_handle.arc() && writer.arc() == queue.arc());
    }
    let core = {
        proof_with! { Ghost(0), Tracked(&start) }
        writer.growing_core()
    };
    let peer = {
        proof_with! { Ghost(0), Tracked(&start) }
        other.growing_core()
    };
    let peer_tail = peer.tail_word();
    proof_decl! {
        let tracked first = start.slots;
        let tracked cursors = start.owner;
        let tracked permissions = start.words;
        let tracked initial_entry = start.entry;
        let tracked recycler = start.recycler;
    }
    let tail_word = core.tail_word();
    let head_word = core.head_word();
    let producer = core.producer_cursor();
    proof_decl! {
        let ghost config = core.configuration();
        core.first_slot_custody(first);
        let ghost initial = permissions.snapshot().0.positions();
        let tracked ((tail, mut epoch, Ghost(words), progress, mut epochs),
            (lease, head_chunk, mut chunk_word, successor, Ghost(successor_stamp)), ledger, head, entry, seen) =
            core.start_mp(first, permissions, cursors);
        let tracked (_, slots) = first;
        let ghost base = seen@;
        assert(core.starts_recycler(true, 0, recycler));
        assert(head == permissions.snapshot().1 && entry == permissions.snapshot().2);
        assert(head_chunk.id() == core.head_chunk_id());
        assert(successor.loc() == lease.chunk_value().successor_location());
        assert(sees_latest(successor, seen@, successor_stamp));
        assert(initial_entry.0.word().loc() == lease.chunk_value().entry_location());
    }
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        assert(config.credit_window() == 2);
        assert(INCREMENT == 2) by (compute);
        assert(RESIZING == 1) by (compute);
        assert(0i64 & RESIZING == 0) by (compute);
        assert(2i64 & RESIZING == 0) by (compute);
        assert(words.head() == head_word.loc());
        producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, seen@);
        // Every producer starts from the queue's publication, which carries the first chunk.
        let tracked mut seen = seen.join(slots.1);
        let ghost slot_view = seen@;
        let ghost original = lease;
        tagged_initialization_matches(original.chunk_value().slot_values(), slots);
        let tracked (life, Ghost(key), consumer, reader) = claimed::first_life(slots, &mut seen, lease);
        ThreadView::contains_trans(seen@, slot_view, base);
        let tracked reader_view = seen;
        assert(tail.hist().value(initial.tail_stamp) == 0);
        assert(ledger.tail() == words.tail() && words.tail() == tail.loc() && words.epoch() == epoch.loc());
        let ghost first_tail;
        let ghost first_epoch;
    }
    let epoch_word = producer.epoch_word_ref();
    proof_decl! { let ghost tail_view_start = seen@; }
    let first = {
        proof_with! { Tracked(&tail), Tracked(&mut seen) => (Ghost(first_tail), _) }
        tail_word.mp_observe()
    };
    proof_decl! { let ghost tail_seen = seen@; }
    let initial_limit = {
        proof_with! { Tracked(&epoch), Tracked(&mut seen) => (Ghost(first_epoch), _) }
        epoch_word.mp_observe()
    };
    proof_decl! {
        assert(first == 0 && initial_limit == 2);
        assert(first_tail.observation().stamp == initial.tail_stamp);
        assert(first_epoch.observation().stamp == initial.epoch_stamp);
        assert(represents(0, 0) && represents(2, 2));
        assert(first_tail.recorded(tail, tail_seen));
        assert(seen@.contains(tail_seen));
        assert(tail_seen.contains(tail_view_start));
        let tracked mut stale_seen = seen;
        let ghost before_read = seen@;
        let ghost read;
    }
    let sampled = {
        proof_with! { Tracked(&chunk_word), Tracked(&mut seen) => Ghost(read) }
        producer.read_chunk()
    };
    proof_decl! {
        let ghost prior_tail = tail;
        let ghost prior_view = seen@;
        let ghost stamp = first_tail.observation().stamp;
        assert(prior_tail.hist().is_max_timestamp(stamp));
        assert(prior_tail.hist().value(stamp) == 0);
        assert(before_read.contains(first_tail.observation().message));
        assert(before_read.contains(base));
        ledger.sampled_generation(chunk_word, prior_tail, stamp, before_read, read.timestamp, sampled);
        assert(ledger.identity(read.timestamp) == original);
        let ghost window = Window {
            words, tail: first_tail, credit: first_epoch, position: 0, limit: 2, generation: read.timestamp,
            chunk: chunk_word, owner: Ghost(original), key, id: consumer.id(), instance: life.instance,
            sampled: before_read, pointer: sampled,
        };
        let tracked active = life.instance.clone();
        let tracked (claims, mut witness) = window.start(life, tail, progress, ledger, serial);
        let tracked reservation;
        let ghost claim_event;
        assert(window.ready(epoch, epochs, seen@));
    }
    let claim = {
        proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&epoch),
        Tracked(&epochs), Tracked(&mut seen), Ghost(window), Ghost(INCREMENT)
        => (Tracked(reservation), Ghost(claim_event)) }
        tail_word.mp_claim_shared::<u64, TaggedSlot<u64>, true>(first, INCREMENT)
    };
    if !serial && claim.is_err() {
        proof! { assert(witness.is_none() && reservation.is_none()); }
        return;
    }
    proof_decl! {
        assert(claim == Ok(0));
        let tracked (winner, mut grants) = reservation.tracked_unwrap();
        assert(grants.contains_key(0));
        assert(window.granted(winner, 0, grants[0], seen@));
        let tracked (grant, cell) = grants.tracked_remove(0);
        let tracked right = grant.slot();
        assert(winner.interval().2 == 2 * right.position && winner.interval().3 == 2 * right.position + 2);
        assert(grant.issued_for(winner, read.timestamp));
        assert(grant.right().ticket.instance_id() == key.registry);
        assert(window.ready(epoch, epochs, stale_seen@));
        let tracked rejected;
    }
    // The peer tries the original ticket while the winner still holds the cell.
    let stale = {
        proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&epoch),
        Tracked(&epochs), Tracked(&mut stale_seen), Ghost(window), Ghost(INCREMENT)
        => (Tracked(rejected), _) }
        peer_tail.mp_claim_shared::<u64, TaggedSlot<u64>, true>(first, INCREMENT)
    };
    if !serial {
        // No exclusive observation and no extraction of the shared invariant. Once the
        // first claim won, a second winner for its slot would duplicate the allocation share.
        proof_decl! {
            assert(witness.is_none());
            let tracked (ticket, mut share) = grant.into_parts();
            if stale.is_ok() {
                let tracked (other_winner, mut batch) = rejected.tracked_unwrap();
                assert(batch.contains_key(0));
                assert(window.granted(other_winner, 0, batch[0], stale_seen@));
                let tracked (other_grant, _) = batch.tracked_remove(0);
                let tracked (_, duplicate) = other_grant.into_parts();
                assert(key.index(0) == 0);
                reveal_with_fuel(remaining, 2);
                assert(share.frac() + duplicate.frac() == 1 as real);
                share.combine(duplicate);
                consumer.bounded();
                share.bounded_with(&consumer);
                assert(false);
            }
            assert(stale.is_err() && rejected.is_none());
            assert(ticket.position == 0 && ticket.ticket.instance_id() == key.registry);
            assert((key.vacant)(0, cell, key.initial));
        }
        // SAFETY: This slot's reservation still holds its share of the exact sampled chunk.
        let live = verus_exec_expr! { unsafe { borrow_raw(sampled, Tracked(share.borrow()), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { live.slot_by_index(0) } };
        proof! { assert(*slot == original.chunk_value().slot_values()[0]); }
        return;
    }
    proof_decl! {
        assert(stale.is_err() && rejected.is_none());
        let tracked (mut life, mut tail, mut progress, mut ledger) = window.finish(claims, active, witness);
        assert(ledger.has_tail(winner.interval().1));
        assert(ledger.generation_at(winner.interval().1) == read.timestamp);
        let tracked held = ledger.borrow_for_claim(&winner, &grant, read.timestamp);
        assert(ledger.identity(read.timestamp).binds(sampled));
        assert(seen@.contains(ledger.identity(read.timestamp).initialized_at()));
        ThreadView::contains_trans(seen@, prior_view, base);
    }
    // SAFETY: The claim won at the sampled write, so the pointer is that generation's live chunk.
    let granted = verus_exec_expr! { unsafe {
        borrow_raw(sampled, Tracked(held), Tracked(&seen))
    } };
    proof! {
        assert(granted.slot_values().len() == ledger.slots());
    }
    proof_decl! {
        let tracked mut entry_next;
        let tracked entry_next_seen;
    }

    // The resizer allocates the successor, then freezes the tail it sampled and writes the
    // chunk word while the tail is frozen.
    let next_chunk = {
        proof_with! { => (Tracked(entry_next), Tracked(entry_next_seen), _, _, _, _) }
        Chunk::<u64>::new(2)
    };
    proof_decl! {
        let tracked ready_next;
        let tracked lease_next;
    }
    let next_owner = {
        proof_with! { => Tracked(ready_next) }
        DetachedChunk::from_box(next_chunk)
    };
    let next_pointer = {
        proof_with! { => Tracked(lease_next) }
        next_owner.into_raw_parts()
    };
    proof_decl! {
        let ghost occupied = claim_event.load_timestamp + 1;
        assert(sees_latest(tail, seen@, occupied));
        let tracked mut resize_seen = seen.join(ready_next);
        let ghost resize_base = resize_seen@;
        assert(resize_base.contains(base));
        tail.get_timestamp_monotonic(resize_seen@, seen@);
        epoch.get_timestamp_monotonic(resize_seen@, seen@);
        let ghost sampled_tail;
        let ghost sampled_epoch;
    }
    let current = {
        proof_with! { Tracked(&tail), Tracked(&mut resize_seen) => (Ghost(sampled_tail), _) }
        tail_word.mp_observe()
    };
    let exhausted = {
        proof_with! { Tracked(&epoch), Tracked(&mut resize_seen) => (Ghost(sampled_epoch), _) }
        epoch_word.mp_observe()
    };
    proof_decl! {
        let ghost before_old_read = resize_seen@;
        let ghost old_read;
    }
    let old_pointer = {
        proof_with! { Tracked(&chunk_word), Tracked(&mut resize_seen) => Ghost(old_read) }
        producer.read_chunk()
    };
    proof_decl! {
        assert(current == 2 && exhausted == current);
        assert(sampled_tail.observation().stamp == occupied);
        progress.positions_cover(tail);
        assert(progress.before_recurrence(occupied));
        assert(sampled_epoch.observation().stamp == initial.epoch_stamp);
        assert(ledger.tip() == occupied);
        assert(ledger.tail() == words.tail());
        assert(ledger.slots() == 2);
        let ghost resize_sample = ledger.resize_sample(
            words.epoch(), sampled_tail.observation().stamp, sampled_epoch.observation().stamp, current, 2, 2,
        );
        ledger.sample_names_generation(
            chunk_word, tail, words.epoch(), sampled_tail.observation().stamp,
            sampled_epoch.observation().stamp, current, 2, 2,
        );
        let tracked frozen;
        let ghost frozen_event;
        let ghost frozen_from = tail;
        let ghost frozen_view = resize_seen@;
        assert(frozen_view.contains(resize_base));
    }
    let freeze = {
        proof_with! { Tracked(&mut tail), Tracked(&epoch), Tracked(&mut progress), Tracked(&epochs),
        Tracked(&mut resize_seen), Ghost(sampled_tail), Ghost(sampled_epoch), Ghost(resize_sample),
        Ghost(config), Ghost(words) => (Tracked(frozen), Ghost(frozen_event)) }
        tail_word.mp_freeze(current)
    };
    proof_decl! {
        assert(freeze == Ok(2));
        let tracked resize = frozen.tracked_unwrap();
        assert(2i64 | RESIZING != 2) by (compute);
        assert(before_old_read.contains(sampled_tail.observation().message));
        assert(before_old_read.contains(base));
        assert(frozen_from.hist().value(sampled_tail.observation().stamp) == 2);
        // The chunk read before the freeze is the generation's chunk, and the sample names
        // that chunk's LINK slot and successor cell.
        ledger.sampled_generation(
            chunk_word, frozen_from, sampled_tail.observation().stamp, before_old_read, old_read.timestamp, old_pointer,
        );
        assert(resize.sample() == resize_sample);
        assert(ledger.identity(old_read.timestamp).binds(old_pointer));
        assert(resize.sample().successor_cell == ledger.identity(old_read.timestamp).chunk_value().successor_location());
        ledger.advance(chunk_word, frozen_from, tail, frozen_view, resize_seen@, 2, 2 | RESIZING, frozen_event);
        assert(ledger.has_tail(winner.interval().1));
        assert(ledger.generation_at(winner.interval().1) == read.timestamp);
        assert(ledger.knows(read.timestamp));
        assert(ledger.identity(read.timestamp) == original);
        let ghost before_write = chunk_word;
        let ghost write_from = resize_seen@;
        let ghost wrote;
    }
    {
        proof_with! { Tracked(&mut chunk_word), Tracked(&mut resize_seen) => Ghost(wrote) }
        producer.write_chunk(next_pointer);
    }
    proof! {
        assert(ledger.base() == base);
        assert(write_from.contains(base));
        assert(tail.loc() == ledger.tail());
        assert(resize.sample().tail == tail.loc());
        assert(sees_latest(tail, write_from, resize.freeze().load_timestamp + 1));
        assert(tail.hist().get(resize.freeze().load_timestamp + 1) == Some((2 | RESIZING, resize.freeze().store_message_view)));
        assert(write_from.contains(resize.freeze().store_message_view));
        ledger.stage_chunk(&lease_next, &resize, tail, before_write, chunk_word, write_from, resize_seen@, next_pointer, wrote);
        assert(ledger.staged() == Some(wrote.timestamp));
        assert(ledger.identity(wrote.timestamp) == lease_next);
        // While the chunk is staged, the tail's current write is frozen, so a peer that loaded
        // the open value cannot update it.
        if tail.hist().value(ledger.tip()) == 2 {
            ledger.frozen_tail_rejects_open_update(chunk_word, tail, 2, ledger.tip());
            assert(false);
        }
    }

    // The winning ticket still names the predecessor after the tail pointer changes.
    proof_decl! {
        assert(ledger.has_tail(winner.interval().1));
        assert(ledger.knows(read.timestamp));
        assert(ledger.generation_at(winner.interval().1) == read.timestamp);
        assert(ledger.identity(read.timestamp) == original);
        life.first_round_seen();
        let tracked (next, link_slot) = life.claim(resize_seen@);
        let tracked frozen_slot = life.freeze(next);
        assert(frozen_slot.position == 1);
        assert(life.consumed == 0);
        use_type_invariant(right);
        life.right_state(&right.ticket, &right.mark);
        assert(life.state(right.position) == PosState::Claimed);
        assert(!life.vacant.contains_key(0));
        assert(winner.interval().2 == 2 * right.position);
        let tracked prior = ledger.borrow_for_claim(&winner, &grant, read.timestamp);
    }
    // SAFETY: The outstanding slot still owns its share of the sampled allocation.
    let retained = verus_exec_expr! { unsafe {
        borrow_raw(sampled, Tracked(prior), Tracked(&seen))
    } };
    proof! {
        assert(*retained == *granted);
    }

    proof_decl! {
        assert(life.key == guarded_key(key, original, consumer.id()));
        life.points[0].get_timestamp_monotonic(seen@, life.key.initial);
        let ghost claimed_share = grant.share();
        let ghost claimed_mark = grant.right().mark.id();
        let ghost to_publish = seen@;
        let tracked (shared, mut sent, instance) = claimed::start(life, claimed_share, 37);
        let ghost delivery = (life, claimed_share, 37u64, sent.id());
    }
    {
        proof_with! { Tracked(grant), Ghost(life), Tracked(&shared), Tracked(instance.clone()),
        Tracked(&mut sent), Tracked(cell), Tracked(&mut seen) }
        claimed::publish_claimed(sampled, 37);
    }
    // An independent consumer sees only the initial view and holds no sender token.
    // The second case forces a FULL read to exercise the successful path.
    proof_decl! {
        let tracked after = if independent { reader_view } else { seen };
        let tracked known = if independent { None } else { Some(&sent) };
        ThreadView::contains_trans(seen@, to_publish, base);
        assert(after@.contains(base));
        ThreadView::contains_trans(after@, base, original.initialized_at());
        let tracked returned;
    }
    // SAFETY: The consumer has its own share and sees this chunk's initialization.
    let front = verus_exec_expr! { unsafe {
        borrow_raw(sampled, Tracked(consumer.borrow()), Tracked(&after))
    } };
    let slot = verus_exec_expr! { unsafe { front.slot_by_index(0) } };
    let word = {
        proof_with! { Tracked(&shared), Tracked(instance), Tracked(reader), Tracked(after),
        Ghost(delivery), Tracked(known) => Tracked(returned) }
        claimed::receive_claim(slot)
    };
    proof! {
        if !independent { assert(word == FULL); }
        assert(word == FULL ==> returned ==
            Some((claimed_share, Ghost((claimed_mark, key.cells[0], 37u64)))));
    }
}
