// verus: proven
//! A winning reservation holds the chunk of the generation it sampled, and a stale sampler
//! cannot win once another producer has moved the tail.

use crate::collections::vec_support::allocated_capacity;
use crate::queues::chunk::empty_slots::tagged_initialization_matches;
use crate::queues::chunk::linked_handoff::claimed;
use crate::queues::chunk::raw_owner::{DetachedChunk, borrow_raw};
use crate::queues::chunk::returned::{publication_id, stored};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
use crate::queues::queue_utils::{FULL, INCREMENT, RESIZING, mp_fill_wanted, rounded_power_of_two};
use crate::queues::sp_access::verus::multi_producer::shared::{Batch, Sample, Shared, Window};
use crate::queues::sp_access::verus::{ResizeSample, producer_state_valid};
use crate::queues::vec_prefix::VecPrefixDrain;
use crate::queues::verus::growing_physical::life::PosState;
use crate::queues::verus::growing_physical::shares::{guarded_key, remaining};
use crate::queues::verus::growing_physical::tickets::{TicketInstance, empty_tickets};
use crate::queues::verus::sp_credit::sees_latest;
use crate::queues::{MpmcQueue, Multi};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
fn a_winning_reservation_borrows_the_sampled_generations_chunk(
    independent: bool,
    serial: bool,
    fill: bool,
) {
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
    proof_decl! {
        let tracked detached = start.detached.tracked_unwrap();
        let tracked first = detached.slots;
        let tracked cursors = detached.owner;
        let tracked permissions = detached.words;
        let tracked initial_entry = detached.entry;
        let tracked recycler = detached.recycler;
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
        let tracked (reads, next) = empty_tickets(0);
        let ghost generation = ledger.generation_at(initial.tail_stamp);
        let ghost window = Window {
            words, first_stamp: initial.tail_stamp, epoch, epochs, reads, limit: 2, generation,
            chunk: chunk_word, owner: Ghost(original), key, id: consumer.id(), instance: life.instance,
            base, pointer: first.0@.pointer(), cursor_only: false,
        };
        let tracked active = life.instance.clone();
        let tracked (claims, mut witness) = window.start(life, tail, progress, ledger, (epoch, chunk_word), next, serial);
        let tracked mut stale_seen = seen;
        let tracked left;
        let tracked right_sample;
    }
    let first_read = {
        proof_with! { Tracked(&claims), Tracked(&active), Tracked(&witness), Tracked(&reads),
        Tracked(&mut seen), Ghost(window) => Tracked(left) }
        core.mp_sample()
    };
    let other_read = {
        proof_with! { Tracked(&claims), Tracked(&active), Tracked(&witness), Tracked(&reads),
        Tracked(&mut stale_seen), Ghost(window) => Tracked(right_sample) }
        peer.mp_sample()
    };
    let (first, initial_limit, sampled) = first_read.unwrap();
    let (other_first, other_limit, other_pointer) = other_read.unwrap();
    proof_decl! {
        let tracked left = left.tracked_unwrap();
        let tracked right_sample = right_sample.tracked_unwrap();
        assert(initial_limit == 2 && other_limit == 2);
        assert(other_pointer == sampled);
        if serial {
            assert(left.0.1@.0.observation().stamp == initial.tail_stamp);
            assert(right_sample.0.1@.0.observation().stamp == initial.tail_stamp);
            assert(first == 0 && other_first == 0);
        }
    }
    if first == initial_limit || other_first == other_limit {
        proof! { assert(!serial); }
        return;
    }
    proof_decl! {
        assert(left.0.1@.1 == 0 && right_sample.0.1@.1 == 0);
        assert(first == 0 && other_first == 0);
        let ghost prior_view = seen@;
        let tracked reservation;
        let ghost claim_event;
    }
    let mut input = verus_exec_expr! { vec![41u64, 41u64, 43u64] };
    let mut drain = VecPrefixDrain::new(&mut input);
    let wanted = mp_fill_wanted(drain.remaining());
    let claim = if fill {
        proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&reads),
        Tracked(left), Tracked(&mut seen), Ghost(window)
        => (Tracked(reservation), Ghost(claim_event)) }
        core.mp_try_claim::<false>(first, initial_limit, sampled, wanted)
    } else {
        proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&reads),
        Tracked(left), Tracked(&mut seen), Ghost(window)
        => (Tracked(reservation), Ghost(claim_event)) }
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
        assert(reserved_items == 1);
        assert(claimed_pointer == sampled && claimed_ticket == 0 && claimed_count == INCREMENT);
        let tracked (winner, mut grants) = reservation.tracked_unwrap();
        assert(grants.contains_key(0));
        assert(window.granted(winner, 0, grants[0], seen@));
        let tracked grant = &grants.tracked_borrow(0).0;
        let tracked right = grant.slot();
        assert(winner.interval().2 == 2 * right.position && winner.interval().3 == 2 * right.position + 2);
        assert(grant.issued_for(winner, generation));
        assert(grant.right().ticket.instance_id() == key.registry);
        assert(window.ready(right_sample, stale_seen@));
        let tracked rejected;
    }
    // The peer tries the original ticket while the winner still holds the cell.
    let stale = {
        proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&reads),
        Tracked(right_sample), Tracked(&mut stale_seen), Ghost(window)
        => (Tracked(rejected), _) }
        peer.mp_try_claim::<false>(other_first, other_limit, other_pointer, wanted)
    };
    if !serial {
        // No exclusive observation and no extraction of the shared invariant. Once the
        // first claim won, a second winner for its slot would duplicate the allocation share.
        if stale.is_some() {
            proof! {
                let tracked (grant, _) = grants.tracked_remove(0);
                let tracked (_, mut share) = grant.into_parts();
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
            return;
        }
        proof_decl! {
            assert(witness.is_none());
            assert(stale.is_none() && rejected.is_none());
            assert(grant.right().position == 0 && grant.right().ticket.instance_id() == key.registry);
            assert((key.vacant)(0, grants[0].1, key.initial));
            ThreadView::contains_trans(seen@, prior_view, key.initial);
            assert(core.ring_layout().slots() == pow2(1));
            let ghost mark = grant.right().mark.id();
            let tracked sent;
        }
        if fill {
            proof_decl! { let tracked receipts; }
            // SAFETY: The winning interval fits the vector and owns each reserved slot.
            unsafe {
                proof_with! { Tracked(&claims), Tracked(&active), Tracked((winner, grants)), Tracked(&mut seen),
                Ghost(window), Ghost(left) => Tracked(receipts) }
                core.mp_publish_batch(claimed_pointer, claimed_ticket, &mut drain, reserved_items);
            }
            proof! {
                assert(receipts.contains_key(0) && !receipts.contains_key(1));
                assert(crate::queues::chunk::returned::publication_id(receipts[0]) == (winner, generation, 0int));
                assert(crate::queues::chunk::returned::stored(receipts[0], 0) == (mark, 41u64));
            }
            let taken = drain.taken();
            drain.close();
            proof! {
                assert(taken == 1);
                assert(input@ =~= seq![41u64, 43u64]);
            }
            return;
        }
        // SAFETY: Only the successful reservation owns this slot, including through the Release.
        let result = unsafe {
            proof_with! { Tracked(&claims), Tracked(active), Tracked((winner, grants)), Tracked(&mut seen),
            Ghost(window), Ghost(left) => Tracked(sent) }
            core.mp_publish_offer(claimed_pointer, claimed_ticket, 41u64)
        };
        proof! {
            assert(result == Ok::<(),u64>(()));
            assert(crate::queues::chunk::returned::publication_id(sent) == (winner, generation, 0int));
            assert(crate::queues::chunk::returned::stored(sent, 0) == (mark, 41u64));
        }
        return;
    }
    proof_decl! {
        assert(stale.is_none() && rejected.is_none());
        let tracked (grant, cell) = grants.tracked_remove(0);
        let tracked right = grant.slot();
        let tracked mut resize_seen = seen;
        let tracked exhausted_sample;
    }
    let exhausted_read = {
        proof_with! { Tracked(&claims), Tracked(&active), Tracked(&witness), Tracked(&reads),
        Tracked(&mut resize_seen), Ghost(window) => Tracked(exhausted_sample) }
        peer.mp_sample()
    };
    let (current, exhausted, old_pointer) = exhausted_read.unwrap();
    proof_decl! {
        let tracked sample = exhausted_sample.tracked_unwrap();
        let ghost sampled_tail = sample.0.1@.0;
        let ghost sampled_epoch = sample.1@;
        let ghost old_read = sample.2@;
        let ghost before_old_read = sampled_epoch.observation().seen;
        let tracked (mut life, mut tail, mut progress, mut ledger, (mut epoch, mut chunk_word)) = window.finish(claims, active, witness);
        assert(ledger.has_tail(winner.interval().1));
        assert(ledger.generation_at(winner.interval().1) == generation);
        let tracked held = ledger.borrow_for_claim(&winner, &grant, generation);
        assert(ledger.identity(generation).binds(sampled));
        assert(seen@.contains(ledger.identity(generation).initialized_at()));
        ThreadView::contains_trans(seen@, prior_view, base);
    }
    // SAFETY: The claim won at the sampled write, so the pointer is that generation's live chunk.
    let granted = verus_exec_expr! { unsafe {
        borrow_raw(claimed_pointer, Tracked(held), Tracked(&seen))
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
        let ghost occupied = claim_event.unwrap().load_timestamp + 1;
        assert(sees_latest(tail, seen@, occupied));
        let tracked mut resize_seen = resize_seen.join(ready_next);
        let ghost resize_base = resize_seen@;
        assert(resize_base.contains(base));
        tail.get_timestamp_monotonic(resize_seen@, seen@);
        epoch.get_timestamp_monotonic(resize_seen@, seen@);
        tail.get_timestamp_monotonic(resize_seen@, sampled_tail.observation().seen);
        epoch.get_timestamp_monotonic(resize_seen@, sampled_epoch.observation().seen);
        assert(sampled_tail.observation().stamp == occupied);
        assert(current == 2 && exhausted == current);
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
        assert(ledger.generation_at(winner.interval().1) == generation);
        assert(ledger.knows(generation));
        assert(ledger.identity(generation) == original);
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
        assert(ledger.knows(generation));
        assert(ledger.generation_at(winner.interval().1) == generation);
        assert(ledger.identity(generation) == original);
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
        let tracked prior = ledger.borrow_for_claim(&winner, &grant, generation);
    }
    // SAFETY: The outstanding slot still owns its share of the sampled allocation.
    let retained = verus_exec_expr! { unsafe {
        borrow_raw(claimed_pointer, Tracked(prior), Tracked(&seen))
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
        claimed::publish_claimed(claimed_pointer, 37);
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
        borrow_raw(claimed_pointer, Tracked(consumer.borrow()), Tracked(&after))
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

#[verus_verify]
fn a_multi_entry_batch_publishes_each_reserved_occurrence_and_restores_the_suffix(split: bool) {
    proof_decl! { let tracked start; }
    let queue = {
        proof_with! { => Tracked(start) }
        MpmcQueue::<u64>::new(4)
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
        let tracked detached = start.detached.tracked_unwrap();
        let tracked first = detached.slots;
        let tracked cursors = detached.owner;
        let tracked permissions = detached.words;
        let ghost config = core.configuration();
        core.first_slot_custody(first);
        let ghost initial = permissions.snapshot().0.positions();
        let tracked ((tail, epoch, Ghost(words), progress, epochs),
            (lease, _head_chunk, chunk_word, _successor, Ghost(_successor_stamp)),
            ledger, head, _entry, seen) = core.start_mp(first, permissions, cursors);
        let tracked (_, slots) = first;
        let ghost base = seen@;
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
        let tracked mut seen = seen.join(slots.1);
        let ghost slot_view = seen@;
        let ghost original = lease;
        tagged_initialization_matches(original.chunk_value().slot_values(), slots);
        let tracked (life, Ghost(key), consumer, _reader) = claimed::first_life(slots, &mut seen, lease);
        ThreadView::contains_trans(seen@, slot_view, base);
        let tracked (reads, next) = empty_tickets(0);
        let ghost generation = ledger.generation_at(initial.tail_stamp);
        let ghost window = Window {
            words, first_stamp: initial.tail_stamp, epoch, epochs, reads, limit: 6, generation,
            chunk: chunk_word, owner: Ghost(original), key, id: consumer.id(), instance: life.instance,
            base, pointer: first.0@.pointer(), cursor_only: true,
        };
        let tracked active = life.instance.clone();
        let tracked (claims, mut witness) =
            window.start(life, tail, progress, ledger, (epoch, chunk_word), next, true);
        let ghost observer_id = witness.unwrap().id();
        assert(claims.constant() == window.context(Some(observer_id)));
        let tracked mut stale_seen = seen;
        let tracked left;
        let tracked peer_sample;
    }
    let first_read = {
        proof_with! { Tracked(&claims), Tracked(&active), Tracked(&witness), Tracked(&reads),
        Tracked(&mut seen), Ghost(window) => Tracked(left) }
        core.mp_sample()
    };
    let other_read = {
        proof_with! { Tracked(&claims), Tracked(&active), Tracked(&witness), Tracked(&reads),
        Tracked(&mut stale_seen), Ghost(window) => Tracked(peer_sample) }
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
            let ghost before = seen@;
            let tracked granted;
            let tracked rejected;
        }
        let reservation = {
            proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&reads),
            Tracked(left), Tracked(&mut seen), Ghost(window) => (Tracked(granted), _) }
            core.mp_try_claim::<false>(first, initial_limit, sampled, wanted)
        };
        let (chunk, tail, count) = reservation.unwrap();
        let count = {
            proof_with! { Ghost(5usize) }
            crate::queues::queue_utils::mp_fill_count(count)
        };
        let stale = {
            proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&reads),
            Tracked(peer_sample), Tracked(&mut stale_seen), Ghost(window) => (Tracked(rejected), _) }
            peer.mp_try_claim::<false>(other_first, other_limit, other_pointer, wanted)
        };
        proof_decl! {
            assert(stale.is_none() && rejected.is_none());
            assert(count == 3 && tail == 0 && chunk == sampled);
            let tracked rights = granted.tracked_unwrap();
            let ghost mark0 = rights.1[0].0.right().mark.id();
            let ghost mark1 = rights.1[1].0.right().mark.id();
            let ghost mark2 = rights.1[2].0.right().mark.id();
            ThreadView::contains_trans(seen@, before, key.initial);
            assert(core.ring_layout().slots() == pow2(2));
            assert(claims.constant() == window.context(Some(observer_id)));
            let tracked receipts;
        }
        // SAFETY: All three positions belong to this producer in the sampled chunk.
        unsafe {
            proof_with! { Tracked(&claims), Tracked(&active), Tracked(rights), Tracked(&mut seen),
            Ghost(window), Ghost(left) => Tracked(receipts) }
            core.mp_publish_batch(chunk, tail, &mut drain, count);
        }
        proof! {
            assert(receipts.contains_key(0) && receipts.contains_key(1) && receipts.contains_key(2));
            assert(!receipts.contains_key(3) && !receipts.contains_key(4));
            assert(publication_id(receipts[0]) == (rights.0, generation, 0int));
            assert(publication_id(receipts[1]) == (rights.0, generation, 1int));
            assert(publication_id(receipts[2]) == (rights.0, generation, 2int));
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
        let ghost before1 = seen@;
        let tracked granted1;
        let tracked rejected;
    }
    let first_claim = {
        proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&reads),
        Tracked(left), Tracked(&mut seen), Ghost(window) => (Tracked(granted1), _) }
        core.mp_try_claim::<false>(first, initial_limit, sampled, wanted1)
    };
    let (chunk1, tail1, raw_count1) = first_claim.unwrap();
    let count1 = {
        proof_with! { Ghost(5usize) }
        crate::queues::queue_utils::mp_fill_count(raw_count1)
    };
    let stale = {
        proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&reads),
        Tracked(peer_sample), Tracked(&mut stale_seen), Ghost(window) => (Tracked(rejected), _) }
        peer.mp_try_claim::<false>(other_first, other_limit, other_pointer, wanted1)
    };
    proof_decl! {
        assert(stale.is_none() && rejected.is_none());
        assert(count1 == 2 && tail1 == 0 && chunk1 == sampled);
        let tracked rights1 = granted1.tracked_unwrap();
        let ghost mark0 = rights1.1[0].0.right().mark.id();
        let ghost mark1 = rights1.1[1].0.right().mark.id();
        ThreadView::contains_trans(seen@, before1, key.initial);
        ThreadView::contains_trans(seen@, before1, base);
        let ghost after_claim1 = seen@;
        assert(core.ring_layout().slots() == pow2(2));
        assert(claims.constant() == window.context(Some(observer_id)));
        let tracked receipts1;
    }
    // SAFETY: The first two positions belong to this producer in the sampled chunk.
    unsafe {
        proof_with! { Tracked(&claims), Tracked(&active), Tracked(rights1), Tracked(&mut seen),
        Ghost(window), Ghost(left) => Tracked(receipts1) }
        core.mp_publish_batch(chunk1, tail1, &mut drain, count1);
    }
    proof_decl! {
        assert(receipts1.contains_key(0) && receipts1.contains_key(1));
        assert(!receipts1.contains_key(2) && !receipts1.contains_key(3) && !receipts1.contains_key(4));
        assert(publication_id(receipts1[0]) == (rights1.0, generation, 0int));
        assert(publication_id(receipts1[1]) == (rights1.0, generation, 1int));
        assert(stored(receipts1[0], 0) == (mark0, 41u64));
        assert(stored(receipts1[1], 1) == (mark1, 41u64));
        assert(receipts1[0] != receipts1[1]);
        ThreadView::contains_trans(seen@, after_claim1, base);
        ThreadView::contains_trans(seen@, after_claim1, key.initial);
        let ghost cursor1 = witness.unwrap()@.1;
        cursor1.0.get_timestamp_monotonic(seen@, after_claim1);
        let tracked second_sample;
    }
    let second_read = {
        proof_with! { Tracked(&claims), Tracked(&active), Tracked(&witness), Tracked(&reads),
        Tracked(&mut seen), Ghost(window) => Tracked(second_sample) }
        core.mp_sample()
    };
    let (second, second_limit, sampled2) = second_read.unwrap();
    let wanted2 = mp_fill_wanted(drain.remaining());
    proof_decl! {
        let tracked second_sample = second_sample.tracked_unwrap();
        assert(second == 4 && second_limit == 6 && sampled2 == sampled);
        assert(wanted2 == 6);
        let ghost before2 = seen@;
        let tracked granted2;
    }
    let second_claim = {
        proof_with! { Tracked(&claims), Tracked(active.clone()), Tracked(&mut witness), Tracked(&reads),
        Tracked(second_sample), Tracked(&mut seen), Ghost(window) => (Tracked(granted2), _) }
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
        let ghost mark2 = rights2.1[2].0.right().mark.id();
        ThreadView::contains_trans(seen@, before2, key.initial);
        assert(claims.constant() == window.context(Some(observer_id)));
        let tracked receipts2;
    }
    // SAFETY: The remaining position belongs to the second reservation on the same drain.
    unsafe {
        proof_with! { Tracked(&claims), Tracked(&active), Tracked(rights2), Tracked(&mut seen),
        Ghost(window), Ghost(second_sample) => Tracked(receipts2) }
        core.mp_publish_batch(chunk2, tail2, &mut drain, count2);
    }
    proof! {
        assert(!receipts2.contains_key(0) && !receipts2.contains_key(1));
        assert(receipts2.contains_key(2) && !receipts2.contains_key(3) && !receipts2.contains_key(4));
        assert(publication_id(receipts2[2]) == (rights2.0, generation, 0int));
        assert(stored(receipts2[2], 2) == (mark2, 43u64));
        assert(rights1.0 != rights2.0);
        assert(publication_id(receipts1[0]) == (rights1.0, generation, 0int));
        assert(publication_id(receipts1[1]) == (rights1.0, generation, 1int));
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
    with Tracked(shared): Tracked<&Shared<T, S>>,
        Tracked(instance): Tracked<&TicketInstance>,
        Tracked(batch): Tracked<Batch<T, S>>,
        Tracked(seen): Tracked<&mut ViewSeen>,
        Ghost(window): Ghost<Window<T, S>>,
        Ghost(sample): Ghost<Sample>
    requires
        core.publication_window(window, shared, *instance),
        window.tail_read(sample.0),
        window.issued(sample, batch, 6, old(seen)@),
        chunk == window.pointer,
        sample.0.1@.0.observation().ticket == i64::MAX - 1,
        old(seen)@.contains(window.key.initial),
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
        let ghost first = sample.0.1@.1 / 2;
        let ghost mark0 = batch.1[first].0.right().mark.id();
        let ghost mark1 = batch.1[first + 1].0.right().mark.id();
        let ghost mark2 = batch.1[first + 2].0.right().mark.id();
        let ghost initial = drain.incoming();
        let tracked receipts;
    }
    // SAFETY: The caller grants three consecutive slots starting at the signed wrap boundary.
    unsafe {
        proof_with! { Tracked(shared), Tracked(instance), Tracked(batch), Tracked(&mut *seen),
        Ghost(window), Ghost(sample) => Tracked(receipts) }
        core.mp_publish_batch(chunk, tail, &mut drain, 3);
    }
    proof! {
        assert(receipts.contains_key(0) && receipts.contains_key(1) && receipts.contains_key(2));
        assert(!receipts.contains_key(3));
        assert(publication_id(receipts[0]) == (batch.0, window.generation, 0int));
        assert(publication_id(receipts[1]) == (batch.0, window.generation, 1int));
        assert(publication_id(receipts[2]) == (batch.0, window.generation, 2int));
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
