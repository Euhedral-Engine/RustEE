// verus: proven
//! A winning reservation holds the chunk of the generation it sampled, and a stale sampler
//! cannot win once another producer has moved the tail.

use crate::queues::chunk::Chunk;
use crate::queues::chunk::raw_owner::{DetachedChunk, borrow_raw};
use crate::queues::core::ProducerState;
use crate::queues::core_config::Config;
use crate::queues::queue_utils::{INCREMENT, RESIZING, rounded_power_of_two};
use crate::queues::sp_access::QueueWord;
use crate::queues::sp_access::verus::{ChunkGenerations, ResizeSample};
use crate::queues::verus::sp_credit::{represents, sees_latest};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
fn a_winning_reservation_borrows_the_sampled_generations_chunk() {
    let config = Config::new(2);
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
        let tracked mut entry;
        let tracked entry_seen;
    }
    let first_chunk = {
        proof_with! { => (Tracked(entry), Tracked(entry_seen), _, _, _, _) }
        Chunk::<u64>::new(2)
    };
    proof_decl! {
        ThreadView::contains_refl(entry_seen@);
        let ghost link_slot = first_chunk.physical_slot(1).1;
        let ghost successor_cell = first_chunk.successor_location();
        let tracked ready;
        let tracked lease;
    }
    let owner = {
        proof_with! { => Tracked(ready) }
        DetachedChunk::from_box(first_chunk)
    };
    let pointer = {
        proof_with! { => Tracked(lease) }
        owner.into_raw_parts()
    };
    proof_decl! {
        let tracked tickets;
        let tracked mut head;
        let tracked mut seen;
    }
    let (tail_word, head_word, epoch_word) = {
        proof_with! { Tracked(&mut entry), Tracked(entry_seen) => (Tracked(tickets), Tracked(head), _, Tracked(seen)) }
        QueueWord::new_tickets(&config)
    };
    proof_decl! {
        let tracked mut chunk_word;
        let tracked chunk_seen;
        let ghost chunk_stamp;
    }
    let producer = {
        proof_with! { => (Tracked(chunk_word), Tracked(chunk_seen), Ghost(chunk_stamp), _) }
        ProducerState::<Chunk<u64>>::new(epoch_word, pointer)
    };
    proof_decl! {
        let ghost initial = tickets.positions();
        let tracked (mut tail, mut epoch, Ghost(words), mut progress, mut epochs) = tickets.into_mp();
        // Every producer starts from the queue's publication, which carries the first chunk.
        let tracked mut seen = seen.join(ready).join(chunk_seen);
        let ghost base = seen@;
        assert(tail.hist().value(initial.tail_stamp) == 0);
        let tracked mut ledger = ChunkGenerations::start(
            chunk_word, tail, chunk_stamp, initial.tail_stamp, pointer, chunk_seen@, base, lease,
        );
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
        let ghost claim_event;
    }
    let claim = {
        proof_with! { Tracked(&mut tail), Tracked(&epoch), Tracked(&mut progress), Tracked(&epochs), Tracked(&mut seen),
        Ghost(first_tail), Ghost(first_epoch), Ghost(words), Ghost((0int, 2int)), Ghost(INCREMENT) => (_, Ghost(claim_event)) }
        tail_word.mp_claim::<true>(first, INCREMENT)
    };
    proof_decl! {
        assert(claim == Ok(0));
        let ghost stamp = first_tail.observation().stamp;
        assert(prior_tail.hist().is_max_timestamp(stamp));
        assert(prior_tail.hist().value(stamp) == 0);
        assert(before_read.contains(first_tail.observation().message));
        assert(before_read.contains(base));
        ledger.sampled_generation(chunk_word, prior_tail, stamp, before_read, read.timestamp, sampled);
        ThreadView::contains_trans(prior_view, before_read, ledger.lease(read.timestamp).initialized_at());
        ThreadView::contains_trans(seen@, prior_view, ledger.lease(read.timestamp).initialized_at());
        assert(prior_view.contains(before_read));
        assert(seen@.contains(base));
        let ghost sampled_slots = ledger.slots();
        ledger.advance(chunk_word, prior_tail, tail, prior_view, seen@, 0, 2, claim_event);
        assert(ledger.holds(read.timestamp));
        assert(ledger.slots() == sampled_slots);
        assert(ledger.lease(read.timestamp).chunk_value().slot_values().len() == ledger.slots());
    }
    proof_decl! {
        assert(ledger.holds(read.timestamp));
        let tracked held = ledger.borrow_lease(read.timestamp);
        assert(ledger.lease(read.timestamp).binds(sampled));
        assert(seen@.contains(ledger.lease(read.timestamp).initialized_at()));
    }
    // SAFETY: The claim won at the sampled write, so the pointer is that generation's live chunk.
    let granted = verus_exec_expr! { unsafe {
        borrow_raw(sampled, Tracked(held), Tracked(&seen))
    } };
    proof! {
        assert(granted.slot_values().len() == ledger.slots());
    }

    // A claim that sampled the first write cannot win once another producer has moved the tail.
    let stale = {
        proof_with! { Tracked(&mut tail), Tracked(&epoch), Tracked(&mut progress), Tracked(&epochs), Tracked(&mut stale_seen),
        Ghost(first_tail), Ghost(first_epoch), Ghost(words), Ghost((0int, 2int)), Ghost(INCREMENT) => (_, _) }
        tail_word.mp_claim::<true>(first, INCREMENT)
    };
    proof! {
        assert(stale.is_err());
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
        assert(current == 2 && exhausted == current);
        assert(sampled_tail.observation().stamp == occupied);
        assert(sampled_epoch.observation().stamp == initial.epoch_stamp);
        let ghost resize_sample = ResizeSample {
            tail: words.tail(), epoch: words.epoch(),
            tail_stamp: sampled_tail.observation().stamp,
            epoch_stamp: sampled_epoch.observation().stamp,
            ticket: current, logical_tail: 2, window: 2,
            link_slot, successor_cell,
        };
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
        ledger.advance(chunk_word, frozen_from, tail, frozen_view, resize_seen@, 2, 2 | RESIZING, frozen_event);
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
        ledger.stage_chunk(lease_next, &resize, tail, before_write, chunk_word, write_from, resize_seen@, next_pointer, wrote);
        assert(ledger.staged() == Some(wrote.timestamp));
    }
}
