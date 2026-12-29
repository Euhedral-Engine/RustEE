// verus: proven
//! A tagged consumer enters the successor and recycles the previous chunk before the tail moves.

use crate::queues::chunk::assembly::vacancy::packet::{later_vacancy, vacant_chunk};
use crate::queues::chunk::assembly::vacancy::{entry_ready, live_accepts, live_required_view};
use crate::queues::chunk::boxed_storage::VacantChunk;
use crate::queues::chunk::linked_handoff::begin_tagged_life;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::retirement::verus::{
    Cell, Record, TaggedLife, read_tagged_link, tagged_key,
};
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::successor::verus::SuccessorRead;
use crate::queues::chunk::tagged_allocation::{
    match_tagged_vacancy, project_initial_tag, tagged_vacancy_later, take_tagged_vacancy,
};
use crate::queues::chunk::tagged_payload::PublishedValue;
use crate::queues::chunk::{Chunk, ChunkPool, EMPTY, FULL, LINK, TaggedSlot};
use crate::queues::core::ConsumerState;
use crate::queues::core::assembly::HeadChunkPointsTo;
use crate::queues::sp_access::verus::{
    EntryPublication, EntryRight, HeadCursor, HeadFloor, HeadRight,
};
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
use crate::queues::verus::growing_physical::life::{Hold, PosState, Reader};
use crate::queues::verus::growing_physical::loan;
use crate::queues::verus::growing_physical::shares::guarded_key;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::ViewSeen;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::resource::frac_opt::Frac;
use vstd::resource::ghost_var::GhostVar;

use std::ptr;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

mod commit;
mod compact_link;
mod follow;
mod producer_progress;
mod recycler_view;
mod refusal;
mod slot_custody;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
#[verus_spec(
    with Ghost(slots): Ghost<Seq<TaggedSlot<u64>>>, Tracked(owner): Tracked<&Frac<ChunkLease<u64>>>,
        Tracked(life): Tracked<&mut TaggedLife<u64>>, Tracked(seen): Tracked<&mut ViewSeen>, Ghost(start): Ghost<nat>
        -> stamp: Ghost<nat>
    requires
        owner.resource().chunk_value().slot_values() == slots, slots.len() == 2, slots[0] == *slot,
        old(life).valid(), old(life).key == guarded_key(
            tagged_key(slots, 0, old(life).floor, old(life).key.registry, old(life).key.reader), owner.resource(), owner.id()),
        old(life).end == 0, old(life).consumed == 0, old(life).frozen.is_none(), old(seen)@ == old(life).floor,
        old(life).empties[0] == start, sees_latest(old(life).points[0], old(seen)@, start),
    ensures
        final(seen)@.contains(old(seen)@),
        final(life).valid(), final(life).key == old(life).key,
        final(life).end == 1, final(life).consumed == 0, final(life).frozen.is_none(), final(life).floor == old(life).floor,
        final(life).points[1] == old(life).points[1], final(life).empties[1] == old(life).empties[1],
        final(life).state(0) == PosState::Published, final(life).records[0].0.0.value().value() == 37,
        final(life).message(0) matches Some(msg) && final(seen)@.contains(msg.message),
        final(life).points[0].hist().get_value(stamp@) == Some(FULL),
        sees_latest(final(life).points[0], final(seen)@, stamp@),
)]
fn publish_before_link(slot: &TaggedSlot<u64>) {
    proof_decl! {
        life.slot_words(0);
        life.first_round_seen();
        let tracked (claim, (cell, guard)) = life.claim(seen@);
        let tracked value = take_tagged_vacancy(slots, 0, cell, seen@, *seen);
        let ghost claimed = *life;
        let tracked mut tag = life.extract_word(0);
        assert(sees_latest(tag, seen@, start));
        let tracked filled;
    }
    {
        proof_with! { Tracked(value), Tracked(&mut tag), Tracked(seen), Ghost(start) => Tracked(filled) }
        slot.publish_payload(37);
    }
    proof! {
        let tracked record = filled.pack_recorded(slots, 0, tag);
        ThreadView::contains_trans(filled.receipt().message_view, filled.staged_view(), guard.0.thread_view());
        life.publish(claimed, claim, (record, guard), tag, FULL, filled.receipt(), filled.staged_view(), seen@);
    }
    proof_decl! { let ghost stamp = filled.receipt().timestamp; }
    proof_with! { |= Ghost(stamp) }
    ()
}

#[verus_verify]
#[verus_spec(
    with Ghost(slots_seq): Ghost<Seq<TaggedSlot<u64>>>, Ghost(stamp): Ghost<nat>, Tracked(owner): Tracked<&Frac<ChunkLease<u64>>>,
        Tracked(life): Tracked<&mut TaggedLife<u64>>,
        Tracked(reader): Tracked<&mut GhostVar<Reader<Record<u64>, Cell<u64>>>>,
        Tracked(seen): Tracked<&mut ViewSeen> -> prior_slot_seen: Ghost<ThreadView>
    requires
        slots_seq.len() == 2, slots_seq[0] == *slot,
        old(life).valid(), old(life).loaned_word.is_none(), old(life).consumed == 0, old(life).state(0) == PosState::Published,
        old(life).key == guarded_key(
            tagged_key(slots_seq, 0, old(life).key.initial, old(life).key.registry, old(reader).id()), owner.resource(), owner.id()),
        old(reader)@.hold == Hold::Free, old(reader)@.consumed == 0, old(seen)@.contains(old(reader)@.floor),
        old(life).records[0].0.0.value().value() == 37,
        old(life).points[0].hist().get_value(stamp) == Some(FULL),
        sees_latest(old(life).points[0], old(seen)@, stamp),
    ensures
        final(life).valid(), final(life).loaned_word.is_none(), final(life).key == old(life).key, final(life).consumed == 1,
        final(life).points[1] == old(life).points[1],
        final(reader).id() == old(reader).id(), final(reader)@.hold == Hold::Free,
        final(reader)@.consumed == 1, final(seen)@.contains(final(reader)@.floor),
        final(seen)@.contains(old(seen)@), final(seen)@.contains(prior_slot_seen@),
        final(seen)@.contains(final(life).points[0].hist().thread_view(final(life).empties[0])),
    opens_invariants none
)]
fn consume_before_link(slot: &TaggedSlot<u64>) {
    use euhedral_weak_memory::atomic_weak::load_acquire;
    proof_decl! { life.slot_words(0); }
    proof_decl! {
        let tracked last_tag = life.points.tracked_borrow(0);
        let ghost acquired;
        let ghost before_read = seen@;
    }
    let (state, (_, observed_load)) = verus_exec_expr! {
        slot.state.observe_link::<Chunk<u64>>(Tracked(last_tag), Tracked(seen), Tracked(None))
    };
    proof! {
        acquired = observed_load@;
    }
    proof_decl! {
        assert(load_acquire(*last_tag, before_read, seen@, state, acquired.timestamp, acquired.message_view));
        assert(acquired.timestamp == stamp);
        assert(state == FULL);
        let tracked (record, guard) = life.lend(reader, acquired, before_read, seen@, state);
        let tracked full = PublishedValue::unpack_recorded(slots_seq, 0, record, life.points[0], life.messages[0].unwrap());
        let tracked readable = full.access(slot, life.points[0], *seen);
        let ghost loaned = *life;
        let ghost before_clear = seen@;
        let tracked mut last_tag = life.extract_word(0);
        let tracked retired0;
        let ghost last_clear;
        let ghost prior_slot_seen;
    }
    let item = {
        proof_with! { Tracked(readable), Tracked(&mut last_tag), Tracked(seen) => (Tracked(retired0), Ghost(last_clear), Ghost(prior_slot_seen)) }
        slot.take_payload()
    };
    proof! {
        assert(item == 37);
        match_tagged_vacancy(slots_seq, 0, retired0, seen@);
        ThreadView::contains_trans(seen@, before_clear, guard.0.thread_view());
        let tracked cell = life.take(loaned, reader, (retired0, guard), last_tag, last_clear, before_clear, prior_slot_seen, seen@);
        life.retire(reader, cell);
        assert(last_tag.hist().get_value(last_clear.timestamp) == Some(EMPTY));
    }
    proof_with! { |= Ghost(prior_slot_seen) }
    ()
}

#[verus_verify]
#[verifier::rlimit(36)]
fn the_consumer_recycles_after_link_before_the_tail_cursor_moves(
    stall: bool,
    finish_before_consuming: bool,
) {
    use crate::queues::chunk::empty_slots::{
        tagged_initialization_matches, tagged_physical_cell_matches,
    };
    use crate::queues::chunk::raw_owner::{DetachedChunk, borrow_raw, recover_raw};
    use crate::queues::chunk::retirement::sealed::SlotRetirement;
    use crate::queues::chunk::retirement::verus::growing::tagged_packet;
    use crate::queues::core::ProducerState;
    use crate::queues::core_config::Config;
    use crate::queues::queue_utils::{INCREMENT, rounded_power_of_two};
    use crate::queues::sp_access::{ChunkEntry, QueueWord};
    use crate::queues::verus::growing_physical::cleanup::quiescent;
    use crate::queues::verus::sp_credit::represents;
    use vstd::arithmetic::power2::lemma_pow2_unfold;
    use vstd::arithmetic::power2::pow2;

    proof_decl! {
        let tracked initial;
        let tracked mut first_entry;
        let tracked first_entry_seen;
        let tracked mut tickets;
        let tracked mut head_right;
        let tracked credit_seen;
        let tracked mut cache;
        let tracked mut next;
        let tracked next_seen;
        let ghost null_stamp;
        let tracked owned_seen;
        let tracked owner;
        let tracked recycle_parts;
    }
    let old_box = {
        proof_with! { => (Tracked(first_entry), Tracked(first_entry_seen), Tracked(initial), Tracked(next), Tracked(next_seen), Ghost(null_stamp)) }
        Chunk::<u64>::new(2)
    };
    let config = Config::new(2);
    proof! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        rounded_power_of_two(2, 1);
        ThreadView::contains_refl(first_entry_seen@);
        assert(config.credit_window() == 2);
    }
    let (tail_word, initial_head, initial_epoch) = {
        proof_with! { Tracked(&mut first_entry), Tracked(first_entry_seen) => (Tracked(tickets), Tracked(head_right), Tracked(cache), Tracked(credit_seen)) }
        QueueWord::new_tickets(&config)
    };
    let old_owner = {
        proof_with! { => Tracked(owned_seen) }
        DetachedChunk::from_box(old_box)
    };
    let old_pointer = {
        proof_with! { => Tracked(owner) }
        old_owner.into_raw_parts()
    };
    proof_decl! { let tracked mut head_point; }
    let consumer = {
        proof_with! { => Tracked(head_point) }
        ConsumerState::new(initial_head, old_pointer)
    };
    let head_word = consumer.head_word_ref();
    proof_decl! {
        let tracked tail_point;
        let tracked tail_initial_view;
        let ghost tail_stamp;
        let tracked mut waiting;
    }
    let producer = {
        proof_with! { => (Tracked(tail_point), Tracked(tail_initial_view), Ghost(tail_stamp), Tracked(waiting)) }
        ProducerState::new(initial_epoch, old_pointer)
    };
    proof_decl! {
        crate::queues::verus::chunk_reuse::capacity_limit();
        let ghost original = owner;
    }
    let recycler = {
        proof_with! { Ghost(live_accepts::<u64, TaggedSlot<u64>>(false, 2, consumer.head_word().loc())), Ghost(live_required_view::<u64, TaggedSlot<u64>>()), Ghost(71) => Tracked(recycle_parts) }
        ChunkPool::<u64>::new(1)
    };
    proof_decl! {
        tagged_initialization_matches(original.chunk_value().slot_values(), initial);
        project_initial_tag(original.chunk_value().slot_values(), initial, 1);
        let tracked slot_view = initial.1;
        let ghost start = initial.0[1].2@;
        let tracked (ring, _, mut ring_tail, recycler_seen) = recycle_parts;
        let tracked mut seen = owned_seen.join(next_seen).join(slot_view).join(recycler_seen).join(credit_seen).join(tail_initial_view);
        ThreadView::contains_refl(owned_seen@);
        let ghost slots_seq = original.chunk_value().slot_values();
        let ghost filled;
        project_initial_tag(slots_seq, initial, 0);
        let ghost empty_stamp = initial.0[0].2@.0;
        let tracked (mut life, mut reader, mut consumer_share) = begin_tagged_life(slots_seq, initial, &mut seen, owner, 0);
        life.points[0].get_timestamp_monotonic(seen@, slot_view@);
    }
    {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(consumer_share.borrow()), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(0) } };
        {
            proof_with! { Ghost(slots_seq), Tracked(&consumer_share), Tracked(&mut life), Tracked(&mut seen), Ghost(empty_stamp) => Ghost(filled) }
            publish_before_link(slot);
        }
        proof_decl! {
            assert(tickets.positions().tail == 0);
            assert(INCREMENT == 2) by (compute);
            assert(represents(2, tickets.positions().tail + 1 * INCREMENT as int));
            let ghost stamps = (tickets.positions().tail_stamp, tickets.positions().epoch_stamp);
        }
        {
            proof_with! { Tracked(&mut tickets), Tracked(&mut seen), Ghost(stamps), Ghost(1) => _ }
            tail_word.sp_publish_tail(2);
        }
    }
    proof_decl! {
        let tracked mut pending_tickets = Some(tickets);
        let tracked mut successor_entry;
        let tracked marker_view;
    }
    proof_decl! { let ghost original_cursor = tail_point; }
    proof_decl! { let tracked second_initial; }
    let successor_slots = {
        proof_with! { => Tracked(second_initial) }
        crate::queues::chunk::empty_slots::boxed_empty::<TaggedSlot<u64>>(2)
    };
    let successor_box = {
        proof_with! { Tracked(&mut pending_tickets), Ghost(2) => (_, _, _, Tracked(successor_entry), Tracked(marker_view)) }
        Chunk::<u64>::assemble(successor_slots, false)
    };
    proof_decl! { let tracked new_lease; let tracked new_view; }
    let successor_owner = {
        proof_with! { => Tracked(new_view) }
        DetachedChunk::from_box(successor_box)
    };
    let new_pointer = {
        proof_with! { => Tracked(new_lease) }
        successor_owner.into_raw_parts()
    };
    proof_decl! { let tracked next_tickets = pending_tickets.tracked_unwrap(); }
    {
        // The sole producer changes its local cache before publishing the link.
        let waiting_for_entry = unsafe {
            proof_with! { Tracked(&mut waiting) }
            producer.waiting()
        };
        proof_with! { Tracked(&next_tickets), Tracked(&mut cache) }
        ChunkEntry::wait_for_entry(waiting_for_entry);
    }
    proof_decl! {
        seen = seen.join(marker_view);
        let tracked staged;
        let tracked staged_link;
        let tracked published;
        let tracked released;
    }
    {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(consumer_share.borrow()), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(1) } };
        proof_decl! {
            next.get_timestamp_monotonic(seen@, next_seen@);
        }
        {
            proof_with! { Tracked(&mut next), Tracked(&mut seen), Tracked(new_lease), Tracked(new_view), Tracked(Some(&successor_entry)), Ghost(slot.state.loc()), Ghost(null_stamp) => (Tracked(staged), Tracked(staged_link), _) }
            chunk.successor().stage(new_pointer);
        }
        proof_decl! {
            let ghost before_link = seen@;
            tail_point.get_timestamp_monotonic(seen@, tail_initial_view@);
            next_tickets.tail_word().get_timestamp_monotonic(seen@, credit_seen@);
            next_tickets.epoch_word().get_timestamp_monotonic(seen@, credit_seen@);
            slot.bounded_word_is_tag();
            tagged_physical_cell_matches(*slot);
            let tracked bound = staged_link.bind_cursor(
                &tail_point, consumer_share.borrow(), &first_entry, &next_tickets, &seen, config.ring_layout(), 2, tail_stamp,
            );
            let tracked producer_receipt;
            life.first_round_seen();
            let tracked (claim, (link_cell, guard)) = life.claim(seen@);
            let tracked frozen = life.freeze(claim);
            let ghost before_store = life;
            let tracked mut tag = life.extract_word(1);
            tag.get_timestamp_monotonic(seen@, slot_view@);
        }
        {
            proof_with! { Tracked(&mut tag), Tracked(&mut seen), Tracked(bound), Tracked(&next), Ghost(start.0) => (Tracked(published), Tracked(producer_receipt)) }
            slot.state.publish_link::<Chunk<u64>>();
        }
        // The final owner can recover both boxes with a pending payload
        // in the predecessor and the LINK word still in the handoff.
        if finish_before_consuming {
            proof_decl! {
                let ghost write = published.receipt();
                assert(seen@ == write.message_view);
                tagged_vacancy_later(slots_seq, 1, link_cell, frozen.mark@.seen, seen@);
                ThreadView::contains_trans(seen@, before_link, guard.0.thread_view());
                assert(life.key.index(1) == 1);
                assert(life.valid_except_link(before_store.points[1]));
                assert(before_store.points.contains_key(1));
                assert(life.points.insert(1usize, before_store.points[1]) =~= before_store.points);
                assert(life.with_link_word(Some(before_store.points[1])) == before_store);
                assert(before_store.marks.contains_key(0));
                assert(before_store.records.contains_key(0));
                assert(before_store.loaned_word.is_none());
                ThreadView::contains_trans(seen@, before_link, before_store.floor);
                ThreadView::contains_trans(seen@, before_link, before_store.message(0).unwrap().message);
                assert forall |p: int| #[trigger] before_store.records.contains_key(p)
                    implies p == 0 by {
                    assert(before_store.marks.contains_key(p));
                };
                let tracked handoff = Some((
                    Ghost(before_store.points[1]), tag, (link_cell, guard), Ghost(write.timestamp),
                ));
                assert(quiescent(|word: u8| word == LINK, life, handoff, seen@));
                let tracked (custody, packet) = tagged_packet(slots_seq, life, handoff, consumer_share, seen);
                assert(custody == original);
                assert(TaggedSlot::<u64>::items(packet).dom() =~= set![0int]);
                assert(TaggedSlot::<u64>::items(packet)[0] == 37);
                let tracked other = staged.into_mp_lease(next, seen);
                let tracked dropped;
            }
            let mut predecessor = verus_exec_expr! {
                unsafe { recover_raw(old_pointer, Tracked(custody), Tracked(seen)) }
            };
            verus_exec_expr! { predecessor.install_terminal(Tracked(packet), Tracked(seen)) };
            {
                proof_with! { => Tracked(dropped) }
                predecessor.drop_slots();
            }
            proof! {
                assert(dropped.dom() == set![0int]);
                assert(dropped[0].value() == 37);
                assert(!dropped.contains_key(1));
                assert(predecessor.terminal_empty());
            }
            let _successor = verus_exec_expr! {
                unsafe { recover_raw(new_pointer, Tracked(other), Tracked(seen)) }
            };
            return;
        }
        proof! {
            assert(seen@.contains(before_link));
            released = producer_receipt.tracked_unwrap();
            let ghost write = published.receipt();
            let tracked record = (link_cell, Ghost((write, tag.loc())));
            tagged_vacancy_later(slots_seq, 1, link_cell, frozen.mark@.seen, write.message_view);
            ThreadView::contains_trans(write.message_view, before_link, guard.0.thread_view());
            life.link(before_store, frozen, (record, guard), tag, LINK, write, before_link, seen@);
            assert(life.consumed == 0 && life.state(0) == PosState::Published);
            assert(life.frozen == Some(1) && life.state(1) == PosState::Linked);
        }
    }
    proof_decl! {
        let tracked producer_view = seen;
        let tracked new_owner;
        let ghost cleared;
        let ghost reset;
        let ghost followed_reset;
        let ghost linked_next = next;
    }
    proof_decl! { let ghost prior_slot_seen; }
    proof_decl! { let tracked mut cursor; }
    let first_head = {
        proof_with! { Tracked(&head_right), Tracked(&mut seen), Ghost(1) => (Tracked(cursor), _) }
        head_word.sc_load_head()
    };
    {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(consumer_share.borrow()), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(0) } };
        proof_decl! { life.points[0].get_timestamp_monotonic(seen@, producer_view@); }
        proof_with! { Ghost(slots_seq), Ghost(filled), Tracked(&consumer_share), Tracked(&mut life), Tracked(&mut reader),
        Tracked(&mut seen) => Ghost(prior_slot_seen) }
        consume_before_link(slot);
    }
    let boundary_ticket = {
        proof_with! { Tracked(&mut cursor) }
        QueueWord::sc_advance::<false>(first_head)
    };
    {
        proof_with! { Tracked(&mut head_right), Tracked(&mut seen), Tracked(cursor) => _ }
        head_word.sc_publish_head(boundary_ticket);
    }
    proof_decl! { let tracked mut cursor; }
    let head_ticket = {
        proof_with! { Tracked(&head_right), Tracked(&mut seen), Ghost(1) => (Tracked(cursor), _) }
        head_word.sc_load_head()
    };
    proof_decl! {
        assert(cursor.position().logical() == 2 * reader@.consumed);
        assert(successor_entry.start() == cursor.position().logical());
        let tracked vacancy_rest;
        let tracked recovered;
        let tracked link_cell;
        let tracked mut tag;
    }
    let followed = {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(consumer_share.borrow()), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(1) } };
        proof_decl! {
            let ghost before = seen@;
            let ghost link_read;
            let tracked observed;
            let tracked point = life.points.tracked_borrow(1);
            point.get_timestamp_monotonic(seen@, producer_view@);
        }
        let (word, (token, observed_load)) = verus_exec_expr! {
            slot.state.observe_link::<Chunk<u64>>(Tracked(point), Tracked(&mut seen), Tracked(Some(&published)))
        };
        proof! {
            observed = token.get();
            link_read = observed_load@;
        }
        proof_decl! {
            assert(word == LINK);
            assert(link_read.timestamp == published.receipt().timestamp);
            let tracked acquired = observed.tracked_unwrap();
            let tracked result = read_tagged_link(slots_seq, life, &reader, &consumer_share, &published, &acquired, before, seen);
            vacancy_rest = result.0;
            link_cell = result.1;
            tag = result.2;
            recovered = result.3;
        }
        proof_with! { Tracked(&mut tag), Tracked(&mut next), Tracked(staged), Tracked(acquired), Tracked(&published),
        Tracked(&mut seen), Ghost(successor_entry.activation()) =>
        (Tracked(new_owner), Ghost(cleared), Ghost(reset), Ghost(followed_reset)) }
        follow::follow_and_clear(chunk, slot)
    };
    proof_decl! {
        let ghost (followed_read, before_reset, after_reset) = followed_reset;
        consumer_share.combine(recovered);
        let tracked (owner, _) = consumer_share.take_resource();
    }
    proof_decl! {
        assert(seen@.contains(TaggedSlot::<u64>::vacancy_view(vacancy_rest)));
        let tracked full = TaggedSlot::<u64>::complete_vacancy(slots_seq, vacancy_rest, 1, link_cell, tag,
            cleared.timestamp, seen);
        let tracked packet_entry = first_entry;
        packet_entry.word().get_timestamp_monotonic(seen@, first_entry_seen@);
        assert(sees_latest(next, seen@, reset.timestamp)) by {
            next.get_timestamp_monotonic(seen@, after_reset);
        }
        let tracked vacancy = (full, next, Ghost(reset.timestamp), packet_entry);
        assert(vacant_chunk(original.chunk_value(), vacancy, seen@));
        assert(entry_ready(false, vacancy, consumer.head_word().loc()));
    }
    proof_decl! {
        let tracked mut consumer_view = seen;
        let ghost floor;
        let ghost marker_event;
        let ghost marker_after;
    }
    // The predecessor can return while a successor claimant still owns its first slot.
    if stall {
        proof_decl! {
            let ghost later_slots = new_owner.chunk_value().slot_values();
            tagged_initialization_matches(later_slots, second_initial);
            let tracked mut later_seen = seen.join(second_initial.1);
            let tracked (mut later_life, later_reader, later_consumer) =
                begin_tagged_life(later_slots, second_initial, &mut later_seen, new_owner, 1);
            later_life.first_round_seen();
            let tracked (later_right, (cell, share)) = later_life.claim(later_seen@);
            let tracked paused = loan::receive(share, later_seen);
        }
        {
            proof_with! { Tracked(&mut head_point), Tracked(&mut head_right), Tracked(&mut cursor),
            Tracked(later_consumer.borrow()), Tracked(owner), Tracked(vacancy), Ghost(followed_read),
            Ghost(prior_slot_seen),
            Tracked(&mut successor_entry), Tracked(&ring), Tracked(&mut ring_tail), Tracked(&mut consumer_view)
            => (Ghost(floor), Ghost(marker_event), Ghost(marker_after)) }
            enter_and_return_predecessor(&consumer, &recycler, old_pointer, followed, head_ticket);
        }
        // SAFETY: The unconsumed successor grant owns a share of this allocation.
        let current = verus_exec_expr! { unsafe { borrow_raw(followed, Tracked(paused.borrow()), Tracked(&later_seen)) } };
        proof! {
            assert(later_right.position == 1);
            assert(later_life.state(1) == PosState::Claimed);
            assert(current.slot_values() == later_slots);
            assert(*head_point.value() == followed);
            assert(floor.position == 2);
        }
        return;
    }
    {
        proof_with! { Tracked(&mut head_point), Tracked(&mut head_right), Tracked(&mut cursor),
        Tracked(&new_owner), Tracked(owner), Tracked(vacancy), Ghost(followed_read),
        Ghost(prior_slot_seen),
        Tracked(&mut successor_entry), Tracked(&ring), Tracked(&mut ring_tail), Tracked(&mut consumer_view)
        => (Ghost(floor), Ghost(marker_event), Ghost(marker_after)) }
        enter_and_return_predecessor(&consumer, &recycler, old_pointer, followed, head_ticket);
    }
    proof! {
        assert(*head_point.value() == new_pointer);
        assert(followed == new_pointer);
        assert(floor.position == 2);
        assert(cleared.order == Ordering::Relaxed);
        assert(floor.seen.contains(prior_slot_seen));
        assert(successor_entry.entry().unwrap().floor == floor);
        assert(marker_event.write.unwrap().message_view.contains(floor.seen));
        assert(marker_event.write.unwrap().order == Ordering::Release);
        assert(tail_point == original_cursor);
        assert(tail_point.hist().is_singleton(tail_stamp, (old_pointer, tail_initial_view@)));
    }
    proof! {
        tail_point.get_timestamp_monotonic(producer_view@, tail_initial_view@);
        assert(sees_latest(tail_point, producer_view@, tail_stamp));
        next_tickets.tail_word().get_timestamp_monotonic(producer_view@, credit_seen@);
        next_tickets.epoch_word().get_timestamp_monotonic(producer_view@, credit_seen@);
        assert(next_tickets.visible(producer_view@));
        assert(consumer_view@.contains(successor_entry.reset_seen()));
    }
    {
        proof_with! { Tracked(tail_point), Tracked(producer_view), Tracked(next_tickets), Tracked(cache),
        Tracked(released), Ghost(tail_stamp), Tracked(new_owner), Tracked(successor_entry),
        Tracked(consumer_view), Ghost(marker_after), Ghost(marker_event), Ghost(floor), Tracked(waiting) }
        producer_progress::finish_producer_progress(&producer, &config, followed);
    }
}

#[verus_verify]
#[verus_spec(
    with Tracked(point): Tracked<&mut HeadChunkPointsTo<*mut Chunk<u64>>>,
        Tracked(head): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
        Tracked(owner): Tracked<&ChunkLease<u64>>, Tracked(original): Tracked<ChunkLease<u64>>,
        Tracked(vacancy): Tracked<VacantChunk<u64, TaggedSlot<u64>>>,
        Ghost(followed): Ghost<SuccessorRead<Chunk<u64>>>,
        Ghost(earlier_slot): Ghost<ThreadView>, Tracked(entry): Tracked<&mut EntryRight>,
        Tracked(ring): Tracked<&RingInvariant<Chunk<u64>>>, Tracked(side): Tracked<&mut SideRight>,
        Tracked(view): Tracked<&mut ViewSeen>
        -> completed: (Ghost<HeadFloor>, Ghost<EntryPublication>, Ghost<ThreadView>)
    requires
        old(point).id() == consumer.head_chunk_id(), *old(point).value() == old_pointer,
        owner.binds(successor), followed.write().cell.lease == owner.allocation_identity(),
        followed.write().cell.lease.pointer() == successor,
        old(view)@.contains(followed.after()), old(view)@.contains(owner.initialized_at()),
        old(entry).activation().0 == owner.chunk_value().entry_location(),
        followed.write().activation == Some(old(entry).activation()),
        consumer.head_word().loc() == old(head).word().loc(),
        old(cursor).current_for(*old(head)), old(cursor).at(ticket), !old(cursor).position().pending,
        old(entry).valid(), old(entry).owner() == Some(consumer.head_word().loc()),
        !old(entry).initial_entered(), old(entry).entry().is_none(),
        old(entry).start() == old(cursor).position().logical(), old(entry).start() == 2,
        old(view)@.contains(old(entry).reset_seen()), old(view)@.contains(earlier_slot),
        sees_latest(old(head).word(), old(view)@, old(head).tip()),
        original.binds(old_pointer), old(view)@.contains(original.initialized_at()),
        original.chunk_value().terminal_empty(), original.chunk_value().recycle_view().is_none(),
        vacant_chunk(original.chunk_value(), vacancy, old(view)@),
        recycler.ring_matches(*ring), recycler.max_spec() == 1,
        original.chunk_value().slot_values().len() == 2,
        entry_ready(false, vacancy, consumer.head_word().loc()),
        (ring.constant().accepts) == (live_accepts::<u64, TaggedSlot<u64>>(false, 2, consumer.head_word().loc())),
        (ring.constant().required_view) == (live_required_view::<u64, TaggedSlot<u64>>()),
        old(side).id() == ring.constant().tail_owner, !old(side)@.pending,
        old(side)@.position == 0, old(side)@.peer_position == 0,
        old(view)@.contains(old(side)@.view),
    ensures
        *final(point).value() == successor,
        final(entry).valid(), final(entry).activation() == old(entry).activation(),
        final(entry).owner() == old(entry).owner(), final(entry).start() == old(entry).start(),
        final(entry).reset_seen() == old(entry).reset_seen(),
        final(entry).initial_entered() == old(entry).initial_entered(),
        final(entry).entry().is_some(), final(entry).entry().unwrap().floor == completed.0@,
        completed.0@.position == 2, completed.0@.seen.contains(earlier_slot),
        completed.1@.write.is_some(), completed.1@.write.unwrap().order == Ordering::Release,
        completed.1@.write.unwrap().message_view.contains(completed.0@.seen),
        completed.1@.write.unwrap().timestamp == final(entry).latest(),
        sees_latest(final(entry).word(), completed.2@, final(entry).latest()),
        final(view)@.contains(completed.2@), final(view)@.contains(old(view)@),
        final(side)@.position == 1,
    opens_invariants any
)]
fn enter_and_return_predecessor(
    consumer: &ConsumerState<Chunk<u64>>,
    recycler: &ChunkPool<u64>,
    old_pointer: *mut Chunk<u64>,
    successor: *mut Chunk<u64>,
    ticket: i64,
) {
    proof_decl! { let ghost before = view@; let ghost entry_view = view@; let tracked boundary; let ghost boundary_write; }
    unsafe {
        proof_with! { Tracked(point), Tracked(head), Tracked(cursor), Tracked(&*entry),
        Tracked(&mut *view), Tracked(owner), Ghost(followed) => (Tracked(boundary), Ghost(boundary_write)) }
        consumer.advance_chunk_boundary(successor, ticket);
    }
    proof_decl! {
        let ghost floor = boundary.floor();
        assert(boundary_write.order == Ordering::Release);
        assert(floor.seen.contains(before));
        let ghost marker_event;
    }
    unsafe {
        proof_with! { Tracked(&*point), Tracked(owner), Tracked(entry),
        Tracked(&mut *view), Tracked(boundary) => Ghost(marker_event) }
        consumer.publish_successor_entry(successor);
    }
    proof_decl! {
        let ghost marker_after = view@;
        let ghost original_chunk = original.chunk_value();
        assert(sees_latest(entry.word(), marker_after, entry.latest()));
        later_vacancy(original_chunk, vacancy, entry_view, view@);
        let ghost inserted;
        let tracked dropped;
    }
    unsafe {
        proof_with! { Tracked(original), Tracked(vacancy), Tracked(ring), Tracked(side), Tracked(view),
        Ghost(false), Ghost(2), Ghost(consumer.head_word().loc()) => (Ghost(inserted), Tracked(dropped)) }
        recycler.return_retired(old_pointer);
    }
    proof! {
        assert(side@.position == 1);
        assert(dropped.is_none());
        assert(inserted.unwrap().1.lease.value().same_cells(&original_chunk));
        assert(inserted.unwrap().1.lease.value().recycle_ready());
    }
    proof_with! { |= (Ghost(floor), Ghost(marker_event), Ghost(marker_after)) }
    ()
}
