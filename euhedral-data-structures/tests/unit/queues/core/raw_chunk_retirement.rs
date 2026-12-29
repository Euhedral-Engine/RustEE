// verus: proven
use super::chunk::raw_owner::{ChunkLease, DetachedChunk};
use super::chunk::retirement_chain::withdraw_chain;
use super::chunk::retirement_generation::final_access;
use super::chunk::retirement_generation::{FinalSlot, complete_entry, next_generation};
use super::chunk::retirement_single::SingleFinal;
use super::chunk::retirement_single_chain as single_chain;
use super::chunk::sealed::Sealed;
use super::chunk::successor::verus::{LinkHandoff, LinkPublication, StagedSuccessor};
use super::chunk::{Chunk, TaggedSlot};
use super::consumer_claim::teardown::FreeRoles;
use super::core::assembly::HeadChunkPointsTo;
use super::core::assembly::RawUnifiedActiveFront;
use super::core::{ConsumerState, Core};
use super::sp_access::verus::multi_producer::live::{
    ConsumerCursor, LiveKey, LiveState, gen_entry_valid, gen_entry_valid_fields, live_inv,
};
use super::sp_access::verus::{EntryRight, HeadCursor, HeadRight};
use super::verus::chunk_window::{RingInvariant, SideRight};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, load_relaxed, store_release};
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::arithmetic::power2::lemma_pow2_unfold;
use vstd::arithmetic::power2::pow2;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(result => ensures result.slot_values().len() == len)]
fn the_matching_allocation_returns_to_the_box(len: usize) -> Box<Chunk<u64>> {
    proof_decl! {
        let tracked _entry;
        let tracked _seen;
        let tracked _slots;
        let tracked next;
        let tracked _next_view;
        let ghost _next_stamp;
        let tracked mut view;
        let tracked custody;
    }
    let boxed = {
        proof_with! { => (Tracked(_entry), Tracked(_seen), Tracked(_slots), Tracked(next), Tracked(_next_view), Ghost(_next_stamp)) }
        Chunk::<u64>::new(len)
    };
    let owner = {
        proof_with! { => Tracked(view) }
        DetachedChunk::from_box(boxed)
    };
    let pointer = {
        proof_with! { => Tracked(custody) }
        owner.into_raw_parts()
    };
    proof! { ThreadView::contains_refl(view@); }
    proof_decl! { let ghost read; }
    // SAFETY: No other owner has received the initial chunk.
    let (recovered, successor) = unsafe {
        proof_with! { Tracked(custody), Tracked(&next), Tracked(&mut view) => Ghost(read) }
        crate::queues::chunk::raw_owner::reclaim_chunk(pointer)
    };
    proof! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        assert(successor == ptr::null_mut::<Chunk<u64>>());
    }
    recovered
}

#[verus_verify]
#[verus_spec(
    with Tracked(predecessor): Tracked<ChunkLease<u64>>,
        Tracked(tag): Tracked<AtomicPointsTo<u8>>,
        Tracked(next): Tracked<AtomicPointsTo<*mut Chunk<u64>>>,
        Tracked(rest): Tracked<<TaggedSlot<u64> as Sealed>::Initialization>,
        Tracked(cell): Tracked<<TaggedSlot<u64> as Sealed>::LinkCell>,
        Tracked(own_entry): Tracked<EntryRight>,
        Tracked(staged): Tracked<StagedSuccessor<u64, TaggedSlot<u64>>>,
        Tracked(link): Tracked<LinkHandoff<Chunk<u64>>>,
        Tracked(publication): Tracked<&LinkPublication<Chunk<u64>, u8>>,
        Tracked(pointer): Tracked<&mut HeadChunkPointsTo<*mut Chunk<u64>>>,
        Tracked(right): Tracked<&mut HeadRight>, Tracked(cursor): Tracked<&mut HeadCursor>,
        Tracked(entry): Tracked<&mut EntryRight>, Tracked(seen): Tracked<&mut ViewSeen>,
        Tracked(ring): Tracked<&RingInvariant<Chunk<u64>>>, Tracked(returner): Tracked<&mut SideRight>
    requires
        core.growing_handoff_ready(chunk, head, predecessor, tag, next, rest, cell, own_entry,
            staged, link, *publication, *old(pointer), *old(right), *old(cursor), *old(entry), old(seen)@, *ring, *old(returner)),
        core.growing_recycler().max_spec() == 1,
        old(returner)@.position == 0, old(returner)@.peer_position == 0,
        !old(entry).initial_entered(),
    ensures final(returner)@.position == 1,
)]
unsafe fn the_first_return_stages_the_predecessor_in_the_capacity_one_recycler(
    core: &Core<u64>,
    chunk: *mut Chunk<u64>,
    head: i64,
) {
    proof_decl! {
        let ghost original = predecessor.chunk_value();
        let ghost before = seen@;
        let ghost prior_entry = *entry;
        let ghost events;
        let ghost transfer;
        let tracked dropped;
    }
    // SAFETY: The caller supplies the sole consumer's predecessor and vacant remainder.
    unsafe {
        proof_with! { Tracked(predecessor), Tracked(tag), Tracked(next), Tracked(rest), Tracked(cell), Tracked(own_entry),
        Tracked(staged), Tracked(link),
        Tracked(publication), Tracked(pointer), Tracked(right), Tracked(cursor), Tracked(entry),
        Tracked(seen), Tracked(ring), Tracked(returner) => (_, Ghost(events), Ghost(transfer), Tracked(dropped)) }
        core.sc_advance_chunk(chunk, head);
    }
    proof_decl! {
        assert(dropped.is_none());
        assert(transfer matches Some((ticket, lease)) && ticket == 0
            && lease.lease.value().same_cells(&original) && lease.lease.value().recycle_ready() && lease.lease.pointer().addr() != 0
            && ring.constant().index(ticket) < ring.constant().cells.len()
            && lease.loc() == ring.constant().cells[ring.constant().index(ticket) as int]);
        assert(events.followed.before() == before);
        assert(events.entry.read.order == Ordering::Relaxed);
        assert(events.entry.read.timestamp == prior_entry.reset());
        assert(load_relaxed(prior_entry.word(), events.boundary.floor().seen, events.entry.after_read,
            false, events.entry.read.timestamp, events.entry.read.message_view));
        assert(entry.entry().unwrap().floor == events.boundary.floor());
        assert(events.entry.write matches Some(write) && write.timestamp == entry.latest()
            && write.order == Ordering::Release && write.timestamp > prior_entry.reset()
            && store_release(prior_entry.word(), entry.word(), events.entry.after_read, events.after_entry,
                true, write.timestamp, write.message_view));
        assert(seen@.contains(events.after_entry));
    }
}

/// The real cursor, two separate boxes and the recorded relaxed store drive the native walk.
#[verus_verify]
fn the_final_owner_recovers_both_allocations_in_link_order() {
    use crate::queues::chunk::linked_handoff::fresh_pair;
    use crate::queues::chunk::raw_owner::borrow_raw;
    use crate::queues::core_config::Config;
    use crate::queues::queue_utils::rounded_power_of_two;
    use crate::queues::sp_access::QueueWord;
    use vstd::arithmetic::power2::lemma_pow2_unfold;
    use vstd::arithmetic::power2::pow2;

    proof_decl! {
        let tracked mut entry;
        let tracked entered;
        let tracked mut next;
        let tracked initial;
        let ghost empty;
        let tracked first_view;
        let tracked first_lease;
        let tracked last;
        let tracked terminal;
        let ghost end;
        let tracked second_view;
        let tracked second_lease;
        let tracked first_slots;
        let tracked second_slots;
    }
    let first = {
        proof_with! { => (Tracked(entry), Tracked(entered), Tracked(first_slots), Tracked(next), Tracked(initial), Ghost(empty)) }
        Chunk::<u64>::new(2)
    };
    let config = Config::new(2);
    proof! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        rounded_power_of_two(2, 1);
        ThreadView::contains_refl(entered@);
        assert(config.credit_window() == 2);
    }
    let (_, head, _) = {
        proof_with! { Tracked(&mut entry), Tracked(entered) => (_, _, _, _) }
        QueueWord::new_tickets(&config)
    };
    let first_owner = {
        proof_with! { => Tracked(first_view) }
        DetachedChunk::from_box(first)
    };
    let first_ptr = {
        proof_with! { => Tracked(first_lease) }
        first_owner.into_raw_parts()
    };
    proof_decl! { let tracked cursor; }
    let consumer = {
        proof_with! { => Tracked(cursor) }
        ConsumerState::new(head, first_ptr)
    };
    let second = {
        proof_with! { => (_, _, Tracked(second_slots), Tracked(last), Tracked(terminal), Ghost(end)) }
        Chunk::<u64>::new(2)
    };
    let second_owner = {
        proof_with! { => Tracked(second_view) }
        DetachedChunk::from_box(second)
    };
    let second_ptr = {
        proof_with! { => Tracked(second_lease) }
        second_owner.into_raw_parts()
    };
    proof_decl! {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        let tracked (first_lease, a) = fresh_pair(first_lease, first_slots);
        let tracked (second_lease, b) = fresh_pair(second_lease, second_slots);
        let tracked both = a.1.join(b.1);
        let tracked before = first_view.join(initial).join(terminal);
        let tracked mut seen = before.join(both);
        let ghost prior = seen@;
        ThreadView::contains_trans(prior, before@, first_view@);
        ThreadView::contains_trans(prior, before@, initial@);
        ThreadView::contains_trans(prior, before@, terminal@);
        next.get_timestamp_monotonic(prior, initial@);
        let tracked staged;
        let ghost write;
    }
    {
        // SAFETY: The first allocation stays owned until the borrow ends.
        let chunk = verus_exec_expr! { unsafe { borrow_raw(first_ptr, Tracked(&first_lease), Tracked(&seen)) } };
        proof_with! {
            Tracked(&mut next), Tracked(&mut seen), Tracked(second_lease), Tracked(second_view),
            Tracked(None), Ghost(first_lease.chunk_value().physical_slot(1).1), Ghost(empty)
            => (Tracked(staged), _, Ghost(write))
        }
        chunk.successor().stage(second_ptr);
    }
    proof_decl! {
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        ThreadView::contains_refl(seen@);
        let tracked successor = staged.into_mp_lease(next, seen);
        ThreadView::contains_trans(seen@, prior, terminal@);
        ThreadView::contains_trans(seen@, prior, first_view@);
        last.get_timestamp_monotonic(seen@, terminal@);
        assert(last.hist().is_max_timestamp(end));
        ThreadView::contains_trans(seen@, prior, both@);
        ThreadView::contains_trans(seen@, both@, a.1@);
        ThreadView::contains_trans(seen@, both@, b.1@);
        let tracked mut packets = Map::tracked_empty();
        packets.tracked_insert(0int, a);
        packets.tracked_insert(1int, b);
        let ghost order = seq![first_ptr, second_ptr];
        let tracked mut links = Map::tracked_empty();
        links.tracked_insert(0int, (first_lease, next, Ghost(write.timestamp)));
        links.tracked_insert(1int, (successor, last, Ghost(end)));
        assert(ConsumerState::<Chunk<u64>>::remaining_chain(order, 0, links, seen@));
        assert(packets.dom() =~= links.dom());
        let ghost reads;
    }
    // SAFETY: The cursor and both complete allocation rights are held by this caller.
    unsafe {
        proof_with! { Tracked(cursor), Ghost(order), Tracked(links), Tracked(packets), Tracked(&mut seen) => Ghost(reads) }
        consumer.reclaim_remaining()
    }
    proof! {
        assert(reads.len() == 2);
        assert(reads[0].0 == first_ptr && reads[0].1 == second_ptr);
        assert(reads[0].2.timestamp == write.timestamp);
        assert(reads[1].0 == second_ptr && reads[1].1 == ptr::null_mut::<Chunk<u64>>());
        assert(reads[1].2.timestamp == end);
        assert(reads[0].3.successor_location() != reads[1].3.successor_location());
        assert(reads[0].3 == first_lease.chunk_value());
        assert(reads[1].3 == second_lease.chunk_value());
        assert(reads[0].4.terminal_ready() && reads[1].4.terminal_ready());
        assert(reads[0].4.terminal_items().dom().is_empty());
        assert(reads[1].4.terminal_items().dom().is_empty());
    }
}

/// Exercise the destructor entry point with the same permissions as the
/// queue protocol. Requiring the whole ledger and cursor rules out taking
/// a prefix of the chain or dropping an item a reader still owns.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with Ghost(key): Ghost<LiveKey<T, S>>,
        Tracked(state): Tracked<LiveState<T, S>>,
        Tracked(cursor): Tracked<ConsumerCursor<T, S>>,
        Tracked(view): Tracked<&mut ViewSeen>
    requires
        final_access(key, state, old(view)@),
        key.consumer_cursor_ready(cursor, old(view)@),
        cursor.head_chunk matches Some(head) && head.id() == consumer.head_chunk_id(),
    ensures final(view)@.contains(old(view)@),
    opens_invariants any
)]
fn cleanup_covers_the_unread_publications<T, S: FinalSlot<T>>(
    consumer: &ConsumerState<Chunk<T, S>>,
) {
    proof_decl! {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        reveal(complete_entry);
        let ghost prior = state;
        let ghost seen = view@;
        let tracked (head, suffix, Ghost(order)) = withdraw_chain(key, state, cursor, *view);
        let tracked (words, packets, Ghost(indices), Ghost(end)) = suffix;
        assert forall |i: int| 0 <= i < order.len() implies {
            let recovered = #[trigger] words[i].0.chunk_value();
            &&& recovered.terminal_empty()
            &&& recovered.slot_values().len() <= usize::MAX
            &&& seen.contains(packets[i].1@)
            &&& S::suffix(recovered.slot_values(), packets[i].0, 0, packets[i].1@)
        } by {
            let g = indices[i];
            assert(complete_entry(prior, g, (words[i], packets[i].0, Ghost(next_generation(prior, g))), seen));
            reveal(live_inv);
            reveal(gen_entry_valid_fields);
            assert(gen_entry_valid(key, prior, g));
        };
        let ghost reads;
    }
    // SAFETY: Both the consumer cursor and all tracked generation owners
    // were withdrawn from the live protocol before starting the traversal.
    unsafe {
        proof_with! {
            Tracked(head), Ghost(order), Tracked(words), Tracked(packets), Tracked(&mut *view)
            => Ghost(reads)
        }
        consumer.reclaim_remaining()
    }
    proof! {
        assert(reads.len() == end);
        assert forall |p: int| #[trigger] prior.pub_table@.contains_key(p)
            && prior.consumer_auth@.gen_consumed <= p implies {
            exists |i: int| 0 <= i < reads.len()
                && #[trigger] reads[i].4.terminal_items().contains_key(p)
                && reads[i].4.terminal_items()[p] == prior.pub_table@[p].2
        } by {
            let i = choose |i: int| 0 <= i < end && #[trigger] S::items(packets[i].0).contains_key(p);
            assert(reads[i].4.terminal_items() == S::items(packets[i].0));
            assert(reads[i].4.terminal_items().contains_key(p));
        };
        assert forall |i: int, p: int| 0 <= i < end && #[trigger] reads[i].4.terminal_items().contains_key(p)
            implies {
            &&& prior.pub_table@.contains_key(p)
            &&& prior.consumer_auth@.gen_consumed <= p
            &&& reads[i].4.terminal_ready()
            &&& reads[i].4.terminal_items()[p] == prior.pub_table@[p].2
            &&& indices[i] == prior.pub_table@[p].0
            &&& forall |j: int| 0 <= j < end && #[trigger] reads[j].4.terminal_items().contains_key(p)
                ==> j == i
        } by {
            assert(S::items(packets[i].0).contains_key(p));
            assert forall |j: int| 0 <= j < end && #[trigger] reads[j].4.terminal_items().contains_key(p)
                implies j == i by {
                assert(S::items(packets[j].0).contains_key(p));
            };
        };
    }
}

/// A fresh two-slot queue has room for at most two data positions in
/// any one allocation. Three successful offers therefore force a link.
/// Peek leaves the first payload on loan through the parked cursor.
#[verus_verify]
#[verus_spec(opens_invariants any)]
fn the_parked_front_and_the_later_chunk_reach_cleanup<T, S: SingleFinal<T>>(
    first: T,
    second: T,
    third: T,
) {
    proof_decl! {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        crate::queues::verus::chunk_reuse::capacity_limit();
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        lemma_pow2_unfold(1);
        assert(pow2(1) == 2);
        crate::queues::verus::queue_utils::rounded_power_of_two(2, 1);
        let tracked producer;
        let tracked mut writer_view;
        let tracked consumer;
        let tracked reader_view;
        let tracked reader;
        let tracked writer;
    }
    let mut core = {
        proof_with! { Ghost(false), Ghost(true), Ghost(false), Ghost(false) =>
            (Tracked(producer), Tracked(writer_view), Tracked(consumer), Tracked(reader_view),
             Tracked(reader), Tracked(writer), _, _, _, _)
        }
        Core::<T, S>::new_growing(2, 0, true, true)
    };
    proof_decl! {
        let tracked role = producer.tracked_unwrap();
        let tracked other = consumer.tracked_unwrap();
        let tracked state = writer.tracked_unwrap().into_progress(core.role_fields().producer_flag().id(), role.stamp());
        let tracked (_, mut physical, _) = reader.tracked_unwrap().into_spsc(
            core.role_fields().consumer_flag().id(), other.stamp(),
        );
        let tracked w1;
        let tracked w2;
        let tracked w3;
        let tracked p1;
        let tracked p2;
        let tracked sent;
    }
    // SAFETY: The initial producer role and its successive writer states
    // authorize exactly these three calls. The consumer has not run yet.
    let _one = unsafe {
        proof_with! { Tracked(state), Tracked(role), Tracked(&mut writer_view) => (Tracked(w1), Tracked(p1), Tracked(sent), _) }
        core.sp_offer(first)
    };
    // SAFETY: The preceding call returned the same producer role.
    let _two = unsafe {
        proof_with! { Tracked(w1), Tracked(p1), Tracked(&mut writer_view) => (Tracked(w2), Tracked(p2), _, _) }
        core.sp_offer(second)
    };
    // SAFETY: The preceding call returned the same producer role.
    let _three = unsafe {
        proof_with! { Tracked(w2), Tracked(p2), Tracked(&mut writer_view) => (Tracked(w3), _, _, _) }
        core.sp_offer(third)
    };
    proof_decl! {
        assert(_one == Ok(()) && _two == Ok(()) && _three == Ok(()));
        let tracked receipt = sent.tracked_unwrap();
        let tracked mut view = writer_view.join(reader_view);
        let ghost start = view@;
        ThreadView::contains_trans(start, reader_view@, physical@.seen);
        ThreadView::contains_trans(start, writer_view@, receipt.record().message.message);
        core.expose_consumer_mode();
        let tracked (cursor, _) = core.unpark_spsc_consumer(
            &mut physical, None, view, create_open_invariant_credit(), create_open_invariant_credit(),
            create_open_invariant_credit(), create_open_invariant_credit(),
        );
        let tracked mut active = RawUnifiedActiveFront { spsc: Some(cursor), mp: None, bmp_held: None };
        let tracked mut reading = Some(physical);
        let tracked claimed;
        let tracked empty;
    }
    // SAFETY: Only this consumer has the reader and its current cursor.
    let _peek = unsafe {
        proof_with! { Tracked(&mut active), Tracked(&mut reading), Tracked(&mut view) =>
            (Tracked(claimed), Tracked(empty))
        }
        core.sc_peek()
    };
    proof! {
        if _peek.is_none() {
            let tracked miss = empty.tracked_unwrap();
            miss.excludes_published(&receipt);
            ThreadView::contains_trans(miss.observed_from(), start, receipt.record().message.message);
            assert(false);
        }
        claimed.tracked_unwrap().agrees_with(&receipt);
        assert(*_peek.unwrap() == first);
    }
    proof_decl! {
        let tracked mut r = reading.tracked_unwrap();
        let tracked front = active.spsc.tracked_unwrap();
        let ghost before_park = view@;
        core.park_spsc_consumer(
            front, &mut r, &mut view, create_open_invariant_credit(),
            create_open_invariant_credit(), create_open_invariant_credit(),
        );
        assert(r@.front_parked && r@.published == 0);
        ThreadView::contains_trans(start, writer_view@, w3.required_view());
        ThreadView::contains_trans(before_park, start, w3.required_view());
        ThreadView::contains_trans(view@, before_park, w3.required_view());
        let ghost prior = core;
    }
    let (protocol, _owner) = core.take_growing_protocol();
    proof! {
        let tracked (head, suffix, Ghost(order)) = single_chain::withdraw_active(
            &prior, protocol.get(), w3, r, view, Some(&receipt),
        );
        assert(head.id() == _owner.head_chunk_id());
        assert(*head.value() == order[0]);
        assert(order.len() >= 2);
        let packets = suffix.1;
        assert(single_chain::in_range(0, 0, 3));
        let index = choose |i: int| 0 <= i < order.len() && #[trigger] S::items(packets[i].0).contains_key(0);
        assert(S::items(packets[index].0)[0] == first);
        assert(index == 0);
        assert(single_chain::in_range(0, 2, 3));
        let last = choose |i: int| 0 <= i < order.len() && #[trigger] S::items(packets[i].0).contains_key(2);
        assert(0 < last < order.len());
    }
}

/// Start with the final owner's actual Core and two idle roles. No
/// caller supplies a list of chunks, a list of items or any raw leases.
///
/// # Safety
/// Only the exclusive destructor may do this walk. It must never access
/// the allocation chain again.
#[verus_verify]
#[verus_spec(
    with Tracked(producer): Tracked<FreeRoles>, Tracked(consumer): Tracked<FreeRoles>,
        Tracked(seen): Tracked<ViewSeen>, Tracked(offer): Tracked<Option<&single_chain::Offer<S>>>
    requires
        old(core).growing_spsc_attached(),
        single_chain::returned(old(core).growing_protocol_opt().unwrap(), producer, consumer, seen@, offer),
    ensures
        final(core).growing_protocol_opt().is_none(),
    opens_invariants any
)]
unsafe fn final_owner_recovers_exactly_the_unread_single_producer_tickets<T, S: SingleFinal<T>>(
    core: &mut Core<T, S>,
) {
    proof_decl! {
        let ghost prior = *core;
        let ghost first = consumer.first();
        let ghost end = producer.writer_end();
    }
    let (protocol, cursor) = core.take_growing_protocol();
    proof_decl! {
        let tracked (head, suffix, Ghost(order)) = single_chain::withdraw_chain(
            &prior, protocol.get(), producer, consumer, seen, offer,
        );
        let tracked (words, packets, mut final_view) = suffix;
        let ghost reads;
    }
    // SAFETY: This destructor-only proof client owns the actual cursor,
    // the full unread suffix and one terminal packet per allocation.
    unsafe {
        proof_with! {
            Tracked(head), Ghost(order), Tracked(words), Tracked(packets), Tracked(&mut final_view)
            => Ghost(reads)
        }
        cursor.reclaim_remaining()
    }
    proof! {
        assert forall |p: int| #[trigger] single_chain::in_range(first, p, end) implies {
            exists |i: int| 0 <= i < reads.len() && #[trigger] reads[i].4.terminal_items().contains_key(p)
        } by {
            let i = choose |i: int| 0 <= i < order.len() && #[trigger] S::items(packets[i].0).contains_key(p);
            assert(reads[i].4.terminal_items() == S::items(packets[i].0));
        };
        assert forall |i: int, p: int| 0 <= i < reads.len() && #[trigger] reads[i].4.terminal_items().contains_key(p)
            implies {
            &&& first <= p < end
            &&& offer matches Some(o) ==> p == o.record().ticket ==>
                reads[i].4.terminal_items()[p] == S::item(o.record().payload)
            &&& forall |j: int| 0 <= j < reads.len() && #[trigger] reads[j].4.terminal_items().contains_key(p)
                ==> j == i
        } by {
            assert(S::items(packets[i].0).contains_key(p));
            assert forall |j: int| 0 <= j < reads.len() && #[trigger] reads[j].4.terminal_items().contains_key(p)
                implies j == i by {
                assert(S::items(packets[j].0).contains_key(p));
            };
        };
        if let Some(o) = offer {
            let ticket = o.record().ticket;
            if first <= ticket < end {
                assert(single_chain::in_range(first, ticket, end));
                let i = choose |i: int| 0 <= i < reads.len() && #[trigger] reads[i].4.terminal_items().contains_key(ticket);
                assert(reads[i].4.terminal_items()[ticket] == S::item(o.record().payload));
            }
        }
    }
}

/// The caller needs the last releases to be free and visible. The
/// per-role identities and the parked cursor then follow from the Core.
#[verus_verify]
#[verus_spec(
    with Tracked(seen): Tracked<ViewSeen>
    requires
        old(core).growing_spsc_attached(), old(core).reader_enrolled(old(core).spsc_reader_id()),
        old(core).role_fields().producer_flag().ready(),
        old(core).role_fields().consumer_flag().ready(),
    ensures
        !final(core).role_fields().producer_flag().ready(),
        !final(core).role_fields().consumer_flag().ready(),
        final(core).growing_protocol_opt().is_none(),
    opens_invariants any
)]
fn cleanup_gets_the_enrolled_roles_from_the_actual_flags<T, S: SingleFinal<T>>(
    core: &mut Core<T, S>,
) {
    let (producer, consumer) = core.take_single_roles();
    proof_decl! {
        let ghost prior = *core;
        let tracked p = producer.get();
        let tracked c = consumer.get();
        assert(p.holds_writer_role() && c.holds_reader_role());
    }
    let (protocol, owner) = core.take_growing_protocol();
    proof! {
        if !p.locked() && !c.locked() && p.visible_in(seen@) && c.visible_in(seen@) {
            assert(single_chain::returned(protocol@, p, c, seen@, None));
            let tracked (head, suffix, Ghost(order)) = single_chain::withdraw_chain(
                &prior, protocol.get(), p, c, seen, None,
            );
            assert(head.id() == owner.head_chunk_id());
            assert(single_chain::prepared(order, suffix, seen@, c.first(), p.writer_end(), None));
        }
    }
}
