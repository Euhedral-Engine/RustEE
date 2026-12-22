// verus: proven
//! A bounded Core supplies role and cursor authority for two detached native slots.

use crate::queues::chunk::compact_payload::{CompactPublication, physical as compact};
use crate::queues::chunk::tagged_allocation::{
    match_tagged_vacancy, tagged_vacancy, take_tagged_vacancy,
};
use crate::queues::chunk::tagged_payload::{PublishedValue, physical as tagged};
use crate::queues::chunk::{CompactPointer, EMPTY, FULL, PointerSlot, SlotStorage, TaggedSlot};
use crate::queues::core::Core;
use crate::queues::core::assembly::activation::BoundedStart;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::terminal::{
    TerminalParts, prepare_terminal, take_terminal,
};
use crate::queues::verus::bounded_physical::{
    CellHistory, PhysicalKey, ReaderProgress, pack_physical,
};
use crate::queues::verus::bounded_spsc::{BoundedKey, RearReservation, Window};
use crate::queues::verus::front_history::{FrontMessage, record_publication};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, store_insert_history,
};
use euhedral_weak_memory::thread_view::{
    Objective, ThreadView, ViewAt, ViewSeen, group_thread_view_axioms,
};
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

proof fn reserve_first<T, S: SlotStorage<T>, R>(
    core: &Core<T, S>, tracked start: BoundedStart<T, S>, tracked role: RoleRight,
    cells: Seq<CellId>,
) -> (tracked out: (Ghost<BoundedKey>, Window<R>, RearReservation))
    requires core.starts_bounded(1, start), cells.len() == 2,
        role.matches(&core.role_fields().producer_flag()),
    ensures
        out.0@.cells == cells, out.0@.capacity == 1,
        out.1.valid(out.0@), out.1.end() == 0, out.1.first() == 0,
        out.1.reservation() == Some(0), out.2.matches(out.0@, 0),
        out.1.claim.is_none(), out.1.retired == Map::empty(),
{
    let tracked (_, tickets, head, entry, _, _) = core.into_bounded_start(1, start);
    let ghost key = BoundedKey {
        head: core.head_counter().loc(), epoch: core.epoch_counter().loc(),
        tail: core.tail_counter().loc(), head_chunk: core.head_chunk_id(),
        tail_chunk: core.tail_chunk_loc(), capacity: 1, cells,
    };
    reveal_with_fuel(vstd::arithmetic::power::pow, 4);
    assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
    crate::queues::queue_utils::rounded_power_of_two(2, 1);
    let tracked mut window = Window::<R>::empty(key, head, tickets);
    let ghost floor = entry.origin();
    let tracked reservation = window.reserve(core, key, floor, role);
    (Ghost(key), window, reservation)
}

proof fn prepare_pair<R: Objective, E: Objective, V>(
    key: BoundedKey, vacancy: V, payload: spec_fn(V) -> bool,
    records: spec_fn(usize, R, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    vacant: spec_fn(usize, E, ThreadView) -> bool,
    tracked window: Window<R>, tracked reservation: RearReservation, tracked full: R,
    before: AtomicPointsTo<V>, empty_first: (nat, ThreadView),
    tracked first: AtomicPointsTo<V>, message: V, release: StoreData,
    tracked second: CellHistory<V>, tracked empty: E, seen: ThreadView,
) -> (tracked out: (Ghost<PhysicalKey<R, E, V>>, TerminalParts<R, E, V>))
    requires
        key.cells.len() == 2, window.valid(key), window.end() == 0, window.first() == 0,
        window.reservation() == Some(0), reservation.matches(key, 0),
        window.claim.is_none(), window.retired == Map::empty(),
        first.loc() == key.cells[0], second.0.loc() == key.cells[1],
        before.hist().is_singleton(empty_first.0, (vacancy, empty_first.1)),
        before.get_timestamp(empty_first.1) matches Some(stamp) && empty_first.0 <= stamp,
        second.0.hist().is_singleton(second.1@.0, (vacancy, second.1@.1)),
        second.0.get_timestamp(second.1@.1) matches Some(stamp) && second.1@.0 <= stamp,
        release.order == Ordering::Release, first.hist().is_max_timestamp(release.timestamp),
        store_insert_history(before, first, message, release.timestamp, release.message_view),
        payload(message), message != vacancy,
        records(0, full, first, FrontMessage { stamp: release.timestamp, word: message, message: release.message_view }),
        vacant(1, empty, seen),
        seen.contains(empty_first.1), seen.contains(second.1@.1), seen.contains(release.message_view),
    ensures
        out.0@.vacancy == vacancy, out.0@.records == records, out.0@.vacant == vacant,
        out.1.0.contains_key(0), out.1.0.contains_key(1),
        out.1.0[0].0 == first, out.1.0[1] == second,
        out.1.3@.0 == Map::empty().insert(0usize,
            (0int, FrontMessage { stamp: release.timestamp, word: message, message: release.message_view })),
        out.1.1[0] == (full, Ghost(release.timestamp)), out.1.2[1] == empty,
        crate::queues::verus::bounded_physical::terminal::terminal_valid(out.0@, out.1, seen),
{
    let tracked mut window = window;
    let ghost stamped = FrontMessage { stamp: release.timestamp, word: message, message: release.message_view };
    record_publication(before, first, empty_first.0, vacancy, stamped);
    let tracked _role = window.release_slot(key, full, &first, before, message, release, reservation);
    let tracked (authority, reader) = GhostVarAuth::new(ReaderProgress { ticket: 0, published: 0, claim: None, parked: false, seen });
    let ghost physical = PhysicalKey {
        window: key, vacancy, payload, claim_history: |_point: AtomicPointsTo<V>| arbitrary::<crate::queues::consumer_reader::ClaimedHistory>(),
        records, vacant, initial: seen, reader: reader.id(), writer: reader.id(),
    };
    assert(physical.index(0) == 0) by (compute);
    let tracked mut cells = Map::tracked_empty();
    cells.tracked_insert(0usize, (first, Ghost(empty_first)));
    cells.tracked_insert(1usize, second);
    let tracked mut vacancies = Map::tracked_empty();
    vacancies.tracked_insert(1usize, empty);
    let ghost publications = Map::empty().insert(0usize, (0int, stamped));
    assert forall |stamp: nat| #[trigger] first.hist().contains_timestamp(stamp) implies
        first.hist().value(stamp) == vacancy || payload(first.hist().value(stamp)) by {
        if stamp != release.timestamp {
            assert(before.hist().contains_timestamp(stamp));
            assert(stamp == empty_first.0);
        }
    };
    assert forall |stamp: nat| #[trigger] second.0.hist().contains_timestamp(stamp) implies
        second.0.hist().value(stamp) == vacancy by {
        assert(stamp == second.1@.0);
    };
    let tracked parts = pack_physical(physical, window, cells, publications, authority, vacancies);
    let tracked terminal = prepare_terminal(physical, parts, reader, seen);
    (Ghost(physical), terminal)
}

} // verus!

#[verus_verify]
fn compact_terminal_recovers_the_written_item_and_spare<T: CompactPointer>(value: T) {
    proof! { assert(1 < crate::queues::queue_utils::MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked role;
        let tracked start;
        let tracked mut first;
        let tracked first_seen;
        let ghost first_stamp;
        let tracked second;
        let tracked second_seen;
        let ghost second_stamp;
        let tracked published;
    }
    let core = {
        proof_with! { Ghost(false) => (Tracked(role), _, _, _, Tracked(start), _) }
        Core::<T, PointerSlot<T>>::bounded(1, true, false)
    };
    let mut occupied = {
        proof_with! { => (Tracked(first), Tracked(first_seen), Ghost(first_stamp)) }
        PointerSlot::<T>::initialize_payload()
    };
    let mut spare = {
        proof_with! { => (Tracked(second), Tracked(second_seen), Ghost(second_stamp)) }
        PointerSlot::<T>::initialize_payload()
    };
    proof_decl! {
        let ghost slots = seq![occupied, spare];
        let tracked (key, window, reserved) = reserve_first::<T, PointerSlot<T>, compact::PublicationParts<T>>(
            &core, start, role.tracked_unwrap(), seq![first.loc(), second.loc()]);
        let ghost before = first;
        let tracked mut seen = first_seen.join(second_seen);
        first.get_timestamp_monotonic(seen@, first_seen@);
    }
    {
        proof_with! { Tracked(&mut first), Tracked(&mut seen), Ghost(first_stamp) => Tracked(published) }
        occupied.publish_payload(value);
    }
    proof_decl! {
        let ghost receipt = published.receipt();
        let ghost raw = published.raw();
        let tracked original = published.pack_recorded(slots, 0, first);
        let tracked (physical, state) = prepare_pair(
            key@, ptr::null_mut::<u8>(), |word: *mut u8| word.addr() != 0 && word.addr() != crate::queues::queue_utils::LINK_ADDRESS,
            |index, data, point, message| compact::records(slots, index, data, point, message),
            |_, _: (), _| true, window, reserved, original, before, (first_stamp, first_seen@),
            first, raw, receipt, (second, Ghost((second_stamp, second_seen@))), (), seen@,
        );
        let tracked (rest, full, full_tip, result) = take_terminal(physical@, state, 0, seen@);
        let tracked recovered = CompactPublication::unpack_recorded(
            slots, 0, result.tracked_unwrap(), full,
            FrontMessage { stamp: receipt.timestamp, word: raw, message: receipt.message_view },
        );
        assert(recovered.item() == value);
        assert(recovered.raw() == raw);
        assert(recovered.stamp() == full_tip@);
        let tracked readable = recovered.access(&occupied, full, seen);
        let tracked (_, empty, empty_tip, missing) = take_terminal(physical@, rest, 1, seen@);
        missing.tracked_unwrap_err();
    }
    {
        proof_with! { Tracked(full), Tracked(Some(readable)), Tracked(seen), Ghost(full_tip@) }
        occupied.drop_payload_if_full();
    }
    {
        proof_with! { Tracked(empty), Tracked(None), Tracked(seen), Ghost(empty_tip@) }
        spare.drop_payload_if_full();
    }
}

#[verus_verify]
fn tagged_terminal_recovers_the_written_item_and_uninitialized_spare(value: u64) {
    proof! { assert(1 < crate::queues::queue_utils::MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked role;
        let tracked start;
        let tracked token;
        let tracked mut first;
        let tracked first_seen;
        let ghost first_stamp;
        let tracked vacant;
        let tracked second;
        let tracked second_seen;
        let ghost second_stamp;
        let tracked published;
    }
    let core = {
        proof_with! { Ghost(false) => (Tracked(role), _, _, _, Tracked(start), _) }
        Core::<u64, TaggedSlot<u64>>::bounded(1, true, false)
    };
    let mut occupied = {
        proof_with! { => (Tracked(token), Tracked(first), Tracked(first_seen), Ghost(first_stamp)) }
        TaggedSlot::<u64>::initialize_payload()
    };
    let mut spare = {
        proof_with! { => (Tracked(vacant), Tracked(second), Tracked(second_seen), Ghost(second_stamp)) }
        TaggedSlot::<u64>::initialize_payload()
    };
    proof_decl! {
        let ghost slots = seq![occupied, spare];
        let tracked (key, window, reserved) = reserve_first::<u64, TaggedSlot<u64>, tagged::PublicationParts<u64>>(
            &core, start, role.tracked_unwrap(), seq![first.loc(), second.loc()]);
        let ghost before = first;
        let tracked (empty, mut seen) = ViewAt::new_incl(vacant, first_seen.join(second_seen));
        first.get_timestamp_monotonic(seen@, first_seen@);
    }
    {
        proof_with! { Tracked(token), Tracked(&mut first), Tracked(&mut seen), Ghost(first_stamp) => Tracked(published) }
        occupied.publish_payload(value);
    }
    proof_decl! {
        let ghost receipt = published.receipt();
        let tracked original = published.pack_recorded(slots, 0, first);
        match_tagged_vacancy(slots, 1, empty, seen@);
        let tracked (physical, state) = prepare_pair(
            key@, EMPTY, |word: u8| word == FULL,
            |index, data, point, message| tagged::records(slots, index, data, point, message),
            |index, data, floor| tagged_vacancy(slots, index, data, floor),
            window, reserved, original, before, (first_stamp, first_seen@),
            first, FULL, receipt, (second, Ghost((second_stamp, second_seen@))), empty, seen@,
        );
        let tracked (rest, full, full_tip, result) = take_terminal(physical@, state, 0, seen@);
        let tracked recovered = PublishedValue::unpack_recorded(
            slots, 0, result.tracked_unwrap(), full,
            FrontMessage { stamp: receipt.timestamp, word: FULL, message: receipt.message_view },
        );
        assert(recovered.item() == value);
        assert(recovered.receipt().timestamp == full_tip@);
        let tracked readable = recovered.access(&occupied, full, seen);
        let ghost floor = (rest.3@.1)(1);
        let tracked (_, empty_tag, empty_tip, missing) = take_terminal(physical@, rest, 1, seen@);
        let tracked reclaimed = take_tagged_vacancy(slots, 1, missing.tracked_unwrap_err(), floor, seen);
        assert(reclaimed == vacant);
    }
    {
        proof_with! { Tracked(full), Tracked(Some(readable)), Tracked(seen), Ghost(full_tip@) }
        occupied.drop_payload_if_full();
    }
    {
        proof_with! { Tracked(empty_tag), Tracked(None), Tracked(seen), Ghost(empty_tip@) }
        spare.drop_payload_if_full();
    }
}

#[verus_verify]
fn acquires_the_head_slot_in_the_original_bounded_allocation() {
    proof! { assert(1 < crate::queues::queue_utils::MAX_SIZE) by (compute); }
    proof_decl! { let tracked role; let tracked role_seen; let tracked start; let tracked pending; }
    let mut core = {
        proof_with! { Ghost(false) => (_, _, Tracked(role), Tracked(role_seen), Tracked(start), Tracked(pending)) }
        Core::<u64, TaggedSlot<u64>>::bounded(1, false, true)
    };
    proof_decl! { let tracked attached; }
    {
        proof_with! { Ghost(1), Ghost(3), Tracked(start), Tracked(&pending) => Tracked(attached) }
        core.attach_tagged_bounded_protocol();
    }
    let owner = std::sync::Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
    let core = &*owner;
    let protocol = verus_exec_expr! { core.borrow_tagged_bounded_protocol() };
    proof_decl! {
        let tracked (reader, _, _, allocation, slot_view, _) = attached;
        let tracked role = role.tracked_unwrap();
        let tracked protocol = protocol.get();
        let tracked invariant = protocol.borrow_slots(core);
        let ghost binding = core.binding_for_slots(protocol.slot_values());
        let tracked mut seen = role_seen.join(allocation).join(slot_view);
        let ghost key = invariant.constant();
        reveal_with_fuel(vstd::arithmetic::power::pow, 4);
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
        crate::queues::queue_utils::rounded_power_of_two(2, 1);
        assert(key.window.cells.len() == 2);
        assert(key.index(reader@.ticket) == 0) by (compute);
        assert(core.slot_index(0) == 0) by (compute);
    }
    let slot = unsafe {
        proof_with! { Ghost(binding), Tracked(&role), Tracked(&seen) }
        core.bounded_head_slot(0)
    };
    proof_decl! {
        assert(slot.bounded_word() == key.window.cells[0]);
        slot.bounded_word_is_tag();
        let ghost observed_read;
    }
    let observed = {
        proof_with! {
            Tracked(invariant), Tracked(&reader), Tracked(&mut seen) => Ghost(observed_read)
        }
        slot.state
            .observe_bounded::<tagged::PublicationParts<u64>, tagged::Vacancy<u64>>()
    };
    proof! {
        assert(observed == EMPTY || observed == FULL);
        let acquired = observed_read.read;
        let published = observed_read.publication;
        assert(acquired.order == Ordering::Acquire);
        assert(published matches Some(actual) ==> actual.word == FULL
            && actual.stamp == acquired.timestamp && seen@.contains(actual.message));
    }
}

#[verus_verify]
fn acquires_the_pointer_word_from_the_adopted_bounded_allocation<T: CompactPointer>() {
    proof! { assert(1 < crate::queues::queue_utils::MAX_SIZE) by (compute); }
    proof_decl! { let tracked role; let tracked role_seen; let tracked start; let tracked pending; }
    let mut core = {
        proof_with! { Ghost(false) => (_, _, Tracked(role), Tracked(role_seen), Tracked(start), Tracked(pending)) }
        Core::<T, PointerSlot<T>>::bounded(1, false, true)
    };
    proof_decl! { let tracked attached; }
    {
        proof_with! { Ghost(1), Ghost(3), Tracked(start), Tracked(&pending) => Tracked(attached) }
        core.attach_compact_bounded_protocol();
    }
    let owner = std::sync::Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
    let core = &*owner;
    let protocol = verus_exec_expr! { core.borrow_compact_bounded_protocol() };
    proof_decl! {
        let tracked (reader, _, _, allocation, slot_view, _) = attached;
        let tracked role = role.tracked_unwrap();
        let tracked protocol = protocol.get();
        let tracked invariant = protocol.borrow_slots(core);
        let ghost binding = core.binding_for_slots(protocol.slot_values());
        let tracked mut seen = role_seen.join(allocation).join(slot_view);
        let ghost key = invariant.constant();
        reveal_with_fuel(vstd::arithmetic::power::pow, 4);
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
        crate::queues::queue_utils::rounded_power_of_two(2, 1);
        assert(key.window.cells.len() == 2);
        assert(key.index(reader@.ticket) == 0) by (compute);
        assert(core.slot_index(0) == 0) by (compute);
    }
    let slot = unsafe {
        proof_with! { Ghost(binding), Tracked(&role), Tracked(&seen) }
        core.bounded_head_slot(0)
    };
    proof_decl! {
        assert(slot.bounded_word() == key.window.cells[0]);
        slot.bounded_word_is_tag();
        let ghost observed_read;
    }
    let observed = {
        proof_with! {
            Tracked(invariant), Tracked(&reader), Tracked(&mut seen) => Ghost(observed_read)
        }
        slot.ptr
            .observe_bounded::<compact::PublicationParts<T>, ()>()
    };
    proof! {
        assert(observed.addr() != crate::queues::queue_utils::LINK_ADDRESS);
        let acquired = observed_read.read;
        let published = observed_read.publication;
        assert(acquired.order == Ordering::Acquire);
        assert(published.is_none() ==> observed == ptr::null_mut::<u8>());
        assert(published matches Some(actual) ==> actual.word == observed && observed.addr() != 0
            && actual.stamp == acquired.timestamp && seen@.contains(actual.message));
    }
}

#[verus_verify]
fn publishes_acquires_and_takes_the_item_in_the_original_compact_slot<T: CompactPointer>(item: T) {
    proof! { assert(1 < crate::queues::queue_utils::MAX_SIZE) by (compute); }
    proof_decl! { let tracked consumer; let tracked consumer_seen; let tracked start; }
    let core = {
        proof_with! { Ghost(false) => (_, _, Tracked(consumer), Tracked(consumer_seen), Tracked(start), _) }
        Core::<T, PointerSlot<T>>::bounded(1, true, true)
    };
    proof_decl! {
        let tracked role = consumer.tracked_unwrap();
        let tracked (initial, _, _, _, _, allocation_seen) = core.into_bounded_start(1, start);
        core.first_slot_custody(initial);
        let tracked (binding, init) = initial;
        let ghost slots = binding@.slot_values();
        crate::queues::chunk::empty_slots::compact_initialization_matches(slots, init);
        crate::queues::chunk::compact_allocation::initialized_cell_matches(slots, init, 0);
        let tracked (mut cells, init_seen) = init;
        let tracked (mut point, receipt) = cells.tracked_remove(0usize);
        let ghost (initial_stamp, ready) = receipt@;
        let tracked mut seen = consumer_seen.join(allocation_seen).join(init_seen);
        point.get_timestamp_monotonic(seen@, ready);
        assert(core.slot_index(0) == 0);
        let tracked publication;
    }
    let slot = unsafe {
        proof_with! { Ghost(binding@), Tracked(&role), Tracked(&seen) }
        core.bounded_head_slot(0)
    };
    proof! { slot.bounded_word_is_tag(); }
    {
        proof_with! { Tracked(&mut point), Tracked(&mut seen), Ghost(initial_stamp) => Tracked(publication) }
        slot.publish_payload(item);
    }
    proof_decl! {
        let ghost full = publication.stamp();
        let ghost raw = publication.raw();
        let ghost read;
        publication.recorded_message(slot, point);
    }
    let observed = {
        proof_with! { Tracked(&point), Tracked(&mut seen), Tracked(None) => (_, Ghost(read)) }
        slot.ptr.observe_link::<()>()
    };
    proof_decl! {
        assert(read.order == Ordering::Acquire);
        assert(read.timestamp == full && observed == raw);
        assert(read.message_view == publication.required_view());
        let tracked readable = publication.access(slot, point, seen);
        let ghost cleared;
    }
    let recovered = {
        proof_with! { Tracked(readable), Tracked(&mut point), Tracked(&mut seen) => (Ghost(cleared), _, _) }
        slot.take_payload()
    };
    proof! {
        assert(recovered == item);
        assert(cleared.order == Ordering::Relaxed);
        assert(point.hist().get_value(cleared.timestamp) == Some(ptr::null_mut::<u8>()));
    }
}

mod payload_clearance;
mod terminal_scan;

#[verus_verify]
fn releases_the_original_compact_item_into_the_adopted_bounded_allocation<T: CompactPointer>(
    item: T,
) {
    proof! { assert(1 < crate::queues::queue_utils::MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked producer;
        let tracked producer_seen;
        let tracked consumer;
        let tracked consumer_seen;
        let tracked start;
        let tracked pending;
        let ghost original = item;
    }
    let mut core = {
        proof_with! { Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending)) }
        Core::<T, PointerSlot<T>>::bounded(1, true, true)
    };
    proof_decl! { let tracked attached; }
    {
        proof_with! { Ghost(1), Ghost(3), Tracked(start), Tracked(&pending) => Tracked(attached) }
        core.attach_compact_bounded_protocol();
    }
    let owner = std::sync::Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
    let core = &*owner;
    let protocol = verus_exec_expr! { core.borrow_compact_bounded_protocol() };
    proof_decl! {
        let tracked (mut reader, _, words, allocation, slot_view, writer) = attached;
        let tracked producer = producer.tracked_unwrap();
        let tracked consumer = consumer.tracked_unwrap();
        let tracked protocol = protocol.get();
        let tracked invariant = protocol.borrow_slots(core);
        let ghost binding = core.binding_for_slots(protocol.slot_values());
        let tracked mut seen = producer_seen.join(consumer_seen).join(words).join(allocation).join(slot_view);
        let ghost key = invariant.constant();
        reveal_with_fuel(vstd::arithmetic::power::pow, 4);
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
        crate::queues::queue_utils::rounded_power_of_two(2, 1);
        assert(key.window.cells.len() == 2);
        assert(key.index(writer@.end) == 0) by (compute);
        assert(core.slot_index(0) == 0) by (compute);
        let tracked returned;
        let tracked mut next_writer;
        let ghost publication;
    }
    let slot = unsafe {
        proof_with! { Ghost(binding), Tracked(&producer), Tracked(&mut seen) }
        core.bounded_tail_slot(0)
    };
    // SAFETY: The producer owns this original vacant rear slot.
    unsafe {
        proof_with! { Tracked(protocol), Tracked(writer), Tracked(&mut seen), Tracked(producer) => (Tracked(returned), Tracked(next_writer), Ghost(publication)) }
        slot.publish_bounded_payload(core, item);
    }
    proof! {
        assert(next_writer@.end == 1);
        assert(next_writer@.tickets.positions().tail == 0);
        assert(returned.matches(&core.role_fields().producer_flag()));
        assert(publication.item() == original);
        assert(publication.history().message.word.addr() != 0);
        assert(seen@.contains(publication.history().message.message));
    }
    let next = {
        proof_with! { Ghost(0) }
        crate::queues::queue_utils::sp_next_ticket(0)
    };
    proof_decl! {
        assert(crate::queues::queue_utils::INCREMENT == 2) by (compute);
        assert(crate::queues::verus::sp_credit::represents(next, 2));
        let ghost previous_tickets = next_writer@.tickets;
        let ghost before_commit = seen@;
        let ghost commit;
    }
    // SAFETY: The producer owns the tail and has published exactly this slot.
    unsafe {
        proof_with! {
            Tracked(invariant), Tracked(&mut next_writer), Tracked(&mut seen), Tracked(&returned) => Ghost(commit)
        }
        core.commit_bounded_tail::<compact::PublicationParts<T>, (), *mut u8>(next);
    }
    proof! {
        assert(commit.order == Ordering::Release);
        assert(next_writer@.end == 1);
        let tickets = next_writer@.tickets;
        assert(previous_tickets.tail_word().loc() == core.tail_counter().loc());
        assert(tickets.tail_word().loc() == core.tail_counter().loc());
        assert(tickets.valid() && tickets.visible(seen@));
        assert(previous_tickets.positions().tail_stamp < commit.timestamp);
        assert(tickets.positions() == (crate::queues::sp_access::verus::ProducerPositions {
            tail: 2, tail_stamp: commit.timestamp, ..previous_tickets.positions()
        }));
        assert(tickets.epoch_word() == previous_tickets.epoch_word());
        assert(euhedral_weak_memory::atomic_weak::store_release(
            previous_tickets.tail_word(), tickets.tail_word(), before_commit, seen@,
            next, commit.timestamp, commit.message_view));
        assert(seen@.contains(publication.history().message.message));
    }
    let front = unsafe {
        proof_with! { Ghost(binding), Tracked(&consumer), Tracked(&seen) }
        core.bounded_head_slot(0)
    };
    proof_decl! {
        assert(front.bounded_word() == key.window.cells[0]);
        front.bounded_word_is_tag();
        let ghost observed_read;
    }
    let observed = {
        proof_with! {
            Tracked(invariant), Tracked(&reader), Tracked(&mut seen) => Ghost(observed_read)
        }
        front
            .ptr
            .observe_bounded::<compact::PublicationParts<T>, ()>()
    };
    proof! {
        assert(observed.addr() != crate::queues::queue_utils::LINK_ADDRESS);
        let acquired = observed_read.read;
        let published = observed_read.publication;
        assert(acquired.order == Ordering::Acquire);
        assert(published matches Some(full) ==> full.word == observed && seen@.contains(full.message));
    }
    proof_decl! { let tracked cursor; let ghost head_read; }
    let head = {
        proof_with! { Tracked(invariant), Tracked(&reader), Tracked(&mut seen) => (Tracked(cursor), Ghost(head_read)) }
        core.head_word()
            .sc_sample_bounded_head::<compact::PublicationParts<T>, (), *mut u8>()
    };
    proof_decl! {
        let ghost prior_reader = reader@;
        let ghost before_poll = seen@;
        let ghost events;
    }
    // SAFETY: The same consumer holds the original slot and the sampled bounded head.
    let recovered = unsafe {
        proof_with! {
            Tracked(protocol), Tracked(&consumer), Tracked(&mut reader), Tracked(&mut seen),
            Tracked(cursor), Ghost(head_read) => Ghost(events)
        }
        front.poll_bounded_payload(core, head)
    };
    proof! {
        assert(seen@.contains(before_poll));
        assert(!reader@.claimed() && reader@.at_published_head());
        if recovered.is_some() {
            let hit = events.consumed.unwrap();
            assert(reader@.ticket == prior_reader.ticket + 1);
            assert(reader@.published == prior_reader.published + 1);
            assert(compact::records(protocol.slot_values(), events.front.index, hit.publication,
                events.front.point, events.front.publication.unwrap()));
            assert(recovered.unwrap() == compact::packed_item(hit.publication));
            assert(events.front.word.addr() != 0);
            assert(events.front.word.addr() != crate::queues::queue_utils::LINK_ADDRESS);
            assert(hit.publication.1@.value() == events.front.word);
            assert(hit.publication.1@.timestamp() == events.front.read.timestamp);
            assert(hit.publication.1@.message_view() == events.front.read.message_view);
            assert(hit.reload.point == events.front.point);
            assert(hit.reload.word == events.front.word);
            assert(hit.reload.read.timestamp == events.front.read.timestamp);
            assert(hit.reload.read.message_view == events.front.read.message_view);
            assert(euhedral_weak_memory::atomic_weak::load_relaxed(hit.reload.point, events.front.after,
                hit.clear.before, events.front.word, hit.reload.read.timestamp, hit.reload.read.message_view));
            assert(hit.clear.prior == events.front.point);
            assert(hit.clear.emptied.loc() == front.bounded_word());
            assert(euhedral_weak_memory::atomic_weak::store_relaxed(hit.clear.prior, hit.clear.emptied,
                hit.clear.before, hit.clear.after, core::ptr::null_mut::<u8>(), hit.clear.write.timestamp, hit.clear.write.message_view));
            assert(hit.clear.emptied.hist() == hit.clear.prior.hist().insert(
                hit.clear.write.timestamp, core::ptr::null_mut::<u8>(), hit.clear.write.message_view));
            assert(hit.head.prior.word().loc() == core.head_counter().loc());
            assert(hit.head.published.word().loc() == core.head_counter().loc());
            assert(hit.head.word == vstd::wrapping::i64_specs::wrapping_add(head, 2));
            assert(hit.head.published.positions() == hit.head.prior.positions().insert(
                hit.head.write.timestamp, 2 * reader@.published));
            assert(hit.head.published.word().hist() == hit.head.prior.word().hist().insert(
                hit.head.write.timestamp, hit.head.word, hit.head.write.message_view));
            assert(euhedral_weak_memory::atomic_weak::store_release(hit.head.prior.word(), hit.head.published.word(),
                hit.clear.after, seen@, hit.head.word, hit.head.write.timestamp, hit.head.write.message_view));
            assert(hit.head.write.message_view.contains(hit.clear.after));
        } else {
            assert(reader@ == prior_reader && events.consumed.is_none());
            assert(events.front.publication.is_none() && events.front.word == core::ptr::null_mut::<u8>());
            assert(events.front.after == seen@);
        }
    }
    {
        proof_with! { Tracked(reader) }
        core.return_compact_bounded_reader();
    }
}

#[verus_verify]
fn releases_the_original_tagged_item_into_the_adopted_bounded_allocation(item: u64) {
    proof! { assert(1 < crate::queues::queue_utils::MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked producer;
        let tracked producer_seen;
        let tracked consumer;
        let tracked consumer_seen;
        let tracked start;
        let tracked pending;
        let ghost original = item;
    }
    let mut core = {
        proof_with! { Ghost(false) => (Tracked(producer), Tracked(producer_seen), Tracked(consumer), Tracked(consumer_seen), Tracked(start), Tracked(pending)) }
        Core::<u64, TaggedSlot<u64>>::bounded(1, true, true)
    };
    proof_decl! { let tracked attached; }
    {
        proof_with! { Ghost(1), Ghost(3), Tracked(start), Tracked(&pending) => Tracked(attached) }
        core.attach_tagged_bounded_protocol();
    }
    let owner = std::sync::Arc::new(core);
    verus_exec_expr! { Core::register_arc(&owner, Tracked(pending)) };
    let core = &*owner;
    let protocol = verus_exec_expr! { core.borrow_tagged_bounded_protocol() };
    proof_decl! {
        let tracked (mut reader, _, words, allocation, slot_view, mut next_writer) = attached;
        let tracked producer = producer.tracked_unwrap();
        let tracked consumer = consumer.tracked_unwrap();
        let tracked protocol = protocol.get();
        let tracked invariant = protocol.borrow_slots(core);
        let ghost binding = core.binding_for_slots(protocol.slot_values());
        let tracked mut seen = producer_seen.join(consumer_seen).join(words).join(allocation).join(slot_view);
        let ghost key = invariant.constant();
        reveal_with_fuel(vstd::arithmetic::power::pow, 4);
        assert(vstd::arithmetic::power2::pow2(1) == 2) by (compute);
        crate::queues::queue_utils::rounded_power_of_two(2, 1);
        assert(key.window.cells.len() == 2);
        assert(key.index(next_writer@.end) == 0) by (compute);
        assert(core.slot_index(0) == 0) by (compute);
        let tracked returned;
        let ghost publication;
    }
    let slot = unsafe {
        proof_with! { Ghost(binding), Tracked(&producer), Tracked(&mut seen) }
        core.bounded_tail_slot(0)
    };
    proof_decl! { let ghost before = seen@; }
    // SAFETY: The producer owns this original vacant rear slot.
    unsafe {
        proof_with! { Tracked(protocol), Tracked(&mut next_writer), Tracked(&mut seen), Tracked(producer) => (Tracked(returned), Ghost(publication)) }
        slot.publish_bounded_payload(core, item);
    }
    proof! {
        assert(next_writer@.end == 1);
        assert(next_writer@.tickets.positions().tail == 0);
        assert(returned.matches(&core.role_fields().producer_flag()));
        assert(publication.payload.0.value().value() == original);
        assert(publication.message.word == FULL);
        assert(publication.before.loc() == key.window.cells[0]);
        assert(publication.after.loc() == key.window.cells[0]);
        assert(publication.before.hist().get_value(publication.empty) == Some(EMPTY));
        assert(publication.empty < publication.release.timestamp);
        assert(publication.release.order == Ordering::Release);
        assert(publication.after.hist() == publication.before.hist().insert(
            publication.release.timestamp, FULL, publication.release.message_view));
        assert(publication.release.message_view == seen@);
        assert(!publication.before.hist().contains_timestamp(publication.release.timestamp));
        assert(publication.seen_before.contains(before));
    }
    let next = {
        proof_with! { Ghost(0) }
        crate::queues::queue_utils::sp_next_ticket(0)
    };
    proof_decl! {
        assert(crate::queues::queue_utils::INCREMENT == 2) by (compute);
        assert(crate::queues::verus::sp_credit::represents(next, 2));
        let ghost commit;
    }
    // SAFETY: The producer owns the tail and has published exactly this slot.
    unsafe {
        proof_with! {
            Tracked(invariant), Tracked(&mut next_writer), Tracked(&mut seen), Tracked(&returned) => Ghost(commit)
        }
        core.commit_bounded_tail::<tagged::PublicationParts<u64>, tagged::Vacancy<u64>, u8>(next);
    }
    proof! {
        assert(commit.order == Ordering::Release);
        assert(next_writer@.tickets.tail_word().loc() == core.tail_counter().loc());
        assert(next_writer@.tickets.positions().tail == 2);
        assert(seen@.contains(publication.message.message));
    }
    let front = unsafe {
        proof_with! { Ghost(binding), Tracked(&consumer), Tracked(&seen) }
        core.bounded_head_slot(0)
    };
    proof_decl! {
        assert(front.bounded_word() == key.window.cells[0]);
        front.bounded_word_is_tag();
        let ghost observed_read;
    }
    let observed = {
        proof_with! {
            Tracked(invariant), Tracked(&reader), Tracked(&mut seen) => Ghost(observed_read)
        }
        front
            .state
            .observe_bounded::<tagged::PublicationParts<u64>, tagged::Vacancy<u64>>()
    };
    proof! {
        assert(observed == EMPTY || observed == FULL);
        let acquired = observed_read.read;
        let published = observed_read.publication;
        assert(acquired.order == Ordering::Acquire);
        assert(published matches Some(full) ==> full.word == observed && seen@.contains(full.message));
    }
    proof_decl! { let tracked cursor; let ghost head_read; }
    let head = {
        proof_with! { Tracked(invariant), Tracked(&reader), Tracked(&mut seen) => (Tracked(cursor), Ghost(head_read)) }
        core.head_word()
            .sc_sample_bounded_head::<tagged::PublicationParts<u64>, tagged::Vacancy<u64>, u8>()
    };
    proof_decl! {
        let ghost prior_reader = reader@;
        let ghost before_poll = seen@;
        let ghost events;
    }
    // SAFETY: The same consumer holds the original slot and the sampled bounded head.
    let recovered = unsafe {
        proof_with! {
            Tracked(protocol), Tracked(&consumer), Tracked(&mut reader), Tracked(&mut seen),
            Tracked(cursor), Ghost(head_read) => Ghost(events)
        }
        front.poll_bounded_payload(core, head)
    };
    proof! {
        assert(seen@.contains(before_poll));
        assert(!reader@.claimed() && reader@.at_published_head());
        if recovered.is_some() {
            let hit = events.consumed.unwrap();
            assert(reader@.ticket == prior_reader.ticket + 1);
            assert(reader@.published == prior_reader.published + 1);
            assert(tagged::records(protocol.slot_values(), events.front.index, hit.publication,
                events.front.point, events.front.publication.unwrap()));
            assert(recovered.unwrap() == hit.publication.0.value().value());
            assert(events.front.word == FULL);
            assert(hit.publication.0.value().id() == front.value.id());
            assert(hit.publication.1@.0.timestamp == events.front.read.timestamp);
            assert(hit.publication.1@.0.message_view == events.front.read.message_view);
            assert(hit.clear.prior == events.front.point);
            assert(hit.clear.emptied.loc() == front.bounded_word());
            assert(euhedral_weak_memory::atomic_weak::store_relaxed(hit.clear.prior, hit.clear.emptied,
                hit.clear.before, hit.clear.after, EMPTY, hit.clear.write.timestamp, hit.clear.write.message_view));
            assert(hit.clear.emptied.hist() == hit.clear.prior.hist().insert(
                hit.clear.write.timestamp, EMPTY, hit.clear.write.message_view));
            assert(hit.head.prior.word().loc() == core.head_counter().loc());
            assert(hit.head.published.word().loc() == core.head_counter().loc());
            assert(hit.head.word == vstd::wrapping::i64_specs::wrapping_add(head, 2));
            assert(hit.head.published.positions() == hit.head.prior.positions().insert(
                hit.head.write.timestamp, 2 * reader@.published));
            assert(hit.head.published.word().hist() == hit.head.prior.word().hist().insert(
                hit.head.write.timestamp, hit.head.word, hit.head.write.message_view));
            assert(euhedral_weak_memory::atomic_weak::store_release(hit.head.prior.word(), hit.head.published.word(),
                hit.clear.after, seen@, hit.head.word, hit.head.write.timestamp, hit.head.write.message_view));
            assert(hit.head.write.message_view.contains(hit.clear.after));
        } else {
            assert(reader@ == prior_reader && events.consumed.is_none());
            assert(events.front.publication.is_none() && events.front.word == EMPTY);
            assert(events.front.after == seen@);
        }
    }
    {
        proof_with! { Tracked(reader) }
        core.return_tagged_bounded_reader();
    }
}

verus! {

proof fn a_tagged_release_cannot_reuse_an_earlier_receipt_for_the_same_item<T>(
    slot: &TaggedSlot<T>, item: T,
    current: crate::queues::chunk::slot_link::TaggedCommit<T>,
    tracked historical: PublishedValue<T>, start: ThreadView, after: ThreadView,
)
    requires
        current.appends(slot, item, start, after),
        historical.matches(slot, current.before), historical.item() == item,
    ensures current.release.timestamp != historical.receipt().timestamp,
{
    let ghost older = historical.receipt();
    historical.recorded_tag(slot, current.before);
    assert(current.before.hist().contains_timestamp(older.timestamp));
    assert(!current.before.hist().contains_timestamp(current.release.timestamp));
}

} // verus!
