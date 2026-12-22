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
        registry: None,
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

mod compact_reuse;
mod payload_clearance;
mod publication_registry;
mod terminal_scan;

mod tagged_reuse;
mod typed_poll;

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

#[verus_verify]
fn the_consumer_recycles_after_link_before_the_tail_cursor_moves() {
    use crate::queues::chunk::empty_slots::tagged_initialization_matches;
    use crate::queues::chunk::raw_owner::{DetachedChunk, borrow_raw, recover_raw};
    use crate::queues::chunk::tagged_allocation::project_initial_tag;
    use crate::queues::chunk::{Chunk, ring::Ring};
    use crate::queues::core_config::Config;
    use crate::queues::queue_utils::{INCREMENT, LINK, rounded_power_of_two};
    use crate::queues::sp_access::QueueWord;
    use crate::queues::verus::sp_credit::represents;
    use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, load_acquire};
    use vstd::arithmetic::power2::pow2;

    proof_decl! {
        let tracked initial;
        let tracked mut first_entry;
        let tracked first_entry_seen;
        let tracked mut tickets;
        let tracked mut head_right;
        let tracked credit_seen;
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
        assert(pow2(1) == 2) by { reveal(vstd::arithmetic::power::pow); }
        rounded_power_of_two(2, 1);
        ThreadView::contains_refl(first_entry_seen@);
        assert(config.credit_window() == 2);
    }
    let (tail_word, head_word, _) = {
        proof_with! { Tracked(&mut first_entry), Tracked(first_entry_seen) => (Tracked(tickets), Tracked(head_right), _, Tracked(credit_seen)) }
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
    let (head, _head_point) = vstd::cell::pcell::PCell::new(old_pointer);
    let (tail, _tail_point, _tail_initial_view, _tail_stamp) = PAtomicWeakPtr::new(old_pointer);
    proof_decl! {
        assert(pow2(0) == 1) by { reveal(vstd::arithmetic::power::pow); }
        assert(exists |shift: nat| shift < usize::BITS && 1 == #[trigger] pow2(shift)) by {
            assert(0nat < usize::BITS);
            assert(pow2(0) == 1);
        };
        let ghost original = owner;
        let ghost accepts = |chunk: Chunk<u64>| chunk == original.chunk_value();
    }
    let recycler = {
        proof_with! { Ghost(1), Ghost(accepts), Ghost(71) => Tracked(recycle_parts) }
        Ring::<Chunk<u64>>::new(1)
    };
    proof_decl! {
        tagged_initialization_matches(original.chunk_value().slot_values(), initial);
        project_initial_tag(original.chunk_value().slot_values(), initial, 0);
        project_initial_tag(original.chunk_value().slot_values(), initial, 1);
        let tracked (mut slots, slot_view) = initial;
        let tracked (last_value, mut last_tag, Ghost(last_start)) = slots.tracked_remove(0);
        let tracked (_value, mut tag, Ghost(start)) = slots.tracked_remove(1);
        let tracked mut tail_point = _tail_point.get();
        let tracked (ring, _, mut ring_tail, recycler_seen) = recycle_parts;
        let tracked mut seen = owned_seen.join(next_seen).join(slot_view).join(recycler_seen).join(credit_seen);
        ThreadView::contains_refl(owned_seen@);
        let ghost last_clear;
        let ghost prior_slot_seen;
    }
    {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(&owner), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(0) } };
        proof_decl! {
            last_tag.get_timestamp_monotonic(seen@, slot_view@);
            let tracked filled;
        }
        {
            proof_with! { Tracked(last_value), Tracked(&mut last_tag), Tracked(&mut seen), Ghost(last_start.0) => Tracked(filled) }
            slot.publish_payload(37);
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
        proof_decl! {
            let ghost acquired;
            let ghost before_read = seen@;
        }
        let state = {
            proof_with! { Tracked(&last_tag), Tracked(&mut seen), Tracked(None) => (_, Ghost(acquired)) }
            slot.state.observe_link::<Chunk<u64>>()
        };
        proof_decl! {
            assert(load_acquire(last_tag, before_read, seen@, state, acquired.timestamp, acquired.message_view));
            assert(acquired.timestamp == filled.receipt().timestamp);
            assert(state == FULL);
            let tracked readable = filled.access(slot, last_tag, seen);
        }
        let item = {
            proof_with! { Tracked(readable), Tracked(&mut last_tag), Tracked(&mut seen) => (_, Ghost(last_clear), Ghost(prior_slot_seen)) }
            slot.take_payload()
        };
        proof! { assert(item == 37); }
    }
    proof_decl! { let tracked mut cursor; }
    let first_head = {
        proof_with! { Tracked(&head_right), Tracked(&mut seen), Ghost(1) => (Tracked(cursor), _) }
        head_word.sc_load_head()
    };
    let boundary_ticket = {
        proof_with! { Tracked(&mut cursor) }
        QueueWord::sc_advance::<false>(first_head)
    };
    {
        proof_with! { Tracked(&mut head_right), Tracked(&mut seen), Tracked(cursor) => _ }
        head_word.sc_publish_head(boundary_ticket);
    }
    proof_decl! {
        let tracked mut pending_tickets = Some(tickets);
        let tracked mut successor_entry;
        let tracked marker_view;
    }
    let successor_slots = {
        proof_with! { => _ }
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
    proof_decl! {
        seen = seen.join(marker_view);
        let tracked staged;
        let tracked staged_link;
        let tracked published;
    }
    {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(&owner), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(1) } };
        proof_decl! {
            next.get_timestamp_monotonic(seen@, next_seen@);
            tag.get_timestamp_monotonic(seen@, slot_view@);
        }
        {
            proof_with! { Tracked(&mut next), Tracked(&mut seen), Tracked(new_lease), Tracked(new_view), Tracked(Some(&successor_entry)), Ghost(|chunk: Chunk<u64>| chunk.entry_location()), Ghost(slot.state.loc()), Ghost(null_stamp) => (Tracked(staged), Tracked(staged_link), _) }
            chunk.successor().stage(new_pointer);
        }
        proof_decl! { let ghost before_link = seen@; }
        {
            proof_with! { Tracked(&mut tag), Tracked(&mut seen), Tracked(staged_link), Tracked(&next), Ghost(start.0) => Tracked(published) }
            slot.state.publish_link::<Chunk<u64>>();
        }
        proof! {
            assert(seen@.contains(before_link));
        }
    }
    proof_decl! {
        let tracked mut producer_view = seen;
        let tracked new_owner;
        let ghost cleared;
        let ghost reset;
    }
    let followed = {
        let chunk = verus_exec_expr! { unsafe { borrow_raw(old_pointer, Tracked(&owner), Tracked(&seen)) } };
        let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(1) } };
        proof_decl! {
            let ghost before_link_read = seen@;
            let tracked observed;
            let ghost link_read;
        }
        let word = {
            proof_with! { Tracked(&tag), Tracked(&mut seen), Tracked(Some(&published)) => (Tracked(observed), Ghost(link_read)) }
            slot.state.observe_link::<Chunk<u64>>()
        };
        proof_decl! {
            assert(load_acquire(tag, before_link_read, seen@, word, link_read.timestamp, link_read.message_view));
            assert(link_read.timestamp == published.receipt().timestamp);
            assert(word == LINK);
            let tracked acquired = observed.tracked_unwrap();
            let tracked reset_right;
        }
        let successor = {
            proof_with! { Tracked(&next), Tracked(&mut seen), Tracked(staged), Tracked(acquired), Ghost(Some(successor_entry.activation())) => (Tracked(new_owner), Tracked(reset_right)) }
            chunk.successor().follow()
        };
        {
            proof_with! { Tracked(&mut tag), Tracked(&mut seen) => Ghost(cleared) }
            slot.state.store(EMPTY, Ordering::Relaxed);
        }
        {
            proof_with! { Tracked(&mut next), Tracked(&mut seen), Tracked(reset_right) => Ghost(reset) }
            chunk.successor().clear();
        }
        successor
    };
    proof_decl! { let tracked mut head_point = _head_point.get(); }
    verus_exec_expr! { head.write(Tracked(&mut head_point), followed) };
    proof_decl! { let tracked mut cursor; let tracked boundary; let ghost boundary_write; }
    let head_ticket = {
        proof_with! { Tracked(&head_right), Tracked(&mut seen), Ghost(1) => (Tracked(cursor), _) }
        head_word.sc_load_head()
    };
    {
        proof_with! { Tracked(&mut head_right), Tracked(&mut seen), Tracked(&mut cursor), Tracked(&successor_entry) => (Tracked(boundary), Ghost(boundary_write)) }
        head_word.publish_boundary(head_ticket);
    }
    proof_decl! { let ghost floor = boundary.floor(); let ghost marker_event; }
    let successor = verus_exec_expr! {
        unsafe { borrow_raw(followed, Tracked(&new_owner), Tracked(&seen)) }
    };
    let entry = successor.entry_marker();
    {
        proof_with! { Tracked(&mut successor_entry), Tracked(&mut seen), Tracked(boundary) => Ghost(marker_event) }
        entry.publish();
    }
    proof_decl! {
        assert(*head_point.value() == new_pointer);
        assert(followed == new_pointer);
        assert(boundary_write.order == Ordering::Release);
        assert(floor.position == 2);
        assert(floor.seen.contains(prior_slot_seen));
        assert(successor_entry.entry().unwrap().floor == floor);
        assert(marker_event.write.unwrap().message_view.contains(floor.seen));
        assert(marker_event.write.unwrap().order == Ordering::Release);
        assert(tag.hist().get_value(cleared.timestamp) == Some(EMPTY));
        assert(last_tag.hist().get_value(last_clear.timestamp) == Some(EMPTY));
        assert(next.hist().get_value(reset.timestamp) == Some(ptr::null_mut::<Chunk<u64>>()));
    }
    let retired =
        verus_exec_expr! { unsafe { recover_raw(old_pointer, Tracked(owner), Tracked(seen)) } };
    proof_decl! {
        let tracked mut consumer_view = seen;
        let ghost inserted;
    }
    {
        proof_with! { Tracked(&ring), Tracked(&mut ring_tail), Tracked(&mut consumer_view) => Ghost(inserted) }
        recycler.push(1, 0, retired);
    }
    proof! {
        assert(ring_tail@.position == 1);
        assert(inserted.unwrap().1.lease.value() == original.chunk_value());
        assert(tail_point.hist().is_singleton(_tail_stamp@, (old_pointer, _tail_initial_view@@)));
    }
    let _cursor_store = verus_exec_expr! {
        tail.store(new_pointer, Ordering::Relaxed, Tracked(&mut producer_view), Tracked(&mut tail_point))
    };
    proof! { assert(tail_point.hist().get_value(_cursor_store@.timestamp) == Some(followed)); }
    let _successor_box = verus_exec_expr! {
        unsafe { recover_raw(followed, Tracked(new_owner), Tracked(consumer_view)) }
    };
}
