// verus: proven
//! Rear admission connects cached head credit to the original writable slot.

use super::live::{
    LiveInterval, LiveParts, PhysicalWriter, WriterProgress, assemble, live_parts_valid,
};
use super::{
    PhysicalInterval, PhysicalKey, PhysicalParts, agrees_with_window, all_cells, cell_valid,
    current, distinct_slots, pack_physical, physical_parts_valid, producer_sees_vacancy,
};
use crate::queues::chunk::SlotStorage;
use crate::queues::core::Core;
use crate::queues::role_access::{RoleFlag, RoleRight};
use crate::queues::sp_access::verus::HeadFloor;
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::bounded_spsc::{RearReservation, Window};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::thread_view::{Objective, ThreadView, group_thread_view_axioms};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

/// The producer owns the actual cursor role, and its head observation justifies the cached limit.
pub(in crate::queues) proof fn reserve_writable<T, S: SlotStorage<T>, R: Objective, E: Objective, V>(
    core: &Core<T, S>, key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    floor: HeadFloor, seen: ThreadView, tracked role: RoleRight,
) -> (tracked out: (PhysicalParts<R, E, V>, RearReservation))
    requires
        PhysicalInterval::inv(key, parts), key.window.matches_core(core),
        role.matches(&core.role_fields().producer_flag()),
        seen.contains(role.required_view()), seen.contains(key.initial), seen.contains(floor.seen),
        ({
            let window = Window::from_parts(parts.0);
            &&& window.reservation().is_none()
            &&& covers_head_message(window.head, floor)
            &&& window.tickets.positions().epoch == floor.position + 2 * key.window.capacity
            &&& 2 * window.end() < window.tickets.positions().epoch
        }),
    ensures
        PhysicalInterval::inv(key, out.0), out.0.1 == parts.1, out.0.1.1.1.0.1 == parts.1.1.1.0.1,
        out.1.matches(key.window, Window::from_parts(parts.0).end()), out.1.role() == role,
        ({
            let before = Window::from_parts(parts.0);
            let after = Window::from_parts(out.0.0);
            let index = key.index(before.end());
            let cell = parts.1.0[index];
            &&& after.reservation() == Some(before.end())
            &&& after.end() == before.end() && after.first() == before.first()
            &&& after.head == before.head && after.tickets == before.tickets
            &&& after.rights == before.rights && after.retired == before.retired
            &&& after.released == before.released && after.cleared == before.cleared
            &&& after.claim == before.claim && after.parked_claim == before.parked_claim && after.taken == before.taken && after.republished == before.republished
            &&& index < key.window.cells.len()
            &&& parts.1.0.contains_key(index)
            &&& !parts.1.1.0@.contains_key(index)
            &&& parts.1.1.1.1.contains_key(index)
            &&& cell.0.loc() == key.window.cells[index as int]
            &&& sees_latest(cell.0, seen, cell.1@.0)
            &&& seen.contains(cell.1@.1)
            &&& cell.0.hist().value(cell.1@.0) == key.vacancy
            &&& (key.vacant)(index, parts.1.1.1.1[index],
                if before.retired.contains_key(index as int) { cell.1@.1 } else { key.initial })
        }),
{
    physical_parts_valid(key, parts);
    let tracked (words, (cells, (Ghost(publications), ((reader, Ghost(loan)), vacant)))) = parts;
    let tracked mut window = Window::unpack(words, key.window);
    let ghost before = window;
    let ghost rear = window.end();
    let ghost index = key.index(rear);
    let tracked reservation = window.reserve(core, key.window, floor, role);
    if window.taken.is_some() {
        distinct_slots(key, window.first() - 1, rear);
        assert(key.index(window.first() - 1) != index);
    }
    let tracked packed = pack_physical(key, window, cells, publications, reader, vacant, loan);
    checked_rear_is_writable(key, packed, reservation, floor, seen);
    (packed, reservation)
}

/// Rechecks the actual tag at commit, including after an intervening consumer step.
pub(in crate::queues) proof fn checked_rear_is_writable<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, parts: PhysicalParts<R, E, V>, reservation: RearReservation,
    floor: HeadFloor, seen: ThreadView,
)
    requires
        PhysicalInterval::inv(key, parts), seen.contains(key.initial), seen.contains(floor.seen),
        ({
            let window = Window::from_parts(parts.0);
            &&& window.reservation() == Some(window.end())
            &&& reservation.matches(key.window, window.end())
            &&& covers_head_message(window.head, floor)
            &&& window.tickets.positions().epoch == floor.position + 2 * key.window.capacity
            &&& 2 * window.end() < window.tickets.positions().epoch
        }),
    ensures ({
        let window = Window::from_parts(parts.0);
        let index = key.index(window.end());
        let cell = parts.1.0[index];
        &&& index < key.window.cells.len()
        &&& parts.1.0.contains_key(index)
        &&& !parts.1.1.0@.contains_key(index)
        &&& cell.0.loc() == key.window.cells[index as int]
        &&& sees_latest(cell.0, seen, cell.1@.0)
        &&& seen.contains(cell.1@.1)
        &&& cell.0.hist().value(cell.1@.0) == key.vacancy
    }),
{
    physical_parts_valid(key, parts);
    let window = Window::from_parts(parts.0);
    let rear = window.end();
    let index = key.index(rear);
    let cells = all_cells(parts.1.0, parts.1.1.1.0.1@);
    if let Some((front, _)) = parts.1.1.1.0.1@ {
        distinct_slots(key, window.first() - 1, rear);
        assert(front != index);
    }
    if window.taken.is_some() {
        distinct_slots(key, window.first() - 1, rear);
        assert(key.index(window.first() - 1) != index);
    }
    assert(cells.contains_key(index));
    assert(parts.1.0.contains_key(index));
    assert(cells[index] == parts.1.0[index]);
    let publications = parts.1.1.0@;
    assert(index < key.window.cells.len());
    if publications.contains_key(index) {
        let earlier = publications[index].0;
        assert(agrees_with_window(key, window, cells, publications, index));
        assert(window.head_ticket() <= earlier < rear);
        distinct_slots(key, earlier, rear);
        assert(false);
    }
    assert(cell_valid(key, index, cells[index], current(publications, index), parts.1.1.1.0.0@.seen));
    if window.retired.contains_key(index as int) {
        let prior = window.retired[index as int]@.ticket;
        let len = key.window.cells.len() as int;
        assert(window.valid_retirement(key.window, index as int));
        assert(prior < window.head_ticket() + window.cleared <= rear);
        if rear - len < prior {
            distinct_slots(key, prior, rear);
            assert(false);
        }
    }
    producer_sees_vacancy(key, parts, reservation, Some(floor), seen);
}

/// Moves the one vacant payload cell to the producer without withdrawing the tag history.
pub(in crate::queues) proof fn lend_rear_vacancy<T, S: SlotStorage<T>, R: Objective, E: Objective, V>(
    core: &Core<T, S>, key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>,
    tracked writer: &mut PhysicalWriter, seen: ThreadView, tracked role: RoleRight,
) -> (tracked out: (LiveParts<R, E, V>, RearReservation, E, Ghost<ThreadView>))
    requires
        LiveInterval::inv(key, live), key.window.matches_core(core),
        old(writer).id() == key.writer, !old(writer)@.reserved,
        role.matches(&core.role_fields().producer_flag()),
        seen.contains(role.required_view()), seen.contains(key.initial), seen.contains(old(writer)@.seen),
        2 * old(writer)@.end < old(writer)@.tickets.positions().epoch,
    ensures
        LiveInterval::inv(key, out.0),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { reserved: true, ..old(writer)@ }),
        out.1.matches(key.window, old(writer)@.end), out.1.role() == role,
        (key.vacant)(key.index(old(writer)@.end), out.2, out.3@),
        seen.contains(out.3@),
        out.2 == live.0.1.1.1.1[key.index(old(writer)@.end)],
        out.0.0.1.0 == live.0.1.0, out.0.0.1.1.1.0.1 == live.0.1.1.1.0.1,
        out.0.0.1.1.0 == live.0.1.1.0,
        out.0.0.1.1.1.0.0 == live.0.1.1.1.0.0,
        out.0.0.1.1.1.1 == live.0.1.1.1.1.remove(key.index(old(writer)@.end)),
        out.0.1.1 == live.1.1,
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (mut authority, (parked, journal))) = live;
    authority.agree(writer);
    let ghost progress = writer@;
    let ghost index = key.index(progress.end);
    let tracked (parts, reservation) = reserve_writable(core, key, parts, progress.floor, seen, role);
    physical_parts_valid(key, parts);
    let tracked (words, (cells, (Ghost(publication), ((reader, Ghost(loan)), mut vacant)))) = parts;
    let tracked window = Window::unpack(words, key.window);
    let ghost required = if window.retired.contains_key(index as int) { cells[index].1@.1 } else { key.initial };
    let tracked rear_vacancy = vacant.tracked_remove(index);
    let tracked parts = pack_physical(key, window, cells, publication, reader, vacant, loan);
    authority.update(writer, WriterProgress { reserved: true, ..progress });
    (assemble(key, parts, authority, parked, journal), reservation, rear_vacancy, Ghost(required))
}

/// Core-independent rear reservation used by the generic SPSC slot trait.
pub(in crate::queues) proof fn reserve_writable_spsc<R: Objective, E: Objective, V>(
    producer_flag: RoleFlag, key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    floor: HeadFloor, seen: ThreadView, tracked role: RoleRight,
) -> (tracked out: (PhysicalParts<R, E, V>, RearReservation))
    requires
        PhysicalInterval::inv(key, parts),
        role.matches(&producer_flag),
        seen.contains(role.required_view()), seen.contains(key.initial), seen.contains(floor.seen),
        ({
            let window = Window::from_parts(parts.0);
            &&& window.reservation().is_none()
            &&& covers_head_message(window.head, floor)
            &&& window.tickets.positions().epoch == floor.position + 2 * key.window.capacity
            &&& 2 * window.end() < window.tickets.positions().epoch
        }),
    ensures
        PhysicalInterval::inv(key, out.0), out.0.1 == parts.1, out.0.1.1.1.0.1 == parts.1.1.1.0.1,
        out.1.matches(key.window, Window::from_parts(parts.0).end()), out.1.role() == role,
        ({
            let before = Window::from_parts(parts.0);
            let after = Window::from_parts(out.0.0);
            let index = key.index(before.end());
            let cell = parts.1.0[index];
            &&& after.reservation() == Some(before.end())
            &&& after.end() == before.end() && after.first() == before.first()
            &&& after.head == before.head && after.tickets == before.tickets
            &&& after.rights == before.rights && after.retired == before.retired
            &&& after.released == before.released && after.cleared == before.cleared
            &&& after.claim == before.claim && after.parked_claim == before.parked_claim && after.taken == before.taken && after.republished == before.republished
            &&& index < key.window.cells.len()
            &&& parts.1.0.contains_key(index)
            &&& !parts.1.1.0@.contains_key(index)
            &&& parts.1.1.1.1.contains_key(index)
            &&& cell.0.loc() == key.window.cells[index as int]
            &&& sees_latest(cell.0, seen, cell.1@.0)
            &&& seen.contains(cell.1@.1)
            &&& cell.0.hist().value(cell.1@.0) == key.vacancy
            &&& (key.vacant)(index, parts.1.1.1.1[index],
                if before.retired.contains_key(index as int) { cell.1@.1 } else { key.initial })
        }),
{
    physical_parts_valid(key, parts);
    let tracked (words, (cells, (Ghost(publications), ((reader, Ghost(loan)), vacant)))) = parts;
    let tracked mut window = Window::unpack(words, key.window);
    let tracked reservation = window.reserve_spsc(producer_flag, key.window, floor, role);
    if window.taken.is_some() {
        distinct_slots(key, window.first() - 1, window.end());
        assert(key.index(window.first() - 1) != key.index(window.end()));
    }
    let tracked packed = pack_physical(key, window, cells, publications, reader, vacant, loan);
    checked_rear_is_writable(key, packed, reservation, floor, seen);
    (packed, reservation)
}

/// Core-independent vacancy lending used by the generic SPSC slot trait.
pub(in crate::queues) proof fn lend_rear_vacancy_spsc<R: Objective, E: Objective, V>(
    producer_flag: RoleFlag, key: PhysicalKey<R, E, V>, tracked live: LiveParts<R, E, V>,
    tracked writer: &mut PhysicalWriter, seen: ThreadView, tracked role: RoleRight,
) -> (tracked out: (LiveParts<R, E, V>, RearReservation, E, Ghost<ThreadView>))
    requires
        LiveInterval::inv(key, live),
        old(writer).id() == key.writer, !old(writer)@.reserved,
        role.matches(&producer_flag),
        seen.contains(role.required_view()), seen.contains(key.initial), seen.contains(old(writer)@.seen),
        2 * old(writer)@.end < old(writer)@.tickets.positions().epoch,
    ensures
        LiveInterval::inv(key, out.0),
        final(writer).id() == old(writer).id(),
        final(writer)@ == (WriterProgress { reserved: true, ..old(writer)@ }),
        out.1.matches(key.window, old(writer)@.end), out.1.role() == role,
        (key.vacant)(key.index(old(writer)@.end), out.2, out.3@),
        seen.contains(out.3@),
        out.2 == live.0.1.1.1.1[key.index(old(writer)@.end)],
        out.0.0.1.0 == live.0.1.0, out.0.0.1.1.1.0.1 == live.0.1.1.1.0.1,
        out.0.0.1.1.0 == live.0.1.1.0,
        out.0.0.1.1.1.0.0 == live.0.1.1.1.0.0,
        out.0.0.1.1.1.1 == live.0.1.1.1.1.remove(key.index(old(writer)@.end)),
        out.0.1.1 == live.1.1,
{
    live_parts_valid(key, live);
    physical_parts_valid(key, live.0);
    let tracked (parts, (mut authority, (parked, journal))) = live;
    authority.agree(writer);
    let ghost progress = writer@;
    let ghost index = key.index(progress.end);
    let tracked (parts, reservation) = reserve_writable_spsc(producer_flag, key, parts, progress.floor, seen, role);
    physical_parts_valid(key, parts);
    let tracked (words, (cells, (Ghost(publication), ((reader, Ghost(loan)), mut vacant)))) = parts;
    let tracked window = Window::unpack(words, key.window);
    let ghost required = if window.retired.contains_key(index as int) { cells[index].1@.1 } else { key.initial };
    let tracked rear_vacancy = vacant.tracked_remove(index);
    let tracked parts = pack_physical(key, window, cells, publication, reader, vacant, loan);
    authority.update(writer, WriterProgress { reserved: true, ..progress });
    (assemble(key, parts, authority, parked, journal), reservation, rear_vacancy, Ghost(required))
}

} // verus!
