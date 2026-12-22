// verus: proven
//! Rear admission connects cached head credit to the original writable slot.

use super::{
    PhysicalInterval, PhysicalKey, PhysicalParts, agrees_with_window, cell_valid, current,
    distinct_slots, pack_physical, physical_parts_valid, producer_sees_vacancy,
};
use crate::queues::chunk::SlotStorage;
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use crate::queues::sp_access::verus::HeadFloor;
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::bounded_spsc::{RearReservation, Window};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::thread_view::{Objective, ThreadView};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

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
        PhysicalInterval::inv(key, out.0), out.0.1 == parts.1,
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
            &&& after.claim == before.claim
            &&& index < key.window.cells.len()
            &&& !parts.1.1.0@.contains_key(index)
            &&& parts.1.1.1.1.contains_key(index)
            &&& cell.0.loc() == key.window.cells[index as int]
            &&& sees_latest(cell.0, seen, cell.1@.0)
            &&& cell.0.hist().value(cell.1@.0) == key.vacancy
            &&& (key.vacant)(index, parts.1.1.1.1[index],
                if before.retired.contains_key(index as int) { cell.1@.1 } else { key.initial })
        }),
{
    physical_parts_valid(key, parts);
    let tracked (words, (cells, (Ghost(publications), (reader, vacant)))) = parts;
    let tracked mut window = Window::unpack(words, key.window);
    let ghost before = window;
    let ghost rear = window.end();
    let ghost index = key.index(rear);
    let tracked reservation = window.reserve(core, key.window, floor, role);
    assert(index < key.window.cells.len());
    if publications.contains_key(index) {
        let earlier = publications[index].0;
        assert(agrees_with_window(key, before, cells, publications, index));
        assert(before.head_ticket() <= earlier < rear);
        distinct_slots(key, earlier, rear);
        assert(false);
    }
    assert(vacant.contains_key(index));
    assert(cell_valid(key, index, cells[index], current(publications, index), reader@.seen));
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
    let tracked packed = pack_physical(key, window, cells, publications, reader, vacant);
    producer_sees_vacancy(key, packed, reservation, Some(floor), seen);
    (packed, reservation)
}

} // verus!
