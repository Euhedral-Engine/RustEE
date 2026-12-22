// verus: proven
//! Owns publication authority while a ticket remains in the bounded FIFO.
use super::{PhysicalKey, PhysicalParts, Publications};
use crate::queues::verus::bounded_spsc::Window;
use crate::queues::verus::publication_registry::{
    ClaimedPublication, EnqueuedPublication, Publication, PublicationInstance, PublicationRegistry,
    StoredPublication, claim_publication, record_publication, registry_matches, stored_matches,
};
use euhedral_weak_memory::thread_view::Objective;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub(in crate::queues) type ActivePublications<R, V> = (
    PublicationRegistry, Map<int, StoredPublication<R, V>>,
);

pub(in crate::queues) open spec fn snapshot<R, E, V>(
    key: PhysicalKey<R, E, V>, window: Window<R>, messages: Publications<V>, ticket: int,
) -> Publication<R, V> {
    let index = key.index(ticket);
    Publication {
        ticket, cell: key.window.cells[index as int], message: messages[index].1,
        payload: window.rights[ticket].0,
    }
}

pub(in crate::queues) open spec fn active_matches<R, E, V>(
    key: PhysicalKey<R, E, V>, window: Window<R>, messages: Publications<V>,
    active: ActivePublications<R, V>, registry_id: InstanceId,
) -> bool {
    &&& registry_matches(active.0, registry_id, window.end())
    &&& active.1.dom() == window.rights.dom()
    &&& forall |ticket: int| #[trigger] active.1.contains_key(ticket) ==>
        stored_matches(active.1[ticket], registry_id, snapshot(key, window, messages, ticket))
}

pub(in crate::queues) proof fn record_released<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, before: PhysicalParts<R, E, V>, after: PhysicalParts<R, E, V>,
    tracked active: ActivePublications<R, V>, tracked instance: &PublicationInstance,
    registry_id: InstanceId, record: Publication<R, V>,
) -> (tracked out: (ActivePublications<R, V>, EnqueuedPublication<R, V>))
    requires
        instance.id() == registry_id,
        active_matches(key, Window::from_parts(before.0), before.1.1.0@, active, registry_id),
        ({
            let older = Window::from_parts(before.0);
            let recent = Window::from_parts(after.0);
            let ticket = older.end();
            let index = key.index(ticket);
            &&& record.ticket == ticket
            &&& !older.rights.contains_key(ticket)
            &&& recent.end() == ticket + 1
            &&& recent.rights == older.rights.insert(ticket, (record.payload, Ghost(record.message.stamp)))
            &&& after.1.1.0@ == before.1.1.0@.insert(index, (ticket, record.message))
            &&& record.cell == key.window.cells[index as int]
            &&& forall |other: int| #[trigger] older.rights.contains_key(other) ==> key.index(other) != index
        }),
    ensures
        active_matches(key, Window::from_parts(after.0), after.1.1.0@, out.0, registry_id),
        out.1.record() == record, out.1.registry() == registry_id,
{
    let tracked (mut registry, mut pending) = active;
    let tracked (stored, enqueue) = record_publication(instance, &mut registry, record);
    pending.tracked_insert(record.ticket, stored);
    let ghost older = Window::from_parts(before.0);
    let ghost recent = Window::from_parts(after.0);
    assert(pending.dom() =~= recent.rights.dom());
    assert forall |ticket: int| #[trigger] pending.contains_key(ticket) implies
        stored_matches(pending[ticket], registry_id, snapshot(key, recent, after.1.1.0@, ticket)) by {
        if ticket == record.ticket {
            assert(snapshot(key, recent, after.1.1.0@, ticket) == record);
        } else {
            assert(older.rights.contains_key(ticket));
        }
    };
    ((registry, pending), enqueue)
}

pub(super) proof fn record_claimed<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, before: PhysicalParts<R, E, V>, after: PhysicalParts<R, E, V>,
    tracked active: ActivePublications<R, V>, registry_id: InstanceId, record: Publication<R, V>,
) -> (tracked out: (ActivePublications<R, V>, ClaimedPublication<R, V>))
    requires
        active_matches(key, Window::from_parts(before.0), before.1.1.0@, active, registry_id),
        ({
            let older = Window::from_parts(before.0);
            let recent = Window::from_parts(after.0);
            &&& older.rights.contains_key(record.ticket)
            &&& record == snapshot(key, older, before.1.1.0@, record.ticket)
            &&& recent.end() == older.end()
            &&& recent.rights == older.rights.remove(record.ticket)
            &&& after.1.1.0@ == before.1.1.0@
        }),
    ensures
        active_matches(key, Window::from_parts(after.0), after.1.1.0@, out.0, registry_id),
        out.1.record() == record, out.1.registry() == registry_id,
{
    let tracked (registry, mut pending) = active;
    let tracked stored = pending.tracked_remove(record.ticket);
    let tracked claim = claim_publication(stored, registry_id, record);
    let ghost recent = Window::from_parts(after.0);
    assert(pending.dom() =~= recent.rights.dom());
    ((registry, pending), claim)
}

} // verus!
