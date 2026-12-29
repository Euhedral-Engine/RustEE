// verus: proven
//! Owns publication authority while a ticket remains in the bounded FIFO.
use super::{PhysicalKey, PhysicalParts, Publications};
use crate::queues::verus::bounded_spsc::Window;
use crate::queues::verus::publication_registry::{
    ClaimedPublication, EnqueuedPublication, Publication, PublicationInstance, PublicationRegistry,
    StoredPublication, claim_publication, claim_publication_item, record_publication,
    registry_empties, registry_matches, stored_matches, stored_matches_item, unclaim_publication,
};
use euhedral_weak_memory::thread_view::{Objective, ThreadView};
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
        if window.republished == Some(ticket) {
            stored_matches_item(
                active.1[ticket], registry_id, ticket,
                key.window.cells[key.index(ticket) as int],
                window.rights[ticket].0, key.same_item, messages[key.index(ticket)].1.message,
            )
        } else {
            stored_matches(active.1[ticket], registry_id, snapshot(key, window, messages, ticket))
        }
}

pub(in crate::queues) proof fn record_released<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, before: PhysicalParts<R, E, V>, after: PhysicalParts<R, E, V>,
    tracked active: ActivePublications<R, V>, tracked instance: &PublicationInstance,
    registry_id: InstanceId, record: Publication<R, V>,
) -> (tracked out: (ActivePublications<R, V>, EnqueuedPublication<R, V>))
    requires
        instance.id() == registry_id,
        key.window.cells.len() > 0,
        active_matches(key, Window::from_parts(before.0), before.1.1.0@, active, registry_id),
        forall |v: ThreadView| #[trigger] registry_empties(active.0).contains((record.ticket, v)) ==>
            !v.contains(record.message.message),
        ({
            let older = Window::from_parts(before.0);
            let recent = Window::from_parts(after.0);
            let ticket = older.end();
            let index = key.index(ticket);
            &&& record.ticket == ticket
            &&& !older.rights.contains_key(ticket)
            &&& older.republished != Some(ticket)
            &&& recent.end() == ticket + 1
            &&& recent.republished == older.republished
            &&& recent.rights == older.rights.insert(ticket, (record.payload, Ghost(record.message.stamp)))
            &&& after.1.1.0@ == before.1.1.0@.insert(index, (ticket, record.message))
            &&& record.cell == key.window.cells[index as int]
            &&& forall |other: int| #[trigger] older.rights.contains_key(other) ==> key.index(other) != index
        }),
    ensures
        active_matches(key, Window::from_parts(after.0), after.1.1.0@, out.0, registry_id),
        registry_empties(out.0.0) == registry_empties(active.0),
        out.1.record() == record, out.1.registry() == registry_id,
{
    let tracked (mut registry, mut pending) = active;
    let tracked (stored, enqueue) = record_publication(instance, &mut registry, record);
    pending.tracked_insert(record.ticket, stored);
    let ghost older = Window::from_parts(before.0);
    let ghost recent = Window::from_parts(after.0);
    assert(pending.dom() =~= recent.rights.dom());
    assert forall |ticket: int| #[trigger] pending.contains_key(ticket) implies
        if recent.republished == Some(ticket) {
            stored_matches_item(
                pending[ticket], registry_id, ticket,
                key.window.cells[key.index(ticket) as int],
                recent.rights[ticket].0, key.same_item, after.1.1.0@[key.index(ticket)].1.message,
            )
        } else {
            stored_matches(pending[ticket], registry_id, snapshot(key, recent, after.1.1.0@, ticket))
        } by {
        if ticket == record.ticket {
            assert(recent.republished != Some(ticket));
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
            &&& older.republished.is_none()
            &&& recent.republished == None
            &&& record == snapshot(key, older, before.1.1.0@, record.ticket)
            &&& recent.end() == older.end()
            &&& recent.rights == older.rights.remove(record.ticket)
            &&& after.1.1.0@ == before.1.1.0@
        }),
    ensures
        active_matches(key, Window::from_parts(after.0), after.1.1.0@, out.0, registry_id),
        registry_empties(out.0.0) == registry_empties(active.0),
        out.1.ready(record.message.message),
        out.1.record() == record, out.1.registry() == registry_id,
{
    let tracked (registry, mut pending) = active;
    let tracked stored = pending.tracked_remove(record.ticket);
    let tracked claim = claim_publication(stored, registry_id, record);
    let ghost older = Window::from_parts(before.0);
    let ghost recent = Window::from_parts(after.0);
    assert(pending.dom() =~= recent.rights.dom());
    assert forall |t: int| #[trigger] pending.contains_key(t) implies
        stored_matches(pending[t], registry_id, snapshot(key, recent, after.1.1.0@, t)) by {
        assert(older.rights.contains_key(t));
        assert(older.republished != Some(t));
    };
    ((registry, pending), claim)
}

pub(super) proof fn record_claimed_spsc<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, before: PhysicalParts<R, E, V>, after: PhysicalParts<R, E, V>,
    tracked active: ActivePublications<R, V>, registry_id: InstanceId, ticket: int,
) -> (tracked out: (ActivePublications<R, V>, ClaimedPublication<R, V>))
    requires
        active_matches(key, Window::from_parts(before.0), before.1.1.0@, active, registry_id),
        ({
            let older = Window::from_parts(before.0);
            let recent = Window::from_parts(after.0);
            &&& older.rights.contains_key(ticket)
            &&& (older.republished matches Some(rt) ==> rt == ticket)
            &&& recent.republished == None
            &&& recent.end() == older.end()
            &&& recent.rights == older.rights.remove(ticket)
            &&& after.1.1.0@ == before.1.1.0@
        }),
    ensures
        active_matches(key, Window::from_parts(after.0), after.1.1.0@, out.0, registry_id),
        registry_empties(out.0.0) == registry_empties(active.0),
        out.1.registry() == registry_id,
        out.1.record().ticket == ticket,
        out.1.record().cell == key.window.cells[key.index(ticket) as int],
        out.1.ready(before.1.1.0@[key.index(ticket)].1.message),
        ({
            let older = Window::from_parts(before.0);
            if older.republished == Some(ticket) {
                &&& (key.same_item)(out.1.record().payload, older.rights[ticket].0)
                &&& before.1.1.0@[key.index(ticket)].1.message.contains(out.1.record().message.message)
            } else {
                out.1.record() == snapshot(key, older, before.1.1.0@, ticket)
            }
        }),
{
    let tracked (registry, mut pending) = active;
    let ghost older = Window::from_parts(before.0);
    let ghost recent = Window::from_parts(after.0);
    let tracked stored = pending.tracked_remove(ticket);
    let tracked claim = if older.republished == Some(ticket) {
        claim_publication_item(
            stored, registry_id, ticket, key.window.cells[key.index(ticket) as int],
            older.rights[ticket].0, key.same_item, before.1.1.0@[key.index(ticket)].1.message,
        )
    } else {
        claim_publication(stored, registry_id, snapshot(key, older, before.1.1.0@, ticket))
    };
    assert(pending.dom() =~= recent.rights.dom());
    assert forall |t: int| #[trigger] pending.contains_key(t) implies
        stored_matches(pending[t], registry_id, snapshot(key, recent, after.1.1.0@, t)) by {
        assert(older.rights.contains_key(t));
        assert(older.republished != Some(t));
    };
    ((registry, pending), claim)
}

pub(super) proof fn record_unclaimed<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, before: PhysicalParts<R, E, V>, after: PhysicalParts<R, E, V>,
    tracked active: ActivePublications<R, V>, registry_id: InstanceId,
    tracked claim: ClaimedPublication<R, V>, ticket: int,
) -> (tracked out: ActivePublications<R, V>)
    requires
        active_matches(key, Window::from_parts(before.0), before.1.1.0@, active, registry_id),
        claim.registry() == registry_id,
        claim.record().ticket == ticket,
        claim.record().cell == key.window.cells[key.index(ticket) as int],
        claim.ready(after.1.1.0@[key.index(ticket)].1.message),
        ({
            let older = Window::from_parts(before.0);
            let recent = Window::from_parts(after.0);
            let index = key.index(ticket);
            &&& !older.rights.contains_key(ticket)
            &&& older.republished.is_none()
            &&& recent.end() == older.end()
            &&& recent.rights.contains_key(ticket)
            &&& recent.rights == older.rights.insert(ticket, recent.rights[ticket])
            &&& (forall |other: int| #[trigger] older.rights.contains_key(other) ==>
                after.1.1.0@[key.index(other)] == before.1.1.0@[key.index(other)])
            &&& if recent.republished == Some(ticket) {
                &&& (key.same_item)(claim.record().payload, recent.rights[ticket].0)
                &&& after.1.1.0@[index].1.message.contains(claim.record().message.message)
            } else {
                recent.republished.is_none()
                    && claim.record() == snapshot(key, recent, after.1.1.0@, ticket)
            }
        }),
    ensures
        active_matches(key, Window::from_parts(after.0), after.1.1.0@, out, registry_id),
        registry_empties(out.0) == registry_empties(active.0),
{
    let tracked (registry, mut pending) = active;
    let tracked stored = unclaim_publication(claim);
    pending.tracked_insert(ticket, stored);
    let ghost older = Window::from_parts(before.0);
    let ghost recent = Window::from_parts(after.0);
    assert(pending.dom() =~= recent.rights.dom());
    assert forall |t: int| #[trigger] pending.contains_key(t) implies
        if recent.republished == Some(t) {
            stored_matches_item(
                pending[t], registry_id, t,
                key.window.cells[key.index(t) as int],
                recent.rights[t].0, key.same_item, after.1.1.0@[key.index(t)].1.message,
            )
        } else {
            stored_matches(pending[t], registry_id, snapshot(key, recent, after.1.1.0@, t))
        } by {
        if t != ticket {
            assert(older.rights.contains_key(t));
            assert(older.republished != Some(t));
        }
    };
    (registry, pending)
}

} // verus!
