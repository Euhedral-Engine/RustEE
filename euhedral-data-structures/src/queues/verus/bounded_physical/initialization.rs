// verus: proven
//! The original slot and cursor rights before the queue invariant is installed.

use super::live::{LiveInterval, LiveParts, PhysicalWriter, WriterProgress, assemble};
use super::parked::{parked_front_id, parked_mark_id, parked_new_with_front};
use super::{
    Cells, ClaimedHistory, PhysicalInvariant, PhysicalKey, PhysicalReader, ReaderProgress,
    cell_valid, pack_physical, vacancy_origin,
};
use crate::queues::consumer_reader::FrontClaim;
use crate::queues::sp_access::verus::HeadFloor;
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::publication_registry::{PublicationInstance, empty_registry};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{Objective, ThreadView, group_thread_view_axioms};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub(in crate::queues) tracked struct InitializedWindow<R, E, V> {
    ghost key: PhysicalKey<R, E, V>,
    tracked live: LiveParts<R, E, V>,
}

impl<R: Objective, E: Objective, V> InitializedWindow<R, E, V> {
    pub(in crate::queues) closed spec fn key(self) -> PhysicalKey<R, E, V> { self.key }

    pub(in crate::queues) closed spec fn ready(self) -> bool { LiveInterval::inv(self.key, self.live) }

    pub(in crate::queues) proof fn install(tracked self, namespace: int)
        -> (tracked installed: PhysicalInvariant<R, E, V>)
        requires self.ready(),
        ensures installed.is_bounded(), installed.constant() == self.key(), installed.namespace() == namespace,
    {
        PhysicalInvariant::new(self.key, self.live, namespace)
    }
}

/// Assembles the original slot and cursor permissions before publishing the invariant,
/// returning the front-parking authority paired with `BoundedFrontPark`.
pub(in crate::queues) proof fn prepare_with_front<R: Objective, E: Objective, V>(
    key: BoundedKey, vacancy: V, payload: spec_fn(V) -> bool, claim_history: spec_fn(AtomicPointsTo<V>) -> ClaimedHistory,
    initialized: ThreadView,
    records: spec_fn(usize, R, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    vacant: spec_fn(usize, E, ThreadView) -> bool,
    same_item: spec_fn(R, R) -> bool,
    tracked vacancies: Map<usize, E>,
    tracked window: Window<R>, tracked cells: Cells<V>, floor: HeadFloor, producer_seen: ThreadView,
) -> (tracked out: (
    InitializedWindow<R, E, V>,
    PhysicalReader,
    PhysicalWriter,
    PublicationInstance,
    GhostVarAuth<Option<(ThreadView, (int, FrontClaim))>>,
))
    requires
        window.valid(key), window.first() == 0, window.end() == 0,
        covers_head_message(window.head, floor), producer_seen.contains(floor.seen),
        window.tickets.visible(producer_seen),
        window.tickets.positions().epoch == floor.position + 2 * key.capacity,
        window.claim.is_none(), !window.parked_claim, window.taken.is_none(), window.republished.is_none(), window.reservation().is_none(),
        window.head_ticket() == 0, window.tail_ticket() == 0,
        sees_latest(window.head.word(), initialized, window.head.tip()),
        window.released == 0, window.cleared == 0,
        window.rights == Map::empty(), window.retired == Map::empty(),
        key.cells.len() <= usize::MAX,
        forall |i: usize| #[trigger] cells.contains_key(i) <==> i < key.cells.len(),
        forall |i: usize| #[trigger] vacancies.contains_key(i) <==> i < key.cells.len(),
        forall |i: usize| i < key.cells.len() ==> vacant(i, #[trigger] vacancies[i], initialized),
        forall |i: usize| i < key.cells.len() ==> {
            let (point, ready) = #[trigger] cells[i];
            &&& point.loc() == key.cells[i as int]
            &&& point.hist().is_singleton(ready@.0, (vacancy, ready@.1))
            &&& point.get_timestamp(ready@.1) matches Some(seen) && ready@.0 <= seen
            &&& initialized.contains(ready@.1)
        },
    ensures
        out.0.ready(),
        out.0.key() == (PhysicalKey {
            window: key, vacancy, payload, claim_history, records, vacant, same_item,
            initial: initialized, reader: out.1.id(), writer: out.2.id(),
            parking: out.0.key().parking, front_park: out.4.id(), registry: Some(out.3.id()),
        }),
        out.1@ == (ReaderProgress {
            ticket: 0, published: 0, claim: None, loan_floor: None, parked: false,
            seen: initialized, taken: false, republished: false, front_parked: false,
        }),
        out.2@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen: producer_seen, floor, pending_refresh: None, initial: initialized, park_token: None }),
        out.4@.is_none(),
{
    let tracked (reader, owner) = GhostVarAuth::new(ReaderProgress {
        ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: initialized,
        taken: false, republished: false, front_parked: false,
    });
    let tracked (writer, writer_owner) = GhostVarAuth::new(WriterProgress {
        tickets: window.tickets, end: window.end(), reserved: false, seen: producer_seen, floor, pending_refresh: None, initial: initialized, park_token: None,
    });
    let tracked (publication_instance, publication_registry) = empty_registry();
    let tracked journal = (publication_registry, Map::tracked_empty());
    let tracked (slot, front_auth) = parked_new_with_front();
    let ghost physical = PhysicalKey {
        window: key, vacancy, payload, claim_history, records, vacant, same_item, initial: initialized,
        reader: owner.id(), writer: writer_owner.id(), parking: parked_mark_id(slot),
        front_park: parked_front_id(slot), registry: Some(publication_instance.id()),
    };
    let ghost publication = Map::<usize, (int, FrontMessage<V>)>::empty();
    assert forall |i: usize| i < key.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(physical, i, cell, None, initialized)
        &&& vacancy_origin(physical, window, i, cell)
    } by {
        let p = cells[i].0;
        let initial = cells[i].1@.0;
        ThreadView::contains_refl(cells[i].1@.1);
        p.covers_initial(initial, vacancy, cells[i].1@.1, cells[i].1@.1);
        assert(p.hist().get_value(initial) == Some(vacancy));
        assert forall |stamp: nat| #[trigger] p.hist().contains_timestamp(stamp) implies {
            let word = p.hist().value(stamp);
            word == vacancy || payload(word)
        } by {
            assert(stamp == initial);
        };
    };
    let tracked state = pack_physical(physical, window, cells, publication, reader, vacancies, None);
    let tracked live = assemble(physical, state, writer, slot, journal);
    (InitializedWindow { key: physical, live }, owner, writer_owner, publication_instance, front_auth)
}

/// Assembles the original slot and cursor permissions before publishing the invariant.
pub(in crate::queues) proof fn prepare<R: Objective, E: Objective, V>(
    key: BoundedKey, vacancy: V, payload: spec_fn(V) -> bool, claim_history: spec_fn(AtomicPointsTo<V>) -> ClaimedHistory,
    initialized: ThreadView,
    records: spec_fn(usize, R, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    vacant: spec_fn(usize, E, ThreadView) -> bool,
    same_item: spec_fn(R, R) -> bool,
    tracked vacancies: Map<usize, E>,
    tracked window: Window<R>, tracked cells: Cells<V>, floor: HeadFloor, producer_seen: ThreadView,
) -> (tracked out: (InitializedWindow<R, E, V>, PhysicalReader, PhysicalWriter, PublicationInstance))
    requires
        window.valid(key), window.first() == 0, window.end() == 0,
        covers_head_message(window.head, floor), producer_seen.contains(floor.seen),
        window.tickets.visible(producer_seen),
        window.tickets.positions().epoch == floor.position + 2 * key.capacity,
        window.claim.is_none(), !window.parked_claim, window.taken.is_none(), window.republished.is_none(), window.reservation().is_none(),
        window.head_ticket() == 0, window.tail_ticket() == 0,
        sees_latest(window.head.word(), initialized, window.head.tip()),
        window.released == 0, window.cleared == 0,
        window.rights == Map::empty(), window.retired == Map::empty(),
        key.cells.len() <= usize::MAX,
        forall |i: usize| #[trigger] cells.contains_key(i) <==> i < key.cells.len(),
        forall |i: usize| #[trigger] vacancies.contains_key(i) <==> i < key.cells.len(),
        forall |i: usize| i < key.cells.len() ==> vacant(i, #[trigger] vacancies[i], initialized),
        forall |i: usize| i < key.cells.len() ==> {
            let (point, ready) = #[trigger] cells[i];
            &&& point.loc() == key.cells[i as int]
            &&& point.hist().is_singleton(ready@.0, (vacancy, ready@.1))
            &&& point.get_timestamp(ready@.1) matches Some(seen) && ready@.0 <= seen
            &&& initialized.contains(ready@.1)
        },
    ensures
        out.0.ready(),
        out.0.key() == (PhysicalKey {
            window: key, vacancy, payload, claim_history, records, vacant, same_item,
            initial: initialized, reader: out.1.id(), writer: out.2.id(),
            parking: out.0.key().parking, front_park: out.0.key().front_park, registry: Some(out.3.id()),
        }),
        out.1@ == (ReaderProgress {
            ticket: 0, published: 0, claim: None, loan_floor: None, parked: false,
            seen: initialized, taken: false, republished: false, front_parked: false,
        }),
        out.2@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen: producer_seen, floor, pending_refresh: None, initial: initialized, park_token: None }),
{
    let tracked (init, owner, writer_owner, instance, _front_auth) = prepare_with_front(
        key, vacancy, payload, claim_history, initialized, records, vacant, same_item,
        vacancies, window, cells, floor, producer_seen,
    );
    (init, owner, writer_owner, instance)
}

} // verus!
