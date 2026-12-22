// verus: proven
//! Physical slot histories and the consumer's separate visibility floor.

pub(in crate::queues) mod front_loan;
pub(in crate::queues) mod live;
pub(in crate::queues) mod publications;
pub(in crate::queues) mod rear;
pub(in crate::queues) mod terminal;

use self::live::{LiveInterval, LiveParts, PhysicalWriter, WriterProgress};
use super::bounded_reuse_view::{acquire_covers_clear, covers_head_message};
use super::bounded_spsc::{BoundedKey, RearReservation, Window, WindowParts};
use super::front_history::{FrontMessage, classify_acquire, front_history, record_publication};
use super::publication_registry::{PublicationInstance, empty_registry};
use super::sp_credit::{published_latest, sees_latest};
pub(in crate::queues) use crate::queues::consumer_reader::{
    ClaimedHistory, FrontClaim, PhysicalReader, ReaderProgress,
};
use crate::queues::role_access::RoleRight;
use crate::queues::sp_access::verus::HeadFloor;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_relaxed,
    store_release,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{
    Objective, ThreadView, ViewSeen, group_thread_view_axioms,
};
use vstd::arithmetic::div_mod::lemma_small_mod;
use vstd::arithmetic::div_mod::lemma_sub_mod_noop;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) type CellHistory<V> = (AtomicPointsTo<V>, Ghost<(nat, ThreadView)>);
pub(in crate::queues) type Cells<V> = Map<usize, CellHistory<V>>;
pub(in crate::queues) type Publications<V> = Map<usize, (int, FrontMessage<V>)>;


#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
pub(in crate::queues) ghost struct PhysicalKey<R, E, V> {
    pub window: BoundedKey,
    pub vacancy: V,
    pub payload: spec_fn(V) -> bool,
    pub claim_history: spec_fn(AtomicPointsTo<V>) -> ClaimedHistory,
    pub records: spec_fn(usize, R, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    pub vacant: spec_fn(usize, E, ThreadView) -> bool,
    pub initial: ThreadView,
    pub reader: Loc,
    pub writer: Loc,
    pub registry: Option<InstanceId>,
}

impl<R, E, V> PhysicalKey<R, E, V> {
    pub(in crate::queues) open spec fn index(self, ticket: int) -> usize {
        (ticket % self.window.cells.len() as int) as usize
    }
}

pub(in crate::queues) open spec fn current<V>(
    publication: Publications<V>, index: usize,
) -> Option<FrontMessage<V>> {
    if publication.contains_key(index) { Some(publication[index].1) } else { None }
}

pub(in crate::queues) open spec fn only_payload_or_vacancy<R, E, V>(
    key: PhysicalKey<R, E, V>, point: AtomicPointsTo<V>,
) -> bool {
    forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp) ==> {
        let word = point.hist().value(stamp);
        word == key.vacancy || (key.payload)(word)
    }
}

pub(in crate::queues) proof fn read_has_no_other_state<R, E, V>(
    key: PhysicalKey<R, E, V>, point: AtomicPointsTo<V>, before: ThreadView,
    after: ThreadView, observed: V, read: LoadData,
)
    requires only_payload_or_vacancy(key, point),
        load_acquire(point, before, after, observed, read.timestamp, read.message_view),
    ensures observed == key.vacancy || (key.payload)(observed),
{
    assert(point.hist().contains_timestamp(read.timestamp));
}

pub(in crate::queues) open spec fn cell_valid<R, E, V>(
    key: PhysicalKey<R, E, V>, index: usize, cell: CellHistory<V>,
    release: Option<FrontMessage<V>>, reader: ThreadView,
) -> bool {
    let (point, empty) = cell;
    &&& index < key.window.cells.len()
    &&& point.loc() == key.window.cells[index as int]
    &&& reader.contains(empty@.1)
    &&& point.get_timestamp(empty@.1) matches Some(seen) && empty@.0 <= seen
    &&& front_history(point, empty@.0, key.vacancy, release)
    &&& only_payload_or_vacancy(key, point)
    &&& release matches Some(full) ==> full.word != key.vacancy && (key.payload)(full.word)
}

pub(in crate::queues) open spec fn agrees_with_window<V, R, E>(
    key: PhysicalKey<R, E, V>, window: Window<R>, cells: Cells<V>, publication: Publications<V>, index: usize,
) -> bool {
    let (ticket, message) = publication[index];
    &&& index == key.index(ticket)
    &&& if window.first() <= ticket < window.end() {
        &&& window.rights[ticket].1@ == message.stamp
        &&& (key.records)(index, window.rights[ticket].0, cells[index].0, message)
    } else {
        &&& ticket + 1 == window.first()
        &&& window.claim matches Some(claim)
            && claim.loc == key.window.cells[index as int] && claim.stamp == message.stamp
    }
}

pub(in crate::queues) open spec fn vacancy_origin<R, E, V>(
    key: PhysicalKey<R, E, V>, window: Window<R>, i: usize, cell: CellHistory<V>,
) -> bool {
    if window.retired.contains_key(i as int) {
        let cleared = window.retired[i as int]@;
        cleared.clear == cell.1@.0 && cleared.seen == cell.1@.1
    } else {
        key.initial.contains(cell.1@.1)
    }
}

pub(in crate::queues) open spec fn physical_valid<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, window: Window<R>, cells: Cells<V>, publication: Publications<V>,
    reader: ReaderProgress, vacant: Map<usize, E>,
) -> bool {
    &&& window.valid(key.window)
    &&& key.window.cells.len() <= usize::MAX
    &&& reader.ticket == window.first()
    &&& reader.claimed() == window.claim.is_some()
    &&& reader.seen.contains(key.initial)
    &&& forall |i: usize| #[trigger] cells.contains_key(i) <==> i < key.window.cells.len()
    &&& forall |i: usize| i < key.window.cells.len() ==> {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(publication, i), reader.seen)
        &&& vacancy_origin(key, window, i, cell)
    }
    &&& forall |i: usize| {
        let empty = i < key.window.cells.len() && !publication.contains_key(i);
        let rear = window.reservation().is_some() && i == key.index(window.end());
        &&& #[trigger] vacant.contains_key(i) ==> empty
        &&& empty && !rear ==> vacant.contains_key(i)
    }
    &&& forall |i: usize| vacant.contains_key(i) ==>
        (key.vacant)(i, #[trigger] vacant[i], if window.retired.contains_key(i as int) { cells[i].1@.1 } else { key.initial })
    &&& forall |i: usize| #[trigger] publication.contains_key(i) ==>
        i < key.window.cells.len() && agrees_with_window(key, window, cells, publication, i)
    &&& forall |ticket: int| #[trigger] window.rights.contains_key(ticket) ==> {
        let i = key.index(ticket);
        &&& publication.contains_key(i)
        &&& publication[i].0 == ticket
    }
    &&& window.claim matches Some(claim) ==> {
        let i = key.index(window.first() - 1);
        &&& publication.contains_key(i)
        &&& publication[i].0 == window.first() - 1
        &&& reader.claim == Some(FrontClaim {
            slot: claim.loc,
            stamp: claim.stamp,
            history: (key.claim_history)(cells[i].0),
        })
    }
}

pub(in crate::queues) type PhysicalParts<R, E, V> = (
    WindowParts<R>, (Cells<V>, (Ghost<Publications<V>>, (GhostVarAuth<ReaderProgress>, Map<usize, E>))),
);

pub(in crate::queues) struct PhysicalInterval;

impl<R: Objective, E: Objective, V> InvariantPredicate<PhysicalKey<R, E, V>, PhysicalParts<R, E, V>> for PhysicalInterval {
    closed spec fn inv(key: PhysicalKey<R, E, V>, parts: PhysicalParts<R, E, V>) -> bool {
        let (window, (cells, (publication, (reader, vacant)))) = parts;
        &&& reader.id() == key.reader
        &&& physical_valid(key, Window::from_parts(window), cells, publication@, reader@, vacant)
    }
}

pub(in crate::queues) type PhysicalInvariant<R, E, V> =
    ObjectiveInvariant<PhysicalKey<R, E, V>, LiveParts<R, E, V>, LiveInterval>;

pub(in crate::queues) proof fn physical_parts_valid<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, parts: PhysicalParts<R, E, V>,
)
    requires PhysicalInterval::inv(key, parts),
    ensures parts.1.1.1.0.id() == key.reader,
        physical_valid(key, Window::from_parts(parts.0), parts.1.0, parts.1.1.0@, parts.1.1.1.0@, parts.1.1.1.1),
{}

pub(in crate::queues) proof fn pack_physical<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked window: Window<R>, tracked cells: Cells<V>,
    publication: Publications<V>, tracked reader: GhostVarAuth<ReaderProgress>, tracked vacant: Map<usize, E>,
) -> (tracked parts: PhysicalParts<R, E, V>)
    requires reader.id() == key.reader, physical_valid(key, window, cells, publication, reader@, vacant),
    ensures PhysicalInterval::inv(key, parts),
        Window::from_parts(parts.0) == window, parts.1.0 == cells,
        parts.1.1.0@ == publication, parts.1.1.1 == (reader, vacant),
{
    (window.pack(key.window), (cells, (Ghost(publication), (reader, vacant))))
}

/// Takes the original initialized histories before either role can use the window.
pub(in crate::queues) proof fn install<R: Objective, E: Objective, V>(
    key: BoundedKey, vacancy: V, payload: spec_fn(V) -> bool, claim_history: spec_fn(AtomicPointsTo<V>) -> ClaimedHistory,
    initialized: ThreadView, namespace: int,
    records: spec_fn(usize, R, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    vacant: spec_fn(usize, E, ThreadView) -> bool, tracked vacancies: Map<usize, E>,
    tracked window: Window<R>, tracked cells: Cells<V>, floor: HeadFloor, producer_seen: ThreadView,
) -> (tracked out: (PhysicalInvariant<R, E, V>, PhysicalReader, PhysicalWriter, PublicationInstance))
    requires
        window.valid(key), window.first() == 0, window.end() == 0,
        covers_head_message(window.head, floor), producer_seen.contains(floor.seen),
        window.tickets.visible(producer_seen),
        window.tickets.positions().epoch == floor.position + 2 * key.capacity,
        window.claim.is_none(), window.reservation().is_none(),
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
        out.0.constant() == (PhysicalKey { window: key, vacancy, payload, claim_history, records, vacant, initial: initialized, reader: out.1.id(), writer: out.2.id(), registry: Some(out.3.id()) }),
        out.0.namespace() == namespace,
        out.1@ == (ReaderProgress { ticket: 0, published: 0, claim: None, parked: false, seen: initialized }),
        out.2@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen: producer_seen, floor, pending_refresh: None }),
{
    let tracked (reader, owner) = GhostVarAuth::new(ReaderProgress {
        ticket: 0, published: 0, claim: None, parked: false, seen: initialized,
    });
    let tracked (writer, writer_owner) = GhostVarAuth::new(WriterProgress {
        tickets: window.tickets, end: window.end(), reserved: false, seen: producer_seen, floor, pending_refresh: None,
    });
    let tracked (publication_instance, publication_registry) = empty_registry();
    let tracked journal = (publication_registry, Map::tracked_empty());
    let ghost physical = PhysicalKey {
        window: key, vacancy, payload, claim_history, records, vacant, initial: initialized,
        reader: owner.id(), writer: writer_owner.id(), registry: Some(publication_instance.id()),
    };
    let ghost publication = Map::<usize, (int, FrontMessage<V>)>::empty();
    assert forall |i: usize| i < key.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(physical, i, cell, None, initialized)
        &&& vacancy_origin(physical, window, i, cell)
    } by {
        let p = cells[i].0;
        let initial = cells[i].1@.0;
        assert(p.hist().get_value(initial) == Some(vacancy));
        assert forall |stamp: nat| #[trigger] p.hist().contains_timestamp(stamp) implies {
            let word = p.hist().value(stamp);
            word == vacancy || payload(word)
        } by {
            assert(stamp == initial);
        };
    };
    let tracked state = pack_physical(physical, window, cells, publication, reader, vacancies);
    let tracked live = live::assemble(physical, state, writer, None, journal);
    (ObjectiveInvariant::new(physical, live, namespace), owner, writer_owner, publication_instance)
}


/// Consumes the FIFO right only when the physical Acquire observed its publication.
pub(in crate::queues) proof fn receive<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>, tracked owner: &mut PhysicalReader,
    before: ThreadView, after: ThreadView, observed: V, read: LoadData,
) -> (tracked out: (PhysicalParts<R, E, V>, Option<R>))
    requires
        PhysicalInterval::inv(key, parts),
        old(owner).id() == key.reader, !old(owner)@.claimed(),
        before.contains(old(owner)@.seen),
        read.order == Ordering::Acquire,
        load_acquire(parts.1.0[key.index(old(owner)@.ticket)].0, before, after,
            observed, read.timestamp, read.message_view),
    ensures
        PhysicalInterval::inv(key, out.0),
        final(owner).id() == old(owner).id(),
        final(owner)@.seen == old(owner)@.seen,
        final(owner)@.published == old(owner)@.published,
        observed == key.vacancy || (key.payload)(observed),
        out.0.1.0 == parts.1.0, out.0.1.1.0@ == parts.1.1.0@,
        out.0.1.1.1.1 == parts.1.1.1.1,
        final(owner)@.parked == old(owner)@.parked,
        ({
            let prior = Window::from_parts(parts.0);
            let next = Window::from_parts(out.0.0);
            &&& next.head == prior.head && next.tickets == prior.tickets
            &&& next.end() == prior.end() && next.reservation() == prior.reservation()
        }),
        out.1.is_none() ==> out.0 == parts && final(owner)@ == old(owner)@ && observed == key.vacancy,
        out.1 matches Some(right) ==> {
            &&& final(owner)@.ticket == old(owner)@.ticket + 1
            &&& final(owner)@.claim == Some(FrontClaim {
                slot: parts.1.0[key.index(old(owner)@.ticket)].0.loc(),
                stamp: read.timestamp,
                history: (key.claim_history)(parts.1.0[key.index(old(owner)@.ticket)].0),
            })
            &&& observed != key.vacancy && (key.payload)(observed)
            &&& (key.records)(key.index(old(owner)@.ticket), right, parts.1.0[key.index(old(owner)@.ticket)].0,
                FrontMessage { stamp: read.timestamp, word: observed, message: read.message_view })
            &&& right == Window::from_parts(parts.0).rights[old(owner)@.ticket].0
            &&& Window::from_parts(out.0.0).rights
                == Window::from_parts(parts.0).rights.remove(old(owner)@.ticket)
            &&& Window::from_parts(out.0.0).retired == Window::from_parts(parts.0).retired
        },
{
    physical_parts_valid(key, parts);
    parts.1.1.1.0.agree(owner);
    let ghost ticket = owner@.ticket;
    let ghost index = key.index(ticket);
    let ghost (point, empty) = parts.1.0[index];
    let ghost publication = parts.1.1.0@;
    assert(index < key.window.cells.len());
    assert(cell_valid(key, index, parts.1.0[index], current(publication, index), owner@.seen));
    point.get_timestamp_monotonic(before, empty@.1);
    read_has_no_other_state(key, point, before, after, observed, read);
    classify_acquire(point, before, after, empty@.0, key.vacancy, current(publication, index), observed, read);
    if read.timestamp == empty@.0 {
        // Preserve the complete invariant state on an EMPTY observation.
        (parts, None)
    } else {
        let tracked (window_parts, (cells, (_, (mut reader, vacant)))) = parts;
        let tracked mut window = Window::unpack(window_parts, key.window);
        let ghost snapshot = window;
        assert(publication.contains_key(index));
        assert(agrees_with_window(key, window, cells, publication, index));
        assert(window.claim.is_none());
        assert(ticket < window.end());
        assert(window.rights.contains_key(ticket));
        let tracked right = window.claim_front(key.window, ticket, &cells.tracked_borrow(index).0,
            observed, before, after, read);
        let ghost claim = FrontClaim {
            slot: point.loc(), stamp: read.timestamp, history: (key.claim_history)(point),
        };
        reader.update(owner, ReaderProgress { ticket: ticket + 1, claim: Some(claim), ..owner@ });
        assert forall |i: usize| #[trigger] publication.contains_key(i) implies
            agrees_with_window(key, window, cells, publication, i) by {
            assert(agrees_with_window(key, snapshot, cells, publication, i));
            if publication[i].0 == ticket {
                assert(i == index);
            } else {
                assert(window.rights[publication[i].0] == snapshot.rights[publication[i].0]);
            }
        };
        assert forall |t: int| #[trigger] window.rights.contains_key(t) implies {
            publication.contains_key(key.index(t)) && publication[key.index(t)].0 == t
        } by {
            assert(snapshot.rights.contains_key(t));
        };
        let tracked packed = pack_physical(key, window, cells, publication, reader, vacant);
        (packed, Some(right))
    }
}


/// Carries a covering receive view without changing the claim or any slot history.
pub(in crate::queues) proof fn advance_claim_view<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    tracked reader: &mut PhysicalReader, tracked seen: &ViewSeen,
) -> (tracked next: PhysicalParts<R, E, V>)
    requires
        PhysicalInterval::inv(key, parts), old(reader).id() == key.reader,
        old(reader)@.claimed(), seen@.contains(old(reader)@.seen),
    ensures
        PhysicalInterval::inv(key, next),
        next.0 == parts.0, next.1.0 == parts.1.0,
        next.1.1.0 == parts.1.1.0, next.1.1.1.1 == parts.1.1.1.1,
        next.1.1.1.0@ == final(reader)@,
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress { seen: seen@, ..old(reader)@ }),
{
    physical_parts_valid(key, parts);
    let tracked (positions, (cells, (publication, (mut authority, vacant)))) = parts;
    authority.agree(reader);
    let ghost prior = reader@;
    authority.update(reader, ReaderProgress { seen: seen@, ..prior });
    let ghost window = Window::from_parts(positions);
    ThreadView::contains_trans(seen@, prior.seen, key.initial);
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(publication@, i), seen@)
        &&& vacancy_origin(key, window, i, cell)
    } by {
        assert(cell_valid(key, i, cells[i], current(publication@, i), prior.seen));
        ThreadView::contains_trans(seen@, prior.seen, cells[i].1@.1);
    }
    (positions, (cells, (publication, (authority, vacant))))
}

/// Installs the exact EMPTY written after the single claimed ticket.
pub(in crate::queues) proof fn finish_clear<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>, tracked owner: &mut PhysicalReader,
    prior: AtomicPointsTo<V>, clear: StoreData, start: ThreadView, after: ThreadView,
    tracked emptied: E,
) -> (tracked new_parts: PhysicalParts<R, E, V>)
    requires
        old(owner).id() == key.reader, old(owner)@.claimed(),
        parts.1.1.1.0.id() == key.reader,
        parts.1.0.contains_key(key.index(old(owner)@.ticket - 1)),
        physical_valid(key, Window::from_parts(parts.0),
            parts.1.0.insert(key.index(old(owner)@.ticket - 1),
                (prior, parts.1.0[key.index(old(owner)@.ticket - 1)].1)),
            parts.1.1.0@, parts.1.1.1.0@, parts.1.1.1.1),
        (key.vacant)(key.index(old(owner)@.ticket - 1), emptied, after),
        start.contains(old(owner)@.seen),
        clear.order == Ordering::Relaxed,
        store_relaxed(prior, parts.1.0[key.index(old(owner)@.ticket - 1)].0, start, after,
            key.vacancy, clear.timestamp, clear.message_view),
        sees_latest(parts.1.0[key.index(old(owner)@.ticket - 1)].0, after, clear.timestamp),
    ensures
        PhysicalInterval::inv(key, new_parts),
        final(owner).id() == old(owner).id(),
        final(owner)@ == (ReaderProgress { claim: None, seen: after, ..old(owner)@ }),
        new_parts.1.0 == parts.1.0.insert(key.index(old(owner)@.ticket - 1),
            (parts.1.0[key.index(old(owner)@.ticket - 1)].0, Ghost((clear.timestamp, after)))),
        new_parts.1.1.1.1 == parts.1.1.1.1.insert(key.index(old(owner)@.ticket - 1), emptied),
        new_parts.1.1.0@ == parts.1.1.0@.remove(key.index(old(owner)@.ticket - 1)),
        ({
            let prior = Window::from_parts(parts.0);
            let next = Window::from_parts(new_parts.0);
            &&& next.head == prior.head && next.tickets == prior.tickets
            &&& next.end() == prior.end() && next.reservation() == prior.reservation()
            &&& next.rights == prior.rights
            &&& forall |ticket: int| #[trigger] next.rights.contains_key(ticket) ==>
                new_parts.1.1.0@[key.index(ticket)] == parts.1.1.0@[key.index(ticket)]
        }),
{
    let tracked (window_parts, (mut cells, (Ghost(publication), (mut reader, mut vacant)))) = parts;
    let tracked mut window = Window::unpack(window_parts, key.window);
    reader.agree(owner);
    let ghost snapshot = window;
    let ghost ticket = owner@.ticket - 1;
    let ghost index = key.index(ticket);
    let ghost previous = old(owner)@;
    let ghost previous_cells = cells.insert(index, (prior, cells[index].1));
    assert(physical_valid(key, snapshot, previous_cells, publication, previous, vacant));
    assert(index < key.window.cells.len());
    assert(publication.contains_key(index));
    assert(publication[index].0 == ticket);
    assert(agrees_with_window(key, snapshot, previous_cells, publication, index));
    assert(cell_valid(key, index, previous_cells[index], current(publication, index), previous.seen));
    let tracked (point, _) = cells.tracked_remove(index);
    assert forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp) implies {
        let word = point.hist().value(stamp);
        word == key.vacancy || (key.payload)(word)
    } by {
        if stamp != clear.timestamp {
            assert(prior.hist().contains_timestamp(stamp));
            assert(point.hist().get(stamp) == prior.hist().get(stamp));
        }
    };
    window.clear_front(key.window, &point, prior, key.vacancy, clear, after);
    cells.tracked_insert(index, (point, Ghost((clear.timestamp, after))));
    let ghost remaining = publication.remove(index);
    reader.update(owner, ReaderProgress { claim: None, seen: after, ..previous });
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(remaining, i), after)
        &&& vacancy_origin(key, window, i, cell)
    } by {
        if i != index {
            assert(previous_cells[i] == cells[i]);
            assert(cell_valid(key, i, previous_cells[i], current(publication, i), previous.seen));
            assert(vacancy_origin(key, snapshot, i, previous_cells[i]));
        }
    };
    assert forall |i: usize| #[trigger] remaining.contains_key(i) implies
        agrees_with_window(key, window, cells, remaining, i) by {
        assert(agrees_with_window(key, snapshot, previous_cells, publication, i));
        assert(publication[i].0 != ticket);
        assert(i != index && cells[i] == previous_cells[i]);
    };
    assert forall |t: int| #[trigger] window.rights.contains_key(t) implies {
        &&& remaining.contains_key(key.index(t))
        &&& remaining[key.index(t)].0 == t
        &&& remaining[key.index(t)] == publication[key.index(t)]
    } by {
        assert(snapshot.rights.contains_key(t));
        assert(publication[key.index(t)].0 == t);
        assert(key.index(t) != index);
    };
    assert(reader@.seen.contains(key.initial));
    assert forall |i: usize| #[trigger] cells.contains_key(i) <==> i < key.window.cells.len() by {
        assert(previous_cells.contains_key(i) == cells.contains_key(i));
    };
    let ghost prior_vacancies = vacant;
    vacant.tracked_insert(index, emptied);
    assert forall |i: usize| #[trigger] vacant.contains_key(i) implies
        (key.vacant)(i, vacant[i], if window.retired.contains_key(i as int) { cells[i].1@.1 } else { key.initial }) by {
        if i != index {
            assert(prior_vacancies.contains_key(i) && vacant[i] == prior_vacancies[i]);
            assert(snapshot.retired.contains_key(i as int) == window.retired.contains_key(i as int));
            assert(cells[i] == previous_cells[i]);
        }
    };
    pack_physical(key, window, cells, remaining, reader, vacant)
}


proof fn distinct_slots<R, E, V>(key: PhysicalKey<R, E, V>, earlier: int, later: int)
    requires
        0 < later - earlier < key.window.cells.len(),
        key.window.cells.len() <= usize::MAX,
    ensures key.index(earlier) != key.index(later),
{
    let len = key.window.cells.len() as int;
    let gap = (later - earlier) as nat;
    lemma_sub_mod_noop(later, earlier, len);
    lemma_small_mod(gap, len as nat);
    lemma_small_mod(0, len as nat);
    if earlier % len == later % len {
        assert(((later % len) - (earlier % len)) % len == 0);
        assert(false);
    }
}

/// Adds the actual Release at the reserved rear while preserving the consumer's view floor.
pub(in crate::queues) proof fn finish_release<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>,
    tracked reserved: RearReservation, tracked right: R,
    prior: AtomicPointsTo<V>, word: V, release: StoreData, start: ThreadView, after: ThreadView,
) -> (tracked out: (PhysicalParts<R, E, V>, RoleRight))
    requires
        parts.1.1.1.0.id() == key.reader,
        parts.1.0.contains_key(key.index(Window::from_parts(parts.0).end())),
        Window::from_parts(parts.0).reservation() == Some(Window::from_parts(parts.0).end()),
        reserved.matches(key.window, Window::from_parts(parts.0).end()),
        physical_valid(key, Window::from_parts(parts.0),
            parts.1.0.insert(key.index(Window::from_parts(parts.0).end()),
                (prior, parts.1.0[key.index(Window::from_parts(parts.0).end())].1)),
            parts.1.1.0@, parts.1.1.1.0@,
            parts.1.1.1.1),
        !parts.1.1.1.1.contains_key(key.index(Window::from_parts(parts.0).end())),
        release.order == Ordering::Release,
        (key.payload)(word), word != key.vacancy,
        (key.records)(key.index(Window::from_parts(parts.0).end()), right, parts.1.0[key.index(Window::from_parts(parts.0).end())].0,
            FrontMessage { stamp: release.timestamp, word, message: release.message_view }),
        sees_latest(prior, start, parts.1.0[key.index(Window::from_parts(parts.0).end())].1@.0),
        store_release(prior, parts.1.0[key.index(Window::from_parts(parts.0).end())].0, start, after,
            word, release.timestamp, release.message_view),
    ensures
        PhysicalInterval::inv(key, out.0), out.1 == reserved.role(),
        out.0.1.0 == parts.1.0, out.0.1.1.1 == parts.1.1.1,
        ({
            let index = key.index(Window::from_parts(parts.0).end());
            let empty = parts.1.0[index].1@.0;
            &&& prior.hist().get_value(empty) == Some(key.vacancy)
            &&& empty < release.timestamp
            &&& sees_latest(parts.1.0[index].0, after, release.timestamp)
        }),
        ({
            let before = Window::from_parts(parts.0);
            let after = Window::from_parts(out.0.0);
            &&& after.end() == before.end() + 1 && after.first() == before.first()
            &&& after.head == before.head && after.tickets == before.tickets
            &&& after.retired == before.retired && after.claim == before.claim
            &&& after.reservation().is_none()
        }),
        ({
            let prior = Window::from_parts(parts.0);
            let next = Window::from_parts(out.0.0);
            &&& !prior.rights.contains_key(prior.end())
            &&& next.rights == prior.rights.insert(prior.end(), (right, Ghost(release.timestamp)))
            &&& forall |ticket: int| #[trigger] prior.rights.contains_key(ticket) ==>
                key.index(ticket) != key.index(prior.end())
        }),
        out.0.1.1.0@ == parts.1.1.0@.insert(key.index(Window::from_parts(parts.0).end()),
            (Window::from_parts(parts.0).end(),
             FrontMessage { stamp: release.timestamp, word, message: release.message_view })),
{
    let tracked (window_parts, (cells, (Ghost(publication), (reader, vacant)))) = parts;
    let tracked mut window = Window::unpack(window_parts, key.window);
    let ghost snapshot = window;
    let ghost ticket = window.end();
    let ghost index = key.index(ticket);
    let ghost (point, empty) = cells[index];
    let ghost old_cells = cells.insert(index, (prior, empty));
    assert(physical_valid(key, snapshot, old_cells, publication, reader@, vacant));
    assert(index < key.window.cells.len());
    assert forall |i: usize| #[trigger] cells.contains_key(i) <==> i < key.window.cells.len() by {
        assert(old_cells.contains_key(i) == cells.contains_key(i));
    };
    if publication.contains_key(index) {
        assert(agrees_with_window(key, snapshot, old_cells, publication, index));
        let other = publication[index].0;
        assert(snapshot.head_ticket() <= other < ticket);
        distinct_slots(key, other, ticket);
        assert(false);
    }
    assert(cell_valid(key, index, old_cells[index], None, reader@.seen));
    let ghost full = FrontMessage { stamp: release.timestamp, word, message: release.message_view };
    published_latest(prior, point, start, after, word, empty@.0, release);
    record_publication(prior, point, empty@.0, key.vacancy, full);
    assert forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp) implies {
        let value = point.hist().value(stamp);
        value == key.vacancy || (key.payload)(value)
    } by {
        if stamp != release.timestamp {
            assert(prior.hist().contains_timestamp(stamp));
            assert(point.hist().get(stamp) == prior.hist().get(stamp));
        }
    };
    assert forall |earlier: int| #[trigger] snapshot.rights.contains_key(earlier) implies
        key.index(earlier) != index by {
        distinct_slots(key, earlier, ticket);
    };
    let tracked role = window.release_slot(key.window, right, &cells.tracked_borrow(index).0,
        prior, word, release, reserved);
    let ghost updated = publication.insert(index, (ticket, full));
    assert forall |i: usize| #[trigger] vacant.contains_key(i)
        <==> i < key.window.cells.len() && !updated.contains_key(i) by {
        if i != index {
            assert(vacant.contains_key(i) <==> i < key.window.cells.len() && !publication.contains_key(i));
        }
    };
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(updated, i), reader@.seen)
        &&& vacancy_origin(key, window, i, cell)
    } by {
        assert(vacancy_origin(key, snapshot, i, old_cells[i]));
        if i != index {
            assert(old_cells[i] == cells[i]);
            assert(cell_valid(key, i, old_cells[i], current(publication, i), reader@.seen));
        }
    };
    assert forall |i: usize| #[trigger] updated.contains_key(i)
        implies agrees_with_window(key, window, cells, updated, i) by {
        if i != index {
            assert(publication.contains_key(i));
            assert(agrees_with_window(key, snapshot, old_cells, publication, i));
            assert(publication[i].0 != ticket);
            assert(old_cells[i] == cells[i]);
        }
    };
    assert forall |t: int| #[trigger] window.rights.contains_key(t) implies {
        updated.contains_key(key.index(t)) && updated[key.index(t)].0 == t
    } by {
        if t != ticket {
            assert(snapshot.rights.contains_key(t));
            assert(publication[key.index(t)].0 == t);
            distinct_slots(key, t, ticket);
        }
    };
    assert forall |i: usize| #[trigger] cells.contains_key(i) <==> i < key.window.cells.len() by {
        assert(old_cells.contains_key(i) == cells.contains_key(i));
    };
    if window.claim.is_some() {
        let claimed = window.first() - 1;
        let claimed_index = key.index(claimed);
        assert(snapshot.claim.is_some() && claimed == snapshot.first() - 1);
        assert(publication.contains_key(claimed_index));
        assert(publication[claimed_index].0 == claimed);
        distinct_slots(key, claimed, ticket);
        assert(updated.contains_key(claimed_index));
        assert(updated[claimed_index].0 == claimed);
    }
    assert forall |i: usize| #[trigger] vacant.contains_key(i) implies
        (key.vacant)(i, vacant[i], if window.retired.contains_key(i as int) { cells[i].1@.1 } else { key.initial }) by {
        assert(i != index && old_cells[i] == cells[i]);
        assert(snapshot.retired.contains_key(i as int) == window.retired.contains_key(i as int));
    };
    (pack_physical(key, window, cells, updated, reader, vacant), role)
}


/// Proves vacancy visibility from the producer's own view and observed credit.
pub(in crate::queues) proof fn producer_sees_vacancy<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, parts: PhysicalParts<R, E, V>,
    reservation: RearReservation, floor: Option<HeadFloor>, seen: ThreadView,
)
    requires
        PhysicalInterval::inv(key, parts),
        reservation.matches(key.window, Window::from_parts(parts.0).end()),
        Window::from_parts(parts.0).reservation() == Some(Window::from_parts(parts.0).end()),
        !parts.1.1.0@.contains_key(key.index(Window::from_parts(parts.0).end())),
        seen.contains(key.initial),
        ({
            let window = Window::from_parts(parts.0);
            let index = key.index(window.end());
            window.retired.contains_key(index as int) ==> {
                &&& floor matches Some(origin)
                    && covers_head_message(window.head, origin)
                    && seen.contains(origin.seen)
                    && window.tickets.positions().epoch == origin.position + 2 * key.window.capacity
                &&& window.retired[index as int]@.ticket <= window.end() - key.window.cells.len()
                &&& 2 * window.end() < window.tickets.positions().epoch
            }
        }),
    ensures ({
        let cell = parts.1.0[key.index(Window::from_parts(parts.0).end())];
        &&& sees_latest(cell.0, seen, cell.1@.0)
        &&& seen.contains(cell.1@.1)
    }),
{
    physical_parts_valid(key, parts);
    let window = Window::from_parts(parts.0);
    let i = key.index(window.end());
    let (point, receipt) = parts.1.0[i];
    assert(i < key.window.cells.len());
    assert(cell_valid(key, i, parts.1.0[i], None, parts.1.1.1.0@.seen));
    assert(vacancy_origin(key, window, i, parts.1.0[i]));
    if window.retired.contains_key(i as int) {
        let cleared = window.retired[i as int]@;
        let origin = floor.unwrap();
        assert(window.valid_retirement(key.window, i as int));
        acquire_covers_clear(window.head, origin, point, cleared, seen);
        assert(cleared.seen == receipt@.1);
    } else {
        assert(seen.contains(receipt@.1));
        point.get_timestamp_monotonic(seen, receipt@.1);
    }
}

} // verus!
