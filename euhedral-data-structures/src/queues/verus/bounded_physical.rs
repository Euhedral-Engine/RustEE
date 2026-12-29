// verus: proven
//! Physical slot histories and the consumer's separate visibility floor.

mod cell_custody;
pub(in crate::queues) mod front_loan;
pub(in crate::queues) mod initialization;
pub(in crate::queues) mod live;
pub(in crate::queues) mod parked;
pub(in crate::queues) mod publications;
pub(in crate::queues) mod rear;
pub(in crate::queues) mod terminal;

pub(in crate::queues) use self::cell_custody::{
    LoanedCell, all_cells, frame_insert, frame_replace, loan_floor, loan_matches,
};
use self::live::{LiveInterval, LiveParts};
use super::bounded_reuse_view::{acquire_covers_clear, covers_head_message};
use super::bounded_spsc::{BoundedKey, RearReservation, Window, WindowParts};
use super::front_history::{FrontMessage, classify_acquire, front_history, record_publication};
use super::growing_spsc::{
    GrowingSpscKey, GrowingSpscParts, SpscInterval, SpscKey, SpscOptInterval, SpscOptInv,
    SpscParts, growing_spsc_valid, spsc_bounded, spsc_growing, spsc_into_bounded,
    spsc_into_growing,
};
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
pub ghost struct PhysicalKey<R, E, V> {
    pub window: BoundedKey,
    pub vacancy: V,
    pub payload: spec_fn(V) -> bool,
    pub claim_history: spec_fn(AtomicPointsTo<V>) -> ClaimedHistory,
    pub records: spec_fn(usize, R, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    pub vacant: spec_fn(usize, E, ThreadView) -> bool,
    pub same_item: spec_fn(R, R) -> bool,
    pub initial: ThreadView,
    pub reader: Loc,
    pub writer: Loc,
    pub parking: Loc,
    pub front_park: Loc,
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
    &&& point.covers_messages(empty@.0, empty@.1)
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
    match window.taken {
        Some(taken) if i == key.index(window.first() - 1) => {
            taken.clear == cell.1@.0 && taken.seen == cell.1@.1
        }
        _ => if window.retired.contains_key(i as int) {
            let cleared = window.retired[i as int]@;
            cleared.clear == cell.1@.0 && cleared.seen == cell.1@.1
        } else {
            key.initial.contains(cell.1@.1)
        }
    }
}

pub(in crate::queues) open spec fn physical_valid<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, window: Window<R>, cells: Cells<V>, publication: Publications<V>,
    reader: ReaderProgress, vacant: Map<usize, E>,
) -> bool {
    &&& window.valid(key.window)
    &&& key.window.cells.len() <= usize::MAX
    &&& reader.front_parked == window.parked_claim
    &&& reader.ticket == window.first() - (if window.parked_claim { 1int } else { 0int })
    &&& reader.claimed() == (window.claim.is_some() && !window.parked_claim)
    &&& reader.taken == window.taken.is_some()
    &&& reader.republished == window.republished.is_some()
    &&& window.parked_claim ==> {
        &&& window.claim.is_some()
        &&& window.cleared == 0
        &&& !reader.claimed() && !reader.loaned() && !reader.taken && !reader.parked
    }
    &&& window.taken matches Some(t) ==> {
        let i = key.index(window.first() - 1);
        &&& !reader.claimed() && !reader.loaned() && !reader.republished
        &&& !publication.contains_key(i)
        &&& !vacant.contains_key(i)
        &&& reader.seen == t.seen
    }
    &&& reader.seen.contains(key.initial)
    &&& forall |i: usize| #[trigger] cells.contains_key(i) <==> i < key.window.cells.len()
    &&& forall |i: usize| i < key.window.cells.len() ==> {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(publication, i), reader.seen)
        &&& !publication.contains_key(i) ==> vacancy_origin(key, window, i, cell)
    }
    &&& forall |i: int| #[trigger] window.retired.contains_key(i) ==> reader.seen.contains(window.retired[i]@.seen)
    &&& forall |i: usize| {
        let empty = i < key.window.cells.len() && !publication.contains_key(i);
        let rear = window.reservation().is_some() && i == key.index(window.end());
        let taken = window.taken.is_some() && i == key.index(window.first() - 1);
        &&& #[trigger] vacant.contains_key(i) ==> empty && !taken
        &&& empty && !rear && !taken ==> vacant.contains_key(i)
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
        &&& !window.parked_claim ==> reader.claim == Some(FrontClaim {
            slot: claim.loc,
            stamp: claim.stamp,
            history: (key.claim_history)(cells[i].0),
        })
    }
}

pub(in crate::queues) type PhysicalParts<R, E, V> = (
    WindowParts<R>, (Cells<V>, (Ghost<Publications<V>>, ((GhostVarAuth<ReaderProgress>, Ghost<LoanedCell<V>>), Map<usize, E>))),
);

pub(in crate::queues) struct PhysicalInterval;

impl<R: Objective, E: Objective, V> InvariantPredicate<PhysicalKey<R, E, V>, PhysicalParts<R, E, V>> for PhysicalInterval {
    closed spec fn inv(key: PhysicalKey<R, E, V>, parts: PhysicalParts<R, E, V>) -> bool {
        let (window, (cells, (publication, ((reader, loan), vacant)))) = parts;
        &&& reader.id() == key.reader
        &&& reader@.loan_floor == loan_floor(loan@)
        &&& loan_matches(key, Window::from_parts(window), cells, loan@)
        &&& physical_valid(key, Window::from_parts(window), all_cells(cells, loan@), publication@, reader@, vacant)
    }
}

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub(in crate::queues) tracked struct PhysicalInvariant<R: Objective, E: Objective, V> {
    tracked inv: SpscOptInv<R, E, V>,
}

impl<R: Objective, E: Objective, V> PhysicalInvariant<R, E, V> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.inv.constant().is_some()
    }

    pub(in crate::queues) closed spec fn spsc_key(&self) -> SpscKey<R, E, V> {
        self.inv.constant().unwrap()
    }

    pub(in crate::queues) open spec fn is_bounded(&self) -> bool {
        self.spsc_key() is Bounded
    }

    pub(in crate::queues) open spec fn constant(&self) -> PhysicalKey<R, E, V> {
        match self.spsc_key() {
            SpscKey::Bounded(k) => k,
            SpscKey::Growing(_) => arbitrary(),
        }
    }

    pub(in crate::queues) open spec fn growing_key(&self) -> GrowingSpscKey<R, V> {
        match self.spsc_key() {
            SpscKey::Growing(k) => k,
            SpscKey::Bounded(_) => arbitrary(),
        }
    }

    pub closed spec fn namespace(&self) -> int {
        self.inv.namespace()
    }

    pub(in crate::queues) proof fn new(
        k: PhysicalKey<R, E, V>, tracked v: LiveParts<R, E, V>, ns: int,
    ) -> (tracked i: Self)
        requires LiveInterval::inv(k, v),
        ensures i.is_bounded(), i.constant() == k, i.spsc_key() == SpscKey::Bounded(k), i.namespace() == ns,
    {
        Self { inv: ObjectiveInvariant::new(Some(SpscKey::Bounded(k)), spsc_bounded(k, v), ns) }
    }

    pub(in crate::queues) proof fn new_growing(
        k: GrowingSpscKey<R, V>, tracked v: GrowingSpscParts<R, E, V>, ns: int,
    ) -> (tracked i: Self)
        requires growing_spsc_valid(k, v),
        ensures !i.is_bounded(), i.growing_key() == k, i.spsc_key() == SpscKey::Growing(k), i.namespace() == ns,
    {
        Self { inv: ObjectiveInvariant::new(Some(SpscKey::Growing(k)), spsc_growing(k, v), ns) }
    }

    pub(in crate::queues) proof fn objective(tracked &self)
        -> (tracked inv: &ObjectiveInvariant<Option<SpscKey<R, E, V>>, SpscParts<R, E, V>, SpscOptInterval>)
        ensures inv.constant() == Some(self.spsc_key()), inv.namespace() == self.namespace(),
    {
        use_type_invariant(self);
        &self.inv
    }

    /// A final owner can withdraw the whole growing ledger, including the parked reader's ticket.
    pub(in crate::queues) proof fn into_growing(tracked self) -> (tracked value: GrowingSpscParts<R, E, V>)
        requires !self.is_bounded(),
        ensures growing_spsc_valid(self.growing_key(), value),
        opens_invariants [self.namespace()]
    {
        use_type_invariant(&self);
        let key = self.spsc_key();
        let tracked state = self.inv.into_inner();
        spsc_into_growing(state, key)
    }

    pub(in crate::queues) proof fn into_inner(tracked self) -> (tracked value: LiveParts<R, E, V>)
        requires self.is_bounded(),
        ensures LiveInterval::inv(self.constant(), value),
        opens_invariants [self.namespace()]
    {
        use_type_invariant(&self);
        let ghost key = self.spsc_key();
        let tracked state = self.inv.into_inner();
        spsc_into_bounded(state, key)
    }
}

pub(in crate::queues) proof fn physical_parts_valid<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, parts: PhysicalParts<R, E, V>,
)
    requires PhysicalInterval::inv(key, parts),
    ensures parts.1.1.1.0.0.id() == key.reader, parts.1.1.1.0.0@.loan_floor == loan_floor(parts.1.1.1.0.1@),
        loan_matches(key, Window::from_parts(parts.0), parts.1.0, parts.1.1.1.0.1@),
        physical_valid(key, Window::from_parts(parts.0), all_cells(parts.1.0, parts.1.1.1.0.1@),
            parts.1.1.0@, parts.1.1.1.0.0@, parts.1.1.1.1),
{}

/// Checks the invariant without repacking the tracked window or its actors.
proof fn validate_physical_parts<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, parts: PhysicalParts<R, E, V>,
)
    requires
        parts.1.1.1.0.0.id() == key.reader, parts.1.1.1.0.0@.loan_floor == loan_floor(parts.1.1.1.0.1@),
        loan_matches(key, Window::from_parts(parts.0), parts.1.0, parts.1.1.1.0.1@),
        physical_valid(key, Window::from_parts(parts.0), all_cells(parts.1.0, parts.1.1.1.0.1@),
            parts.1.1.0@, parts.1.1.1.0.0@, parts.1.1.1.1),
    ensures PhysicalInterval::inv(key, parts),
{}

pub(in crate::queues) proof fn pack_physical<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked window: Window<R>, tracked cells: Cells<V>,
    publication: Publications<V>, tracked reader: GhostVarAuth<ReaderProgress>, tracked vacant: Map<usize, E>,
    loan: LoanedCell<V>,
) -> (tracked parts: PhysicalParts<R, E, V>)
    requires reader.id() == key.reader, reader@.loan_floor == loan_floor(loan), loan_matches(key, window, cells, loan),
        physical_valid(key, window, all_cells(cells, loan), publication, reader@, vacant),
    ensures PhysicalInterval::inv(key, parts),
        Window::from_parts(parts.0) == window, parts.1.0 == cells,
        parts.1.1.0@ == publication, parts.1.1.1 == ((reader, Ghost(loan)), vacant),
{
    (window.pack(key.window), (cells, (Ghost(publication), ((reader, Ghost(loan)), vacant))))
}

/// Consumes the FIFO right only when the physical Acquire observed its publication.
pub(in crate::queues) proof fn receive<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>, tracked owner: &mut PhysicalReader,
    before: ThreadView, after: ThreadView, observed: V, read: LoadData,
) -> (tracked out: (PhysicalParts<R, E, V>, Option<R>))
    requires
        PhysicalInterval::inv(key, parts),
        old(owner).id() == key.reader, !old(owner)@.claimed(), !old(owner)@.taken, !old(owner)@.front_parked,
        before.contains(old(owner)@.seen),
        read.order == Ordering::Acquire,
        load_acquire(parts.1.0[key.index(old(owner)@.ticket)].0, before, after,
            observed, read.timestamp, read.message_view),
    ensures
        PhysicalInterval::inv(key, out.0),
        final(owner).id() == old(owner).id(),
        final(owner)@.seen == old(owner)@.seen, final(owner)@.loan_floor == old(owner)@.loan_floor,
        final(owner)@.published == old(owner)@.published,
        !final(owner)@.taken,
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
            &&& !final(owner)@.republished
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
    parts.1.1.1.0.0.agree(owner);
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
        let tracked (window_parts, (cells, (_, ((mut reader, Ghost(loan)), vacant)))) = parts;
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
        reader.update(owner, ReaderProgress { ticket: ticket + 1, claim: Some(claim), republished: false, ..owner@ });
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
        let tracked packed = pack_physical(key, window, cells, publication, reader, vacant, loan);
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
        next.0 == parts.0, next.1.0 == parts.1.0, next.1.1.1.0.1 == parts.1.1.1.0.1,
        next.1.1.0 == parts.1.1.0, next.1.1.1.1 == parts.1.1.1.1,
        next.1.1.1.0.0@ == final(reader)@,
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress { seen: seen@, ..old(reader)@ }),
{
    physical_parts_valid(key, parts);
    let tracked (positions, (owned, (publication, ((mut authority, loan), vacant)))) = parts;
    let ghost cells = all_cells(owned, loan@);
    authority.agree(reader);
    let ghost prior = reader@;
    authority.update(reader, ReaderProgress { seen: seen@, ..prior });
    let ghost window = Window::from_parts(positions);
    ThreadView::contains_trans(seen@, prior.seen, key.initial);
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(publication@, i), seen@)
        &&& !publication@.contains_key(i) ==> vacancy_origin(key, window, i, cell)
    } by {
        assert(cell_valid(key, i, cells[i], current(publication@, i), prior.seen));
        ThreadView::contains_trans(seen@, prior.seen, cells[i].1@.1);
    }
    (positions, (owned, (publication, ((authority, loan), vacant))))
}

/// Installs the exact EMPTY written after the single claimed ticket.
pub(in crate::queues) proof fn finish_clear<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, tracked parts: PhysicalParts<R, E, V>, tracked owner: &mut PhysicalReader,
    prior: AtomicPointsTo<V>, clear: StoreData, start: ThreadView, after: ThreadView,
    tracked emptied: E,
) -> (tracked new_parts: PhysicalParts<R, E, V>)
    requires
        old(owner).id() == key.reader, old(owner)@.claimed(), !old(owner)@.loaned(),
        parts.1.1.1.0.1@.is_none(), parts.1.1.1.0.0.id() == key.reader, parts.1.1.1.0.0@.loan_floor == loan_floor(parts.1.1.1.0.1@),
        parts.1.0.contains_key(key.index(old(owner)@.ticket - 1)),
        physical_valid(key, Window::from_parts(parts.0),
            parts.1.0.insert(key.index(old(owner)@.ticket - 1),
                (prior, parts.1.0[key.index(old(owner)@.ticket - 1)].1)),
            parts.1.1.0@, parts.1.1.1.0.0@, parts.1.1.1.1),
        (key.vacant)(key.index(old(owner)@.ticket - 1), emptied, after),
        start.contains(old(owner)@.seen),
        start.contains(prior.hist().thread_view(old(owner)@.claim.unwrap().stamp)),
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
    let tracked (window_parts, (mut cells, (Ghost(publication), ((mut reader, _), mut vacant)))) = parts;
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
    let floor = previous_cells[index].1@;
    super::front_history::clear_visible_front(
        prior, point, floor.0, key.vacancy, publication[index].1, floor.1, start, after, clear,
    );
    window.clear_front(key.window, &point, prior, key.vacancy, clear, after);
    cells.tracked_insert(index, (point, Ghost((clear.timestamp, after))));
    let ghost remaining = publication.remove(index);
    reader.update(owner, ReaderProgress { claim: None, seen: after, ..previous });
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(remaining, i), after)
        &&& !remaining.contains_key(i) ==> vacancy_origin(key, window, i, cell)
    } by {
        if i != index {
            assert(previous_cells[i] == cells[i]);
            assert(cell_valid(key, i, previous_cells[i], current(publication, i), previous.seen));
            if !remaining.contains_key(i) {
                assert(!publication.contains_key(i));
                assert(vacancy_origin(key, snapshot, i, previous_cells[i]));
            }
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
    pack_physical(key, window, cells, remaining, reader, vacant, None)
}


pub(in crate::queues) proof fn distinct_slots<R, E, V>(key: PhysicalKey<R, E, V>, earlier: int, later: int)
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
        parts.1.1.1.0.0.id() == key.reader, parts.1.1.1.0.0@.loan_floor == loan_floor(parts.1.1.1.0.1@),
        parts.1.0.contains_key(key.index(Window::from_parts(parts.0).end())),
        loan_matches(key, Window::from_parts(parts.0), parts.1.0, parts.1.1.1.0.1@),
        Window::from_parts(parts.0).reservation() == Some(Window::from_parts(parts.0).end()),
        reserved.matches(key.window, Window::from_parts(parts.0).end()),
        physical_valid(key, Window::from_parts(parts.0),
            all_cells(parts.1.0, parts.1.1.1.0.1@).insert(key.index(Window::from_parts(parts.0).end()),
                (prior, parts.1.0[key.index(Window::from_parts(parts.0).end())].1)),
            parts.1.1.0@, parts.1.1.1.0.0@,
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
        out.0.1.0 == parts.1.0, out.0.1.1.1 == parts.1.1.1, out.0.1.1.1.0.1 == parts.1.1.1.0.1,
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
            &&& after.taken == before.taken && after.republished == before.republished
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
    let tracked (window_parts, (owned, (Ghost(publication), ((reader, Ghost(loan)), vacant)))) = parts;
    let ghost cells = all_cells(owned, loan);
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
    prior.preserves_prefix(point, empty@.0, empty@.1, word, release.timestamp, release.message_view);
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
    assert(cells[index] == owned[index]);
    if snapshot.taken.is_some() {
        let taken_ticket = snapshot.first() - 1;
        distinct_slots(key, taken_ticket, ticket);
        assert(key.index(taken_ticket) != index);
    }
    let tracked role = window.release_slot(key.window, right, &owned.tracked_borrow(index).0,
        prior, word, release, reserved);
    let ghost updated = publication.insert(index, (ticket, full));
    assert forall |i: usize| {
        let empty = i < key.window.cells.len() && !updated.contains_key(i);
        let taken = window.taken.is_some() && i == key.index(window.first() - 1);
        &&& #[trigger] vacant.contains_key(i) ==> empty && !taken
        &&& empty && !taken ==> vacant.contains_key(i)
    } by {
        if i != index {
            let old_empty = i < key.window.cells.len() && !publication.contains_key(i);
            let old_taken = snapshot.taken.is_some() && i == key.index(snapshot.first() - 1);
            assert(vacant.contains_key(i) ==> old_empty && !old_taken);
            assert(old_empty && !old_taken ==> vacant.contains_key(i));
        }
    };
    assert forall |i: usize| i < key.window.cells.len() implies {
        let cell = #[trigger] cells[i];
        &&& cell_valid(key, i, cell, current(updated, i), reader@.seen)
        &&& !updated.contains_key(i) ==> vacancy_origin(key, window, i, cell)
    } by {
        if i != index {
            assert(old_cells[i] == cells[i]);
            assert(cell_valid(key, i, old_cells[i], current(publication, i), reader@.seen));
            if !updated.contains_key(i) {
                assert(!publication.contains_key(i));
                assert(vacancy_origin(key, snapshot, i, old_cells[i]));
            }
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
    (pack_physical(key, window, owned, updated, reader, vacant, loan), role)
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
    if let Some((front, _)) = parts.1.1.1.0.1@ {
        distinct_slots(key, window.first() - 1, window.end());
        assert(front != i);
    }
    if window.taken.is_some() {
        distinct_slots(key, window.first() - 1, window.end());
        assert(key.index(window.first() - 1) != i);
    }
    if let Some(rt) = window.republished {
        distinct_slots(key, rt, window.end());
        assert(key.index(rt) != i);
    }
    let (point, receipt) = parts.1.0[i];
    assert(all_cells(parts.1.0, parts.1.1.1.0.1@)[i] == parts.1.0[i]);
    assert(i < key.window.cells.len());
    assert(cell_valid(key, i, parts.1.0[i], None, parts.1.1.1.0.0@.seen));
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
