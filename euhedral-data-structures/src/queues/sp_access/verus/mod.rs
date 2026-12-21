// verus: proven
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, UpdateData, group_view_history, store_insert_history,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use crate::queues::chunk::successor::verus::LinkPublication;
use crate::queues::queue_utils::RESIZING;
use crate::queues::verus::sp_credit::{represents, sees_latest};

verus! {

broadcast use group_view_history;

pub(in crate::queues) ghost struct TicketObservation {
    pub word: CellId,
    pub ticket: i64,
    pub stamp: nat,
    pub message: ThreadView,
    pub seen: ThreadView,
}

pub(in crate::queues) ghost struct TicketEvidence {
    pub(super) observation: TicketObservation,
}

pub(in crate::queues) ghost struct MpQueueWords {
    tail: CellId,
    epoch: CellId,
    head: CellId,
    window: i64,
}

impl MpQueueWords {
    pub(in crate::queues) closed spec fn tail(self) -> CellId { self.tail }

    pub(in crate::queues) closed spec fn epoch(self) -> CellId { self.epoch }

    pub(in crate::queues) closed spec fn head(self) -> CellId { self.head }

    pub(in crate::queues) closed spec fn window(self) -> i64 { self.window }
}

/// One successful tail update's claim on a logical ticket interval.
pub(in crate::queues) tracked struct TailReservation {
    pub(super) ghost interval: (CellId, nat, int, int),
}

impl TailReservation {
    pub(in crate::queues) closed spec fn interval(self) -> (CellId, nat, int, int) {
        self.interval
    }
}

impl TicketEvidence {
    pub(in crate::queues) closed spec fn observation(self) -> TicketObservation {
        self.observation
    }

    pub(in crate::queues) open spec fn recorded(self, point: AtomicPointsTo<i64>, view: ThreadView) -> bool {
        let found = self.observation();
        &&& found.word == point.loc()
        &&& point.hist().get(found.stamp) == Some((found.ticket, found.message))
        &&& point.get_timestamp(view) matches Some(seen) && found.stamp <= seen
        &&& view.contains(found.seen)
        &&& found.seen.contains(found.message)
    }
}

pub(in crate::queues) open spec fn no_ticket_gaps(point: AtomicPointsTo<i64>) -> bool {
    forall |older: nat, newer: nat| #![trigger point.hist().contains_timestamp(older), point.hist().contains_timestamp(newer)]
        point.hist().contains_timestamp(older) && point.hist().contains_timestamp(newer) && older < newer
            ==> point.hist().contains_timestamp(older + 1)
}

pub(in crate::queues) open spec fn same_ticket(point: AtomicPointsTo<i64>, stamp: nat, ticket: i64) -> bool {
    forall |other: nat| #[trigger] point.hist().get_value(other) == Some(ticket) && stamp <= other ==> other == stamp
}

pub(super) proof fn mp_tail_step(
    prior: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>, value: i64, event: UpdateData,
)
    requires
        no_ticket_gaps(prior), prior.hist().contains_timestamp(event.load_timestamp),
        store_insert_history(prior, after, value, event.load_timestamp + 1, event.store_message_view),
    ensures
        prior.hist().is_max_timestamp(event.load_timestamp),
        after.hist().is_max_timestamp(event.load_timestamp + 1),
        no_ticket_gaps(after),
{
    let read = event.load_timestamp;
    let write = read + 1;
    assert forall |stamp: nat| #[trigger] prior.hist().contains_timestamp(stamp) implies stamp <= read by {
        if read < stamp {
            assert(prior.hist().contains_timestamp(read + 1));
        }
    };
    assert forall |stamp: nat| #[trigger] after.hist().contains_timestamp(stamp) implies stamp <= write by {
        if stamp != write {
            assert(prior.hist().contains_timestamp(stamp));
        }
    };
    assert forall |older: nat, newer: nat|
        #![trigger after.hist().contains_timestamp(older), after.hist().contains_timestamp(newer)]
        after.hist().contains_timestamp(older) && after.hist().contains_timestamp(newer) && older < newer
        implies after.hist().contains_timestamp(older + 1) by {
        assert(prior.hist().contains_timestamp(older));
        if older < read {
            assert(prior.hist().contains_timestamp(older + 1));
        }
    };
}

pub(in crate::queues) ghost struct ResizeSample {
    pub tail: CellId,
    pub epoch: CellId,
    pub tail_stamp: nat,
    pub epoch_stamp: nat,
    pub ticket: i64,
    pub logical_tail: int,
    pub window: i64,
    pub link_slot: CellId,
    pub successor_cell: CellId,
}

pub(in crate::queues) tracked struct ResizeClaim {
    pub(super) ghost sample: ResizeSample,
    pub(super) ghost freeze: UpdateData,
    pub(super) ghost installed: Option<(StoreData, ThreadView)>,
    pub(super) ghost linked: Option<StoreData>,
}

impl ResizeClaim {
    pub(in crate::queues) closed spec fn sample(self) -> ResizeSample { self.sample }

    pub(in crate::queues) closed spec fn freeze(self) -> UpdateData { self.freeze }

    pub(in crate::queues) closed spec fn installed(self) -> Option<(StoreData, ThreadView)> {
        self.installed
    }

    pub(in crate::queues) closed spec fn linked(self) -> Option<StoreData> { self.linked }

    pub(in crate::queues) open spec fn frozen(self, point: AtomicPointsTo<i64>, view: ThreadView) -> bool {
        let stamp = self.freeze().load_timestamp + 1;
        &&& self.sample().tail == point.loc()
        &&& sees_latest(point, view, stamp)
        &&& point.hist().get(stamp) == Some((self.sample().ticket | RESIZING, self.freeze().store_message_view))
        &&& view.contains(self.freeze().store_message_view)
    }

    pub(super) proof fn begin(sample: ResizeSample, freeze: UpdateData) -> (tracked claim: Self)
        ensures
            claim.sample() == sample, claim.freeze() == freeze,
            claim.installed().is_none(), claim.linked().is_none(),
    {
        Self { sample, freeze, installed: None, linked: None }
    }

    pub(in crate::queues) proof fn record_link<T, A>(
        tracked &mut self, tracked publication: &LinkPublication<T, A>, point: AtomicPointsTo<A>,
    )
        requires
            old(self).installed().is_some(),
            old(self).linked().is_none(),
            publication.recorded_by(point),
            point.hist().is_max_timestamp(publication.receipt().timestamp),
            publication.successor().slot == old(self).sample().link_slot,
            publication.successor().cell.loc() == old(self).sample().successor_cell,
            publication.successor().activation.is_none(),
            publication.receipt().message_view.contains(old(self).installed().unwrap().1),
        ensures
            final(self).sample() == old(self).sample(),
            final(self).freeze() == old(self).freeze(),
            final(self).installed() == old(self).installed(),
            final(self).linked() == Some(publication.receipt()),
    {
        self.linked = Some(publication.receipt());
    }
}

/// The sole writer's logical positions, keyed by actual head writes.
pub(in crate::queues) tracked struct HeadRight {
    pub(super) point: AtomicPointsTo<i64>,
    pub(super) logical: Ghost<Map<nat, int>>,
    pub(super) tip: Ghost<nat>,
}

impl HeadRight {
    pub(in crate::queues) closed spec fn word(self) -> AtomicPointsTo<i64> {
        self.point
    }

    pub(in crate::queues) proof fn borrow_word(tracked &self) -> (tracked point: &AtomicPointsTo<i64>)
        ensures *point == self.word(),
    {
        &self.point
    }

    pub(in crate::queues) closed spec fn positions(self) -> Map<nat, int> {
        self.logical@
    }

    pub(in crate::queues) closed spec fn tip(self) -> nat {
        self.tip@
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& self.word().hist().is_max_timestamp(self.tip())
        &&& self.positions().dom() == self.word().hist().dom()
        &&& forall|stamp: nat| #[trigger] self.positions().contains_key(stamp) ==> {
            &&& represents(self.word().hist().value(stamp), self.positions()[stamp])
            &&& self.positions()[stamp] % 2 == 0
        }
        &&& forall|older: nat, newer: nat|
            #![trigger self.positions()[older], self.positions()[newer]]
            0 <= older <= newer && self.positions().contains_key(older)
            && self.positions().contains_key(newer) ==>
                self.positions()[older] <= self.positions()[newer]
    }
}

/// Logical progress between the consumer's initial load and its last Release.
pub(in crate::queues) ghost struct ConsumerPosition {
    pub word: CellId,
    pub first: int,
    pub published_stamp: nat,
    pub limit: u64,
    pub completed: u64,
    pub pending: bool,
}

impl ConsumerPosition {
    pub(in crate::queues) open spec fn logical(self) -> int {
        self.first + 2 * (self.completed as int + if self.pending { 1int } else { 0int })
    }
}

/// Private cursor state. A pending transfer must be accepted or restored before
/// normal publication.
pub(in crate::queues) tracked struct HeadCursor {
    pub(super) ghost position: ConsumerPosition,
}

impl HeadCursor {
    pub(in crate::queues) closed spec fn position(self) -> ConsumerPosition {
        self.position
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        let pos = self.position();
        &&& pos.first % 2 == 0
        &&& pos.completed <= pos.limit
        &&& pos.pending ==> pos.completed < pos.limit
    }

    pub(in crate::queues) open spec fn at(self, ticket: i64) -> bool {
        self.valid() && represents(ticket, self.position().logical())
    }

    pub(in crate::queues) open spec fn current_for(self, right: HeadRight) -> bool {
        let pos = self.position();
        &&& right.valid()
        &&& pos.word == right.word().loc()
        &&& pos.published_stamp == right.tip()
        &&& right.positions()[right.tip()] <= pos.logical()
    }
}

/// The producer's current logical credit and its physical write stamps.
pub(in crate::queues) ghost struct ProducerPositions {
    pub head: CellId,
    pub window: i64,
    pub bounded: bool,
    pub first: (CellId, nat),
    pub current: Option<(CellId, nat)>,
    pub pending: Option<(CellId, nat)>,
    pub tail_stamp: nat,
    pub epoch_stamp: nat,
    pub tail: int,
    pub epoch: int,
}

/// The sole producer's paired tail and epoch histories.
pub(in crate::queues) tracked struct ProducerTickets {
    pub(super) tail: AtomicPointsTo<i64>,
    pub(super) epoch: AtomicPointsTo<i64>,
    pub(super) ghost positions: ProducerPositions,
}

impl ProducerTickets {
    pub(in crate::queues) proof fn into_mp(tracked self)
        -> (tracked words: (AtomicPointsTo<i64>, AtomicPointsTo<i64>, Ghost<MpQueueWords>))
        requires self.valid(), self.positions().pending.is_none(), self.positions().current.is_none(),
        ensures
            words.0 == self.tail_word(), words.1 == self.epoch_word(),
            words.2@.tail() == words.0.loc(), words.2@.epoch() == words.1.loc(),
            words.2@.head() == self.positions().head, words.2@.window() == self.positions().window,
            0 < words.2@.window(), words.2@.window() % 2 == 0,
    {
        let words = MpQueueWords {
            tail: self.tail.loc(), epoch: self.epoch.loc(), head: self.positions.head, window: self.positions.window,
        };
        (self.tail, self.epoch, Ghost(words))
    }

    pub(in crate::queues) closed spec fn tail_word(self) -> AtomicPointsTo<i64> {
        self.tail
    }

    pub(in crate::queues) closed spec fn epoch_word(self) -> AtomicPointsTo<i64> {
        self.epoch
    }

    pub(in crate::queues) closed spec fn positions(self) -> ProducerPositions {
        self.positions
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        let p = self.positions();
        &&& 0 < p.window
        &&& p.window % 2 == 0
        &&& p.bounded ==> p.current.is_none() && p.pending.is_none()
        &&& p.pending.is_some() ==> p.tail == p.epoch
        &&& p.tail % 2 == 0
        &&& p.epoch % 2 == 0
        &&& 0 <= p.epoch - p.tail <= p.window
        &&& self.tail_word().hist().is_max_timestamp(p.tail_stamp)
        &&& self.epoch_word().hist().is_max_timestamp(p.epoch_stamp)
        &&& represents(self.tail_word().hist().value(p.tail_stamp), p.tail)
        &&& represents(self.epoch_word().hist().value(p.epoch_stamp), p.epoch)
    }

    pub(in crate::queues) open spec fn active(self) -> (CellId, nat) {
        match self.positions().current {
            Some(activation) => activation,
            None => self.positions().first,
        }
    }

    pub(in crate::queues) open spec fn ready_to_stage(self, start: int) -> bool {
        let p = self.positions();
        &&& self.valid()
        &&& !p.bounded
        &&& p.pending.is_none()
        &&& p.tail == p.epoch == start
    }

    pub(in crate::queues) open spec fn staged(self, prior: Self, activation: (CellId, nat)) -> bool {
        &&& self.valid()
        &&& self.tail_word() == prior.tail_word()
        &&& self.epoch_word() == prior.epoch_word()
        &&& self.positions() == (ProducerPositions { pending: Some(activation), ..prior.positions() })
    }

    pub(in crate::queues) open spec fn visible(self, seen: ThreadView) -> bool {
        &&& sees_latest(self.tail_word(), seen, self.positions().tail_stamp)
        &&& sees_latest(self.epoch_word(), seen, self.positions().epoch_stamp)
    }
}

/// Evidence that a thread has seen a particular head publication or sample.
pub(in crate::queues) ghost struct HeadFloor {
    pub head: CellId,
    pub stamp: nat,
    pub position: int,
    pub seen: ThreadView,
}

impl HeadFloor {
    pub(in crate::queues) open spec fn matches(self, right: HeadRight) -> bool {
        &&& right.word().loc() == self.head
        &&& right.positions().contains_key(self.stamp)
        &&& right.positions()[self.stamp] == self.position
        &&& right.word().get_timestamp(self.seen).is_some()
        &&& self.stamp <= right.word().get_timestamp(self.seen).unwrap()
    }
}

/// The consumer's boundary receipt for the exact activation it entered.
pub(in crate::queues) tracked struct BoundaryHead {
    ghost marker: CellId,
    ghost reset: nat,
    ghost floor: HeadFloor,
}

impl BoundaryHead {
    pub(in crate::queues) closed spec fn activation(self) -> (CellId, nat) {
        (self.marker, self.reset)
    }

    pub(in crate::queues) closed spec fn floor(self) -> HeadFloor {
        self.floor
    }

    pub(super) proof fn new(activation: (CellId, nat), floor: HeadFloor) -> (tracked boundary: Self)
        ensures boundary.activation() == activation, boundary.floor() == floor,
    {
        Self { marker: activation.0, reset: activation.1, floor }
    }
}

pub(in crate::queues) ghost struct EntryPublication {
    pub read: LoadData,
    pub after_read: ThreadView,
    pub write: Option<StoreData>,
}

pub(in crate::queues) ghost struct CreditRenewal {
    pub sampled: i64,
    pub read: LoadData,
    pub floor: HeadFloor,
    pub epoch_write: Option<StoreData>,
}

/// The head floor published by this activation's single entry write.
pub(in crate::queues) ghost struct EntryWrite {
    pub stamp: nat,
    pub floor: HeadFloor,
}

/// Custody of the marker and its current activation.
pub(in crate::queues) tracked struct EntryRight {
    pub(super) point: AtomicPointsTo<bool>,
    pub(super) owner: Ghost<Option<CellId>>,
    pub(super) reset: Ghost<nat>,
    pub(super) reset_seen: Ghost<ThreadView>,
    pub(super) initial_entered: Ghost<bool>,
    pub(super) start: Ghost<int>,
    pub(super) entry: Ghost<Option<EntryWrite>>,
}

impl EntryRight {
    pub(in crate::queues) closed spec fn word(self) -> AtomicPointsTo<bool> {
        self.point
    }

    pub(in crate::queues) closed spec fn owner(self) -> Option<CellId> {
        self.owner@
    }

    pub(in crate::queues) closed spec fn reset(self) -> nat {
        self.reset@
    }

    pub(in crate::queues) closed spec fn reset_seen(self) -> ThreadView {
        self.reset_seen@
    }

    pub(in crate::queues) closed spec fn initial_entered(self) -> bool {
        self.initial_entered@
    }

    pub(in crate::queues) closed spec fn start(self) -> int {
        self.start@
    }

    pub(in crate::queues) closed spec fn entry(self) -> Option<EntryWrite> {
        self.entry@
    }

    pub(in crate::queues) open spec fn activation(self) -> (CellId, nat) {
        (self.word().loc(), self.reset())
    }

    pub(in crate::queues) open spec fn latest(self) -> nat {
        match self.entry() {
            Some(write) => write.stamp,
            None => self.reset(),
        }
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& !self.initial_entered() ==> self.owner().is_some()
        &&& self.word().hist().get_value(self.reset()) == Some(self.initial_entered())
        &&& self.word().hist().is_max_timestamp(self.latest())
        &&& self.word().get_timestamp(self.reset_seen()).is_some()
        &&& self.reset() <= self.word().get_timestamp(self.reset_seen()).unwrap()
        &&& forall|stamp: nat| #[trigger] self.word().hist().contains_timestamp(stamp)
            && self.reset() < stamp ==> stamp == self.latest()
        &&& match self.entry() {
            Some(write) => {
                &&& !self.initial_entered()
                &&& self.reset() < write.stamp
                &&& write.floor.position == self.start()
                &&& self.owner() == Some(write.floor.head)
                &&& self.word().hist().get_value(write.stamp) == Some(true)
                &&& self.word().hist().thread_view(write.stamp).contains(write.floor.seen)
            }
            None => true,
        }
    }
}

/// The sole producer's credit origin and cached entry for its current activation.
pub(in crate::queues) tracked struct EntryCache {
    pub(super) ghost owner: CellId,
    pub(super) ghost marker: Option<(CellId, nat)>,
    pub(super) ghost start: int,
    pub(super) ghost floor: Option<HeadFloor>,
    pub(super) ghost renewed: Option<HeadFloor>,
}

impl EntryCache {
    pub(in crate::queues) closed spec fn owner(self) -> CellId {
        self.owner
    }

    pub(in crate::queues) closed spec fn marker(self) -> Option<(CellId, nat)> {
        self.marker
    }

    pub(in crate::queues) closed spec fn start(self) -> int {
        self.start
    }

    pub(in crate::queues) closed spec fn floor(self) -> Option<HeadFloor> {
        self.floor
    }

    pub(in crate::queues) closed spec fn renewed(self) -> Option<HeadFloor> {
        self.renewed
    }

    pub(in crate::queues) open spec fn matches(self, entry: EntryRight, waiting: bool) -> bool {
        &&& entry.owner() == Some(self.owner())
        &&& self.marker() == Some(entry.activation())
        &&& self.start() == entry.start()
        &&& !entry.initial_entered()
        &&& waiting == self.floor().is_none()
        &&& self.floor().is_some() ==> {
            &&& entry.entry().is_some()
            &&& self.floor().unwrap() == entry.entry().unwrap().floor
        }
    }

    pub(in crate::queues) open spec fn origin(self) -> HeadFloor {
        match self.renewed() {
            Some(renewal) => renewal,
            None => self.floor().unwrap(),
        }
    }

    pub(in crate::queues) open spec fn current_for(self, tickets: ProducerTickets) -> bool {
        &&& self.owner() == tickets.positions().head
        &&& self.marker() == tickets.positions().current
        &&& tickets.positions().pending.is_none()
    }

    pub(in crate::queues) open spec fn entered(self, head: HeadRight) -> bool {
        &&& self.owner() == head.word().loc()
        &&& self.floor().is_some()
        &&& self.floor().unwrap().position == self.start()
        &&& self.floor().unwrap().matches(head)
        &&& self.origin().matches(head)
        &&& self.start() <= self.origin().position
    }
}

pub(super) broadcast proof fn head_fields(value: HeadRight)
    ensures
        #![trigger value.word()]
        #![trigger value.positions()]
        #![trigger value.tip()]
        value.word() == value.point,
        value.positions() == value.logical@,
        value.tip() == value.tip@,
{
}

pub(super) broadcast proof fn marker_fields(value: EntryRight)
    ensures
        #![trigger value.word()]
        #![trigger value.owner()]
        #![trigger value.reset()]
        #![trigger value.reset_seen()]
        #![trigger value.initial_entered()]
        #![trigger value.start()]
        #![trigger value.entry()]
        value.word() == value.point,
        value.owner() == value.owner@,
        value.reset() == value.reset@,
        value.reset_seen() == value.reset_seen@,
        value.initial_entered() == value.initial_entered@,
        value.start() == value.start@,
        value.entry() == value.entry@,
{
}

pub(super) broadcast proof fn cache_fields(value: EntryCache)
    ensures
        #![trigger value.owner()]
        #![trigger value.marker()]
        #![trigger value.start()]
        #![trigger value.floor()]
        #![trigger value.renewed()]
        value.owner() == value.owner,
        value.marker() == value.marker,
        value.start() == value.start,
        value.floor() == value.floor,
        value.renewed() == value.renewed,
{
}

pub(super) broadcast proof fn ticket_fields(value: ProducerTickets)
    ensures
        #![trigger value.tail_word()]
        #![trigger value.epoch_word()]
        #![trigger value.positions()]
        value.tail_word() == value.tail,
        value.epoch_word() == value.epoch,
        value.positions() == value.positions,
{
}

pub(super) broadcast proof fn consumer_fields(cursor: HeadCursor)
    ensures #[trigger] cursor.position() == cursor.position,
{
}

pub(super) broadcast proof fn resize_fields(claim: ResizeClaim)
    ensures
        #![trigger claim.sample()]
        #![trigger claim.freeze()]
        #![trigger claim.installed()]
        #![trigger claim.linked()]
        claim.sample() == claim.sample,
        claim.freeze() == claim.freeze,
        claim.installed() == claim.installed,
        claim.linked() == claim.linked,
{
}

pub(super) broadcast proof fn ticket_observation(evidence: TicketEvidence)
    ensures #[trigger] evidence.observation() == evidence.observation,
{
}

pub(super) broadcast proof fn tail_reservation(reservation: TailReservation)
    ensures #[trigger] reservation.interval() == reservation.interval,
{
}

pub(super) broadcast group group_access_fields {
    head_fields,
    consumer_fields,
    ticket_fields,
    marker_fields,
    cache_fields,
    resize_fields,
}

} // verus!
