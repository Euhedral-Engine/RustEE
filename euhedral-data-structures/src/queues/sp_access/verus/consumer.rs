// verus: proven
//! Consumer head receipts and progress across batch operations.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, load_relaxed,
    store_release,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::multi_producer::cycle_budget::{CycleBudgetTok, budget_count, budget_id};
use super::multi_producer::live::{ConsumerHeadTok, CycleFloorTok, HeadRead, LiveKey};
use super::multi_producer::observations::{self, TailRead};
use crate::queues::WriterState;
use crate::queues::chunk::SlotStorage;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::sp_credit::TICKET_PERIOD;
use crate::queues::verus::sp_credit::{published_latest, represents, sees_latest};
use crate::queues::verus::ticket_period::exact_observed_head_distance;
use vstd::resource::Loc;
use vstd::wrapping::i64_specs::wrapping_sub;

verus! {

broadcast use group_view_history;

/// The latest legal load at this view has a particular logical position.
pub(in crate::queues) open spec fn reads_position(
    pt: AtomicPointsTo<i64>, before: ThreadView, position: int,
) -> bool {
    &&& pt.get_timestamp(before) matches Some(floor)
    &&& forall |t: nat| #[trigger] pt.hist().contains_timestamp(t) && floor <= t ==>
        represents(pt.hist().value(t), position)
}

pub(in crate::queues) proof fn latest_position(
    pt: AtomicPointsTo<i64>, before: ThreadView, tip: nat, position: int,
)
    requires sees_latest(pt, before, tip), represents(pt.hist().value(tip), position),
    ensures reads_position(pt, before, position),
{
    assert forall |t: nat| #[trigger] pt.hist().contains_timestamp(t) && pt.get_timestamp(before).unwrap() <= t
        implies represents(pt.hist().value(t), position) by {
        assert(t == tip);
    };
}

/// Rights retained during an idle measurement. The MP bound charges
/// outstanding credits to producers even if they are not currently active.
pub tracked struct IdleSize<'a> {
    pub(in crate::queues) tracked reader: Option<&'a PhysicalReader>,
    pub(in crate::queues) tracked writer: Option<&'a WriterState>,
    pub(in crate::queues) tracked checkout: Option<&'a crate::queues::consumer_claim::McIdle>,
    pub(in crate::queues) tracked active: Option<&'a ConsumerHeadTok>,
    pub(in crate::queues) tracked consumed: Option<&'a HeadRead>,
    pub(in crate::queues) tracked last: Option<&'a TailRead>,
    pub(in crate::queues) tracked cycle: Option<(&'a CycleFloorTok, &'a CycleBudgetTok)>,
    pub(in crate::queues) ghost first: int,
    pub(in crate::queues) ghost end: int,
    pub(in crate::queues) ghost ready: ThreadView,
}

impl<'a> IdleSize<'a> {
    pub closed spec fn head_ticket(self) -> int { self.first }

    pub closed spec fn tail_ticket(self) -> int { self.end }

    /// The distance between the advertised consumer and producer positions.
    pub closed spec fn count(self) -> nat { (self.end - self.first) as nat }

    pub(in crate::queues) open spec fn parked(self) -> bool {
        self.cycle.is_some() && (self.checkout.is_some() || self.reader.is_some())
    }

    pub(in crate::queues) open spec fn spsc(
        self, reader_id: Loc, writer_id: Loc,
    ) -> bool {
        &&& !self.parked()
        &&& match self.checkout {
            Some(idle) => self.reader.is_none() && self.ready.contains(idle.seen()) && self.first == idle.published(),
            None => {
                &&& self.reader matches Some(reader)
                &&& reader.id() == reader_id
                &&& !reader@.parked
                &&& self.ready.contains(reader@.seen)
                &&& reader@.published == self.first
            },
        }
        &&& self.writer matches Some(state)
        &&& state.valid()
        &&& state.writer().id() == writer_id
        &&& state.writer()@.end == self.end
        &&& self.ready.contains(state.writer()@.seen)
    }

    pub(in crate::queues) open spec fn live<T, S: SlotStorage<T>>(self, key: LiveKey<T, S>) -> bool {
        &&& self.ready.contains(key.base)
        &&& self.cycle matches Some((floor, budget))
        &&& floor.id() == key.cycle_floor_id
        &&& 0 <= floor@
        &&& budget_id(*budget) == key.cycle.id()
        &&& 2 * self.end == floor@ + TICKET_PERIOD - 1 - key.words.window() - budget_count(*budget) as int
        &&& match self.last {
            Some(er) => observations::issued(*er, key.tail_reads)
                && self.ready.contains(er.1@.0.observation().seen)
                && observations::reached(*er, 2 * self.end),
            None => self.end == 0,
        }
        &&& self.checkout matches Some(idle) ==> {
            &&& self.ready.contains(idle.seen())
            &&& self.first == idle.published()
        }
        &&& self.reader matches Some(rd) ==> {
            &&& self.ready.contains(rd@.seen)
            &&& !rd@.loaned()
            &&& rd@.published == self.first
        }
        &&& !self.parked() ==> match self.active {
            Some(tok) => tok.id() == key.consumer_id && tok@.head_pos == 2 * self.first
                && self.ready.contains(tok@.head_view),
            None => self.first == self.end && match self.consumed {
                Some(hr) => observations::issued(*hr, key.head_reads)
                    && self.ready.contains(hr.1@.0.observation().seen)
                    && hr.1@.1 == 2 * self.first,
                None => self.first == 0,
            },
        }
    }

    pub(in crate::queues) proof fn expose(self)
        ensures
            self.count() == (self.end - self.first) as nat,
            self.head_ticket() == self.first, self.tail_ticket() == self.end,
    {}
}

/// A borrowed consumer position bounds every epoch sampled during a fill.
/// A prior reservation, when supplied, also gives a lower bound on the tail.
pub tracked struct MpFillWindow<'a> {
    pub(in crate::queues) tracked reader: Option<&'a PhysicalReader>,
    pub(in crate::queues) tracked checkout: Option<&'a crate::queues::consumer_claim::McIdle>,
    pub(in crate::queues) tracked active: Option<&'a ConsumerHeadTok>,
    pub(in crate::queues) tracked last: Option<&'a TailRead>,
    pub(in crate::queues) ghost ready: ThreadView,
    pub(in crate::queues) ghost head: int,
    pub(in crate::queues) ghost limit: int,
}

impl<'a> MpFillWindow<'a> {
    pub closed spec fn head_ticket(&self) -> int { self.head }

    pub closed spec fn limit(&self) -> int { self.limit }

    pub closed spec fn lower(&self, floor: int) -> int { fill_lower(self.last, floor) }

    pub open spec fn needed(&self, floor: int) -> nat { (self.limit() - self.lower(floor)) as nat }

    pub(in crate::queues) proof fn expose(&self)
        ensures
            self.head_ticket() == self.head,
            self.limit() == self.limit,
            forall |floor: int| #[trigger] self.lower(floor) == fill_lower(self.last, floor),
    {}
}

/// A reservation ends at an even counter value. Resize evidence can name
/// the preceding odd stamp together with the later reopening write.
pub(in crate::queues) open spec fn fill_lower(last: Option<&TailRead>, floor: int) -> int {
    match last {
        Some(r) => r.1@.1 + r.1@.1 % 2,
        None => floor,
    }
}

pub(in crate::queues) ghost struct SizeWord {
    pub(in crate::queues) point: AtomicPointsTo<i64>,
    pub(in crate::queues) read: LoadData,
    pub(in crate::queues) wire: i64,
    pub(in crate::queues) after: ThreadView,
}

impl SizeWord {
    pub(in crate::queues) open spec fn acquired(self, loc: CellId, before: ThreadView) -> bool {
        &&& self.point.loc() == loc
        &&& self.read.order == Ordering::Acquire
        &&& load_acquire(self.point, before, self.after, self.wire, self.read.timestamp, self.read.message_view)
    }

    pub(in crate::queues) proof fn exact(self, before: ThreadView, position: int)
        requires
            self.acquired(self.point.loc(), before),
            reads_position(self.point, before, position),
        ensures represents(self.wire, position),
    {
        assert(self.point.hist().contains_timestamp(self.read.timestamp));
    }
}

/// The actual head and tail acquires, in order. They can describe
/// different instants when other callers are active.
pub ghost struct SizeObservation {
    pub(in crate::queues) head: SizeWord,
    pub(in crate::queues) tail: SizeWord,
    pub(in crate::queues) bounded: bool,
    pub(in crate::queues) window: i64,
}

impl SizeObservation {
    pub closed spec fn head_word(self) -> i64 { self.head.wire }

    pub closed spec fn tail_word(self) -> i64 { self.tail.wire }

    pub closed spec fn is_bounded(self) -> bool { self.bounded }

    pub closed spec fn window(self) -> i64 { self.window }

    pub open spec fn count(self) -> u64 {
        let d = wrapping_sub(self.tail_word(), self.head_word());
        if d < 0 && (self.is_bounded() || d as int >= -self.window()) { 0u64 }
        else { (d as u64) >> 1u32 }
    }

    pub(in crate::queues) open spec fn acquired(
        self, head: CellId, tail: CellId, bounded: bool, window: i64,
        before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& self.head.acquired(head, before)
        &&& self.tail.acquired(tail, self.head.after)
        &&& self.tail.after == after
        &&& self.bounded == bounded
        &&& self.window == window
    }

    /// Counter words encode twice the logical ticket modulo the wire period.
    pub open spec fn positions(self, idle: IdleSize) -> bool {
        &&& (2 * idle.head_ticket() - self.head_word() as int) % 0x1_0000_0000_0000_0000int == 0
        &&& (2 * idle.tail_ticket() - self.tail_word() as int) % 0x1_0000_0000_0000_0000int == 0
    }

    /// The negative-distance clamp cannot absorb a positive backlog in this range.
    pub open spec fn in_range(self, count: nat) -> bool {
        2 * count < 0x1_0000_0000_0000_0000int && (2 * count <= i64::MAX || (!self.is_bounded() && 2 * count < 0x1_0000_0000_0000_0000int - self.window()))
    }

    pub(in crate::queues) proof fn exact_count(self, idle: IdleSize)
        requires
            idle.first <= idle.end,
            self.in_range(idle.count()),
            represents(self.head.wire, 2 * idle.first),
            represents(self.tail.wire, 2 * idle.end),
        ensures self.count() == idle.count(),
    {
        let delta = wrapping_sub(self.tail.wire, self.head.wire);
        let count = idle.count();
        exact_observed_head_distance(self.tail.wire, self.head.wire, 2 * idle.end, 2 * idle.first);
        assert((delta as u64) as int == 2 * count);
        if delta < 0 {
            assert((delta as u64) as int == 0x1_0000_0000_0000_0000int + delta as int);
            assert(!self.is_bounded() && (delta as int) < -self.window());
        }
        assert((delta as u64) >> 1u32 == (delta as u64) / 2u64) by (bit_vector);
    }

    pub(in crate::queues) proof fn expose(self)
        ensures
            self.head_word() == self.head.wire, self.tail_word() == self.tail.wire,
            self.is_bounded() == self.bounded, self.window() == self.window,
    {}
}

/// The sole writer's logical positions, keyed by actual head writes.
pub(in crate::queues) tracked struct HeadRight {
    pub(in crate::queues::sp_access) point: AtomicPointsTo<i64>,
    pub(in crate::queues::sp_access) logical: Ghost<Map<nat, int>>,
    pub(in crate::queues::sp_access) tip: Ghost<nat>,
}

pub(in crate::queues) type HeadParts = (AtomicPointsTo<i64>, (Ghost<Map<nat, int>>, Ghost<nat>));

impl HeadRight {
    pub(in crate::queues) closed spec fn from_parts(parts: HeadParts) -> Self {
        Self { point: parts.0, logical: parts.1.0, tip: parts.1.1 }
    }

    pub(in crate::queues) proof fn original_word(parts: HeadParts)
        ensures Self::from_parts(parts).word() == parts.0,
    {}

    pub(in crate::queues) proof fn unpack(tracked parts: HeadParts) -> (tracked right: Self)
        ensures right == Self::from_parts(parts),
    {
        let tracked (point, (logical, tip)) = parts;
        Self { point, logical, tip }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: HeadParts)
        ensures Self::from_parts(parts) == self,
    {
        (self.point, (self.logical, self.tip))
    }

    pub(in crate::queues) closed spec fn word(self) -> AtomicPointsTo<i64> {
        self.point
    }

    pub(in crate::queues) proof fn borrow_word(tracked &self) -> (tracked point: &AtomicPointsTo<i64>)
        ensures *point == self.word(),
    {
        &self.point
    }

    pub(in crate::queues::sp_access) proof fn expose_word(&self)
        ensures self.word() == self.point,
    {}

    pub(in crate::queues) proof fn record_head_release(
        tracked &mut self, prior: Self, value: i64, position: int,
        before: ThreadView, after: ThreadView, write: StoreData,
    )
        requires
            prior.valid(),
            prior.positions()[prior.tip()] <= position,
            represents(value, position), position % 2 == 0,
            sees_latest(prior.word(), before, prior.tip()),
            write.order == Ordering::Release,
            store_release(prior.word(), old(self).word(), before, after,
                value, write.timestamp, write.message_view),
        ensures
            final(self).valid(),
            final(self).word() == old(self).word(),
            final(self).positions() == prior.positions().insert(write.timestamp, position),
            final(self).tip() == write.timestamp,
            prior.tip() < write.timestamp,
            sees_latest(final(self).word(), after, write.timestamp),
    {
        published_latest(prior.point, self.point, before, after, value, prior.tip(), write);
        assert(prior.tip@ < write.timestamp);
        self.logical = Ghost(prior.logical@.insert(write.timestamp, position));
        self.tip = Ghost(write.timestamp);
        assert forall|stamp: nat| #[trigger] self.point.hist().contains_timestamp(stamp)
            implies stamp <= write.timestamp by {
            if stamp != write.timestamp {
                assert(prior.point.hist().contains_timestamp(stamp));
            }
        }
        assert(self.logical@.dom() =~= self.point.hist().dom());
        assert forall|stamp: nat| #[trigger] self.logical@.contains_key(stamp) implies {
            &&& represents(self.point.hist().value(stamp), self.logical@[stamp])
            &&& self.logical@[stamp] % 2 == 0
        } by {
            if stamp != write.timestamp {
                assert(prior.logical@.contains_key(stamp));
            }
        }
        assert forall|older: nat, newer: nat|
            #![trigger self.logical@[older], self.logical@[newer]]
            older <= newer && self.logical@.contains_key(older)
            && self.logical@.contains_key(newer) implies
                self.logical@[older] <= self.logical@[newer] by {
            if older != write.timestamp {
                if newer == write.timestamp {
                    assert(prior.logical@.contains_key(older));
                    assert(prior.point.hist().contains_timestamp(older));
                    assert(older <= prior.tip@);
                    assert(prior.logical@[older] <= prior.logical@[prior.tip@]);
                } else {
                    assert(prior.logical@.contains_key(older));
                    assert(prior.logical@.contains_key(newer));
                    assert(prior.logical@[older] <= prior.logical@[newer]);
                }
            } else {
                assert(self.point.hist().contains_timestamp(newer));
                assert(newer <= write.timestamp);
                assert(newer == write.timestamp);
            }
        }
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

/// The exact word and view read from the bounded consumer head.
pub(in crate::queues) ghost struct HeadSample {
    pub head: HeadRight,
    pub word: i64,
    pub ticket: int,
    pub before: ThreadView,
    pub after: ThreadView,
    pub read: LoadData,
}

impl HeadSample {
    pub(in crate::queues) open spec fn at(
        self, cell: CellId, ticket: int, before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& self.head.valid()
        &&& self.head.word().loc() == cell
        &&& self.ticket == ticket
        &&& self.before == before &&& self.after == after
        &&& self.read.order == Ordering::Relaxed
        &&& self.read.timestamp == self.head.tip()
        &&& self.head.positions()[self.read.timestamp] == 2 * ticket
        &&& self.head.word().hist().get(self.read.timestamp) == Some((self.word, self.read.message_view))
        &&& load_relaxed(self.head.word(), before, after, self.word, self.read.timestamp, self.read.message_view)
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
    pub(in crate::queues::sp_access) ghost position: ConsumerPosition,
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

/// Evidence that a thread has seen a particular head publication or sample.
pub ghost struct HeadFloor {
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

    pub(in crate::queues::sp_access) proof fn new(activation: (CellId, nat), floor: HeadFloor) -> (tracked boundary: Self)
        ensures boundary.activation() == activation, boundary.floor() == floor,
    {
        Self { marker: activation.0, reset: activation.1, floor }
    }
}

pub(in crate::queues::sp_access) broadcast proof fn head_fields(value: HeadRight)
    ensures
        #![trigger value.word()]
        #![trigger value.positions()]
        #![trigger value.tip()]
        value.word() == value.point,
        value.positions() == value.logical@,
        value.tip() == value.tip@,
{
}

pub(in crate::queues::sp_access) broadcast proof fn consumer_fields(cursor: HeadCursor)
    ensures #[trigger] cursor.position() == cursor.position,
{
}

} // verus!
