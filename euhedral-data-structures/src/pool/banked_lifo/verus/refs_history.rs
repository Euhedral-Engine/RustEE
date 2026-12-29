// verus: proven
//! History regions for private reference counts that can be reused.

use super::super::banks::intervals;
use super::super::references::ReferenceCount;
use super::super::references::pin_limit;
use super::metadata::MetadataKey;
use super::refs_model::ReferenceUnits;
use super::slot_actors::{RiseGrant, SlotActorCatalog, TransferCounts, visit_limit};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::AtomicHistory;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::LoadData;
use euhedral_weak_memory::atomic_weak::UpdateData;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::atomic_weak::load_relaxed;
use euhedral_weak_memory::atomic_weak::load_timestamp_in_view;
use euhedral_weak_memory::atomic_weak::store_insert_history;
use euhedral_weak_memory::atomic_weak::update_fail;
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

euhedral_weak_memory::objective_tokens!(count_log {
    Instance,
    writes,
    reads
});

tokenized_state_machine! {
    count_log {
        fields {
            #[sharding(variable)]
            pub writes: Map<nat, (u64, ThreadView)>,
            #[sharding(persistent_set)]
            pub reads: Set<(nat, (u64, ThreadView))>,
        }

        #[invariant]
        pub fn reads_match_messages(&self) -> bool {
            forall|message: (nat, (u64, ThreadView))| #[trigger] self.reads.contains(message) ==>
                self.writes.get(message.0) == Some(message.1)
        }

        init! {
            initialize(at: nat, view: ThreadView, initial: u64) {
                init writes = Map::empty().insert(at, (initial, view));
                init reads = Set::empty();
            }
        }

        transition! {
            append(at: nat, count: u64, view: ThreadView) {
                require(!pre.writes.dom().contains(at));
                update writes = pre.writes.insert(at, (count, view));
            }
        }

        transition! {
            observe(at: nat, count: u64, view: ThreadView) {
                require(pre.writes.get(at) == Some((count, view)));
                add reads (union)= set { (at, (count, view)) };
            }
        }

        property! {
            recall(message: (nat, (u64, ThreadView))) {
                have reads >= set { message };
                assert(pre.writes.get(message.0) == Some(message.1));
            }
        }

        property! {
            agree(left: (nat, (u64, ThreadView)), right: (nat, (u64, ThreadView))) {
                have reads >= set { left };
                have reads >= set { right };
                assert(left.0 == right.0 ==> left.1 == right.1);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, at: nat, view: ThreadView, initial: u64) {}

        #[inductive(append)]
        fn append_inductive(pre: Self, post: Self, at: nat, count: u64, view: ThreadView) {}

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self, at: nat, count: u64, view: ThreadView) {}
    }
}

verus! {

broadcast use group_view_history;

pub tracked struct CountObservation {
    pub tracked receipt: count_log::reads,
    pub ghost point: AtomicPointsTo<u64>,
    pub ghost view: ThreadView,
}

pub(in crate::pool::banked_lifo) open spec fn constant_suffix(
    point: AtomicPointsTo<u64>, cutoff: nat, value: u64,
) -> bool {
    forall|at: nat| cutoff <= at && point.hist().contains_timestamp(at) ==>
        #[trigger] point.hist().value(at) == value
}

impl CountObservation {
    pub open spec fn at(self) -> nat { self.receipt.element().0 }

    pub open spec fn count(self) -> u64 { self.receipt.element().1.0 }

    pub open spec fn message(self) -> ThreadView { self.receipt.element().1.1 }

    pub open spec fn witnessed(self, log: InstanceId, loc: CellId) -> bool {
        &&& self.receipt.instance_id() == log
        &&& self.point.loc() == loc
        &&& self.point.hist().get(self.at()) == Some((self.count(), self.message()))
        &&& self.point.get_timestamp(self.view).is_some()
        &&& self.at() <= self.point.get_timestamp(self.view).unwrap()
    }

    /// A strong count comparison that reads a different value spends a
    /// distinct timestamp below every constant suffix, including when
    /// the initial relaxed read came from a historical prefix.
    pub(in crate::pool::banked_lifo) proof fn count_retry_bound(
        self, prior: Self, initial: nat, failures: nat,
    )
        requires
            self.witnessed(prior.receipt.instance_id(), prior.point.loc()),
            self.point.hist().get(prior.at()) == Some((prior.count(), prior.message())),
            initial + failures <= prior.at() < self.at(), prior.count() != self.count(),
        ensures
            initial + failures + 1 <= self.at(),
            forall|cutoff: nat, value: u64| #[trigger] constant_suffix(self.point, cutoff, value)
                ==> initial + failures + 1 <= cutoff,
    {
        assert forall|cutoff: nat, value: u64| #[trigger] constant_suffix(self.point, cutoff, value)
            implies initial + failures + 1 <= cutoff by {
            if cutoff <= prior.at() {
                assert(self.point.hist().contains_timestamp(prior.at()));
                assert(self.point.hist().contains_timestamp(self.at()));
                assert(self.point.hist().value(prior.at()) == value);
                assert(self.point.hist().value(self.at()) == value);
            }
        }
    }

    pub proof fn advances_on_change(
        tracked &self, tracked next: &Self, tracked log: &count_log::Instance, entered: ThreadView,
    )
        requires
            self.witnessed(log.id(), self.point.loc()), next.witnessed(log.id(), self.point.loc()),
            entered.contains(self.view), next.count() != self.count(),
            load_timestamp_in_view(next.point, entered, next.view, next.at()),
        ensures self.at() < next.at(),
    {
        self.point.get_timestamp_monotonic(entered, self.view);
        self.point.get_timestamp_loc(next.point, entered);
        log.agree(self.receipt.element(), next.receipt.element(), &self.receipt, &next.receipt);
    }
}

pub ghost struct PinLoad {
    pub point: AtomicPointsTo<u64>,
    pub event: LoadData,
    pub count: u64,
    pub returned: ThreadView,
}

pub ghost struct PinUpdate {
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub entered: ThreadView,
    pub returned: ThreadView,
}

impl PinUpdate {
    pub open spec fn sampled(self, loc: CellId, count: u64) -> bool {
        &&& self.before.loc() == loc && self.after.loc() == loc
        &&& self.event.success_order == Ordering::Relaxed
        &&& self.event.failure_order.is_none() && self.event.weak.is_none()
        &&& update_success(self.before, self.after, self.entered, self.returned,
            count, count, Ordering::Relaxed, self.event)
    }

    pub proof fn advances_sample(
        self, tracked previous: &CountObservation, tracked sample: &CountObservation, log: InstanceId,
    )
        requires
            self.sampled(previous.point.loc(), sample.count()), previous.count() == 0,
            previous.witnessed(log, previous.point.loc()),
            sample.witnessed(log, previous.point.loc()),
            self.entered.contains(previous.view), sample.point == self.after,
            sample.view == self.returned, sample.at() == self.event.load_timestamp + 1,
        ensures previous.at() < sample.at(),
    {
        previous.point.get_timestamp_monotonic(self.entered, previous.view);
        previous.point.get_timestamp_loc(self.before, self.entered);
    }
}

/// Each refusal retains both count-log observations until the terminal
/// comparison or zero sample rechecks them against the physical history.
pub(in crate::pool::banked_lifo) tracked struct PinHistory {
    pub tracked observations: Map<nat, (CountObservation, CountObservation)>,
    pub ghost windows: intervals::Windows,
    pub ghost losses: Seq<PinUpdate>,
    pub ghost payment: Option<TransferCounts>,
}

impl PinHistory {
    pub(in crate::pool::banked_lifo) proof fn new(log: InstanceId, loc: CellId) -> (tracked history: Self)
        ensures history.valid(log, loc), history.windows.len() == 0, history.losses == Seq::empty(), history.payment.is_none(),
    {
        reveal(PinHistory::valid);
        intervals::fresh();
        let tracked history = PinHistory { observations: Map::tracked_empty(), windows: Seq::empty(), losses: Seq::empty(), payment: None };
        assert(history.observations.dom() =~= Set::<nat>::range(0, 0));
        history
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn valid(self, log: InstanceId, loc: CellId) -> bool {
        &&& intervals::ordered(self.windows) && self.losses.len() == self.windows.len()
        &&& self.observations.dom() == Set::<nat>::range(0, self.windows.len())
        &&& forall|i: nat| i < self.windows.len() ==> {
            let (prior, next) = #[trigger] self.observations[i];
            let loss = self.losses[i as int];
            &&& prior.witnessed(log, loc) && next.witnessed(log, loc)
            &&& self.windows[i as int] == ((prior.at(), prior.count()), (next.at(), next.count()))
            &&& loss.failed(prior, next, loc)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn lost(
        tracked &mut self, log: InstanceId, loc: CellId,
        tracked prior: CountObservation, tracked next: &CountObservation, step: PinUpdate,
    )
        requires
            old(self).valid(log, loc), prior.witnessed(log, loc), next.witnessed(log, loc),
            intervals::upper(old(self).windows) <= prior.at(), step.failed(prior, *next, loc),
        ensures
            final(self).valid(log, loc), final(self).windows.len() == old(self).windows.len() + 1,
            intervals::upper(final(self).windows) == next.at(), final(self).losses == old(self).losses.push(step),
    {
        reveal(PinHistory::valid);
        let entry = ((prior.at(), prior.count()), (next.at(), next.count()));
        let tracked kept = CountObservation { receipt: next.receipt.clone(), point: next.point, view: next.view };
        let i = self.windows.len();
        intervals::append(self.windows, entry.0, entry.1);
        self.observations.tracked_insert(i, (prior, kept));
        self.windows = self.windows.push(entry);
        self.losses = self.losses.push(step);
        assert(self.observations.dom() =~= Set::<nat>::range(0, i + 1));
        assert forall|j: nat| j < self.windows.len() implies {
            let (left, right) = #[trigger] self.observations[j];
            let loss = self.losses[j as int];
            &&& left.witnessed(log, loc) && right.witnessed(log, loc)
            &&& self.windows[j as int] == ((left.at(), left.count()), (right.at(), right.count()))
            &&& loss.failed(left, right, loc)
        } by {
            if j < i {
                assert(self.observations[j] == old(self).observations[j]);
                assert(self.windows[j as int] == old(self).windows[j as int]);
                assert(self.losses[j as int] == old(self).losses[j as int]);
            }
        }
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn counted(self, h: AtomicHistory<u64>) -> bool {
        let last = choose|t: nat| h.is_max_timestamp(t);
        &&& h.is_max_timestamp(last)
        &&& self.losses.len() <= intervals::changes(h, 0, last, true).len()
        &&& forall|i: nat| !(#[trigger] intervals::mismatch(h, 0, last, self.windows, i))
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn funded(self, capacity: u32) -> bool {
        &&& self.payment.is_some() == (self.losses.len() > 0)
        &&& self.payment.is_some() ==> {
            let counts = self.payment.unwrap();
            &&& counts.bounded()
            &&& self.losses.len() <= TransferCounts::pin_bound(capacity, counts.entered)
        }
    }

    /// Authenticate the current prefix at the failed comparison. Its
    /// payment remains valid even when the worker never completes.
    pub(in crate::pool::banked_lifo) proof fn account(
        tracked &mut self, point: AtomicPointsTo<u64>, last: nat, log: InstanceId,
        tracked catalog: &SlotActorCatalog, tracked paid: &Option<RiseGrant>,
    )
        requires
            old(self).valid(log, point.loc()), old(self).counted(point.hist()),
            old(self).losses.len() > 0, traffic(point, last, (catalog.id(), catalog.capacity()), *paid),
        ensures
            final(self).valid(log, point.loc()), final(self).counted(point.hist()),
            final(self).windows == old(self).windows, final(self).losses == old(self).losses,
            final(self).observations == old(self).observations, final(self).funded(catalog.capacity()),
    {
        reveal(PinHistory::funded);
        reveal(PinHistory::valid);
        reveal(PinHistory::counted);
        let end = choose|t: nat| point.hist().is_max_timestamp(t);
        assert(end == last);
        assert(self.losses.len() <= intervals::changes(point.hist(), 0, last, true).len());
        assert(paid.is_some());
        let tracked supply = paid.tracked_borrow();
        let counts = catalog.payment(supply);
        reveal(visit_limit);
        let limit = pin_limit(catalog.capacity());
        let budget = 2 * (counts.entered * visit_limit(catalog.capacity(), counts.entered));
        assert(supply.count() <= budget);
        assert(supply.count() * limit <= budget * limit)
            by(nonlinear_arith) requires supply.count() <= budget;
        self.payment = Some(counts);
        counts.rank(catalog.capacity(), self.losses.len());
    }

    pub(in crate::pool::banked_lifo) proof fn confirm(
        tracked &self, tracked log: &count_log::Instance, tracked writes: &count_log::writes,
        point: AtomicPointsTo<u64>, region: RefRegion,
    )
        requires
            self.valid(log.id(), point.loc()), writes.instance_id() == log.id(),
            writes.value() == point.hist().0, region.covers(point.hist()),
        ensures self.counted(point.hist()),
    {
        reveal(PinHistory::valid);
        reveal(PinHistory::counted);
        let h = point.hist();
        let last = choose|t: nat| h.is_max_timestamp(t);
        assert(h.contains_timestamp(region.last));
        assert(h.contains_timestamp(last));
        assert(last == region.last);
        assert(intervals::adjacent(h, 0, last, true));
        if exists|i: nat| #[trigger] intervals::mismatch(h, 0, last, self.windows, i) {
            let i = choose|i: nat| #[trigger] intervals::mismatch(h, 0, last, self.windows, i);
            if i < self.windows.len() {
                assert(self.observations.dom().contains(i));
                let tracked pair = self.observations.tracked_borrow(i);
                log.recall(pair.0.receipt.element(), writes, &pair.0.receipt);
                log.recall(pair.1.receipt.element(), writes, &pair.1.receipt);
                assert(h.contains_timestamp(pair.0.at()));
                assert(h.contains_timestamp(pair.1.at()));
                assert(false);
            }
        }
        assert forall|i: int| 0 <= i < self.windows.len() implies (#[trigger] self.windows[i]).0.1 > 0 by {
            assert(self.observations[i as nat].0.count() > 0);
        }
        intervals::account(h, 0, last, self.windows, true);
    }
}

impl PinUpdate {
    pub(in crate::pool::banked_lifo) open spec fn failed(
        self, prior: CountObservation, next: CountObservation, loc: CellId,
    ) -> bool {
        &&& self.before == self.after && self.before == next.point && self.before.loc() == loc
        &&& self.event.weak == Some(false) && self.event.success_order == Ordering::AcqRel
        &&& self.event.failure_order == Some(Ordering::Relaxed)
        &&& self.entered.contains(prior.view) && self.returned == next.view
        &&& self.event.load_timestamp == next.at() && self.event.load_message_view == next.message()
        &&& prior.count() > 0 && prior.count() != next.count() && prior.at() < next.at()
        &&& self.before.hist().get(prior.at()) == Some((prior.count(), prior.message()))
        &&& update_fail(self.before, self.after, self.entered, self.returned, next.count(), Ordering::Relaxed, self.event)
    }
}

pub tracked struct RawRecordPin<'a> {
    pub ghost history: PinHistory,
    pub ghost failures: nat,
    pub tracked count: &'a ReferenceCount,
    pub ghost key: MetadataKey,
    pub ghost initial: PinLoad,
    pub ghost terminal: PinUpdate,
    pub tracked read: CountObservation,
    pub tracked units: Option<ReferenceUnits>,
}

impl<'a> RawRecordPin<'a> {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, count: &ReferenceCount, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let step = self.terminal;
        let first = self.initial;
        let observed = self.read.count();
        let limit = pin_limit(count.slot_catalog().1);
        &&& self.history.valid(count.history_id(), count.loc())
        &&& self.history.counted(step.before.hist())
        &&& self.history.funded(count.slot_catalog().1)
        &&& self.history.windows.len() == self.failures
        &&& count.wf()
        &&& self.count == count && self.key == count.key() && first.point.loc() == count.loc()
        &&& first.event.order == Ordering::Relaxed
        &&& first.count <= limit && observed <= limit
        &&& load_relaxed(first.point, invoked, first.returned, first.count, first.event.timestamp,
            first.event.message_view)
        &&& step.entered.contains(first.returned) && step.returned == returned
        &&& self.read.witnessed(count.history_id(), count.loc()) && self.read.view == returned
        &&& first.event.timestamp <= step.event.load_timestamp
        &&& if self.units.is_some() {
            &&& 0 < observed < u64::MAX
            &&& observed as nat + 1 <= limit
            &&& self.units.unwrap().acquired(count, returned, 1)
            &&& self.units.unwrap().point == step.after
            &&& (RefRegion { first: self.units.unwrap().birth, last: step.event.load_timestamp }).covers(step.before.hist())
            &&& self.read.point == step.before && self.read.at() == step.event.load_timestamp
            &&& self.read.message() == step.event.load_message_view
            &&& step.before.loc() == count.loc() && step.after.loc() == count.loc()
            &&& step.before.hist().is_max_timestamp(step.event.load_timestamp)
            &&& step.after.hist().is_max_timestamp(step.event.load_timestamp + 1)
            &&& step.event.success_order == Ordering::AcqRel
            &&& step.event.failure_order == Some(Ordering::Relaxed) && step.event.weak == Some(false)
            &&& update_success(step.before, step.after, step.entered, returned,
                observed, (observed + 1) as u64, Ordering::AcqRel, step.event)
        } else {
            &&& observed == 0 && step.sampled(count.loc(), 0)
            &&& self.read.point == step.after && self.read.at() == step.event.load_timestamp + 1
            &&& self.read.message() == step.event.store_message_view
        }
    }
}

/// The current count reserves one unit for each possible future
/// decrease. Only a new publication or a successful pin adds units.
pub(in crate::pool::banked_lifo) closed spec fn traffic(
    point: AtomicPointsTo<u64>, last: nat, catalog: (InstanceId, u32), paid: Option<RiseGrant>,
) -> bool {
    let supply = if paid.is_some() { paid.unwrap().count() } else { 0nat };
    let edits = intervals::changes(point.hist(), 0, last, true);
    &&& point.hist().is_max_timestamp(last)
    &&& paid.is_some() ==> paid.unwrap().instance_id() == catalog.0
    &&& edits.len() + point.hist().value(last) <= supply * pin_limit(catalog.1)
}

pub(in crate::pool::banked_lifo) proof fn initial_traffic(
    point: AtomicPointsTo<u64>, at: nat, view: ThreadView, catalog: (InstanceId, u32),
)
    requires point.hist().is_singleton(at, (0, view)),
    ensures traffic(point, at, catalog, None),
{
    let edits = intervals::changes(point.hist(), 0, at, true);
    assert forall|time: nat| #[trigger] edits.contains(time) implies false by {
        assert(point.hist().contains_timestamp((time-1) as nat));
    }
    assert(edits =~= Set::<nat>::empty());
}

/// Appending a nonzero publication can leave a gap after zero.
/// A zero confirmation can even fill such a gap below the maximum.
/// Neither operation changes a positive predecessor in the gap.
proof fn extend_traffic(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, prior: nat, last: nat,
    at: nat, next: u64, view: ThreadView,
)
    requires
        before.hist().is_max_timestamp(prior), after.hist().is_max_timestamp(last),
        store_insert_history(before, after, next, at, view),
        at == last || (last == prior && next == 0),
        at <= prior ==> at > 0 && before.hist().value((at-1) as nat) == 0,
        at > prior + 1 ==> before.hist().value(prior) == 0,
    ensures ({
        let old = intervals::changes(before.hist(), 0, prior, true);
        let new = intervals::changes(after.hist(), 0, last, true);
        let changed = before.hist().value(prior) != after.hist().value(last);
        &&& new.len() == old.len() + if changed && before.hist().value(prior) > 0 { 1nat } else { 0nat }
        &&& at != last ==> before.hist().value(prior) == after.hist().value(last)
    }),
{
    let h = before.hist();
    let g = after.hist();
    let old = intervals::changes(h, 0, prior, true);
    let new = intervals::changes(g, 0, last, true);
    let extra = h.value(prior) != g.value(last) && h.value(prior) > 0;
    assert(prior != at);
    assert(h.get(prior) == g.get(prior));
    assert(prior <= last);
    assert forall|t: nat| #[trigger] new.contains(t) <==> old.contains(t) || (extra && t == at) by {
        if t == at {
            if at > prior + 1 {
                assert(!h.contains_timestamp((t-1) as nat));
            }
            assert(g.get((t-1) as nat) == h.get((t-1) as nat));
        } else if t > 0 {
            assert(g.get(t) == h.get(t));
            if t == at + 1 {
                if t <= last { assert(next == 0); }
            } else {
                assert(g.get((t-1) as nat) == h.get((t-1) as nat));
            }
        }
    }
    if extra {
        assert(!old.contains(at));
        assert(new =~= old.insert(at));
    } else {
        assert(new =~= old);
    }
}

pub(in crate::pool::banked_lifo) proof fn advance_traffic(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, prior: nat, last: nat,
    at: nat, next: u64, view: ThreadView, catalog: (InstanceId, u32),
    tracked paid: Option<RiseGrant>, tracked grant: Option<RiseGrant>,
) -> (tracked result: Option<RiseGrant>)
    requires
        traffic(before, prior, catalog, paid), after.hist().is_max_timestamp(last),
        store_insert_history(before, after, next, at, view),
        at == last || (last == prior && next == 0),
        at <= prior ==> at > 0 && before.hist().value((at-1) as nat) == 0,
        at > prior + 1 ==> before.hist().value(prior) == 0,
        !grant.is_some() ==> next <= before.hist().value(prior),
        grant.is_some() ==> {
            &&& grant.unwrap().instance_id() == catalog.0 && grant.unwrap().count() == 1
            &&& next <= pin_limit(catalog.1)
            &&& before.hist().value(prior) > 0 ==> next <= before.hist().value(prior) + 1
        },
    ensures traffic(after, last, catalog, result),
{
    extend_traffic(before, after, prior, last, at, next, view);
    let amount = if paid.is_some() { paid.unwrap().count() } else { 0nat };
    let limit = pin_limit(catalog.1);
    if grant.is_some() {
        assert((amount + 1) * limit == amount * limit + limit) by (nonlinear_arith);
        if paid.is_some() {
            let tracked mut held = paid.tracked_unwrap();
            held.join(grant.tracked_unwrap());
            Some(held)
        } else {
            grant
        }
    } else {
        paid
    }
}

pub open spec fn history_bounded(history: AtomicHistory<u64>, limit: nat) -> bool {
    forall|at: nat| history.contains_timestamp(at) ==> #[trigger] history.value(at) <= limit
}

pub proof fn preserve_history_bound(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, at: nat,
    count: u64, view: ThreadView, limit: nat,
)
    requires
        history_bounded(before.hist(), limit), count <= limit,
        store_insert_history(before, after, count, at, view),
    ensures history_bounded(after.hist(), limit),
{
    assert forall|time: nat| after.hist().contains_timestamp(time) implies
        #[trigger] after.hist().value(time) <= limit by {
        if time == at {
            assert(after.hist().value(time) == count);
        } else {
            assert(before.hist().get(time) == after.hist().get(time));
            assert(before.hist().contains_timestamp(time));
            assert(before.hist().value(time) <= limit);
        }
    }
}

pub ghost struct RefRegion {
    pub first: nat,
    pub last: nat,
}

impl RefRegion {
    pub open spec fn covers(self, history: AtomicHistory<u64>) -> bool {
        &&& self.first <= self.last
        &&& history.is_max_timestamp(self.last)
        &&& forall|time: nat| self.first <= time <= self.last ==> #[trigger] history.contains_timestamp(time)
        &&& forall|time: nat| self.first <= time <= self.last ==> (#[trigger] history.value(time) == 0
            <==> history.value(self.last) == 0)
        &&& forall|time: nat| #[trigger] history.contains_timestamp(time)
            && time < self.last && history.value(time) != 0 ==> history.contains_timestamp(time + 1)
    }
}

pub proof fn initial_ref_region(point: AtomicPointsTo<u64>, at: nat, view: ThreadView)
    requires point.hist().is_singleton(at, (0, view)),
    ensures (RefRegion { first: at, last: at }).covers(point.hist()),
{
    assert forall|time: nat| #[trigger] point.hist().contains_timestamp(time) implies time == at by {}
}

/// A writer that observes the previous final zero starts a new region at its release store.
pub proof fn publish_region(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, old: RefRegion,
    count: u64, at: nat, view: ThreadView, message: ThreadView,
) -> (new: RefRegion)
    requires
        old.covers(before.hist()), before.hist().value(old.last) == 0, count != 0,
        before.get_timestamp(view).is_some(),
        old.first <= before.get_timestamp(view).unwrap() < at,
        store_insert_history(before, after, count, at, message),
    ensures
        new.covers(after.hist()), new.first == at, new.last == at, at > old.last,
        after.hist().contains_timestamp((at - 1) as nat) ==> after.hist().value((at - 1) as nat) == 0,
{
    if at <= old.last {
        assert(before.hist().contains_timestamp(at));
    }
    assert(at > old.last);
    if after.hist().contains_timestamp((at - 1) as nat) {
        assert(before.hist().contains_timestamp((at - 1) as nat));
        assert(at == old.last + 1);
    }
    assert forall|time: nat| #[trigger] after.hist().contains_timestamp(time) implies time <= at by {
        if time != at {
            assert(before.hist().contains_timestamp(time));
        }
    }
    assert forall|time: nat| #[trigger] after.hist().contains_timestamp(time)
        && time < at && after.hist().value(time) != 0 implies after.hist().contains_timestamp(time + 1) by {
        assert(before.hist().contains_timestamp(time));
        assert(before.hist().value(time) == after.hist().value(time));
        assert(time < old.last);
        assert(before.hist().contains_timestamp(time + 1));
    }
    RefRegion { first: at, last: at }
}

/// A positive RMW observes the current count. A zero no-op may instead fill a historical gap.
pub proof fn apply_ref_update(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, old: RefRegion,
    value: u64, next: u64, event: UpdateData,
) -> (new: RefRegion)
    requires
        old.covers(before.hist()),
        before.hist().contains_timestamp(event.load_timestamp),
        before.hist().value(event.load_timestamp) == value,
        value == 0 ==> next == 0,
        store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
    ensures
        new.covers(after.hist()),
        value != 0 ==> event.load_timestamp == old.last,
        event.load_timestamp != old.last ==> value == 0 && new == old,
        event.load_timestamp == old.last ==> {
            &&& new.last == old.last + 1
            &&& next == 0 && value != 0 ==> new.first == old.last + 1
            &&& next != 0 || value == 0 ==> new.first == old.first
        },
{
    let read = event.load_timestamp;
    let at = read + 1;
    let old_history = before.hist();
    let history = after.hist();
    assert(read <= old.last);
    assert(!old_history.contains_timestamp(at));
    if read < old.last {
        if old.first <= read {
            assert(old_history.contains_timestamp(at));
        }
        if value != 0 {
            assert(old_history.contains_timestamp(at));
        }
        assert(at < old.first) by {
            if at == old.first {
                assert(old_history.contains_timestamp(at));
            }
        }
        assert forall|time: nat| #[trigger] history.contains_timestamp(time) implies time <= old.last by {
            if time != at {
                assert(old_history.contains_timestamp(time));
            }
        }
        assert forall|time: nat| #[trigger] history.contains_timestamp(time)
            && time < old.last && history.value(time) != 0 implies history.contains_timestamp(time + 1) by {
            assert(time != at);
            assert(old_history.contains_timestamp(time));
            assert(old_history.value(time) == history.value(time));
            assert(old_history.contains_timestamp(time + 1));
        }
        assert(history.value(old.last) == old_history.value(old.last));
        assert forall|time: nat| old.first <= time <= old.last implies #[trigger] history.contains_timestamp(time) by {
            assert(old_history.contains_timestamp(time));
        }
        assert forall|time: nat| old.first <= time <= old.last implies
            (#[trigger] history.value(time) == 0 <==> history.value(old.last) == 0) by {
            assert(old_history.contains_timestamp(time));
            assert(history.value(time) == old_history.value(time));
        }
        assert(old.covers(history));
        old
    } else {
        assert forall|time: nat| #[trigger] history.contains_timestamp(time) implies time <= at by {
            if time != at {
                assert(old_history.contains_timestamp(time));
            }
        }
        assert forall|time: nat| #[trigger] history.contains_timestamp(time)
            && time < at && history.value(time) != 0 implies history.contains_timestamp(time + 1) by {
            if time != old.last {
                assert(old_history.contains_timestamp(time));
                assert(old_history.value(time) == history.value(time));
                assert(old_history.contains_timestamp(time + 1));
            }
        }
        let first = if next == 0 && value != 0 { at } else { old.first };
        assert forall|time: nat| first <= time <= at implies
            (#[trigger] history.value(time) == 0 <==> next == 0) by {
            if time != at {
                assert(old_history.contains_timestamp(time));
                assert(old_history.value(time) == history.value(time));
            }
        }
        assert forall|time: nat| first <= time <= at implies #[trigger] history.contains_timestamp(time) by {
            if time != at {
                assert(old_history.contains_timestamp(time));
            }
        }
        let new = RefRegion { first, last: at };
        assert(new.covers(history));
        new
    }
}

} // verus!
