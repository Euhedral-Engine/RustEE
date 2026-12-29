// verus: proven
//! Same-word samples keep the last published mark. Each changed
//! selector has a strictly higher count of physical changes.

use super::selectors::{self, Edits, History, changes};
use crate::pool::banked_lifo::cohort_admission::proof::verus::system::outstanding;
use crate::pool::banked_lifo::fast::FastHead;
use crate::pool::banked_lifo::tagged::TaggedHead;
use crate::pool::banked_lifo::trusted::gate_model::{BankSwitch, HeadLoss, SwitchAttempt};
use crate::pool::banked_lifo::trusted::slot_actors::{
    GateCursor, GateGrant, SlotActorCatalog, TransferCounts,
};
use crate::pool::banked_lifo::trusted::tags::LatestSample;
use crate::pool::banked_lifo::trusted::tags::MarkObservation;
use crate::pool::banked_lifo::trusted::tags::{self, HeadMark, TagHistory};
use crate::pool::trusted::history::{contiguous, last_of};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history, store_insert_history};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_view_history;

/// Both words and the actor catalog read under one head guard.
/// Counts cover the complete histories through this observation.
pub ghost struct HeadChanges {
    pub selector: AtomicPointsTo<u64>,
    pub first: nat,
    pub root: AtomicPointsTo<u64>,
    pub initial: nat,
    pub catalog: InstanceId,
    pub ordinal: nat,
    pub transfers: nat,
    pub retries: (nat, nat, nat),
    pub invocation: nat,
    pub calls: TransferCounts,
}

impl HeadChanges {
    /// Positions are physical store timestamps. A same-word RMW
    /// still has a timestamp but contributes no value change.
    pub open spec fn changed(point: AtomicPointsTo<u64>, first: nat) -> Set<nat> {
        let history = point.hist();
        Set::<nat>::range(first + 1, last_of(point, first) + 1)
            .filter(|at: nat| history.value((at-1) as nat) != history.value(at))
    }

    pub open spec fn edits(self) -> nat {
        Self::changed(self.selector, self.first).len()
    }

    pub open spec fn root_edits(self) -> nat {
        Self::changed(self.root, self.initial).len()
    }

    pub open spec fn charged(self, capacity: nat) -> bool {
        &&& contiguous(self.selector.hist(), self.first, last_of(self.selector, self.first))
        &&& contiguous(self.root.hist(), self.initial, last_of(self.root, self.initial))
        &&& self.calls.bounded() && self.calls.unfinished > 0 && self.invocation < self.calls.entered
        &&& self.calls.startup <= capacity
        &&& self.transfers <= self.calls.published + self.calls.withdrawn
        &&& self.edits() <= 2 * self.transfers + 1
        &&& self.retries.0 + self.retries.1 <= self.retries.2
        &&& 0 < self.retries.2 <= self.edits()
        &&& self.root_edits() <= capacity + 1 + 2 * self.transfers
    }

    /// An unlimited number of head changes cannot be explained by
    /// keeping a bounded number of callers in flight.
    pub proof fn force_returns(self, capacity: nat, width: nat, limit: nat)
        requires self.charged(capacity), self.calls.unfinished <= width,
        ensures self.edits() + self.root_edits() > capacity + 2 + 8 * (self.calls.startup + width + limit)
            ==> self.calls.returned > limit,
            self.edits() + self.root_edits() > 9 * capacity + 2 + 8 * (width + limit)
                ==> self.calls.returned > limit,
    {}
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn rank(mark: HeadMark) -> nat {
    if mark.publication.is_none() {
        0
    } else {
        let (first, _, after, _, _, _) = mark.publication.unwrap();
        changes(after.hist(), first, mark.revision).len()
    }
}

/// A publication contains at least its own physical change.
pub(in crate::pool::banked_lifo) proof fn positive(mark: HeadMark, loc: CellId)
    requires selectors::authentic(mark, loc), mark.publication.is_some(),
    ensures rank(mark) > 0,
{
    reveal(selectors::authentic);
    reveal(rank);
    let (first, before, after, step, _, _) = mark.publication.unwrap();
    let at = step.load_timestamp;
    assert(before.hist().contains_timestamp(at));
    assert(after.hist().value(at) == before.hist().value(at));
    assert(after.hist().value(at+1) == mark.word);
    let events = changes(after.hist(), first, mark.revision);
    assert(events.contains(mark.revision));
    assert(events.len() > 0);
}

pub(in crate::pool::banked_lifo) open spec fn follows(first: HeadMark, second: HeadMark) -> bool {
    first == second || rank(first) < rank(second)
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn ranked(
    log: TagHistory, h: History, first: nat, last: nat,
) -> bool {
    &&& rank(log.marks[last]) == changes(h, first, last).len()
    &&& forall|i: nat, j: nat| #[trigger] log.marks.dom().contains(i)
        && #[trigger] log.marks.dom().contains(j) && i <= j ==> follows(log.marks[i], log.marks[j])
}

pub(in crate::pool::banked_lifo) proof fn initial(log: TagHistory, h: History, first: nat)
    requires log.marks.dom() == set![first], log.marks[first].publication.is_none(),
    ensures ranked(log, h, first, first), rank(log.marks[first]) == 0,
{
    reveal(ranked);
    reveal(rank);
    assert(changes(h, first, first) =~= Set::empty());
}

pub(in crate::pool::banked_lifo) proof fn extend_history(
    prior: AtomicPointsTo<u64>, next: AtomicPointsTo<u64>, first: nat, last: nat,
)
    requires
        contiguous(prior.hist(), first, last),
        store_insert_history(prior, next, next.hist().value(last + 1), last + 1, next.hist().thread_view(last + 1)),
    ensures
        changes(next.hist(), first, last+1).len() == changes(prior.hist(), first, last).len()
            + if prior.hist().value(last) != next.hist().value(last+1) { 1nat } else { 0nat },
{
    let old = changes(prior.hist(), first, last);
    let new = changes(next.hist(), first, last + 1);
    assert forall|at: nat| first <= at <= last implies prior.hist().value(at) == next.hist().value(at) by {
        assert(prior.hist().contains_timestamp(at));
    }
    if prior.hist().value(last) != next.hist().value(last+1) {
        assert(!old.contains(last+1));
        assert(new =~= old.insert(last+1));
    } else {
        assert(new =~= old);
    }
}

pub(in crate::pool::banked_lifo) proof fn append(
    log: TagHistory, prior: AtomicPointsTo<u64>, next: AtomicPointsTo<u64>,
    first: nat, last: nat, mark: HeadMark, publish: bool,
)
    requires
        contiguous(prior.hist(), first, last), ranked(log, prior.hist(), first, last),
        log.marks.dom() == prior.hist().dom(),
        store_insert_history(prior, next, next.hist().value(last + 1), last + 1, next.hist().thread_view(last + 1)),
        publish == (prior.hist().value(last) != next.hist().value(last+1)),
        publish ==> mark.publication.is_some() && mark.publication.unwrap().0 == first
            && mark.publication.unwrap().2 == next && mark.revision == last+1,
        !publish ==> mark == log.marks[last],
    ensures
        ranked(tags::append(log, last+1, mark, publish), next.hist(), first, last+1),
        publish ==> rank(log.marks[last]) + 1 == rank(mark),
{
    reveal(ranked);
    extend_history(prior, next, first, last);
    if publish {
        assert(rank(mark) == changes(next.hist(), first, last+1).len()) by { reveal(rank); }
    }
    assert(follows(log.marks[last], mark));
    let future = tags::append(log, last+1, mark, publish);
    assert(log.marks.dom().contains(last)) by { assert(prior.hist().contains_timestamp(last)); }
    assert forall|i: nat, j: nat| #[trigger] future.marks.dom().contains(i)
        && #[trigger] future.marks.dom().contains(j) && i <= j implies follows(future.marks[i], future.marks[j]) by {
        if j != last + 1 {
            assert(log.marks.dom().contains(j));
            assert(prior.hist().contains_timestamp(j));
            assert(log.marks.dom().contains(i));
        } else if i != last + 1 {
            assert(log.marks.dom().contains(i));
            assert(follows(log.marks[i], log.marks[last]));
        }
    }
}

pub(in crate::pool::banked_lifo) proof fn compare(
    log: TagHistory, h: History, first: nat, last: nat, i: nat, j: nat,
)
    requires ranked(log, h, first, last),
        log.marks.dom().contains(i), log.marks.dom().contains(j), i <= j,
    ensures follows(log.marks[i], log.marks[j]),
{
    reveal(ranked);
}

pub(in crate::pool::banked_lifo) open spec fn missing(
    head: (CellId, InstanceId), mark: HeadMark, rows: Edits, at: nat,
) -> bool {
    let (first, _, after, _, _, _) = mark.publication.unwrap();
    mark.publication.is_some() && selectors::omitted(after.hist(), head, first, mark.revision, rows, at)
}

/// Count all changes since construction, including any changes
/// before the call began. No row is needed for a sample or a helper.
pub(in crate::pool::banked_lifo) proof fn account(
    head: (CellId, InstanceId), mark: HeadMark, rows: Edits,
    owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
) -> (outside: Option<nat>)
    requires
        selectors::authentic(mark, head.0),
        outstanding(owners, returned, width), rows.len() == owners.len(),
    ensures
        outside.is_some() == (exists|at: nat| #[trigger] missing(head, mark, rows, at)),
        outside.is_some() ==> missing(head, mark, rows, outside.unwrap()),
        rank(mark) <= 2 * (width + returned.len()) + 1 || outside.is_some(),
{
    reveal(rank);
    reveal(selectors::authentic);
    if mark.publication.is_some() {
        let (first, _, after, _, _, _) = mark.publication.unwrap();
        let h = after.hist();
        reveal(selectors::physical);
        let gap = selectors::turnover(h, head, first, mark.revision, first, mark.revision, rows, owners, returned, width);
        if gap.is_some() {
            assert(missing(head, mark, rows, gap.unwrap()));
        } else {
            assert forall|at: nat| !(#[trigger] missing(head, mark, rows, at)) by {
                assert(!selectors::omitted(h, head, first, mark.revision, rows, at));
            }
        }
        gap
    } else {
        None
    }
}

pub(in crate::pool::banked_lifo) open spec fn issued(rows: Edits, owners: Seq<nat>, returned: Map<nat, nat>, width: nat) -> bool {
    rows.len() == owners.len() && outstanding(owners, returned, width)
}

/// A prefix need not return. A suspended caller can retain one slot,
/// but cannot grant another invocation the same slot before its return.
#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn bounded(
    head: (CellId, InstanceId), mark: HeadMark, used: nat,
) -> bool {
    forall|rows: Edits, owners: Seq<nat>, returned: Map<nat, nat>, width: nat|
        #[trigger] issued(rows, owners, returned, width) ==> used <= 2 * (width + returned.len()) + 1
            || exists|at: nat| #[trigger] missing(head, mark, rows, at)
}

pub(in crate::pool::banked_lifo) proof fn pending(
    head: (CellId, InstanceId), mark: HeadMark, used: nat,
)
    requires selectors::authentic(mark, head.0), used <= rank(mark),
    ensures bounded(head, mark, used),
{
    reveal(bounded);
    assert forall|rows: Edits, owners: Seq<nat>, returned: Map<nat, nat>, width: nat|
        #[trigger] issued(rows, owners, returned, width) implies used <= 2 * (width + returned.len()) + 1
            || exists|at: nat| #[trigger] missing(head, mark, rows, at) by {
        account(head, mark, rows, owners, returned, width);
    }
}

impl FastHead {
    pub(in crate::pool::banked_lifo) open spec fn switched(
        self, from: MarkObservation, attempt: BankSwitch, view: ThreadView,
    ) -> bool {
        let stamp = attempt.reached.unwrap();
        let (time, mark) = stamp.element();
        &&& attempt.reached.is_some()
        &&& self.tagged.selected(mark.word, stamp, view)
        &&& selectors::authentic(mark, self.tagged.loc())
        &&& rank(from.element().1) < rank(mark)
        &&& attempt.won.is_some() ==> stamp == attempt.won.unwrap().published
        &&& attempt.lost.is_some() ==> {
            let loss = attempt.lost.unwrap();
            time == loss.event.load_timestamp && mark.word == loss.actual
        }
    }
}

pub(in crate::pool::banked_lifo) type Switches = Seq<SwitchAttempt>;
pub(in crate::pool::banked_lifo) type Miss = (MarkObservation, MarkObservation, Option<HeadLoss>, Option<(LatestSample, ThreadView, ThreadView)>);
pub(in crate::pool::banked_lifo) type Trace = (Switches, Seq<Miss>);

/// Keep the selector operations separate from the route assembled by
/// each caller. A completed inner loop must extend this exact prefix.
pub(in crate::pool::banked_lifo) tracked struct Counter {
    pub(in crate::pool::banked_lifo) tracked cursor: Option<GateCursor>,
    pub ghost switches: Switches,
    pub ghost misses: Seq<Miss>,
}

impl Counter {
    pub(in crate::pool::banked_lifo) closed spec fn visits(self) -> nat {
        self.cursor.unwrap().value()
    }

    pub(in crate::pool::banked_lifo) closed spec fn source(self) -> Option<InstanceId> {
        if self.cursor.is_some() { Some(self.cursor.unwrap().instance_id()) } else { None }
    }

    pub(in crate::pool::banked_lifo) proof fn new(tracked cursor: GateCursor) -> (tracked out: Self)
        ensures
            out.switches.len() == 0, out.misses.len() == 0, out.visits() == cursor.value(),
            out.source() == Some(cursor.instance_id()),
    {
        Counter { cursor: Some(cursor), switches: Seq::empty(), misses: Seq::empty() }
    }

    pub(in crate::pool::banked_lifo) proof fn enter(
        tracked &mut self, tracked head: &TaggedHead, tracked mark: &MarkObservation,
        tracked credit: vstd::invariant::OpenInvariantCredit,
    ) -> (tracked pair: (GateGrant, SlotActorCatalog))
        requires old(self).source() == Some(head.actor_registration().0), old(self).visits() <= rank(mark.element().1),
            head.wf(), mark.instance_id() == head.history_id(),
        ensures
            final(self).source() == Some(head.actor_registration().0), final(self).visits() == old(self).visits() + 1,
            final(self).switches == old(self).switches, final(self).misses == old(self).misses,
            pair.0.count() == 2, pair.0.instance_id() == head.actor_registration().0,
            pair.1.id() == head.actor_registration().0, pair.1.capacity() == head.capacity(),
        opens_invariants [head.namespace()]
    {
        let tracked (cursor, grant, catalog, Ghost(read)) = head.passage(mark, self.cursor.tracked_take(), credit);
        assert(cursor.value() <= 4 * (head.capacity() as nat + read.entered) + 2);
        self.cursor = Some(cursor);
        (grant, catalog)
    }


    pub(in crate::pool::banked_lifo) proof fn helped(
        tracked &mut self, from: u64, direct: bool, invoked: ThreadView, returned: ThreadView, switch: BankSwitch,
    )
        ensures
            final(self).visits() == old(self).visits(),
            final(self).source() == old(self).source(),
            final(self).switches == old(self).switches.push(SwitchAttempt { from, direct, invoked, returned, switch }),
            final(self).misses == old(self).misses,
    {
        self.switches = self.switches.push(SwitchAttempt { from, direct, invoked, returned, switch });
    }

    pub(in crate::pool::banked_lifo) proof fn missed(
        tracked &mut self, prior: MarkObservation, reached: MarkObservation, loss: Option<HeadLoss>,
        sample: Option<(LatestSample, ThreadView, ThreadView)>,
    )
        ensures
            final(self).switches == old(self).switches,
            final(self).visits() == old(self).visits(),
            final(self).source() == old(self).source(),
            final(self).misses == old(self).misses.push((prior, reached, loss, sample)),
    {
        self.misses = self.misses.push((prior, reached, loss, sample));
    }
}

pub(in crate::pool::banked_lifo) open spec fn work(trace: Trace) -> nat {
    trace.0.len() + trace.1.len()
}

pub(in crate::pool::banked_lifo) open spec fn floor(current: Option<MarkObservation>) -> nat {
    if current.is_none() { 0 } else { rank(current.unwrap().element().1) }
}

impl FastHead {
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn mismatch(self, event: Miss) -> bool {
        let (prior, reached, loss, probe) = event;
        let old = prior.element();
        let new = reached.element();
        let loc = self.tagged.loc();
        let history = self.tagged.history_id();
        &&& prior.instance_id() == history && reached.instance_id() == history
        &&& selectors::authentic(new.1, loc) && selectors::authentic(old.1, loc)
        &&& rank(old.1) < rank(new.1) && old.1.word != new.1.word && old.0 < new.0
        &&& loss.is_some() != probe.is_some()
        &&& loss.is_some() ==> loss.unwrap().observed(loc, (old.0, old.1.word), (new.0, new.1.word))
        &&& probe.is_some() ==> {
            let (sample, before, after) = probe.unwrap();
            &&& sample.stamp == reached
            &&& sample.witnessed(loc, history, new.1.word, before, after)
            &&& old.0 < sample.update.load_timestamp
        }
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn path(
        self, route: Trace, invoked: ThreadView, returned: ThreadView, ceiling: nat,
    ) -> bool {
        &&& self.switches(route.0, invoked, returned)
        &&& work(route) <= ceiling
        &&& forall|i: int| 0 <= i < route.1.len() ==> {
            let event = #[trigger] route.1[i];
            &&& self.mismatch(event)
            &&& rank(event.1.element().1) <= ceiling
            &&& i > 0 ==> rank(route.1[i-1].1.element().1) <= rank(event.0.element().1)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn prefix_work(
        self, route: Trace, invoked: ThreadView, returned: ThreadView, ceiling: nat,
    )
        requires self.path(route, invoked, returned, ceiling),
        ensures route.0.len() + route.1.len() <= ceiling,
    {
        reveal(FastHead::path);
    }

    pub(in crate::pool::banked_lifo) proof fn begin(self, invoked: ThreadView) -> (out: Trace)
        ensures self.path(out, invoked, invoked, 0), out.0.len() == 0, out.1.len() == 0,
    {
        reveal(FastHead::path);
        (Seq::empty(), Seq::empty())
    }

    pub(in crate::pool::banked_lifo) proof fn visit(
        self, route: Trace, switches: Switches, invoked: ThreadView, entered: ThreadView,
        returned: ThreadView, prior: nat, stamp: MarkObservation,
    ) -> (out: Trace)
        requires
            self.path(route, invoked, entered, prior), self.switches(switches, entered, returned),
            entered.contains(invoked), returned.contains(entered),
            prior + switches.len() <= rank(stamp.element().1),
        ensures
            out == (route.0 + switches, route.1),
            self.path(out, invoked, returned, rank(stamp.element().1)),
    {
        reveal(FastHead::path);
        self.append_switches(route.0, switches, invoked, entered, returned);
        (route.0 + switches, route.1)
    }

    pub(in crate::pool::banked_lifo) proof fn finish_path(
        self, route: Trace, invoked: ThreadView, entered: ThreadView,
        returned: ThreadView, prior: HeadMark, last: HeadMark,
    )
        requires self.path(route, invoked, entered, rank(prior)),
            entered.contains(invoked), returned.contains(entered), follows(prior, last),
        ensures self.path(route, invoked, returned, rank(last)),
    {
        reveal(FastHead::path);
        self.append_switches(route.0, Seq::empty(), invoked, entered, returned);
        assert(route.0 + Seq::empty() =~= route.0);
    }

    pub(in crate::pool::banked_lifo) proof fn retry_path(
        self, trace: Trace, invoked: ThreadView, entered: ThreadView, returned: ThreadView, event: Miss,
    ) -> (out: Trace)
        requires
            self.path(trace, invoked, entered, rank(event.0.element().1)),
            entered.contains(invoked), returned.contains(entered), self.mismatch(event),
        ensures
            out == (trace.0, trace.1.push(event)),
            self.path(out, invoked, returned, rank(event.1.element().1)),
    {
        reveal(FastHead::path);
        reveal(FastHead::mismatch);
        self.finish_path(trace, invoked, entered, returned, event.0.element().1, event.1.element().1);
        let next = trace.1.push(event);
        assert forall|i: int| 0 <= i < next.len() implies {
            let current = #[trigger] next[i];
            &&& self.mismatch(current)
            &&& rank(current.1.element().1) <= rank(event.1.element().1)
            &&& i > 0 ==> rank(next[i-1].1.element().1) <= rank(current.0.element().1)
        } by {
            if i < trace.1.len() { assert(next[i] == trace.1[i]); }
            if i > 0 { assert(next[i-1] == trace.1[i-1]); }
        }
        (trace.0, next)
    }
}

} // verus!
