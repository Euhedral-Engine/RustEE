// verus: proven
//! Account for positive count changes, including retired and reused record generations.

use crate::pool::banked_lifo::BankedLifo;
use crate::pool::banked_lifo::banks::intervals;
use crate::pool::banked_lifo::cohort_admission::proof::verus::system::bound_positions;
use crate::pool::banked_lifo::cohort_push::{PushAttempt, PushHistory};
use crate::pool::banked_lifo::references::ReferenceCount;
use crate::pool::banked_lifo::trusted::refs_history::{
    PinHistory, PinUpdate, RawRecordPin, RefRegion,
};
use crate::pool::banked_lifo::trusted::refs_model::{RecordPublication, RootPublication};
use crate::pool::banked_lifo::trusted::root_records::CohortPin;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, group_view_history, update_success,
};
use vstd::prelude::*;
use vstd::tokens::InstanceId;

pub(in crate::pool::banked_lifo) mod aggregate;

verus! {

broadcast use group_view_history;

type History = AtomicHistory<u64>;
pub(in crate::pool::banked_lifo) type Publication = ((InstanceId, nat), RecordPublication);
pub(in crate::pool::banked_lifo) type Trial = (Option<Publication>, Option<PinUpdate>);
pub(in crate::pool::banked_lifo) type Trials = Seq<Trial>;

impl<'a> PushAttempt<'a> {
    pub(in crate::pool::banked_lifo) open spec fn record_pin(self) -> Option<RawRecordPin<'a>> {
        if self.pin.is_some() { self.pin.unwrap().raw } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn row(self) -> TrialRow {
        (self.trial().0, observation(self.pair.1, self.record_pin()))
    }

    pub(in crate::pool::banked_lifo) proof fn check_row(
        self, stack: &BankedLifo, head: &crate::pool::banked_lifo::LifoHead, slot: u32,
        prior: crate::pool::banked_lifo::dispatch::SlotCustody,
        before: euhedral_weak_memory::thread_view::ThreadView,
        after: euhedral_weak_memory::thread_view::ThreadView, accepted: bool,
    )
        requires self.witnessed(stack, head, slot, prior, before, after, accepted),
        ensures recorded(stack, self.row().1),
    {
        reveal(CohortPin::push_validation);
        let item = snapshot(stack, self.pair.1, self.record_pin(), self.sampled);
        assert(item == self.row().1);
    }

    /// A failed installation still published the candidate count. Its
    /// decrement identifies that exact birth even after the record is reused.
    pub(in crate::pool::banked_lifo) open spec fn trial(self) -> Trial {
        let settlement = if self.first.is_some() { self.first.unwrap().settlement }
            else if self.extension.is_some() { self.extension.unwrap().settlement }
            else { None };
        let birth = if settlement.is_none() { None } else {
            let result = settlement.unwrap();
            if result.release.is_some() {
                Some(result.release.unwrap().0.subject)
            } else {
                let installed = result.comparison.roots.unwrap().1.value();
                Some((installed.identity.unwrap(), installed.publication.unwrap()))
            }
        };
        (birth, increment(self.record_pin()))
    }
}

pub(in crate::pool::banked_lifo) open spec fn increment(pin: Option<RawRecordPin>) -> Option<PinUpdate> {
    if pin.is_some() && pin.unwrap().units.is_some() { Some(pin.unwrap().terminal) } else { None }
}

pub(in crate::pool::banked_lifo) open spec fn pending(history: PushHistory) -> Seq<TrialRow> {
    Seq::new(history.len(), |i: int| history[i].2.row())
}

/// Keep the physical record index with the comparisons. Its
/// validation may have failed and released the pin before return.
/// A pending comparison has no terminal outcome. A completed one
/// reports whether it took a reference or confirmed a zero.
pub(in crate::pool::banked_lifo) type Snapshot = (usize, PinHistory, PinUpdate, nat, Option<bool>, Option<Publication>);
pub(in crate::pool::banked_lifo) type TrialRow = (Option<Publication>, Option<Snapshot>);

pub(in crate::pool::banked_lifo) open spec fn recorded(stack: &BankedLifo, item: Option<Snapshot>) -> bool {
    item.is_some() ==> confirms(stack, item.unwrap())
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn confirms(stack: &BankedLifo, snap: Snapshot) -> bool {
    let (id, history, terminal, failures, positive, origin) = snap;
    let count = stack.records@[id as int].ref_count();
    &&& stack.record_at(id)
    &&& terminal.before.loc() == count.loc()
    &&& origin.is_some() == (positive == Some(true))
    &&& origin.is_some() ==> generation(count, terminal, origin.unwrap())
    &&& positive.is_none() ==> failures > 0 && history.losses.last() == terminal
    &&& positive == Some(false) ==> terminal.sampled(count.loc(), 0)
    &&& positive == Some(true) ==> pays(count, terminal.after.hist(), terminal.event.load_timestamp+1,
        false, seq![(None, Some(terminal))], 0)
    &&& history.valid(count.history_id(), count.loc())
    &&& history.counted(terminal.before.hist())
    &&& history.funded(count.slot_catalog().1)
    &&& history.windows.len() == failures
}

/// The positive region cannot start after this pin or cross a zero.
/// Its first message belongs to this generation of this physical count.
#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn generation(
    count: &ReferenceCount, step: PinUpdate, source: Publication,
) -> bool {
    let ((instance, birth), publication) = source;
    let history = step.before.hist();
    let at = step.event.load_timestamp;
    &&& instance == count.id() && publication.binding.key == count.key()
    &&& publication.binding.key.refs == (count.loc(), instance)
    &&& step.before.loc() == count.loc() && step.after.loc() == count.loc()
    &&& (RefRegion { first: birth, last: at }).covers(history)
    &&& history.value(at) > 0
    &&& history.contains_timestamp(birth) && history.thread_view(birth) == publication.view
    &&& step.after.hist().contains_timestamp(birth) && step.after.hist().thread_view(birth) == publication.view
    &&& step.returned.contains(publication.view)
}

/// The row of an operation paused immediately after a failed pin CAS.
/// It contains no credit for a later pin or proposal store.
pub(in crate::pool::banked_lifo) proof fn interrupted(
    stack: &BankedLifo, id: usize, history: PinHistory, step: PinUpdate, failures: nat,
) -> (row: TrialRow)
    requires
        stack.record_at(id),
        ({
            let count = stack.records@[id as int].ref_count();
            &&& history.valid(count.history_id(), count.loc())
            &&& history.counted(step.before.hist())
            &&& history.funded(count.slot_catalog().1)
            &&& history.windows.len() == failures && failures > 0
            &&& history.losses.last() == step
        }),
    ensures
        row == (None, Some((id, history, step, failures, None, None))),
        recorded(stack, row.1),
        pop_losses(seq![row], 0) == failures,
        pop_trials(seq![row])[0] == (None, None),
{
    reveal(confirms);
    reveal(PinHistory::valid);
    let i = (failures - 1) as nat;
    assert(history.observations.dom().contains(i));
    let (before, after) = history.observations[i];
    assert(step.failed(before, after, stack.records@[id as int].ref_count().loc()));
    (None, Some((id, history, step, failures, None, None)))
}

pub(in crate::pool::banked_lifo) open spec fn origin(pin: RawRecordPin) -> Option<Publication> {
    if pin.units.is_none() { None } else {
        let units = pin.units.unwrap();
        Some(((units.publication.instance_id(), units.birth), units.publication.value()))
    }
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn observation(id: usize, pin: Option<RawRecordPin>) -> Option<Snapshot> {
    if pin.is_none() { None } else {
        let raw = pin.unwrap();
        Some((id, raw.history, raw.terminal, raw.failures, Some(raw.units.is_some()), origin(raw)))
    }
}

pub(in crate::pool::banked_lifo) proof fn snapshot(
    stack: &BankedLifo, id: usize, pin: Option<RawRecordPin>,
    invoked: euhedral_weak_memory::thread_view::ThreadView,
) -> (item: Option<Snapshot>)
    requires pin.is_some() ==> {
        let raw = pin.unwrap();
        &&& stack.record_at(id)
        &&& raw.witnessed(stack.records@[id as int].ref_count(), invoked, raw.terminal.returned)
    },
    ensures
        recorded(stack, item), item == observation(id, pin), item.is_some() == pin.is_some(),
        item.is_some() ==> item.unwrap() ==
            (id, pin.unwrap().history, pin.unwrap().terminal, pin.unwrap().failures, Some(pin.unwrap().units.is_some()), origin(pin.unwrap())),
{
    reveal(confirms);
    reveal(observation);
    if pin.is_some() {
        let raw = pin.unwrap();
        if raw.units.is_some() { incremented(raw, invoked); }
        Some((id, raw.history, raw.terminal, raw.failures, Some(raw.units.is_some()), origin(raw)))
    } else { None }
}

pub(in crate::pool::banked_lifo) open spec fn records(stack: &BankedLifo, rows: Seq<TrialRow>) -> bool {
    rows.len() == 0 || all_records(stack, rows)
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn all_records(stack: &BankedLifo, rows: Seq<TrialRow>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> recorded(stack, (#[trigger] rows[i]).1)
}

pub(in crate::pool::banked_lifo) proof fn append_pending(
    stack: &BankedLifo, rows: Seq<TrialRow>, item: TrialRow,
)
    requires records(stack, rows), recorded(stack, item.1),
    ensures records(stack, rows.push(item)),
{
    reveal(all_records);
    assert forall|i: int| 0 <= i < rows.push(item).len() implies recorded(stack, (#[trigger] rows.push(item)[i]).1) by {
        if i < rows.len() { assert(rows.push(item)[i] == rows[i]); }
    }
}

/// The pin and proposal operations fill the pending row at their
/// physical source. A retry may only report that same pair.
pub(in crate::pool::banked_lifo) tracked struct PopJournal {
    pub ghost rows: Seq<TrialRow>,
    pub ghost pending: TrialRow,
}

impl PopJournal {
    pub(in crate::pool::banked_lifo) open spec fn matches(self, stack: &BankedLifo, rows: Seq<TrialRow>) -> bool {
        self.rows == rows && records(stack, rows) && self.pending == (None, None)
    }

    pub(in crate::pool::banked_lifo) proof fn new(stack: &BankedLifo) -> (tracked out: Self)
        ensures out.matches(stack, Seq::empty()),
    {
        reveal(all_records);
        PopJournal { rows: Seq::empty(), pending: (None, None) }
    }

    pub(in crate::pool::banked_lifo) proof fn pinned(
        tracked &mut self, id: usize, raw: RawRecordPin,
    )
        requires old(self).pending.1.is_none(),
        ensures
            final(self).rows == old(self).rows,
            final(self).pending == (old(self).pending.0, observation(id, Some(raw))),
    {
        self.pending = (self.pending.0, observation(id, Some(raw)));
    }

    pub(in crate::pool::banked_lifo) proof fn published(
        tracked &mut self, proposal: Publication,
    )
        requires old(self).pending.0.is_none(),
        ensures
            final(self).rows == old(self).rows,
            final(self).pending == (Some(proposal), old(self).pending.1),
    {
        self.pending = (Some(proposal), self.pending.1);
    }

    pub(in crate::pool::banked_lifo) proof fn append(tracked &mut self, stack: &BankedLifo, item: TrialRow)
        requires records(stack, old(self).rows), recorded(stack, item.1), item == old(self).pending,
        ensures final(self).matches(stack, old(self).rows.push(item)),
            final(self).rows.len() > 0, final(self).rows.last() == item,
    {
        append_pending(stack, self.rows, item);
        self.rows = self.rows.push(item);
        self.pending = (None, None);
    }

    pub(in crate::pool::banked_lifo) proof fn report(self, stack: &BankedLifo, rows: Seq<TrialRow>) -> (items: Seq<TrialRow>)
        requires self.matches(stack, rows),
        ensures items == self.rows, items == rows, records(stack, items),
    {
        rows
    }
}

pub(in crate::pool::banked_lifo) open spec fn pop_trials(rows: Seq<TrialRow>) -> Trials {
    Seq::new(rows.len(), |i: int| {
        let (birth, item) = rows[i];
        let pin = if item.is_some() && item.unwrap().4 == Some(true) { Some(item.unwrap().2) } else { None };
        (birth, pin)
    })
}

pub(in crate::pool::banked_lifo) open spec fn pop_losses(rows: Seq<TrialRow>, index: nat) -> nat {
    let item = rows[index as int].1;
    if index < rows.len() && item.is_some() { item.unwrap().3 } else { 0 }
}

pub(in crate::pool::banked_lifo) open spec fn pop_payment(
    rows: Seq<TrialRow>, index: nat,
) -> Option<crate::pool::banked_lifo::trusted::slot_actors::TransferCounts> {
    let item = rows[index as int].1;
    if index < rows.len() && item.is_some() { item.unwrap().1.payment } else { None }
}

pub(in crate::pool::banked_lifo) open spec fn pop_outside(
    stack: &BankedLifo, rows: Seq<TrialRow>, index: nat, event: (bool, nat),
) -> bool {
    let item = rows[index as int].1;
    let (id, _, step, _, _, _) = item.unwrap();
    &&& index < rows.len() && item.is_some()
    &&& omitted(stack.records@[id as int].ref_count(), step.before.hist(), pop_trials(rows), event)
}

pub(in crate::pool::banked_lifo) proof fn pop_limit(
    stack: &BankedLifo, rows: Seq<TrialRow>, index: nat,
) -> (outside: Option<(bool, nat)>)
    requires records(stack, rows),
    ensures
        outside.is_some() == (exists|e: (bool, nat)| #[trigger] pop_outside(stack, rows, index, e)),
        outside.is_some() ==> pop_outside(stack, rows, index, outside.unwrap()),
        crate::pool::banked_lifo::trusted::slot_actors::TransferCounts::funds_pin(
            pop_payment(rows, index), stack.capacity(), pop_losses(rows, index)),
        pop_losses(rows, index) <= (stack.capacity() + 3) * rows.len() || outside.is_some(),
        index >= rows.len() ==> pop_losses(rows, index) == 0 && outside.is_none(),
{
    reveal(PinHistory::funded);
    reveal(confirms);
    reveal(all_records);
    let item = rows[index as int].1;
    if index >= rows.len() || item.is_none() {
        assert forall|e: (bool, nat)| !(#[trigger] pop_outside(stack, rows, index, e)) by {}
        return None;
    }
    let (id, history, step, losses, _, _) = item.unwrap();
    assert(recorded(stack, item));
    stack.project_record_at(id);
    let count = stack.records@[id as int].ref_count();
    let h = step.before.hist();
    reveal(PinHistory::counted);
    reveal(PinHistory::valid);
    let event = total(count, h, pop_trials(rows));
    if event.is_some() {
        assert(pop_outside(stack, rows, index, event.unwrap()));
    } else {
        assert forall|e: (bool, nat)| !(#[trigger] pop_outside(stack, rows, index, e)) by {
            assert(!omitted(count, h, pop_trials(rows), e));
        }
        assert(losses <= (stack.capacity() + 3) * rows.len());
    }
    event
}

/// A missing timestamp contributes no live references. Positive
/// counts must be followed by a real successor before a later count.
pub(in crate::pool::banked_lifo) open spec fn weight(h: History, t: nat) -> nat {
    if h.contains_timestamp(t) { h.value(t) as nat } else { 0 }
}

pub(in crate::pool::banked_lifo) open spec fn previous(h: History, t: nat) -> nat {
    if t == 0 { 0 } else { weight(h, (t-1) as nat) }
}

pub(in crate::pool::banked_lifo) open spec fn growth(h: History, end: nat, birth: bool) -> Set<nat> {
    Set::<nat>::range(0, end + 1).filter(|t: nat| {
        &&& weight(h, t) > previous(h, t)
        &&& (previous(h, t) == 0) == birth
    })
}

spec fn small(h: History, at: nat, capacity: nat) -> bool {
    if previous(h, at) == 0 {
        weight(h, at) <= capacity + 1
    } else {
        weight(h, at) <= previous(h, at) + 1
    }
}

/// Every charged decrease pays for itself out of the prior count.
/// A positive pin pays for its own increment and a future decrease.
proof fn balance(h: History, end: nat, capacity: nat)
    requires forall|i: nat| i <= end ==> #[trigger] small(h, i, capacity),
    ensures intervals::changes(h, 0, end, true).len() + weight(h, end)
        <= (capacity + 1) * growth(h, end, true).len() + 2 * growth(h, end, false).len(),
    decreases end,
{
    let edits = intervals::changes(h, 0, end, true);
    let births = growth(h, end, true);
    let pins = growth(h, end, false);
    assert(small(h, end, capacity));
    if end == 0 {
        assert(edits =~= Set::<nat>::empty());
        assert(pins =~= Set::<nat>::empty());
        if weight(h, end) > 0 {
            assert(births =~= set![0nat]);
            assert((capacity + 1) * births.len() == capacity + 1)
                by (nonlinear_arith) requires births.len() == 1;
        }
        else { assert(births =~= Set::<nat>::empty()); }
    } else {
        let prior = (end-1) as nat;
        balance(h, prior, capacity);
        let earlier = intervals::changes(h, 0, prior, true);
        let started = growth(h, prior, true);
        let acquired = growth(h, prior, false);
        assert(!earlier.contains(end) && !started.contains(end) && !acquired.contains(end));
        if edits.contains(end) { assert(edits =~= earlier.insert(end)); }
        else { assert(edits =~= earlier); }
        if births.contains(end) {
            assert(births =~= started.insert(end));
            assert((capacity + 1) * births.len() == (capacity + 1) * started.len() + capacity + 1)
                by (nonlinear_arith) requires births.len() == started.len() + 1;
        } else {
            assert(births =~= started);
        }
        if pins.contains(end) { assert(pins =~= acquired.insert(end)); }
        else { assert(pins =~= acquired); }
        if weight(h, end) > weight(h, prior) {
            if weight(h, prior) == 0 {
                assert(births.contains(end));
                assert(!edits.contains(end));
            } else {
                assert(pins.contains(end));
            }
        }
        if weight(h, end) == weight(h, prior) {
            assert(!edits.contains(end));
        }
        assert(edits.len() + weight(h, end)
            <= (capacity + 1) * births.len() + 2 * pins.len());
    }
}

pub(in crate::pool::banked_lifo) open spec fn pays(
    count: &ReferenceCount, h: History, at: nat, birth: bool, rows: Trials, i: nat,
) -> bool {
    &&& i < rows.len()
    &&& if birth {
        let source = rows[i as int].0.unwrap();
        &&& rows[i as int].0.is_some() && source.0.0 == count.id()
        &&& source.0.1 == at
        &&& source.1.binding.key == count.key()
        &&& h.get(at) == Some((h.value(at), source.1.view))
        &&& source.1.initial_references() == h.value(at)
        &&& h.value(at) <= count.slot_catalog().1 + 1
    } else {
        let step = rows[i as int].1.unwrap();
        let event = step.event;
        let prior = event.load_timestamp;
        &&& rows[i as int].1.is_some() && prior + 1 == at
        &&& step.before.loc() == count.loc() && step.after.loc() == count.loc()
        &&& event.success_order == Ordering::AcqRel && event.failure_order == Some(Ordering::Relaxed)
        &&& event.weak == Some(false) && h.value(prior) > 0 && h.value(at) == h.value(prior) + 1
        &&& h.get(prior) == Some((h.value(prior), event.load_message_view))
        &&& h.get(at) == Some((h.value(at), event.store_message_view))
        &&& update_success(step.before, step.after, step.entered, step.returned, h.value(prior),
            h.value(at), Ordering::AcqRel, event)
    }
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn issued(
    point: AtomicPointsTo<u64>, source: RecordPublication, birth: nat,
) -> bool {
    let h = point.hist();
    &&& point.loc() == source.binding.key.refs.0
    &&& h.is_max_timestamp(birth)
    &&& previous(h, birth) == 0
    &&& h.get(birth) == Some((h.value(birth), source.view))
    &&& h.value(birth) == source.initial_references() && h.value(birth) > 0
}

pub(in crate::pool::banked_lifo) proof fn seal_publication(point: AtomicPointsTo<u64>, root: RootPublication)
    requires
        point.loc() == root.value().binding.key.refs.0,
        point.hist().is_max_timestamp(root.key()),
        previous(point.hist(), root.key()) == 0,
        point.hist().get(root.key()) == Some((point.hist().value(root.key()), root.value().view)),
        point.hist().value(root.key()) == root.value().initial_references() && point.hist().value(root.key()) > 0,
    ensures issued(point, root.value(), root.key()),
{
    reveal(issued);
}

/// Match the physical Release store at the birth position with its
/// own proposal, even when other proposals used the same record later.
pub(in crate::pool::banked_lifo) open spec fn matched(
    stack: &BankedLifo, point: AtomicPointsTo<u64>, rows: Trials, i: nat,
) -> bool {
    let (key, source) = rows[i as int].0.unwrap();
    let id = source.binding.key.index;
    let count = stack.records@[id as int].ref_count();
    let h = point.hist();
    &&& i < rows.len() && rows[i as int].0.is_some()
    &&& stack.record_at(id)
    &&& point.loc() == count.loc() && h.is_max_timestamp(key.1)
    &&& growth(h, key.1, true).contains(key.1)
    &&& pays(count, h, key.1, true, rows, i)
    &&& !missing(count, h, key.1, true, key.1, rows)
}

pub(in crate::pool::banked_lifo) proof fn published(
    count: &ReferenceCount, h: History, source: RootPublication,
)
    requires
        source.instance_id() == count.id(), source.value().binding.key == count.key(),
        h.get(source.key()) == Some((h.value(source.key()), source.value().view)),
        source.value().initial_references() == h.value(source.key()),
        0 < h.value(source.key()) <= count.slot_catalog().1 + 1, previous(h, source.key()) == 0,
    ensures growth(h, source.key(), true).contains(source.key()),
        pays(count, h, source.key(), true,
        seq![(Some(((source.instance_id(), source.key()), source.value())), None)], 0),
{
}

pub(in crate::pool::banked_lifo) proof fn incremented(
    pin: RawRecordPin, invoked: euhedral_weak_memory::thread_view::ThreadView,
)
    requires pin.witnessed(pin.count, invoked, pin.terminal.returned), pin.units.is_some(),
    ensures ({
        let h = pin.terminal.after.hist();
        let at = pin.terminal.event.load_timestamp + 1;
        &&& generation(pin.count, pin.terminal, origin(pin).unwrap())
        &&& growth(h, at, false).contains(at)
        &&& pays(pin.count, h, at, false, seq![(None, increment(Some(pin)))], 0)
    }),
{
    let h = pin.terminal.after.hist();
    let at = pin.terminal.event.load_timestamp;
    assert(h.contains_timestamp(at));
    assert(h.contains_timestamp(at + 1));
    assert(h.get(at) == pin.terminal.before.hist().get(at));
    reveal(generation);
    let birth = pin.units.unwrap().birth;
    let before = pin.terminal.before.hist();
    assert(before.contains_timestamp(birth));
    assert(before.get(birth) == h.get(birth));
}

pub(in crate::pool::banked_lifo) open spec fn missing(
    count: &ReferenceCount, h: History, last: nat, birth: bool, at: nat, rows: Trials,
) -> bool {
    &&& growth(h, last, birth).contains(at)
    &&& forall|i: nat| !(#[trigger] pays(count, h, at, birth, rows, i))
}

proof fn charged(
    count: &ReferenceCount, h: History, last: nat, birth: bool, rows: Trials,
)
    requires forall|at: nat| !(#[trigger] missing(count, h, last, birth, at, rows)),
    ensures
        growth(h, last, birth).len() <= rows.len(),
        forall|at: nat| #[trigger] growth(h, last, birth).contains(at) ==> small(h, at, count.slot_catalog().1 as nat),
{
    let rises = growth(h, last, birth);
    let author = Map::new(rises, |t: nat|
        ((choose|i: nat| #[trigger] pays(count, h, t, birth, rows, i)), 0nat));
    assert forall|t: nat| #[trigger] author.dom().contains(t) implies
        pays(count, h, t, birth, rows, author[t].0) && author[t].0 < rows.len() by {
        assert(!missing(count, h, last, birth, t, rows));
        assert(exists|i: nat| #[trigger] pays(count, h, t, birth, rows, i));
    }
    assert(author.is_injective()) by {
        assert forall|a: nat, b: nat| #[trigger] author.dom().contains(a)
            && #[trigger] author.dom().contains(b) && author[a] == author[b] implies a == b by {
            assert(pays(count, h, a, birth, rows, author[a].0));
            assert(pays(count, h, b, birth, rows, author[b].0));
        }
    }
    assert forall|at: nat| #[trigger] rises.contains(at) implies small(h, at, count.slot_catalog().1 as nat) by {
        assert(pays(count, h, at, birth, rows, author[at].0));
    }
    bound_positions(rises, author, rows.len(), 1);
}

pub(in crate::pool::banked_lifo) open spec fn end(h: History) -> nat {
    choose|i: nat| h.is_max_timestamp(i)
}

pub(in crate::pool::banked_lifo) open spec fn omitted(
    count: &ReferenceCount, h: History, rows: Trials, event: (bool, nat),
) -> bool {
    missing(count, h, end(h), event.0, event.1, rows)
}

proof fn limit(
    births: nat, pins: nat, attempts: nat, capacity: nat,
)
    requires births <= attempts, pins <= attempts,
    ensures (capacity + 1) * births + 2 * pins <= (capacity + 3) * attempts,
{
    assert((capacity + 1) * births <= (capacity + 1) * attempts)
        by (nonlinear_arith) requires births <= attempts;
    assert((capacity + 1) * attempts + 2 * attempts == (capacity + 3) * attempts)
        by (nonlinear_arith);
}

/// The rows cover proposals across all heads sharing this record,
/// including calls paused after a publication or a successful pin.
pub(in crate::pool::banked_lifo) proof fn total(
    count: &ReferenceCount, h: History, rows: Trials,
) -> (outside: Option<(bool, nat)>)
    requires h.is_max_timestamp(end(h)),
    ensures
        outside.is_some() == (exists|e: (bool, nat)| #[trigger] omitted(count, h, rows, e)),
        outside.is_some() ==> omitted(count, h, rows, outside.unwrap()),
        intervals::changes(h, 0, end(h), true).len() <= (count.slot_catalog().1 + 3) * rows.len()
            || outside.is_some(),
{
    if exists|e: (bool, nat)| #[trigger] omitted(count, h, rows, e) {
        return Some(choose|e: (bool, nat)| #[trigger] omitted(count, h, rows, e));
    }
    let last = end(h);
    assert forall|t: nat| !(#[trigger] missing(count, h, last, false, t, rows)) by {
        assert(!omitted(count, h, rows, (false, t)));
    }
    assert forall|t: nat| !(#[trigger] missing(count, h, last, true, t, rows)) by {
        assert(!omitted(count, h, rows, (true, t)));
    }
    charged(count, h, last, true, rows);
    charged(count, h, last, false, rows);
    let capacity = count.slot_catalog().1 as nat;
    assert forall|t: nat| t <= last implies #[trigger] small(h, t, capacity) by {
        if weight(h, t) > previous(h, t) {
            if previous(h, t) == 0 { assert(growth(h, last, true).contains(t)); }
            else { assert(growth(h, last, false).contains(t)); }
        }
    }
    balance(h, last, capacity);
    limit(growth(h, last, true).len(), growth(h, last, false).len(), rows.len(), capacity);
    None
}

pub(in crate::pool::banked_lifo) proof fn bound(
    pin: RawRecordPin, rows: Trials,
) -> (outside: Option<(bool, nat)>)
    requires pin.history.valid(pin.count.history_id(), pin.count.loc()),
        pin.history.counted(pin.terminal.before.hist()), pin.failures == pin.history.windows.len(),
    ensures
        outside.is_some() == (exists|e: (bool, nat)| #[trigger] omitted(pin.count, pin.terminal.before.hist(), rows, e)),
        outside.is_some() ==> omitted(pin.count, pin.terminal.before.hist(), rows, outside.unwrap()),
        pin.failures <= (pin.count.slot_catalog().1 + 3) * rows.len() || outside.is_some(),
{
    reveal(crate::pool::banked_lifo::trusted::refs_history::PinHistory::valid);
    reveal(crate::pool::banked_lifo::trusted::refs_history::PinHistory::counted);
    total(pin.count, pin.terminal.before.hist(), rows)
}

} // verus!
