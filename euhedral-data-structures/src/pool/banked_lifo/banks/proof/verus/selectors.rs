// verus: proven
//! Count physical selector changes, excluding samples of the same word.

use crate::pool::banked_lifo::cohort_admission::proof::verus::system::{
    bound_positions, count_invocations, outstanding,
};
use crate::pool::banked_lifo::tagged::tag;
use crate::pool::banked_lifo::trusted::tags::{HeadMark, TagHistory, TaggedMutation};
use crate::pool::banked_lifo::word::{COHORT, FROZEN};
use crate::pool::trusted::history::contiguous;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, UpdateData, group_view_history, store_insert_history,
    update_success,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_view_history;

pub(in crate::pool::banked_lifo) type History = AtomicHistory<u64>;
pub(in crate::pool::banked_lifo) type Edits = Seq<Option<TaggedMutation>>;

/// An activation must leave the frozen state. A permanent fallback
/// cannot be followed by another change.
pub(in crate::pool::banked_lifo) open spec fn allowed(old: u64, new: u64) -> bool {
    old == new || tag(old) < COHORT && (tag(old) != FROZEN || tag(new) != FROZEN)
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn physical(h: History, first: nat, end: nat) -> bool {
    &&& contiguous(h, first, end)
    &&& tag(h.value(first)) == 0
    &&& forall|at: nat| first < at <= end ==> allowed(h.value((at-1) as nat), #[trigger] h.value(at))
}

pub(in crate::pool::banked_lifo) proof fn initial(h: History, first: nat)
    requires contiguous(h, first, first), tag(h.value(first)) == 0,
    ensures physical(h, first, first),
{
    reveal(physical);
}

pub(in crate::pool::banked_lifo) proof fn append(
    prior: AtomicPointsTo<u64>, next: AtomicPointsTo<u64>, first: nat, last: nat,
)
    requires
        physical(prior.hist(), first, last),
        contiguous(next.hist(), first, last + 1),
        store_insert_history(prior, next, next.hist().value(last + 1), last + 1, next.hist().thread_view(last + 1)),
        allowed(prior.hist().value(last), next.hist().value(last + 1)),
    ensures physical(next.hist(), first, last + 1),
{
    reveal(physical);
    let h = next.hist();
    assert(prior.hist().contains_timestamp(first));
    assert forall|at: nat| first < at <= last + 1 implies
        allowed(h.value((at-1) as nat), #[trigger] h.value(at)) by {
        assert(prior.hist().contains_timestamp((at-1) as nat));
        if at <= last {
            assert(prior.hist().contains_timestamp(at));
            assert(h.value(at) == prior.hist().value(at));
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn changes(h: History, start: nat, end: nat) -> Set<nat> {
    Set::<nat>::range(start + 1, end + 1).filter(|at: nat| h.value((at-1) as nat) != h.value(at))
}

/// An active edit consumes one invocation. A change from a frozen word
/// is help. A change to the permanent fallback is also help.
pub(in crate::pool::banked_lifo) open spec fn edits(h: History, start: nat, end: nat) -> Set<nat> {
    changes(h, start, end).filter(|at: nat| tag(h.value((at-1) as nat)) < FROZEN && tag(h.value(at)) < COHORT)
}

pub(in crate::pool::banked_lifo) open spec fn potential(word: u64) -> nat {
    if tag(word) < FROZEN { 1 } else if tag(word) == FROZEN { 2 } else { 0 }
}

proof fn count_changes(h: History, first: nat, last: nat, start: nat, end: nat)
    requires physical(h, first, last), first <= start <= end <= last,
    ensures
        changes(h, start, end).len() + potential(h.value(end))
            <= 2 * edits(h, start, end).len() + potential(h.value(start)),
    decreases end,
{
    let all = changes(h, start, end);
    let work = edits(h, start, end);
    if end == start {
        assert(all =~= Set::<nat>::empty());
        assert(work =~= Set::<nat>::empty());
    } else {
        let prior = (end - 1) as nat;
        count_changes(h, first, last, start, prior);
        let earlier = changes(h, start, prior);
        let previous = edits(h, start, prior);
        assert(!earlier.contains(end) && !previous.contains(end));
        assert(allowed(h.value(prior), h.value(end))) by { reveal(physical); }
        if all.contains(end) {
            assert(all =~= earlier.insert(end));
        } else {
            assert(all =~= earlier);
        }
        if work.contains(end) {
            assert(work =~= previous.insert(end));
        } else {
            assert(work =~= previous);
        }
    }
}

/// A mark retains the publication through each same-word sample.
pub type Publication = (
    nat, AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData, ThreadView, ThreadView,
);

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn authentic(
    mark: HeadMark, loc: CellId,
) -> bool {
    let (first, old, new, step, entered, exited) = mark.publication.unwrap();
    let previous = old.hist().value(step.load_timestamp);
    if mark.publication.is_none() {
        tag(mark.word) == 0
    } else {
        &&& new.loc() == loc && old.loc() == loc
        &&& step.weak == Some(false) && step.success_order == Ordering::AcqRel
        &&& step.failure_order == Some(Ordering::Acquire)
        &&& step.load_timestamp + 1 == mark.revision
        &&& update_success(old, new, entered, exited, previous, mark.word, Ordering::AcqRel, step)
        &&& tag(mark.word) == COHORT ==> mark.cohort_view == Some(step.store_message_view)
        &&& previous != mark.word && tag(previous) < COHORT
        &&& first <= step.load_timestamp
        &&& physical(new.hist(), first, mark.revision)
    }
}

pub(in crate::pool::banked_lifo) proof fn certify(
    mark: HeadMark, first: nat, old: AtomicPointsTo<u64>, new: AtomicPointsTo<u64>, step: UpdateData,
    entered: ThreadView, exited: ThreadView,
)
    requires
        mark.publication == Some((first, old, new, step, entered, exited)),
        step.weak == Some(false), step.success_order == Ordering::AcqRel,
        step.failure_order == Some(Ordering::Acquire), step.load_timestamp + 1 == mark.revision,
        update_success(old, new, entered, exited, old.hist().value(step.load_timestamp), mark.word, Ordering::AcqRel, step),
        tag(mark.word) == COHORT ==> mark.cohort_view == Some(step.store_message_view),
        old.hist().value(step.load_timestamp) != mark.word, tag(old.hist().value(step.load_timestamp)) < COHORT,
        first <= step.load_timestamp, physical(new.hist(), first, mark.revision),
    ensures authentic(mark, old.loc()),
{
    reveal(authentic);
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn issued(log: TagHistory, loc: CellId) -> bool {
    forall|i: nat| #[trigger] log.marks.dom().contains(i) ==> authentic(log.marks[i], loc)
}

pub(in crate::pool::banked_lifo) proof fn start(
    log: TagHistory, loc: CellId, at: nat,
)
    requires
        log.marks.dom() == set![at], log.marks[at].publication.is_none(), tag(log.marks[at].word) == 0,
    ensures issued(log, loc),
{
    reveal(issued);
    reveal(authentic);
}

pub(in crate::pool::banked_lifo) proof fn remember(
    log: TagHistory, loc: CellId, at: nat, mark: HeadMark, publish: bool,
)
    requires
        issued(log, loc), publish ==> authentic(mark, loc),
        !publish ==> at > 0 && log.marks.get((at-1) as nat) == Some(mark),
    ensures issued(crate::pool::banked_lifo::trusted::tags::append(log, at, mark, publish), loc),
{
    reveal(issued);
    if !publish { assert(authentic(mark, loc)); }
    let next = crate::pool::banked_lifo::trusted::tags::append(log, at, mark, publish);
    assert forall|i: nat| #[trigger] next.marks.dom().contains(i) implies authentic(next.marks[i], loc) by {
        if i != at { assert(log.marks.dom().contains(i)); }
    }
}

pub(in crate::pool::banked_lifo) proof fn recall(
    log: TagHistory, loc: CellId, at: nat,
)
    requires issued(log, loc), log.marks.dom().contains(at),
    ensures authentic(log.marks[at], loc),
{
    reveal(issued);
}

pub(in crate::pool::banked_lifo) open spec fn reports(
    h: History, head: (CellId, InstanceId), at: nat, rows: Edits, index: nat,
) -> bool {
    let m = rows[index as int].unwrap();
    let prior = (at - 1) as nat;
    &&& index < rows.len() && rows[index as int].is_some()
    &&& m.during(head.0, head.1, m.entered, m.exited)
    &&& m.event.weak == Some(false) && m.event.success_order == Ordering::AcqRel
    &&& m.event.failure_order == Some(Ordering::Acquire)
    &&& at == m.event.load_timestamp + 1
    &&& h.get(prior) == Some((m.previous.element().1.word, m.event.load_message_view))
    &&& h.get(at) == Some((m.published.element().1.word, m.event.store_message_view))
}

pub(in crate::pool::banked_lifo) open spec fn omitted(
    h: History, head: (CellId, InstanceId), start: nat, end: nat, rows: Edits, at: nat,
) -> bool {
    &&& edits(h, start, end).contains(at)
    &&& forall|i: nat| !(#[trigger] reports(h, head, at, rows, i))
}

/// Each operation supplies at most one successful edit. Compare both
/// messages against the actual history before counting a supplied row.
proof fn charge_edits(
    h: History, head: (CellId, InstanceId), start: nat, end: nat, rows: Edits,
)
    requires forall|at: nat| !(#[trigger] omitted(h, head, start, end, rows, at)),
    ensures edits(h, start, end).len() <= rows.len(),
{
    let work = edits(h, start, end);
    let author = Map::new(work,
        |at: nat| ((choose|i: nat| #[trigger] reports(h, head, at, rows, i)), 0nat));
    assert forall|at: nat| #[trigger] author.dom().contains(at) implies
        reports(h, head, at, rows, author[at].0) && author[at].0 < rows.len() by {
        assert(!omitted(h, head, start, end, rows, at));
        assert(exists|i: nat| #[trigger] reports(h, head, at, rows, i));
    }
    assert(author.is_injective()) by {
        assert forall|a: nat, b: nat| #[trigger] author.dom().contains(a)
            && #[trigger] author.dom().contains(b) && author[a] == author[b] implies a == b by {
            assert(reports(h, head, a, rows, author[a].0));
            assert(reports(h, head, b, rows, author[b].0));
        }
    }
    bound_positions(work, author, rows.len(), 1);
}

pub(in crate::pool::banked_lifo) proof fn turnover(
    h: History, head: (CellId, InstanceId), first: nat, last: nat, start: nat, end: nat, rows: Edits,
    owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
) -> (outside: Option<nat>)
    requires
        physical(h, first, last), first <= start <= end <= last,
        outstanding(owners, returned, width), rows.len() == owners.len(),
    ensures
        outside.is_some() == (exists|at: nat| #[trigger] omitted(h, head, start, end, rows, at)),
        outside.is_some() ==> omitted(h, head, start, end, rows, outside.unwrap()),
        changes(h, start, end).len() <= 2 * (width + returned.len()) + potential(h.value(start))
            || outside.is_some(),
{
    count_changes(h, first, last, start, end);
    if exists|at: nat| #[trigger] omitted(h, head, start, end, rows, at) {
        Some(choose|at: nat| #[trigger] omitted(h, head, start, end, rows, at))
    } else {
        charge_edits(h, head, start, end, rows);
        count_invocations(owners, returned, width);
        None
    }
}

pub(in crate::pool::banked_lifo) open spec fn accounted(
    head: (CellId, InstanceId), mark: HeadMark, mutation: Option<TaggedMutation>,
) -> (nat, bool) {
    let (_, _, after, step, _, _) = mark.publication.unwrap();
    let start = step.load_timestamp;
    let h = after.hist();
    (changes(h, start, start + 1).len(),
        exists|at: nat| #[trigger] omitted(h, head, start, start + 1, seq![mutation], at))
}

/// The caller supplies its own tagged edit or the actual earlier
/// transition to permanent fallback. Only the former needs an edit row.
pub(in crate::pool::banked_lifo) proof fn one_change(
    head: (CellId, InstanceId), mark: HeadMark, mutation: Option<TaggedMutation>,
)
    requires
        authentic(mark, head.0),
        mutation.is_none() ==> tag(mark.word) == COHORT,
        mutation.is_some() ==> {
            let m = mutation.unwrap();
            &&& m.during(head.0, head.1, m.entered, m.exited)
            &&& m.published.element().1 == mark
        },
    ensures
        mark.publication.is_some(), accounted(head, mark, mutation) == (1nat, false),
{
    reveal(authentic);
    assert(mark.publication.is_some());
    let (first, before, after, step, entered, exited) = mark.publication.unwrap();
    let start = step.load_timestamp;
    let end = start + 1;
    let h = after.hist();
    let rows = seq![mutation];
    assert(h.contains_timestamp(start));
    assert(h.value(start) == before.hist().value(start));
    assert(h.value(end) == mark.word);
    assert(changes(h, start, end) =~= set![end]);
    if edits(h, start, end).contains(end) {
        assert(mutation.is_some());
        let change = mutation.unwrap();
        assert(change.event == step);
        assert(h.get(start) == Some((change.previous.element().1.word, step.load_message_view)));
        assert(h.get(end) == Some((change.published.element().1.word, step.store_message_view)));
        assert(reports(h, head, end, rows, 0));
    }
    let outside = turnover(h, head, first, end, start, end, rows, seq![0nat], Map::empty(), 1);
    if outside.is_some() {
        assert(outside.unwrap() == end);
        assert(!reports(h, head, end, rows, 0));
        assert(false);
    }
}

} // verus!
