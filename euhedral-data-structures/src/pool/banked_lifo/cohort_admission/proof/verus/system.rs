// verus: proven
//! Counting physical changes over a finite execution prefix.

use super::progress::{AdmissionLoss, retries};
use super::progress::{
    Candidate, Flights, count_edits, count_interval, edits_to, recorded_losses, same_selector,
};
use crate::pool::banked_lifo::trusted::inventory::{WordObservation, bitmap_inventory};
use crate::pool::banked_lifo::trusted::root_records::CohortCas;
use crate::pool::banked_lifo::trusted::root_records::CohortMessage;
use crate::pool::banked_lifo::{BankedLifo, LifoHead};
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

/// Calls are numbered at entry to the banked primitive. An owner is a
/// nonoverlapping execution slot, independent of any cloneable handle.
/// A suspended call keeps its slot. A nested call uses another slot.
pub(in crate::pool) open spec fn outstanding(
    owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
) -> bool {
    &&& returned.dom().subset_of(Set::<nat>::range(0, owners.len()))
    // The return clock is the number of entries when this call returned.
    // A later return cannot retroactively permit an earlier overlapping entry.
    &&& forall|i: nat| #[trigger] returned.dom().contains(i) ==> i < returned[i] <= owners.len()
    &&& forall|i: nat| i < owners.len() ==> #[trigger] owners[i as int] < width
    &&& forall|i: nat, j: nat| i < j < owners.len()
        && #[trigger] owners[i as int] == #[trigger] owners[j as int] ==> returned.dom().contains(i) && returned[i] <= j
}

pub(in crate::pool) proof fn slots<K>(events: Set<K>, charged: Map<K, nat>, capacity: nat)
    requires
        events.subset_of(charged.dom()),
        forall|a: K| #[trigger] events.contains(a) ==> charged[a] < capacity,
        forall|a: K, b: K| #[trigger] events.contains(a) && #[trigger] events.contains(b)
            && charged[a] == charged[b] ==> a == b,
    ensures events.len() <= capacity,
{
    let assignment = Map::new(events, |a: K| charged[a]);
    let positions = Set::<nat>::range(0, capacity);
    vstd::set_lib::range_set_properties(0nat, capacity);
    assert(assignment.is_injective());
    assignment.lemma_injective_values_len();
    assert forall|i: nat| #[trigger] assignment.values().contains(i) implies positions.contains(i) by {
        let e = choose|e: K| assignment.dom().contains(e) && #[trigger] assignment[e] == i;
        assert(charged[e] == i);
    }
    let occupied = |position: nat| assignment.values().contains(position);
    positions.lemma_len_filter(occupied);
    assert(positions.filter(occupied) =~= assignment.values());
}

pub(in crate::pool) proof fn count_invocations(
    owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
)
    requires outstanding(owners, returned, width),
    ensures owners.len() <= width + returned.len(),
{
    let entered = Set::<nat>::range(0, owners.len());
    vstd::set_lib::range_set_properties(0nat, owners.len());
    let pending = entered.difference(returned.dom());
    let charged = Map::new(pending, |i: nat| owners[i as int]);
    assert forall|i: nat, j: nat| #[trigger] pending.contains(i) && #[trigger] pending.contains(j)
        && charged[i] == charged[j] implies i == j by {
        assert(owners[i as int] == owners[j as int]);
    }
    slots(pending, charged, width);
    crate::pool::banked_lifo::trusted::quota::count_remaining(entered, returned.dom());
}

/// Each inner invocation comes from one public call, in any order.
/// A caller may stall before entering, or after the inner call returns.
pub(in crate::pool) open spec fn distinct_entries(hosts: Seq<nat>, total: nat) -> bool {
    &&& forall|i: int| 0 <= i < hosts.len() ==> #[trigger] hosts[i] < total
    &&& forall|i: int, j: int| 0 <= i < j < hosts.len() ==> #[trigger] hosts[i] != #[trigger] hosts[j]
}

pub(in crate::pool) proof fn count_entries(
    hosts: Seq<nat>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
)
    requires outstanding(owners, returned, width), distinct_entries(hosts, owners.len()),
    ensures hosts.len() <= owners.len(), hosts.len() <= width + returned.len(),
{
    let events = Set::<nat>::range(0, hosts.len());
    vstd::set_lib::range_set_properties(0nat, hosts.len());
    let charged = Map::new(events, |i: nat| hosts[i as int]);
    assert forall|i: nat, j: nat| #[trigger] events.contains(i) && #[trigger] events.contains(j)
        && charged[i] == charged[j] implies i == j by {
        assert(hosts[i as int] == hosts[j as int]);
    }
    slots(events, charged, owners.len());
    count_invocations(owners, returned, width);
}

/// The clock of the single installation or a successful non-clear
/// comparison. A pop can have both an admission and a later removal.
pub(in crate::pool::banked_lifo) open spec fn vacant(message: CohortMessage, empty: u64) -> bool {
    message.word == empty && message.identity.is_none() && message.publication.is_none()
}

pub(in crate::pool::banked_lifo) open spec fn productive(
    log: Map<nat, CohortMessage>, at: nat, empty: u64,
) -> bool {
    let prior = (at - 1) as nat;
    &&& at > 0 && log.dom().contains(at) && log.dom().contains(prior)
    &&& !same_selector(log[prior], log[at])
    &&& !vacant(log[at], empty)
}

pub(in crate::pool::banked_lifo) open spec fn through(
    log: Map<nat, CohortMessage>, at: nat, empty: u64,
) -> Set<nat> {
    log.dom().filter(|i: nat| i <= at && productive(log, i, empty))
}

/// A clear has to follow a nonempty state. Repeating the same empty
/// value contributes no edits, even if many helpers take turns sampling.
proof fn count_clears(log: Map<nat, CohortMessage>, start: nat, at: nat, empty: u64)
    requires
        start <= at,
        forall|i: nat| i <= at ==> (#[trigger] log.dom().contains(i) <==> start <= i),
    ensures
        edits_to(log, at) + (if vacant(log[at], empty) { 0nat } else { 1nat })
            <= 2 * through(log, at, empty).len() + 1,
    decreases at,
{
    if at == start {
        no_edits_before(log, start);
    } else {
        let prior = (at - 1) as nat;
        count_clears(log, start, prior, empty);
        assert(log.dom().contains(at));
        assert(log.dom().contains(prior));
        let prior_updates = through(log, prior, empty);
        let updates = through(log, at, empty);
        if productive(log, at, empty) {
            assert(!prior_updates.contains(at));
            assert(updates =~= prior_updates.insert(at));
            assert(updates.len() == prior_updates.len() + 1);
        } else {
            assert(updates =~= prior_updates);
            if vacant(log[prior], empty) && vacant(log[at], empty) {
                assert(same_selector(log[prior], log[at]));
            }
        }
    }
}

proof fn no_edits_before(log: Map<nat, CohortMessage>, at: nat)
    requires forall|i: nat| i < at ==> !(#[trigger] log.dom().contains(i)),
    ensures edits_to(log, at) == 0,
    decreases at,
{
    if at > 0 {
        no_edits_before(log, (at - 1) as nat);
    }
}

/// Map each selector edit with a nonempty destination to the unique
/// physical success which wrote that version. Position zero is reserved
/// for the one transition out of UNINITIALIZED. Each actual call has
/// positions for its primary comparison and for its retained pop.
pub(in crate::pool::banked_lifo) open spec fn named_edits(
    log: Map<nat, CohortMessage>, start: nat, last: nat, empty: u64,
    names: Map<nat, nat>, calls: nat,
) -> bool {
    &&& start <= last
    &&& forall|i: nat| i <= last ==> (#[trigger] log.dom().contains(i) <==> start <= i)
    &&& names.is_injective()
    &&& through(log, last, empty).subset_of(names.dom())
    &&& forall|i: nat| #[trigger] names.dom().contains(i) ==> names[i] <= 2 * calls
}

pub(in crate::pool::banked_lifo) open spec fn selector_limit(calls: nat) -> nat {
    4 * calls + 3
}

pub(in crate::pool::banked_lifo) proof fn bound_selector(
    log: Map<nat, CohortMessage>, start: nat, last: nat, empty: u64,
    names: Map<nat, nat>, calls: nat,
)
    requires named_edits(log, start, last, empty, names, calls),
    ensures edits_to(log, last) <= selector_limit(calls),
{
    let changes = through(log, last, empty);
    count_clears(log, start, last, empty);
    slots(changes, names, 2 * calls + 1);
}

/// Per invocation, a new record can be waiting for comparison, or
/// have reached the only successful proposal, or be a rejected proposal.
/// An immediate pop attempt precedes the retained-pop loop. Its proposal
/// has its own position even if that attempt fails.
pub(in crate::pool::banked_lifo) open spec fn record_limit(calls: nat) -> nat {
    calls * (selector_limit(calls) + 2)
}

proof fn charge_bounds(call: nat, phase: nat, calls: nat, stride: nat)
    requires call < calls, phase < stride,
    ensures call * stride + phase < calls * stride,
{
    assert(call * stride + phase < (call + 1) * stride) by(nonlinear_arith)
        requires phase < stride;
    assert((call + 1) * stride <= calls * stride) by(nonlinear_arith)
        requires call < calls, 0 <= stride;
}

proof fn different_calls(a: nat, b: nat, left: nat, right: nat, stride: nat)
    requires a != b, left < stride, right < stride,
    ensures a * stride + left != b * stride + right,
{
    if a < b { charge_bounds(a, left, b, stride); }
    else { charge_bounds(b, right, a, stride); }
}

pub(in crate::pool::banked_lifo) proof fn bound_positions(
    claims: Set<nat>, author: Map<nat, (nat, nat)>, calls: nat, stride: nat,
)
    requires
        claims.subset_of(author.dom()), author.is_injective(),
        forall|i: nat| #[trigger] claims.contains(i) ==> {
            let (call, ordinal) = author[i];
            call < calls && ordinal < stride
        },
    ensures claims.len() <= calls * stride,
{
    let charged = Map::new(claims, |i: nat| author[i].0 * stride + author[i].1);
    assert forall|i: nat| #[trigger] claims.contains(i) implies charged[i] < calls * stride by {
        charge_bounds(author[i].0, author[i].1, calls, stride);
    }
    assert forall|a: nat, b: nat| #[trigger] claims.contains(a) && #[trigger] claims.contains(b)
        && charged[a] == charged[b] implies a == b by {
        if author[a].0 != author[b].0 {
            different_calls(author[a].0, author[b].0, author[a].1, author[b].1, stride);
        }
        assert(author[a] == author[b]);
    }
    slots(claims, charged, calls * stride);
}

pub(in crate::pool::banked_lifo) proof fn bound_claims(
    claims: Set<nat>, author: Map<nat, (nat, nat)>, calls: nat,
)
    requires
        claims.subset_of(author.dom()), author.is_injective(),
        forall|i: nat| #[trigger] claims.contains(i) ==> {
            let (call, ordinal) = author[i];
            call < calls && ordinal < selector_limit(calls) + 2
        },
    ensures claims.len() <= record_limit(calls),
{
    bound_positions(claims, author, calls, selector_limit(calls) + 2);
}

/// The call row records the comparison that can finish a push or admit
/// work and, for a pop, the later removal. A retained pop can have both.
/// Repeated attempts by a single invocation stay in the same row.
pub(in crate::pool::banked_lifo) type Success = (CohortCas, ThreadView, ThreadView);
pub(in crate::pool::banked_lifo) type Successes = Seq<(Option<Success>, Option<Success>)>;

pub(in crate::pool::banked_lifo) open spec fn successful(
    head: vstd::tokens::InstanceId, win: Success,
) -> bool {
    let (cas, entered, returned) = win;
    let (before, after) = cas.roots.unwrap();
    &&& cas.roots.is_some()
    &&& cas.event.success_order == AcqRel && cas.event.failure_order == Some(Acquire)
    &&& cas.event.weak == Some(false)
    &&& update_success(cas.before, cas.after, entered, returned,
        before.value().word, after.value().word, AcqRel, cas.event)
    &&& before.instance_id() == head && after.instance_id() == head
    &&& before.key() == cas.event.load_timestamp && after.key() == before.key() + 1
}

/// Every admission retry precedes the final empty sample or winning
/// comparison. A retained pop carries this prefix past its loop break.
pub(in crate::pool::banked_lifo) type Admissions = (
    Map<nat, AdmissionLoss>, Map<nat, CohortMessage>, ThreadView, Option<Success>,
);

impl LifoHead {
    pub(in crate::pool::banked_lifo) open spec fn has_admission(&self, history: Admissions, won: bool) -> bool {
        let (losses, log, before, update) = history;
        &&& self.awaiting_admission(losses, before)
        &&& recorded_losses(losses, log)
        &&& update.is_some() == won
        &&& won ==> successful(self.fast.tagged.record_log_id(), update.unwrap())
    }
}

pub(in crate::pool::banked_lifo) open spec fn installed_by(
    log: Map<nat, CohortMessage>, head: vstd::tokens::InstanceId, at: nat, win: Success,
) -> bool {
    let (before, after) = win.0.roots.unwrap();
    &&& successful(head, win)
    &&& log.get(before.key()) == Some(before.value()) && log.get(after.key()) == Some(after.value())
    &&& at == after.key()
}

pub(in crate::pool::banked_lifo) open spec fn wrote(
    log: Map<nat, CohortMessage>, head: vstd::tokens::InstanceId, start: nat, at: nat,
    rows: Successes, position: nat,
) -> bool {
    if position == 0 {
        at == start + 1 && log[start].word == crate::pool::banked_lifo::word::UNINITIALIZED
    } else {
        let cas = if position <= rows.len() {
            rows[position - 1].0
        } else {
            rows[position - rows.len() - 1].1
        };
        position <= 2 * rows.len() && cas.is_some() && installed_by(log, head, at, cas.unwrap())
    }
}

/// This is trace completeness. Each changed nonempty selector belongs
/// to its initialization or to a caller's actual successful comparison.
pub(in crate::pool::banked_lifo) open spec fn reports_edits(
    log: Map<nat, CohortMessage>, head: vstd::tokens::InstanceId,
    start: nat, last: nat, empty: u64, rows: Successes,
) -> bool {
    &&& start <= last
    &&& forall|i: nat| i <= last ==> (#[trigger] log.dom().contains(i) <==> start <= i)
    &&& forall|at: nat| #[trigger] through(log, last, empty).contains(at) ==>
        exists|position: nat| #[trigger] wrote(log, head, start, at, rows, position)
}

pub(in crate::pool::banked_lifo) proof fn count_reported_edits(
    log: Map<nat, CohortMessage>, head: vstd::tokens::InstanceId, start: nat,
    last: nat, empty: u64, rows: Successes,
)
    requires reports_edits(log, head, start, last, empty, rows),
    ensures edits_to(log, last) <= selector_limit(rows.len()),
{
    let edits = through(log, last, empty);
    let names = Map::new(edits, |at: nat|
        choose|position: nat| #[trigger] wrote(log, head, start, at, rows, position));
    assert forall|at: nat| #[trigger] names.dom().contains(at) implies
        wrote(log, head, start, at, rows, names[at]) && names[at] <= 2 * rows.len() by {
        assert(edits.contains(at));
        assert(exists|position: nat| #[trigger] wrote(log, head, start, at, rows, position));
    }
    assert(names.is_injective()) by {
        assert forall|a: nat, b: nat| #[trigger] names.dom().contains(a)
            && #[trigger] names.dom().contains(b) && names[a] == names[b] implies a == b by {
            assert(wrote(log, head, start, a, rows, names[a]));
            assert(wrote(log, head, start, b, rows, names[b]));
        }
    }
    bound_selector(log, start, last, empty, names, rows.len());
}

/// For every invocation keep its optional immediate pop attempt, its
/// successful or still pending candidate, and its ordered retry prefix.
/// Each lost comparison records the reservation(s) made in that attempt.
pub(in crate::pool::banked_lifo) type CallRow = (
    Option<Candidate>, Option<Candidate>, Flights,
    Option<(Map<nat, CohortMessage>, vstd::tokens::InstanceId, nat, nat, u64)>,
);

pub(in crate::pool::banked_lifo) open spec fn complete_row(row: CallRow, wins: Successes) -> bool {
    let losses = row.2.0;
    losses.len() > 0 ==> {
        let (log, head, start, last, empty) = row.3.unwrap();
        &&& row.3.is_some() && reports_edits(log, head, start, last, empty, wins)
        &&& recorded_losses(losses, log)
        &&& losses[(losses.len()-1) as nat].1.key() <= last
        &&& forall|i: nat| #[trigger] losses.dom().contains(i) <==> i < losses.len()
        &&& forall|i: nat| #[trigger] losses.dom().contains(i) ==> {
            let (a, b, _, _) = losses[i];
            &&& a.instance_id() == head && b.instance_id() == head
            &&& a.key() < b.key() && !same_selector(a.value(), b.value())
            &&& i > 0 ==> losses[(i - 1) as nat].1.key() < a.key()
        }
    }
}

proof fn bound_row(row: CallRow, wins: Successes)
    requires complete_row(row, wins),
    ensures row.2.0.len() <= selector_limit(wins.len()),
{
    let losses = row.2.0;
    if losses.len() > 0 {
        let (log, head, start, last, empty) = row.3.unwrap();
        let prior = (losses.len()-1) as nat;
        count_reported_edits(log, head, start, last, empty, wins);
        count_interval(losses, log, prior);
        count_edits(log, losses[prior].1.key(), last);
    }
}

pub(in crate::pool::banked_lifo) open spec fn reserved(row: CallRow, phase: nat) -> Option<Candidate> {
    if phase == 0 { row.0 }
    else if phase == 1 { row.1 }
    else if phase - 2 < row.2.0.len() { row.2.0[(phase - 2) as nat].3@ }
    else { None }
}

pub(in crate::pool::banked_lifo) open spec fn issued(
    rows: Seq<CallRow>, sample: bitmap_inventory::samples, epoch: bool, birth: nat, position: (nat, nat),
) -> bool {
    let (call, phase) = position;
    let retained = reserved(rows[call as int], phase);
    let candidate = retained.unwrap();
    let right = if epoch { candidate.1.unwrap() } else { candidate.0 };
    &&& call < rows.len() && retained.is_some()
    &&& candidate.0.value().change.is_some()
    &&& candidate.0.value().change.unwrap().record_sponsor == Some(candidate.2)
    &&& epoch ==> candidate.1.is_some() && candidate.3.is_some()
    &&& right.value().changed_birth == Some(birth)
    &&& right.instance_id() == sample.instance_id() && right.key() == birth
    &&& right.value().change.is_some() && !right.value().change.unwrap().available
    &&& sample.value().births.get(birth) == right.value().change
}

/// Both inventories use the reservation from the actual attempt.
/// An epoch can be claimed only by the first push in a cohort.
pub(in crate::pool::banked_lifo) open spec fn reports_claims(
    rows: Seq<CallRow>, sample: bitmap_inventory::samples, epoch: bool,
) -> bool {
    &&& sample.value().counted() && sample.key() == sample.value().revision
    &&& forall|i: nat| #[trigger] sample.value().births.dom().contains(i) ==>
        exists|position: (nat, nat)| #[trigger] issued(rows, sample, epoch, i, position)
}

pub(in crate::pool::banked_lifo) proof fn bound_inventory(
    rows: Seq<CallRow>, wins: Successes, sample: bitmap_inventory::samples, epoch: bool,
)
    requires
        rows.len() == wins.len(),
        forall|i: int| 0 <= i < rows.len() ==> complete_row(#[trigger] rows[i], wins),
        reports_claims(rows, sample, epoch),
    ensures
        sample.value().births.len() <= record_limit(wins.len()),
        sample.key() <= 2 * record_limit(wins.len()),
{
    let events = sample.value().births.dom();
    let author = Map::new(events, |i: nat|
        choose|position: (nat, nat)| #[trigger] issued(rows, sample, epoch, i, position));
    assert forall|i: nat| #[trigger] events.contains(i) implies
        issued(rows, sample, epoch, i, author[i]) by {
        assert(exists|position: (nat, nat)| #[trigger] issued(rows, sample, epoch, i, position));
    }
    assert(author.is_injective()) by {
        assert forall|a: nat, b: nat| #[trigger] author.dom().contains(a)
            && #[trigger] author.dom().contains(b) && author[a] == author[b] implies a == b by {
            assert(issued(rows, sample, epoch, a, author[a]));
            assert(issued(rows, sample, epoch, b, author[b]));
        }
    }
    assert forall|i: nat| #[trigger] events.contains(i) implies {
        let (call, phase) = author[i];
        call < wins.len() && phase < selector_limit(wins.len()) + 2
    } by {
        let (call, phase) = author[i];
        let row = rows[call as int];
        bound_row(row, wins);
        assert(reserved(row, phase).is_some());
    }
    bound_claims(events, author, wins.len());
}

/// One epoch allocator loop per candidate position. Positions without
/// an epoch attempt carry an empty sequence, including an attempt still
/// waiting for the record reservation.
pub(in crate::pool::banked_lifo) type EpochLoop = (
    Seq<(WordObservation, WordObservation)>, ThreadView, ThreadView,
);

pub(in crate::pool::banked_lifo) open spec fn reports_attempts(
    stack: BankedLifo, row: CallRow, admission: CallRow, epochs: Seq<EpochLoop>,
    rows: Seq<CallRow>, wins: Successes,
) -> bool {
    &&& complete_row(row, wins)
    &&& complete_row(admission, wins)
    &&& admission.2.1.is_none()
    &&& row.2.1.is_some() ==> {
        let (first, last, count) = row.2.1.unwrap();
        first.key() + count@ <= last.key() && reports_claims(rows, last, false)
    }
    &&& epochs.len() == row.2.0.len() + 2
    &&& forall|i: int| 0 <= i < epochs.len() ==> {
        let (misses, entered, returned) = #[trigger] epochs[i];
        &&& stack.epoch_retries(misses, entered, returned)
        &&& misses.len() > 0 ==> reserved(row, i as nat).is_some()
            && reports_claims(rows, misses.last().1.snapshot, true)
    }
}

pub(in crate::pool::banked_lifo) open spec fn epoch_steps(epochs: Seq<EpochLoop>, end: nat) -> nat
    decreases end,
{
    if end == 0 { 0 } else { epoch_steps(epochs, (end - 1) as nat) + epochs[end - 1].0.len() }
}

proof fn count_epoch_steps(
    stack: BankedLifo, row: CallRow, admission: CallRow, epochs: Seq<EpochLoop>,
    rows: Seq<CallRow>, wins: Successes, end: nat,
)
    requires
        end <= epochs.len(), rows.len() == wins.len(),
        forall|i: int| 0 <= i < rows.len() ==> complete_row(#[trigger] rows[i], wins),
        reports_attempts(stack, row, admission, epochs, rows, wins),
    ensures epoch_steps(epochs, end) <= end * (2 * record_limit(wins.len())),
    decreases end,
{
    if end > 0 {
        let previous = (end - 1) as nat;
        count_epoch_steps(stack, row, admission, epochs, rows, wins, previous);
        let (misses, entered, returned) = epochs[end - 1];
        if misses.len() > 0 {
            reveal(BankedLifo::ordered_epoch_misses);
            reveal(BankedLifo::epoch_miss_progress);
            assert(stack.epoch_retries(misses, entered, returned));
            assert(stack.epoch_miss_progress(misses[0], entered, returned));
            assert(stack.epoch_miss_progress(misses[misses.len() - 1], entered, returned));
            let first = misses[0].0.snapshot.value();
            let last = misses.last().1.snapshot.value();
            let cost = first.occupied.len() + 2 * last.new_claims(first).len();
            last.bound_changes(first);
            assert(misses.len() <= cost);
            assert(cost + first.revision == 2 * last.births.len());
            bound_inventory(rows, wins, misses.last().1.snapshot, true);
            assert(cost <= 2 * record_limit(wins.len()));
        }
        let cost = 2 * record_limit(wins.len());
        assert(previous * cost + cost == end * cost) by(nonlinear_arith)
            requires previous + 1 == end;
    }
}

pub(in crate::pool::banked_lifo) open spec fn per_call(calls: nat) -> nat {
    2 * selector_limit(calls) + (selector_limit(calls) + 3) * (2 * record_limit(calls))
}

proof fn count_attempts(
    stack: BankedLifo, row: CallRow, admission: CallRow, epochs: Seq<EpochLoop>,
    rows: Seq<CallRow>, wins: Successes,
)
    requires
        rows.len() == wins.len(),
        forall|i: int| 0 <= i < rows.len() ==> complete_row(#[trigger] rows[i], wins),
        reports_attempts(stack, row, admission, epochs, rows, wins),
    ensures retries(row.2) + retries(admission.2) + epoch_steps(epochs, epochs.len())
        <= per_call(wins.len()),
{
    bound_row(row, wins);
    bound_row(admission, wins);
    if row.2.1.is_some() {
        bound_inventory(rows, wins, row.2.1.unwrap().1, false);
    }
    count_epoch_steps(stack, row, admission, epochs, rows, wins, epochs.len());
    let cost = 2 * record_limit(wins.len());
    let limit = selector_limit(wins.len());
    assert(epochs.len() * cost + cost <= (limit + 3) * cost) by(nonlinear_arith)
        requires epochs.len() <= limit + 2, cost >= 0;
}

/// The measured steps are back edges of the four unbounded loops.
/// Successful exits, initial attempts and callers suspended before the
/// first retry do not need a progress event.
pub(in crate::pool::banked_lifo) open spec fn measured_steps(
    rows: Seq<CallRow>, admissions: Seq<CallRow>, epochs: Seq<Seq<EpochLoop>>, end: nat,
) -> nat
    decreases end,
{
    if end == 0 { 0 } else {
        let i = end - 1;
        measured_steps(rows, admissions, epochs, i as nat)
            + retries(rows[i].2) + retries(admissions[i].2)
            + epoch_steps(epochs[i], epochs[i].len())
    }
}

proof fn count_all(
    stack: BankedLifo, rows: Seq<CallRow>, admissions: Seq<CallRow>,
    epochs: Seq<Seq<EpochLoop>>, wins: Successes, end: nat,
)
    requires
        rows.len() == wins.len(), admissions.len() == rows.len(), epochs.len() == rows.len(),
        end <= rows.len(),
        forall|i: int| 0 <= i < rows.len() ==>
            reports_attempts(stack, #[trigger] rows[i], admissions[i], epochs[i], rows, wins),
    ensures measured_steps(rows, admissions, epochs, end) <= end * per_call(rows.len()),
    decreases end,
{
    if end > 0 {
        let i = end - 1;
        count_all(stack, rows, admissions, epochs, wins, i as nat);
        count_attempts(stack, rows[i], admissions[i], epochs[i], rows, wins);
        let cost = per_call(rows.len());
        assert(i * cost + cost == end * cost) by(nonlinear_arith)
            requires i + 1 == end;
    }
}

pub(in crate::pool::banked_lifo) open spec fn retry_limit(calls: nat) -> nat {
    calls * per_call(calls)
}

proof fn product(a: nat, b: nat, x: nat, y: nat)
    requires a <= x, b <= y,
    ensures a * b <= x * y,
{
    assert(a * b <= x * y) by(nonlinear_arith) requires 0 <= a <= x, 0 <= b <= y;
}

pub(in crate::pool::banked_lifo) proof fn monotone_limit(small: nat, large: nat)
    requires small <= large,
    ensures retry_limit(small) <= retry_limit(large),
{
    product(small, selector_limit(small) + 2, large, selector_limit(large) + 2);
    product(selector_limit(small) + 3, 2 * record_limit(small),
        selector_limit(large) + 3, 2 * record_limit(large));
    product(small, per_call(small), large, per_call(large));
}

/// A fixed bound on the number of simultaneously outstanding operations
/// and finitely many completed operations imply finitely many retries.
/// A suspended caller still owns its slot. No individual caller is
/// required to resume, return or win a comparison.
pub(in crate::pool::banked_lifo) proof fn system_progress(
    stack: BankedLifo, rows: Seq<CallRow>, admissions: Seq<CallRow>,
    epochs: Seq<Seq<EpochLoop>>, wins: Successes,
    owners: Seq<nat>, returned: Map<nat, nat>, width: nat, completed: nat,
)
    requires
        owners.len() == rows.len(), outstanding(owners, returned, width),
        rows.len() == wins.len(), admissions.len() == rows.len(), epochs.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==>
            reports_attempts(stack, #[trigger] rows[i], admissions[i], epochs[i], rows, wins),
    ensures
        measured_steps(rows, admissions, epochs, rows.len()) <= retry_limit(rows.len()),
        measured_steps(rows, admissions, epochs, rows.len()) <= retry_limit(width + returned.len()),
        measured_steps(rows, admissions, epochs, rows.len()) > retry_limit(width + completed)
            ==> returned.len() > completed,
{
    count_invocations(owners, returned, width);
    count_all(stack, rows, admissions, epochs, wins, rows.len());
    monotone_limit(rows.len(), width + returned.len());
    if returned.len() <= completed {
        monotone_limit(width + returned.len(), width + completed);
    }
}

/// Each entry to push, pop or detach receives the next invocation
/// ordinal. A thread returning from a call can reuse its execution slot.
/// A new caller may share a handle with a still active call.
pub(in crate::pool::banked_lifo) proof fn enter(
    owners: Seq<nat>, returned: Map<nat, nat>, width: nat, slot: nat,
)
    requires
        outstanding(owners, returned, width), slot < width,
        forall|i: nat| i < owners.len() && #[trigger] owners[i as int] == slot ==> returned.dom().contains(i),
    ensures outstanding(owners.push(slot), returned, width),
{
    let next = owners.push(slot);
    assert(returned.dom().subset_of(Set::<nat>::range(0, next.len())));
    assert forall|i: nat, j: nat| i < j < next.len()
        && #[trigger] next[i as int] == #[trigger] next[j as int] implies returned.dom().contains(i) && returned[i] <= j by {
        assert(next[i as int] == owners[i as int]);
        if j < owners.len() { assert(next[j as int] == owners[j as int]); }
    }
}

pub(in crate::pool::banked_lifo) proof fn exit(
    owners: Seq<nat>, returned: Map<nat, nat>, width: nat, invocation: nat,
)
    requires
        outstanding(owners, returned, width), invocation < owners.len(),
        !returned.dom().contains(invocation),
    ensures
        outstanding(owners, returned.insert(invocation, owners.len()), width),
        returned.insert(invocation, owners.len()).len() == returned.len() + 1,
{
    assert(returned.insert(invocation, owners.len()).dom().subset_of(Set::<nat>::range(0, owners.len())));
}

pub(in crate::pool::banked_lifo) open spec fn clock(
    head: LifoHead, losses: Map<nat, AdmissionLoss>, log: Map<nat, CohortMessage>, start: nat, empty: u64,
) -> Option<(Map<nat, CohortMessage>, vstd::tokens::InstanceId, nat, nat, u64)> {
    if losses.len() == 0 { None }
    else { Some((log, head.fast.tagged.record_log_id(), start, losses[(losses.len()-1) as nat].1.key(), empty)) }
}

/// Project the data actually returned by count_delays. The only
/// additional input is the trace of the successful comparisons.
pub(in crate::pool::banked_lifo) proof fn project_attempts(
    stack: BankedLifo, head: LifoHead, evidence: (Flights, Map<nat, CohortMessage>),
    immediate: Option<Candidate>, current: Option<Candidate>, start: nat,
    empty: u64, wins: Successes, attempts: nat,
) -> (row: CallRow)
    requires
        stack.bounds_delays(&head, evidence, attempts),
        evidence.0.0.len() > 0 ==> reports_edits(evidence.1, head.fast.tagged.record_log_id(),
            start, evidence.0.0[(evidence.0.0.len() - 1) as nat].1.key(), empty, wins),
    ensures
        row.0 == immediate, row.1 == current, row.2 == evidence.0,
        row.3 == clock(head, evidence.0.0, evidence.1, start, empty),
        retries(row.2) == attempts, complete_row(row, wins),
        row.2.1.is_some() ==> row.2.1.unwrap().0.key() + row.2.1.unwrap().2@ <= row.2.1.unwrap().1.key(),
{
    let (prefix, log) = evidence;
    if prefix.0.len() == 0 { return (immediate, current, prefix, None); }
    let last = prefix.0[(prefix.0.len() - 1) as nat].1.key();
    (immediate, current, prefix, Some((log, head.fast.tagged.record_log_id(), start, last, empty)))
}

/// An admission has no record or epoch candidate. This consumes the
/// same ordered prefix and log established by append_loss, even when
/// admission is followed by further attempts at physical removal.
pub(in crate::pool::banked_lifo) proof fn project_admission(
    head: LifoHead, losses: Map<nat, AdmissionLoss>, returned: ThreadView, log: Map<nat, CohortMessage>,
    start: nat, empty: u64, wins: Successes,
) -> (row: CallRow)
    requires
        head.awaiting_admission(losses, returned), recorded_losses(losses, log),
        losses.len() > 0 ==> reports_edits(log, head.fast.tagged.record_log_id(),
            start, losses[(losses.len() - 1) as nat].1.key(), empty, wins),
    ensures
        row.0.is_none(), row.1.is_none(), row.3 == clock(head, losses, log, start, empty),
        row.2 == (losses, None::<(bitmap_inventory::samples, bitmap_inventory::samples, Ghost<nat>)>),
        retries(row.2) == losses.len(), complete_row(row, wins),
{
    if losses.len() == 0 { return (None, None, (losses, None), None); }
    let last = losses[(losses.len() - 1) as nat].1.key();
    (None, None, (losses, None), Some((log, head.fast.tagged.record_log_id(), start, last, empty)))
}

} // verus!
