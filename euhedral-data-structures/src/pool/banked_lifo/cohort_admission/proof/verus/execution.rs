// verus: proven
//! Projection of invocation receipts onto their physical retry clocks.

use super::progress::{Candidate, Flights, covers, recorded_losses, retries};
use super::system::{
    Admissions, CallRow, EpochLoop, Success, Successes, bound_inventory, clock, complete_row,
    count_invocations, enter, exit, issued, measured_steps, outstanding, productive,
    project_admission, project_attempts, record_limit, reports_attempts, reports_claims,
    reports_edits, reserved, retry_limit, successful, system_progress, through, wrote,
};
use crate::pool::banked_lifo::cohort_admission::AdmissionLoss;
use crate::pool::banked_lifo::pin::growth::{self, TrialRow};
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::root_records::CohortMessage;
use crate::pool::banked_lifo::{BankedLifo, LifoHead};
use vstd::prelude::*;

verus! {

/// One invocation, including an unfinished attempt. The immediate
/// proposal can lose after admission but before the first retained retry.
/// A receipt keeps that reservation even if its slot has been reused.
pub(in crate::pool::banked_lifo) ghost struct Call {
    pub head: LifoHead,
    pub trials: Seq<TrialRow>,
    pub admission: Admissions,
    pub attempts: (Flights, Map<nat, CohortMessage>),
    pub immediate: Option<Candidate>,
    pub current: Option<Candidate>,
    pub installation: Option<Success>,
    pub returned: bool,
}

type Samples = bitmap_inventory::samples;

pub(in crate::pool::banked_lifo) open spec fn span(log: Map<nat, CohortMessage>) -> (nat, nat) {
    choose|range: (nat, nat)| #[trigger] covers(log, range.0, range.1)
}

/// A receipt's unreported selector change has both messages, a physical
/// position, and a changed nonempty destination. Exclude the first
/// installation and every CAS represented by an invocation.
pub(in crate::pool::banked_lifo) open spec fn missing_edit(
    head: LifoHead, losses: Map<nat, AdmissionLoss>, log: Map<nat, CohortMessage>,
    empty: u64, wins: Successes, at: nat,
) -> bool {
    let start = span(log).0;
    let id = head.fast.tagged.record_log_id();
    losses.len() > 0 && productive(log, at, empty) && at <= losses[(losses.len()-1) as nat].1.key()
        && forall|pos: nat| !(#[trigger] wrote(log, id, start, at, wins, pos))
}

proof fn account_edits(
    head: LifoHead, losses: Map<nat, AdmissionLoss>, log: Map<nat, CohortMessage>,
    empty: u64, wins: Successes,
)
    requires
        recorded_losses(losses, log),
        forall|i: nat| #[trigger] losses.dom().contains(i) <==> i < losses.len(),
        forall|at: nat| !(#[trigger] missing_edit(head, losses, log, empty, wins, at)),
    ensures
        losses.len() > 0 ==> reports_edits(log, head.fast.tagged.record_log_id(),
            span(log).0, losses[(losses.len()-1) as nat].1.key(), empty, wins),
{
    if losses.len() == 0 { return; }
    let i = (losses.len()-1) as nat;
    let last = losses[i].1.key();
    assert(losses.dom().contains(i));
    assert(log.dom().contains(last));
    let (first, end) = choose|first: nat, end: nat| #[trigger] covers(log, first, end);
    assert(covers(log, first, end));
    assert(exists|range: (nat, nat)| #[trigger] covers(log, range.0, range.1)) by {
        let range = (first, end);
        assert(covers(log, range.0, range.1));
    }
    let (start, top) = span(log);
    assert(covers(log, start, top));
    let id = head.fast.tagged.record_log_id();
    assert forall|at: nat| #[trigger] through(log, last, empty).contains(at) implies
        exists|pos: nat| #[trigger] wrote(log, id, start, at, wins, pos) by {
        assert(productive(log, at, empty));
        assert(!missing_edit(head, losses, log, empty, wins, at));
    }
}

/// A missing bitmap claim identifies its actual valid bit-clearing RMW,
/// inventory, and birth revision. Releasing that bit cannot erase the birth.
pub(in crate::pool::banked_lifo) open spec fn missing_birth(
    rows: Seq<CallRow>, sample: Samples, epoch: bool, at: nat,
) -> bool {
    let births = sample.value().births;
    births.dom().contains(at) && 0 < at <= sample.key()
        && births[at].valid() && !births[at].available
        && forall|pos: (nat, nat)| !(#[trigger] issued(rows, sample, epoch, at, pos))
}

proof fn account_births(rows: Seq<CallRow>, sample: Samples, epoch: bool)
    requires
        sample.value().counted(), sample.key() == sample.value().revision,
        forall|at: nat| !(#[trigger] missing_birth(rows, sample, epoch, at)),
    ensures reports_claims(rows, sample, epoch),
{
    assert forall|at: nat| #[trigger] sample.value().births.dom().contains(at) implies
        exists|pos: (nat, nat)| #[trigger] issued(rows, sample, epoch, at, pos) by {
        assert(sample.value().births[at].valid());
        assert(!missing_birth(rows, sample, epoch, at));
    }
}

impl Call {
    pub(in crate::pool::banked_lifo) open spec fn covers_trials(self, stack: BankedLifo) -> bool {
        &&& growth::records(&stack, self.trials)
        &&& self.trials.len() <= retries(self.attempts.0) + 2
    }

    pub(in crate::pool::banked_lifo) open spec fn valid(self, stack: BankedLifo) -> bool {
        &&& self.head.has_admission(self.admission, self.admission.3.is_some())
        &&& stack.bounds_delays(&self.head, self.attempts, retries(self.attempts.0))
        &&& self.immediate.is_some() ==> stack.reserved_candidate(self.immediate.unwrap())
        &&& self.current.is_some() ==> stack.reserved_candidate(self.current.unwrap())
        &&& self.installation.is_some() ==> self.current.is_some()
            && successful(self.head.fast.tagged.record_log_id(), self.installation.unwrap())
        &&& self.returned && self.current.is_some() ==> self.installation.is_some()
    }

    pub(in crate::pool::banked_lifo) open spec fn attempts_row(self, empty: u64) -> CallRow {
        let (prefix, log) = self.attempts;
        (self.immediate, self.current, prefix, clock(self.head, prefix.0, log, span(log).0, empty))
    }

    pub(in crate::pool::banked_lifo) open spec fn admission_row(self, empty: u64) -> CallRow {
        let (losses, log, _, _) = self.admission;
        (None, None, (losses, None), clock(self.head, losses, log, span(log).0, empty))
    }

    pub(in crate::pool::banked_lifo) open spec fn epochs(self, empty: u64) -> Seq<EpochLoop> {
        let row = self.attempts_row(empty);
        Seq::new(row.2.0.len() + 2, |i: int| {
            let candidate = reserved(row, i as nat);
            if candidate.is_some() && candidate.unwrap().3.is_some() { candidate.unwrap().3.unwrap() }
            else { (Seq::empty(), self.admission.2, self.admission.2) }
        })
    }

    pub(in crate::pool::banked_lifo) open spec fn missing_at(
        self, empty: u64, rows: Seq<CallRow>, wins: Successes, inventory: Option<bool>, at: nat,
    ) -> bool {
        let (prefix, log) = self.attempts;
        let row = self.attempts_row(empty);
        let epochs = self.epochs(empty);
        if inventory.is_none() {
            ||| missing_edit(self.head, prefix.0, log, empty, wins, at)
            ||| missing_edit(self.head, self.admission.0, self.admission.1, empty, wins, at)
        } else {
            let epoch_inventory = inventory.unwrap();
            ||| !epoch_inventory && prefix.1.is_some() && missing_birth(rows, prefix.1.unwrap().1, false, at)
            ||| exists|i: int| 0 <= i < epochs.len() && {
                let candidate = reserved(row, i as nat);
                let misses = (#[trigger] epochs[i]).0;
                ||| epoch_inventory && misses.len() > 0 && missing_birth(rows, misses.last().1.snapshot, true, at)
                ||| candidate.is_some() && {
                    let (record, epoch, _, _) = candidate.unwrap();
                    if epoch_inventory { epoch.is_some() && missing_birth(rows, epoch.unwrap(), true, at) }
                    else { missing_birth(rows, record, false, at) }
                }
            }
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn missing(
        self, empty: u64, rows: Seq<CallRow>, wins: Successes,
    ) -> bool {
        exists|inventory: Option<bool>, at: nat| #[trigger] self.missing_at(empty, rows, wins, inventory, at)
    }

    proof fn account(self, stack: BankedLifo, empty: u64, rows: Seq<CallRow>, wins: Successes)
        requires self.valid(stack), !self.missing(empty, rows, wins),
        ensures
            reports_attempts(stack, self.attempts_row(empty), self.admission_row(empty),
                self.epochs(empty), rows, wins),
            self.current.is_some() ==> {
                let (record, epoch, _, _) = self.current.unwrap();
                reports_claims(rows, record, false)
                    && (epoch.is_some() ==> reports_claims(rows, epoch.unwrap(), true))
            },
            forall|i: int| 0 <= i < self.epochs(empty).len() ==> {
                let candidate = #[trigger] reserved(self.attempts_row(empty), i as nat);
                candidate.is_some() ==> {
                    let (record, epoch, _, _) = candidate.unwrap();
                    reports_claims(rows, record, false)
                        && (epoch.is_some() ==> reports_claims(rows, epoch.unwrap(), true))
                }
            },
    {
        let (prefix, log) = self.attempts;
        let (losses, seen, view, _) = self.admission;
        assert forall|at: nat| !(#[trigger] missing_edit(self.head, losses, seen, empty, wins, at)) by {
            assert(!self.missing_at(empty, rows, wins, None, at));
        }
        assert forall|at: nat| !(#[trigger] missing_edit(self.head, prefix.0, log, empty, wins, at)) by {
            assert(!self.missing_at(empty, rows, wins, None, at));
        }
        account_edits(self.head, losses, seen, empty, wins);
        let admission = project_admission(self.head, losses, view, seen, span(seen).0, empty, wins);
        assert(admission == self.admission_row(empty));
        account_edits(self.head, prefix.0, log, empty, wins);
        let row = project_attempts(stack, self.head, self.attempts, self.immediate, self.current,
            span(log).0, empty, wins, retries(prefix));
        assert(row == self.attempts_row(empty));
        if prefix.1.is_some() {
            assert forall|at: nat| !(#[trigger] missing_birth(rows, prefix.1.unwrap().1, false, at)) by {
                assert(!self.missing_at(empty, rows, wins, Some(false), at));
            }
            account_births(rows, prefix.1.unwrap().1, false);
        }
        let epochs = self.epochs(empty);
        assert forall|i: int| 0 <= i < epochs.len() implies {
            let (misses, entered, returned) = #[trigger] epochs[i];
            let candidate = reserved(row, i as nat);
            &&& stack.epoch_retries(misses, entered, returned)
            &&& misses.len() > 0 ==> candidate.is_some()
                && reports_claims(rows, misses.last().1.snapshot, true)
            &&& candidate.is_some() ==> {
                let (record, epoch, _, _) = candidate.unwrap();
                reports_claims(rows, record, false)
                    && (epoch.is_some() ==> reports_claims(rows, epoch.unwrap(), true))
            }
        } by {
            let candidate = reserved(row, i as nat);
            if candidate.is_some() {
                if i >= 2 {
                    assert(prefix.0.dom().contains((i - 2) as nat));
                }
                assert(stack.reserved_candidate(candidate.unwrap()));
                reveal(BankedLifo::reserved_candidate);
                let (record, epoch, _, _) = candidate.unwrap();
                assert forall|at: nat| !(#[trigger] missing_birth(rows, record, false, at)) by {
                    assert(!self.missing_at(empty, rows, wins, Some(false), at));
                }
                account_births(rows, record, false);
                if epoch.is_some() {
                    assert forall|at: nat| !(#[trigger] missing_birth(rows, epoch.unwrap(), true, at)) by {
                        assert(!self.missing_at(empty, rows, wins, Some(true), at));
                    }
                    account_births(rows, epoch.unwrap(), true);
                }
            }
            let (misses, entered, returned) = epochs[i];
            if misses.len() > 0 {
                reveal(BankedLifo::ordered_epoch_misses);
                reveal(BankedLifo::epoch_miss_progress);
                assert(stack.epoch_retries(misses, entered, returned));
                assert(stack.epoch_miss_progress(misses[misses.len()-1], entered, returned));
                let last = misses.last().1.snapshot;
                assert forall|at: nat| !(#[trigger] missing_birth(rows, last, true, at)) by {
                    assert(!self.missing_at(empty, rows, wins, Some(true), at));
                }
                account_births(rows, last, true);
            }
        }
        assert(reserved(row, 1) == self.current);
        assert(stack.epoch_retries(epochs[1].0, epochs[1].1, epochs[1].2));
        assert forall|i: int| 0 <= i < epochs.len() implies {
            let candidate = #[trigger] reserved(self.attempts_row(empty), i as nat);
            candidate.is_some() ==> {
                let (record, epoch, _, _) = candidate.unwrap();
                reports_claims(rows, record, false)
                    && (epoch.is_some() ==> reports_claims(rows, epoch.unwrap(), true))
            }
        } by {
            assert(stack.epoch_retries(epochs[i].0, epochs[i].1, epochs[i].2));
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn vacancy(stack: BankedLifo) -> u64 {
    stack.encoding.word(0, stack.encoding.empty_id())
}

pub(in crate::pool::banked_lifo) open spec fn rows(calls: Seq<Call>, empty: u64) -> Seq<CallRow> {
    Seq::new(calls.len(), |i: int| calls[i].attempts_row(empty))
}

pub(in crate::pool::banked_lifo) open spec fn wins(calls: Seq<Call>) -> Successes {
    Seq::new(calls.len(), |i: int| (calls[i].admission.3, calls[i].installation))
}

pub(in crate::pool::banked_lifo) open spec fn omitted(stack: BankedLifo, calls: Seq<Call>) -> bool {
    let empty = vacancy(stack);
    exists|i: int| 0 <= i < calls.len()
        && (#[trigger] calls[i]).missing(empty, rows(calls, empty), wins(calls))
}

pub(in crate::pool::banked_lifo) open spec fn outside_event(
    stack: BankedLifo, calls: Seq<Call>, inventory: Option<bool>, at: nat,
) -> bool {
    let empty = vacancy(stack);
    exists|i: int| 0 <= i < calls.len()
        && (#[trigger] calls[i]).missing_at(empty, rows(calls, empty), wins(calls), inventory, at)
}

pub(in crate::pool::banked_lifo) proof fn identify_event(
    stack: BankedLifo, calls: Seq<Call>,
) -> (event: (Option<bool>, nat))
    requires omitted(stack, calls),
    ensures event.1 > 0, outside_event(stack, calls, event.0, event.1),
{
    let empty = vacancy(stack);
    let row = rows(calls, empty);
    let updates = wins(calls);
    let i = choose|i: int| 0 <= i < calls.len()
        && (#[trigger] calls[i]).missing(empty, row, updates);
    let (inventory, at) = choose|inventory: Option<bool>, at: nat|
        #[trigger] calls[i].missing_at(empty, row, updates, inventory, at);
    (inventory, at)
}

pub(in crate::pool::banked_lifo) open spec fn steps(stack: BankedLifo, calls: Seq<Call>) -> nat {
    let empty = vacancy(stack);
    measured_steps(rows(calls, empty), Seq::new(calls.len(), |i: int| calls[i].admission_row(empty)),
        Seq::new(calls.len(), |i: int| calls[i].epochs(empty)), calls.len())
}

/// The execution must supply every actual invocation in entry order,
/// its full receipt at the cutoff and the entry count at each return.
/// The bound applies to the supplied histories. A false omission flag
/// alone cannot establish that every participant or loss was supplied.
pub(in crate::pool::banked_lifo) proof fn account_execution(
    stack: BankedLifo, calls: Seq<Call>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat, completed: nat,
)
    requires
        calls.len() == owners.len(), outstanding(owners, returned, width),
        forall|i: int| 0 <= i < calls.len() ==> (#[trigger] calls[i]).valid(stack)
            && calls[i].returned == returned.dom().contains(i as nat),
    ensures
        !omitted(stack, calls) ==> steps(stack, calls) <= retry_limit(calls.len()),
        !omitted(stack, calls) ==> steps(stack, calls) <= retry_limit(width + returned.len()),
        !omitted(stack, calls) && steps(stack, calls) > retry_limit(width + completed)
            ==> returned.len() > completed,
{
    if omitted(stack, calls) { return; }
    let empty = vacancy(stack);
    let attempts = rows(calls, empty);
    let admissions = Seq::new(calls.len(), |i: int| calls[i].admission_row(empty));
    let epochs = Seq::new(calls.len(), |i: int| calls[i].epochs(empty));
    let successful = wins(calls);
    assert forall|i: int| 0 <= i < attempts.len() implies
        reports_attempts(stack, #[trigger] attempts[i], admissions[i], epochs[i], attempts, successful) by {
        calls[i].account(stack, empty, attempts, successful);
    }
    system_progress(stack, attempts, admissions, epochs, successful, owners, returned, width, completed);
}

/// Give each banked invocation its actual public host. Even a completed
/// detach can still belong to an open drain, for example in a callback.
/// The execution supplies the complete public and banked prefixes.
pub(in crate::pool::banked_lifo) proof fn public_progress(
    stack: BankedLifo, calls: Seq<Call>, bank_owners: Seq<nat>, bank_returns: Map<nat, nat>,
    bank_width: nat, hosts: Seq<nat>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat, completed: nat,
)
    requires
        supplied(stack, calls, bank_owners, bank_returns, bank_width),
        outstanding(owners, returned, width), hosts.len() == calls.len(),
        super::system::distinct_entries(hosts, owners.len()),
        forall|i: int| 0 <= i < calls.len() && returned.dom().contains(#[trigger] hosts[i])
            ==> calls[i].returned,
    ensures
        calls.len() <= width + returned.len(),
        !omitted(stack, calls) ==> steps(stack, calls) <= retry_limit(calls.len()),
        !omitted(stack, calls) ==> steps(stack, calls) <= retry_limit(width + returned.len()),
        !omitted(stack, calls) && steps(stack, calls) > retry_limit(width + completed)
            ==> returned.len() > completed,
{
    super::system::count_entries(hosts, owners, returned, width);
    account_execution(stack, calls, bank_owners, bank_returns, bank_width, completed);
    super::system::monotone_limit(calls.len(), width + returned.len());
    if returned.len() <= completed {
        super::system::monotone_limit(width + returned.len(), width + completed);
    }
}

pub(in crate::pool::banked_lifo) proof fn detached(stack: BankedLifo, call: Call)
    requires call.valid(stack), call.returned,
    ensures !omitted(stack, seq![call]) ==> steps(stack, seq![call]) <= retry_limit(1),
{
    let owners = seq![0nat];
    let open = Map::<nat,nat>::empty();
    let inner = open.insert(0, 1);
    let calls = seq![call];
    assert forall|i: int| 0 <= i < calls.len() implies (#[trigger] calls[i]).valid(stack)
        && calls[i].returned == inner.dom().contains(i as nat) by {
        assert(i == 0);
    }
    public_progress(stack, calls, owners, inner, 1, owners, owners, open, 1, 0);
}

pub(in crate::pool::banked_lifo) open spec fn supplied(
    stack: BankedLifo, calls: Seq<Call>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
) -> bool {
    &&& calls.len() == owners.len() && outstanding(owners, returned, width)
    &&& forall|i: int| 0 <= i < calls.len() ==> (#[trigger] calls[i]).valid(stack)
        && calls[i].returned == returned.dom().contains(i as nat)
}

pub(in crate::pool::banked_lifo) open spec fn bitmap_limit(calls: nat) -> nat {
    2 * record_limit(calls)
}

proof fn monotone_bitmap(before: nat, after: nat)
    requires before <= after,
    ensures bitmap_limit(before) <= bitmap_limit(after),
{
    assert(before * (4 * before + 5) <= after * (4 * after + 5)) by (nonlinear_arith)
        requires 0 <= before <= after;
}

/// A scan may still be waiting for a bit. Its own sample can be newer
/// than any candidate in the supplied rows. An omitted claim therefore
/// names a real bit transition in that sample or in an invocation row.
proof fn account_word(
    sample: Samples, epoch: bool, stack: BankedLifo, calls: Seq<Call>,
    owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
)
    requires
        sample.value().counted(), sample.key() == sample.value().revision,
        supplied(stack, calls, owners, returned, width), !omitted(stack, calls),
        forall|at: nat| !(#[trigger] missing_birth(rows(calls, vacancy(stack)), sample, epoch, at)),
    ensures sample.key() <= bitmap_limit(width + returned.len()),
{
    let empty = vacancy(stack);
    let attempts = rows(calls, empty);
    let successful = wins(calls);
    account_births(attempts, sample, epoch);
    assert forall|i: int| 0 <= i < attempts.len() implies complete_row(#[trigger] attempts[i], successful) by {
        calls[i].account(stack, empty, attempts, successful);
    }
    bound_inventory(attempts, successful, sample, epoch);
    count_invocations(owners, returned, width);
    monotone_bitmap(calls.len(), width + returned.len());
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn bounded_word(sample: Samples, epoch: bool, retries: nat) -> bool {
    forall|stack: BankedLifo, calls: Seq<Call>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat|
        #[trigger] supplied(stack, calls, owners, returned, width) ==>
            retries <= bitmap_limit(width + returned.len()) || omitted(stack, calls)
            || exists|at: nat| #[trigger] missing_birth(rows(calls, vacancy(stack)), sample, epoch, at)
}

pub(in crate::pool::banked_lifo) proof fn pending_word(sample: Samples, epoch: bool, retries: nat)
    requires sample.value().counted(), sample.key() == sample.value().revision, retries <= sample.key(),
    ensures bounded_word(sample, epoch, retries),
{
    reveal(bounded_word);
    assert forall|stack: BankedLifo, calls: Seq<Call>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat|
        #[trigger] supplied(stack, calls, owners, returned, width) implies
            retries <= bitmap_limit(width + returned.len()) || omitted(stack, calls)
            || exists|at: nat| #[trigger] missing_birth(rows(calls, vacancy(stack)), sample, epoch, at) by {
        if !omitted(stack, calls) &&
            !(exists|at: nat| #[trigger] missing_birth(rows(calls, vacancy(stack)), sample, epoch, at)) {
            account_word(sample, epoch, stack, calls, owners, returned, width);
        }
    }
}

impl Call {
    /// Revisions at the winning claims, or zero for an unused inventory.
    /// Each claim includes one additional physical edit after all retries.
    pub(in crate::pool::banked_lifo) open spec fn revisions(self) -> (nat, nat) {
        if self.current.is_none() { (0, 0) }
        else {
            let (record, epoch, _, _) = self.current.unwrap();
            (record.key(), if epoch.is_some() { epoch.unwrap().key() } else { 0nat })
        }
    }
}

proof fn first_revisions(stack: BankedLifo, calls: Seq<Call>)
    requires
        calls.len() > 0, !omitted(stack, calls),
        forall|i: int| 0 <= i < calls.len() ==> (#[trigger] calls[i]).valid(stack),
    ensures
        calls[0].revisions().0 <= bitmap_limit(calls.len()),
        calls[0].revisions().1 <= bitmap_limit(calls.len()),
{
    if calls[0].current.is_none() { return; }
    let empty = vacancy(stack);
    let attempts = rows(calls, empty);
    let successful = wins(calls);
    assert forall|i: int| 0 <= i < attempts.len() implies complete_row(#[trigger] attempts[i], successful) by {
        calls[i].account(stack, empty, attempts, successful);
    }
    let first = calls[0];
    first.account(stack, empty, attempts, successful);
    let (record, epoch, _, _) = first.current.unwrap();
    assert(reports_claims(attempts, record, false));
    bound_inventory(attempts, successful, record, false);
    if epoch.is_some() {
        assert(reports_claims(attempts, epoch.unwrap(), true));
        bound_inventory(attempts, successful, epoch.unwrap(), true);
    }
}

/// Reserve distinct slots through both returns. The bound depends only
/// on the two entries and remains valid if their lifetimes overlap.
pub(in crate::pool::banked_lifo) proof fn completed_pair(stack: BankedLifo, first: Call, second: Call)
    requires first.valid(stack), second.valid(stack), first.returned, second.returned,
    ensures
        retry_limit(2) == 1_500,
        (first.revisions().0 > 0) == first.current.is_some(),
        !omitted(stack, seq![first, second]) ==> first.revisions().0 <= 52 && first.revisions().1 <= 52,
        !omitted(stack, seq![first, second]) ==> steps(stack, seq![first, second]) <= retry_limit(2),
{
    let owners = Seq::<nat>::empty();
    let returned = Map::<nat, nat>::empty();
    assert(retry_limit(2) == 1_500) by (compute_only);
    enter(owners, returned, 2, 0);
    let one = owners.push(0);
    enter(one, returned, 2, 1);
    let two = one.push(1);
    exit(two, returned, 2, 0);
    let after = returned.insert(0, 2);
    exit(two, after, 2, 1);
    let complete = after.insert(1, 2);
    let calls = seq![first, second];
    assert forall|i: int| 0 <= i < calls.len() implies (#[trigger] calls[i]).valid(stack)
        && calls[i].returned == complete.dom().contains(i as nat) by {
        assert(i == 0 || i == 1);
    }
    if first.current.is_some() {
        reveal(BankedLifo::reserved_candidate);
    }
    if !omitted(stack, calls) {
        first_revisions(stack, calls);
        assert(bitmap_limit(2) == 52) by (compute_only);
    }
    public_progress(stack, calls, two, complete, 2, two, two, complete, 2, 1);
}

impl Call {
    pub(in crate::pool::banked_lifo) open spec fn quiet(self) -> bool {
        &&& self.admission.0.len() == 0
        &&& self.attempts.0.0.len() == 0 && self.attempts.0.1.is_none()
        &&& self.immediate.is_none() && self.current.is_none()
    }

    pub(in crate::pool::banked_lifo) proof fn all_accounted(self, empty: u64, calls: Seq<Call>)
        requires self.quiet(),
        ensures !self.missing(empty, rows(calls, empty), wins(calls)),
    {
        let row = self.attempts_row(empty);
        let epochs = self.epochs(empty);
        assert forall|i: int| 0 <= i < epochs.len() implies
            (#[trigger] epochs[i]).0.len() == 0 && reserved(row, i as nat).is_none() by {
            assert(i == 0 || i == 1);
        }
    }
}

/// Before reserving a record the attempt already owns every earlier
/// selector and bitmap loss from this invocation.
pub(in crate::pool::banked_lifo) proof fn start_push(
    stack: BankedLifo, head: LifoHead, attempts: (Flights, Map<nat, CohortMessage>),
    entered: euhedral_weak_memory::thread_view::ThreadView, trials: Seq<TrialRow>,
) -> (active: Call)
    requires stack.bounds_delays(&head, attempts, retries(attempts.0)),
        trials.len() == retries(attempts.0), growth::records(&stack, trials),
    ensures active.starting(stack, head), active.attempts == attempts, active.trials == trials, active.covers_trials(stack),
{
    Call {
        head, admission: (Map::empty(), Map::empty(), entered, None), attempts, trials,
        immediate: None, current: None, installation: None, returned: false,
    }
}

impl Call {
    pub(in crate::pool::banked_lifo) open spec fn starting(self, stack: BankedLifo, head: LifoHead) -> bool {
        &&& self.valid(stack) && self.head == head && !self.returned
        &&& self.current.is_none() && self.immediate.is_none()
        &&& self.admission.3.is_none() && self.installation.is_none()
        &&& self.covers_trials(stack) && self.trials.len() == retries(self.attempts.0)
    }

    pub(in crate::pool::banked_lifo) open spec fn awaiting_epoch(self, stack: BankedLifo, slot: int) -> bool {
        &&& self.valid(stack) && !self.returned
        &&& self.current.is_some() && self.current.unwrap().1.is_none() && self.current.unwrap().3.is_none()
        &&& slot == 2 * stack.capacity() + self.current.unwrap().2.1
        &&& self.admission.3.is_none() && self.installation.is_none()
        &&& self.covers_trials(stack) && self.trials.len() == retries(self.attempts.0)
    }

    pub(in crate::pool::banked_lifo) proof fn reserve(
        self, stack: BankedLifo, head: LifoHead, record: Samples,
        sponsor: (vstd::tokens::InstanceId, nat), slot: int,
    ) -> (waiting: Call)
        requires
            self.starting(stack, head), slot == 2 * stack.capacity() + sponsor.1,
            record.instance_id() == stack.free_records.inventory_id(),
            record.key() == record.value().revision, record.value().counted(),
            record.value().changed_birth == Some(record.key()),
            record.value().change.is_some(), !record.value().change.unwrap().available,
            sponsor.0 == stack.slot_actor_id(), record.value().change.unwrap().record_sponsor == Some(sponsor),
        ensures
            waiting.awaiting_epoch(stack, slot),
            waiting == (Call { current: Some((record, None, sponsor, None)), ..self }),
    {
        reveal(BankedLifo::reserved_candidate);
        Call { current: Some((record, None, sponsor, None)), ..self }
    }

    /// Even the cutoff immediately after claiming an epoch has no
    /// successful comparison and no return. Count this pending invocation
    /// with its own slot, retaining the same record, actor and all scans.
    pub(in crate::pool::banked_lifo) proof fn pending_epoch(
        self, stack: BankedLifo, slot: int, scans: EpochLoop, epoch: Option<Samples>,
    ) -> (pending: Call)
        requires
            self.awaiting_epoch(stack, slot),
            stack.epoch_retries(scans.0, scans.1, scans.2),
            epoch.is_some() ==> {
                let at = epoch.unwrap();
                &&& at.instance_id() == stack.free_epochs.inventory_id()
                &&& at.key() == at.value().revision && at.value().counted()
                &&& at.value().changed_birth == Some(at.key())
                &&& at.value().change.is_some() && !at.value().change.unwrap().available
            },
        ensures
            pending.valid(stack), !pending.returned, pending.installation.is_none(),
            pending.current == Some((self.current.unwrap().0, epoch, self.current.unwrap().2, Some(scans))),
            pending.attempts == self.attempts,
            pending.trials == self.trials, pending.covers_trials(stack),
            pending.trials.len() == retries(pending.attempts.0),
            pending.epochs(vacancy(stack))[1] == scans,
            !omitted(stack, seq![pending]) ==> steps(stack, seq![pending]) <= retry_limit(1),
            !omitted(stack, seq![pending]) ==> pending.revisions().0 <= bitmap_limit(1)
                && pending.revisions().1 <= bitmap_limit(1),
    {
        reveal(BankedLifo::reserved_candidate);
        let proposal = (self.current.unwrap().0, epoch, self.current.unwrap().2, Some(scans));
        let current = Call { current: Some(proposal), ..self };
        assert(current.valid(stack));
        let owners = Seq::<nat>::empty();
        let returned = Map::<nat, nat>::empty();
        enter(owners, returned, 1, 0);
        let calls = seq![current];
        assert forall|i: int| 0 <= i < calls.len() implies (#[trigger] calls[i]).valid(stack)
            && calls[i].returned == returned.dom().contains(i as nat) by {
            assert(i == 0);
        }
        if !omitted(stack, calls) {
            first_revisions(stack, calls);
        }
        account_execution(stack, calls, owners.push(0), returned, 1, 0);
        current
    }
}

} // verus!
