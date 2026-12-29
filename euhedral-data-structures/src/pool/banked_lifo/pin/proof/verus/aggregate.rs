// verus: proven
//! Bound count comparisons across complete proposal receipts.

use super::{TrialRow, all_records, pop_limit, pop_losses, pop_outside, recorded, records};
use crate::pool::banked_lifo::BankedLifo;
use crate::pool::banked_lifo::cohort_admission::proof::verus::execution::{
    Call, account_execution, omitted, rows, steps, vacancy,
};
use crate::pool::banked_lifo::cohort_admission::proof::verus::system::{
    count_invocations, enter, exit, measured_steps, outstanding, retry_limit,
};
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) open spec fn joined(calls: Seq<Call>, end: nat) -> Seq<TrialRow>
    decreases end,
{
    if end == 0 { Seq::empty() }
    else { joined(calls, (end-1) as nat) + calls[end-1].trials }
}

pub(in crate::pool::banked_lifo) open spec fn losses(history: Seq<TrialRow>, end: nat) -> nat
    decreases end,
{
    if end == 0 { 0 }
    else { losses(history, (end-1) as nat) + pop_losses(history, (end-1) as nat) }
}

proof fn concat(stack: BankedLifo, a: Seq<TrialRow>, b: Seq<TrialRow>)
    requires records(&stack, a), records(&stack, b),
    ensures records(&stack, a + b),
{
    reveal(all_records);
    assert forall|i: int| 0 <= i < (a + b).len() implies recorded(&stack, (#[trigger] (a + b)[i]).1) by {
        if i < a.len() { assert((a + b)[i] == a[i]); }
        else { assert((a + b)[i] == b[i - a.len()]); }
    }
}

/// A push has one row per previous retry. A retained pop can also
/// have the admission row. Neither needs a terminal pin outcome to
/// include the comparison losses already observed at the cutoff.
pub(in crate::pool::banked_lifo) proof fn pending(
    stack: BankedLifo, active: Call, current: TrialRow,
) -> (updated: Call)
    requires
        active.valid(stack), active.covers_trials(stack), !active.returned,
        active.trials.len() <= crate::pool::banked_lifo::cohort_admission::progress::retries(active.attempts.0) + 1,
        recorded(&stack, current.1),
    ensures
        updated == (Call { trials: active.trials.push(current), ..active }),
        updated.valid(stack), updated.covers_trials(stack), !updated.returned,
{
    super::append_pending(&stack, active.trials, current);
    Call { trials: active.trials.push(current), ..active }
}

/// At the pin site the enclosing operation is still on the call
/// stack. The row can be joined to its prefix before the pin returns.
#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn usable(stack: BankedLifo, current: TrialRow) -> bool {
    forall|active: Call| active.valid(stack) && #[trigger] active.covers_trials(stack) && !active.returned
        && active.trials.len() <= crate::pool::banked_lifo::cohort_admission::progress::retries(active.attempts.0) + 1
        ==> {
            let next = Call { trials: active.trials.push(current), ..active };
            &&& next.valid(stack) && next.covers_trials(stack) && !next.returned
        }
}

pub(in crate::pool::banked_lifo) proof fn at_cutoff(stack: BankedLifo, current: TrialRow)
    requires recorded(&stack, current.1),
    ensures usable(stack, current),
{
    reveal(usable);
    assert forall|active: Call| active.valid(stack) && #[trigger] active.covers_trials(stack) && !active.returned
        && active.trials.len() <= crate::pool::banked_lifo::cohort_admission::progress::retries(active.attempts.0) + 1
        implies {
            let next = Call { trials: active.trials.push(current), ..active };
            &&& next.valid(stack) && next.covers_trials(stack) && !next.returned
        } by {
        let next = pending(stack, active, current);
    }
}

/// Each push has at most one unfinished or successful attempt beyond
/// the losses. Pop may additionally carry one admission proposal.
pub(in crate::pool::banked_lifo) proof fn count(stack: BankedLifo, calls: Seq<Call>, end: nat)
    requires
        end <= calls.len(),
        forall|i: int| 0 <= i < calls.len() ==> (#[trigger] calls[i]).covers_trials(stack),
    ensures ({
        let empty = vacancy(stack);
        let attempts = rows(calls, empty);
        let admission = Seq::new(calls.len(), |i: int| calls[i].admission_row(empty));
        let epochs = Seq::new(calls.len(), |i: int| calls[i].epochs(empty));
        &&& records(&stack, joined(calls, end))
        &&& joined(calls, end).len() <= measured_steps(attempts, admission, epochs, end) + 2 * end
    }),
    decreases end,
{
    if end > 0 {
        let i = end - 1;
        count(stack, calls, i as nat);
        let current = calls[i];
        assert(current.covers_trials(stack));
        assert(rows(calls, vacancy(stack))[i].2 == current.attempts.0);
        concat(stack, joined(calls, i as nat), current.trials);
    }
}

/// The row identifies its own physical counter and terminal history.
/// The Boolean says whether the unmatched rise was a birth or a pin.
pub(in crate::pool::banked_lifo) open spec fn missing(
    stack: BankedLifo, history: Seq<TrialRow>, event: (nat, bool, nat),
) -> bool {
    pop_outside(&stack, history, event.0, (event.1, event.2))
}

proof fn sum(stack: BankedLifo, history: Seq<TrialRow>, end: nat)
    requires
        records(&stack, history), end <= history.len(),
        forall|event: (nat, bool, nat)| !(#[trigger] missing(stack, history, event)),
    ensures
        losses(history, end) <= (stack.capacity() + 3) * history.len() * end,
    decreases end,
{
    if end > 0 {
        let i = (end-1) as nat;
        sum(stack, history, i);
        let event = pop_limit(&stack, history, i);
        if event.is_some() {
            assert(!missing(stack, history, (i, event.unwrap().0, event.unwrap().1)));
            assert(false);
        }
        let rate = (stack.capacity() + 3) * history.len();
        assert(rate * end == rate * i + rate) by (nonlinear_arith) requires end == i + 1;
    }
}

pub(in crate::pool::banked_lifo) proof fn account(
    stack: BankedLifo, history: Seq<TrialRow>, limit: nat,
) -> (outside: Option<(nat, bool, nat)>)
    requires records(&stack, history), history.len() <= limit,
    ensures
        outside.is_some() == (exists|e: (nat, bool, nat)| #[trigger] missing(stack, history, e)),
        outside.is_some() ==> missing(stack, history, outside.unwrap()),
        losses(history, history.len()) <= (stack.capacity() + 3) * limit * limit || outside.is_some(),
{
    if exists|e: (nat, bool, nat)| #[trigger] missing(stack, history, e) {
        return Some(choose|e: (nat, bool, nat)| #[trigger] missing(stack, history, e));
    }
    sum(stack, history, history.len());
    let n = history.len();
    let factor = stack.capacity() + 3;
    assert(factor * n * n <= factor * limit * limit) by (nonlinear_arith)
        requires n <= limit, factor >= 0;
    None
}

/// Same owner and return clocks as the cohort bound. All invocations
/// sharing the table must be supplied at the execution cutoff. The
/// omission test ranges over the supplied count observations only.
pub(in crate::pool::banked_lifo) proof fn system(
    stack: BankedLifo, calls: Seq<Call>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
) -> (outside: Option<(nat, bool, nat)>)
    requires
        calls.len() == owners.len(), outstanding(owners, returned, width),
        forall|i: int| 0 <= i < calls.len() ==> (#[trigger] calls[i]).valid(stack)
            && calls[i].covers_trials(stack) && calls[i].returned == returned.dom().contains(i as nat),
    ensures ({
        let bound = width + returned.len();
        let limit = retry_limit(bound) + 2 * bound;
        let history = joined(calls, calls.len());
        &&& outside.is_some() ==> missing(stack, history, outside.unwrap())
        &&& history.len() <= steps(stack, calls) + 2 * calls.len()
        &&& outside.is_some() == (exists|e: (nat, bool, nat)| #[trigger] missing(stack, history, e))
        &&& losses(history, history.len()) <= (stack.capacity() + 3) * history.len() * history.len() || outside.is_some()
        &&& !omitted(stack, calls) ==> {
            &&& history.len() <= limit
            &&& losses(history, history.len()) <= (stack.capacity() + 3) * limit * limit || outside.is_some()
        }
    }),
{
    count_invocations(owners, returned, width);
    account_execution(stack, calls, owners, returned, width, returned.len());
    count(stack, calls, calls.len());
    let n = width + returned.len();
    let history = joined(calls, calls.len());
    assert(history.len() <= steps(stack, calls) + 2 * calls.len());
    let outside = account(stack, history, history.len());
    if !omitted(stack, calls) {
        let limit = retry_limit(n) + 2 * n;
        assert(history.len() <= limit);
        let factor = stack.capacity() + 3;
        assert(factor * history.len() * history.len() <= factor * limit * limit)
            by (nonlinear_arith) requires history.len() <= limit, factor >= 0;
    }
    outside
}

pub(in crate::pool::banked_lifo) proof fn pair(stack: BankedLifo, first: Call, second: Call)
    -> (outside: Option<(nat, bool, nat)>)
    requires
        first.valid(stack), second.valid(stack), first.returned, second.returned,
        first.covers_trials(stack), second.covers_trials(stack),
    ensures ({
        let calls = seq![first, second];
        let history = first.trials + second.trials;
        &&& history.len() <= steps(stack, calls) + 4
        &&& outside.is_some() == (exists|e: (nat, bool, nat)| #[trigger] missing(stack, history, e))
        &&& outside.is_some() ==> missing(stack, history, outside.unwrap())
        &&& losses(history, history.len()) <= (stack.capacity() + 3) * history.len() * history.len() || outside.is_some()
    }),
{
    let empty = Map::<nat, nat>::empty();
    let owners = Seq::<nat>::empty();
    enter(owners, empty, 2, 0);
    let one = owners.push(0);
    enter(one, empty, 2, 1);
    let two = one.push(1);
    exit(two, empty, 2, 0);
    let prior = empty.insert(0, 2);
    exit(two, prior, 2, 1);
    let done = prior.insert(1, 2);
    let calls = seq![first, second];
    assert forall|i: int| 0 <= i < calls.len() implies (#[trigger] calls[i]).valid(stack)
        && calls[i].covers_trials(stack) && calls[i].returned == done.dom().contains(i as nat) by {
        assert(i == 0 || i == 1);
    }
    reveal_with_fuel(joined, 3);
    assert(joined(calls, calls.len()) =~= first.trials + second.trials);
    system(stack, calls, two, done, 2)
}

} // verus!
