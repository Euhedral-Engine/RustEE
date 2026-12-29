// verus: proven
//! The invocation counted by each public dispatch receipt.

use super::{Detached, Popped, Pushed, SlotCustody};
use crate::pool::banked_lifo::banks::readers::{changed, missing, recorded, turnover};
use crate::pool::banked_lifo::banks::selectors;
use crate::pool::banked_lifo::cohort_admission::progress::no_delays;
use crate::pool::banked_lifo::cohort_admission::proof::verus::execution::{
    Call, completed_pair, identify_event, omitted, outside_event, steps, vacancy,
};
use crate::pool::banked_lifo::cohort_admission::proof::verus::system::retry_limit;
use crate::pool::banked_lifo::dispatch::{
    quiet_pop, witnessed_detach, witnessed_pop, witnessed_push,
};
use crate::pool::banked_lifo::free_ids::CandidateLoan;
use crate::pool::banked_lifo::gate::traffic::rises;
use crate::pool::banked_lifo::trusted::chain::OwnedChain;
use crate::pool::banked_lifo::trusted::tags::HeadMark;
use crate::pool::banked_lifo::trusted::{RawActorRight, SlotActor};
use crate::pool::banked_lifo::word::CLOSED;
use crate::pool::banked_lifo::{BankedLifo, LifoHead};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, update_success,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

spec fn selected(pushed: Pushed) -> HeadMark {
    if pushed.fallback.is_some() {
        pushed.tagged.2.unwrap().element().1
    } else {
        pushed.tagged.0.unwrap().published.element().1
    }
}

pub(in crate::pool) closed spec fn selector_step(
    head: LifoHead, pushed: Pushed,
) -> (AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData, ThreadView, ThreadView, bool, nat, bool) {
    let mark = selected(pushed);
    let (_, prior, next, step, entered, exited) = mark.publication.unwrap();
    let (n, outside) = selectors::accounted(head.selector_identity(), mark, pushed.tagged.0);
    (prior, next, step, entered, exited, pushed.fallback.is_some(), n, outside)
}

pub(in crate::pool) proof fn account_selector(
    lifo: BankedLifo, head: LifoHead, pushed: Pushed, idx: u32, input: SlotCustody,
    invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_push(pushed, &lifo, &head, idx, input, invoked, returned),
    ensures ({
        let (before, after, step, entered, exited, fallback, changes, outside) = selector_step(head, pushed);
        let old = before.hist().value(step.load_timestamp);
        let new = after.hist().value(step.load_timestamp + 1);
        &&& changes == 1 && !outside
        &&& before.loc() == head.selector_identity().0 && after.loc() == head.selector_identity().0
        &&& step.weak == Some(false) && step.success_order == Ordering::AcqRel
        &&& step.failure_order == Some(Ordering::Acquire)
        &&& update_success(before, after, entered, exited, old, new, Ordering::AcqRel, step)
        &&& old != new && after.hist().value(step.load_timestamp) == old
        &&& if fallback {
            (new >> 32) as u32 == u32::MAX && returned.contains(step.store_message_view)
        } else {
            entered.contains(invoked) && returned.contains(exited) && new as u32 == idx
        }
    }),
{
    head.project_selector_identity();
    let mark = selected(pushed);
    let identity = head.selector_identity();
    if pushed.fallback.is_none() {
        let m = pushed.tagged.0.unwrap();
        ThreadView::contains_refl(m.entered);
        ThreadView::contains_refl(m.exited);
        assert(m.during(identity.0, identity.1, m.entered, m.exited));
    }
    selectors::one_change(identity, mark, pushed.tagged.0);
    reveal(selectors::authentic);
    let (_, prior, next, step, entered, exited) = mark.publication.unwrap();
    assert(next.hist().value(step.load_timestamp + 1) == mark.word);
    assert(prior.hist().contains_timestamp(step.load_timestamp));
    if pushed.fallback.is_some() {
        ThreadView::contains_trans(returned, pushed.checked, step.store_message_view);
    }
}

spec fn tagged(head: LifoHead, view: ThreadView) -> Call {
    Call {
        head, admission: (Map::empty(), Map::empty(), view, None), attempts: no_delays(),
        immediate: None, current: None, installation: None, returned: true,
    }
}

pub(in crate::pool::banked_lifo) closed spec fn publication(
    head: LifoHead, pushed: Pushed, returned: ThreadView,
) -> Call {
    if pushed.fallback.is_none() { tagged(head, pushed.checked) }
    else {
        let path = pushed.fallback.unwrap();
        let actor = (path.held.1.instance_id(), path.held.1.key());
        let step = path.installed;
        let (candidate, cas, entered) = if step.first.is_some() {
            let first = step.first.unwrap();
            let scans = (first.retries, first.reserved, first.last_scan);
            ((first.allocation.claim.unwrap().revision, first.epoch_revision, actor, Some(scans)),
                first.settlement.unwrap().comparison, first.compared_from)
        } else {
            let extension = step.extension.unwrap();
            ((extension.allocation.claim.unwrap().revision, None, actor, None),
                extension.settlement.unwrap().comparison, extension.compared_from)
        };
        Call {
            head, admission: (Map::empty(), Map::empty(), path.entered, None),
            attempts: step.history, immediate: None, current: Some(candidate),
            installation: Some((cas, entered, returned)), returned: true,
        }
    }
}

pub(in crate::pool::banked_lifo::dispatch) proof fn account_push(
    stack: BankedLifo, head: LifoHead, pushed: Pushed,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
    ensures
        publication(head, pushed, returned).valid(stack),
        publication(head, pushed, returned).returned,
        publication(head, pushed, returned).installation.is_some() == pushed.fallback.is_some(),
        publication(head, pushed, returned).current.is_some() == pushed.fallback.is_some(),
{
    if pushed.fallback.is_some() {
        if pushed.fallback.unwrap().installed.first.is_some() {
            account_first(stack, head, pushed, slot, input, invoked, returned);
        } else {
            account_extension(stack, head, pushed, slot, input, invoked, returned);
        }
    }
}

proof fn account_first(
    stack: BankedLifo, head: LifoHead, pushed: Pushed,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires
        witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
        pushed.fallback.is_some(), pushed.fallback.unwrap().installed.first.is_some(),
    ensures publication(head, pushed, returned).valid(stack),
{
    let step = pushed.fallback.unwrap().installed;
    reveal(BankedLifo::reserved_candidate);
    reveal(BankedLifo::first_push_result);
    let first = step.first.unwrap();
    assert(first.settlement.is_some());
    CandidateLoan::project_installation(first.allocation.claim.unwrap().bit.occupation_id(),
        &head.fast.tagged, first.settlement.unwrap().comparison, first.compared_from, returned);
}

proof fn account_extension(
    stack: BankedLifo, head: LifoHead, pushed: Pushed,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires
        witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
        pushed.fallback.is_some(), !pushed.fallback.unwrap().installed.first.is_some(),
    ensures publication(head, pushed, returned).valid(stack),
{
    let step = pushed.fallback.unwrap().installed;
    reveal(BankedLifo::reserved_candidate);
    reveal(BankedLifo::extended_push_result);
    assert(step.extension.is_some());
    let extension = step.extension.unwrap();
    assert(extension.settlement.is_some());
    CandidateLoan::project_installation(extension.allocation.claim.unwrap().bit.occupation_id(),
        &head.fast.tagged, extension.settlement.unwrap().comparison, extension.compared_from, returned);
}

pub(in crate::pool::banked_lifo) closed spec fn removal(head: LifoHead, popped: Popped) -> Call {
    if popped.fallback.is_none() { tagged(head, popped.checked) }
    else {
        let outcome = popped.fallback.unwrap().outcome;
        Call {
            head, admission: outcome.admissions, attempts: outcome.attempts, immediate: outcome.immediate,
            current: outcome.installed, returned: true,
            installation: if outcome.update.is_some() { outcome.update.unwrap().comparison() } else { None },
        }
    }
}

pub(in crate::pool::banked_lifo::dispatch) proof fn account_pop(
    stack: BankedLifo, head: LifoHead, popped: Popped,
    result: Option<u32>, custody: Option<SlotCustody>, invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_pop(popped, &stack, &head, result, custody, invoked, returned),
    ensures
        removal(head, popped).valid(stack), removal(head, popped).returned,
        removal(head, popped).admission.3.is_some() == (popped.fallback.is_some() && result.is_some()),
        quiet_pop(popped) && result.is_none() ==> removal(head, popped).quiet(),
{
}

pub(in crate::pool::banked_lifo) closed spec fn drain(head: LifoHead, receipt: Detached) -> Call {
    if receipt.fallback.is_none() { tagged(head, receipt.checked) }
    else {
        Call {
            head, admission: receipt.fallback.unwrap().outcome.admissions, attempts: no_delays(),
            immediate: None, current: None, installation: None, returned: true,
        }
    }
}

pub(in crate::pool::banked_lifo::dispatch) proof fn account_drain(
    stack: BankedLifo, head: LifoHead, receipt: Detached, first: u32, chain: Option<OwnedChain>,
    actors: Option<Map<nat, (SlotActor, RawActorRight)>>, invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_detach(receipt, &stack, &head, first, chain, actors, invoked, returned),
    ensures
        drain(head, receipt).valid(stack), drain(head, receipt).returned,
        drain(head, receipt).admission.3.is_some() == (receipt.fallback.is_some() && chain.is_some()),
{
}

spec fn pair(stack: BankedLifo, first: Call, second: Call) -> (nat, nat, bool) {
    let calls = seq![first, second];
    (steps(stack, calls), retry_limit(2), omitted(stack, calls))
}

pub(in crate::pool) closed spec fn publish_then_checkout(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, published: ThreadView, popped: Popped,
) -> (nat, nat, bool) {
    pair(stack, publication(head, pushed, published), removal(head, popped))
}

pub(in crate::pool) closed spec fn unmatched(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, published: ThreadView, popped: Popped,
    inventory: Option<bool>, at: nat,
) -> bool {
    let calls = seq![publication(head, pushed, published), removal(head, popped)];
    outside_event(stack, calls, inventory, at)
}

pub(in crate::pool) proof fn identify_unmatched(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, published: ThreadView, popped: Popped,
) -> (event: (Option<bool>, nat))
    requires publish_then_checkout(stack, head, pushed, published, popped).2,
    ensures event.1 > 0, unmatched(stack, head, pushed, published, popped, event.0, event.1),
{
    identify_event(stack, seq![publication(head, pushed, published), removal(head, popped)])
}

pub(in crate::pool) proof fn account_publication_pair(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, slot: u32, input: SlotCustody,
    invoked: ThreadView, published: ThreadView, popped: Popped, result: Option<u32>,
    custody: Option<SlotCustody>, entered: ThreadView, removed: ThreadView,
)
    requires
        witnessed_push(pushed, &stack, &head, slot, input, invoked, published),
        witnessed_pop(popped, &stack, &head, result, custody, entered, removed),
    ensures ({
        let (count, limit, outside) = publish_then_checkout(stack, head, pushed, published, popped);
        limit == 1_500 && (count <= limit || outside)
    }),
{
    account_push(stack, head, pushed, slot, input, invoked, published);
    account_pop(stack, head, popped, result, custody, entered, removed);
    completed_pair(stack, publication(head, pushed, published), removal(head, popped));
}

pub(in crate::pool) closed spec fn checkouts(
    stack: BankedLifo, head: LifoHead, first: Popped, second: Popped,
) -> (nat, nat, bool) {
    pair(stack, removal(head, first), removal(head, second))
}

pub(in crate::pool) proof fn account_empty_pair(
    stack: BankedLifo, head: LifoHead, first: Popped, entered: ThreadView, left: ThreadView,
    second: Popped, next: ThreadView, end: ThreadView,
    a: Option<SlotCustody>, b: Option<SlotCustody>,
)
    requires
        witnessed_pop(first, &stack, &head, None, a, entered, left), quiet_pop(first),
        witnessed_pop(second, &stack, &head, None, b, next, end), quiet_pop(second),
    ensures ({
        let (count, limit, outside) = checkouts(stack, head, first, second);
        limit == 1_500 && count <= limit && !outside
    }),
{
    account_pop(stack, head, first, None, a, entered, left);
    account_pop(stack, head, second, None, b, next, end);
    let a = removal(head, first);
    let b = removal(head, second);
    let calls = seq![a, b];
    a.all_accounted(vacancy(stack), calls);
    b.all_accounted(vacancy(stack), calls);
    assert(!omitted(stack, calls)) by {
        if omitted(stack, calls) {
            let i = choose|i: int| 0 <= i < calls.len() && (#[trigger] calls[i]).missing(vacancy(stack),
                crate::pool::banked_lifo::cohort_admission::proof::verus::execution::rows(calls, vacancy(stack)),
                crate::pool::banked_lifo::cohort_admission::proof::verus::execution::wins(calls));
            assert(i == 0 || i == 1);
        }
    }
    completed_pair(stack, a, b);
}

pub(in crate::pool) closed spec fn startup_gate(head: LifoHead) -> (nat, u64, bool) {
    let gate = head.fast.banks[0];
    let first = gate.first();
    let h = gate.origin().hist();
    (rises(h, first, first).len(), h.value(first), missing(Seq::empty(), gate.loc(), h, first, first))
}

pub(in crate::pool) proof fn account_startup(stack: BankedLifo, head: LifoHead, ns: int)
    requires head.uses(&stack, ns),
    ensures startup_gate(head) == (0nat, 0u64, false),
{
    head.project_links(&stack, ns);
    let gate = head.fast.banks[0];
    let first = gate.first();
    let h = gate.origin().hist();
    assert(gate.head_identity().2 == 0);
    gate.initial_open();
    assert(rises(h, first, first) =~= Set::empty());
    turnover(Seq::empty(), Seq::empty(), Map::empty(), 0, gate.loc(), h, first, first, first, first, 0);
}

pub(in crate::pool) closed spec fn visits(popped: Popped) -> (nat, nat, bool) {
    (popped.readers.ledger.visits, popped.readers.entries.0.len(), popped.fallback.is_none())
}

/// The last failed comparison precedes return. Its gate evidence ends
/// there, while a mismatch can come from the whole completed invocation.
pub(in crate::pool) closed spec fn initial_losses(head: LifoHead, popped: Popped) -> (nat, bool) {
    let log = popped.readers.losses[0];
    (popped.readers.ledger.totals.0, log.len() > 0 && head.fast.interference(0, log.last(), None, seq![popped.readers.entries], 0))
}

pub(in crate::pool) closed spec fn reader_event(
    head: LifoHead, popped: Popped, kind: Option<bool>, at: nat,
) -> bool {
    let gate = head.fast.banks[0];
    let log = popped.readers.losses[0];
    let row = popped.readers.entries;
    let h = log.last().1.point.hist();
    let end = log.last().1.at();
    &&& log.len() > 0
    &&& match kind {
        None => {
            &&& at < row.0.len()
            &&& row.0[at as int].1.0 < row.0[at as int].2.0
            &&& row.0[at as int].1.1 != row.0[at as int].2.1
        },
        Some(true) => gate.first() <= at <= end && h.value(at) >= CLOSED,
        Some(false) => {
            &&& rises(h, gate.first(), end).contains(at)
            &&& forall|slot: (nat, nat)| !(#[trigger] recorded(seq![row], gate.loc(), h, at, slot))
        },
    }
}

proof fn identify_reader_event(head: LifoHead, popped: Popped) -> (event: (Option<bool>, nat))
    requires initial_losses(head, popped).1,
    ensures reader_event(head, popped, event.0, event.1),
{
    let gate = head.fast.banks[0];
    let log = popped.readers.losses[0];
    let row = popped.readers.entries;
    let h = log.last().1.point.hist();
    let end = log.last().1.at();
    if changed(row, 0) {
        let i = choose|i: int| 0 <= i < row.0.len() && {
            let (_, first, last, _) = #[trigger] row.0[i];
            0 <= first.0 < last.0 && first.1 != last.1
        };
        return (None, i as nat);
    }
    if exists|at: nat| gate.first() <= at <= end && #[trigger] h.value(at) >= CLOSED {
        let at = choose|at: nat| gate.first() <= at <= end && #[trigger] h.value(at) >= CLOSED;
        return (Some(true), at);
    }
    assert(missing(seq![row], gate.loc(), h, gate.first(), end));
    let at = choose|at: nat| #[trigger] rises(h, gate.first(), end).contains(at)
        && forall|slot: (nat, nat)| !(#[trigger] recorded(seq![row], gate.loc(), h, at, slot));
    (Some(false), at)
}

proof fn one_reader(head: LifoHead, popped: Popped)
    requires head.fast.wf(), head.fast.counted(popped.readers),
    ensures initial_losses(head, popped).0 <= 2 || initial_losses(head, popped).1,
{
    let log = popped.readers.losses[0];
    let row = popped.readers.entries;
    reveal(crate::pool::banked_lifo::banks::counts::matched);
    assert(log.len() == popped.readers.ledger.totals.0);
    assert(popped.readers.losses[1].len() == popped.readers.ledger.totals.1);
    if log.len() > 0 {
        head.fast.order_readers(row);
        head.fast.bound_counts(0, log, log.len()-1, None, popped.readers, 0, seq![row], seq![0nat], Map::empty(), 1, 0);
    }
}

pub(in crate::pool) proof fn account_reader(
    stack: BankedLifo, head: LifoHead, ns: int, popped: Popped, result: Option<u32>,
    custody: Option<SlotCustody>, invoked: ThreadView, returned: ThreadView,
) -> (alternative: Option<(Option<bool>, nat)>)
    requires head.uses(&stack, ns), witnessed_pop(popped, &stack, &head, result, custody, invoked, returned),
    ensures ({
        let (count, retries, tagged) = visits(popped);
        let (losses, outside) = initial_losses(head, popped);
        &&& count == retries + if tagged { 1nat } else { 0nat }
        &&& alternative.is_some() && alternative.unwrap().0.is_none() ==> alternative.unwrap().1 < retries
        &&& losses <= 2 || outside
        &&& alternative.is_some() == outside
        &&& alternative.is_some() ==> reader_event(head, popped, alternative.unwrap().0, alternative.unwrap().1)
    }),
{
    head.project_links(&stack, ns);
    one_reader(head, popped);
    if initial_losses(head, popped).1 { Some(identify_reader_event(head, popped)) } else { None }
}

} // verus!
