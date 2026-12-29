// verus: proven
//! The invocation counted by each public dispatch receipt.

use super::{Detached, Popped, Pushed, SlotCustody};
use crate::pool::banked_lifo::cohort_admission::progress::no_delays;
use crate::pool::banked_lifo::cohort_admission::proof::verus::execution::{
    Call, completed_pair, identify_event, omitted, outside_event, steps, vacancy,
};
use crate::pool::banked_lifo::cohort_admission::proof::verus::system::retry_limit;
use crate::pool::banked_lifo::dispatch::{
    quiet_pop, witnessed_detach, witnessed_pop, witnessed_push,
};
use crate::pool::banked_lifo::free_ids::CandidateLoan;
use crate::pool::banked_lifo::trusted::chain::OwnedChain;
use crate::pool::banked_lifo::trusted::{RawActorRight, SlotActor};
use crate::pool::banked_lifo::{BankedLifo, LifoHead};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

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
        let path = pushed.fallback.unwrap();
        let step = path.installed;
        reveal(BankedLifo::reserved_candidate);
        if step.first.is_some() {
            reveal(BankedLifo::first_push_result);
            let first = step.first.unwrap();
            assert(first.settlement.is_some());
            CandidateLoan::project_installation(first.allocation.claim.unwrap().bit.occupation_id(),
                &head.fast.tagged, first.settlement.unwrap().comparison, first.compared_from, returned);
        } else {
            reveal(BankedLifo::extended_push_result);
            let extension = step.extension.unwrap();
            assert(step.extension.is_some());
            assert(extension.settlement.is_some());
            CandidateLoan::project_installation(extension.allocation.claim.unwrap().bit.occupation_id(),
                &head.fast.tagged, extension.settlement.unwrap().comparison, extension.compared_from, returned);
        }
    }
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

} // verus!
