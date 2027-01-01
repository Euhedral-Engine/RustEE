// verus: proven

#[cfg(not(verus_keep_ghost))]
use crate::utils::math::unsigned_multiply_high;
#[cfg(verus_keep_ghost)]
use crate::verus::math::unsigned_multiply_high;
use vstd::prelude::*;

verus! {

#[inline]
fn ceil_div_positive(value: u64, divisor: u64) -> (quotient: u64)
    requires value > 0, divisor > 0,
    ensures
        quotient as int == 1 + (value as int - 1) / (divisor as int),
        1 <= quotient <= value,
{
    let prior = value - 1;
    assert(prior as int / divisor as int <= prior as int) by (nonlinear_arith)
        requires divisor > 0;
    1 + prior / divisor
}

#[inline]
pub(super) fn pull_bucket(demand: u64, target: u64, handles: u64, ceil: bool) -> (bucket: u64)
    requires target > 0,
    ensures
        demand == 0 || handles < 2 ==> bucket == demand,
        demand > 0 ==> 1 <= bucket <= demand,
        demand > 0 && handles >= 2 ==> {
            let needed = if ceil { 1 + (demand as int - 1) / target as int }
                else { demand as int / target as int };
            let buckets = if needed < 1 { 1 } else if needed > handles { handles as int }
                else { needed };
            bucket as int == 1 + (demand as int - 1) / buckets
        },
{
    if demand == 0 || handles < 2 {
        return demand;
    }
    let needed = if ceil { ceil_div_positive(demand, target) } else { demand / target };
    let buckets = if needed < 1 { 1 } else if needed > handles { handles } else { needed };
    ceil_div_positive(demand, buckets)
}

#[inline]
pub(super) fn pull_outcome(
    result: Option<u64>,
    stopped: bool,
    previously_productive: bool,
    pushed: bool,
) -> (outcome: (u64, bool, bool))
    ensures
        outcome.0 == result.unwrap_or(0),
        outcome.1 == (stopped || outcome.0 == 0),
        result.is_none() || result == Some(0) && stopped ==> outcome.2 == previously_productive,
        result == Some(0) && !stopped ==> outcome.2 == pushed,
        outcome.0 > 0 ==> outcome.2,
{
    let pulled = result.unwrap_or(0);
    let productive = match result {
        Some(0) if !stopped => pushed,
        Some(0) | None => previously_productive,
        Some(_) => true,
    };
    (pulled, stopped || pulled == 0, productive)
}

#[inline]
pub(super) fn take_shuffled<T>(entries: &mut Vec<T>, seed: u64) -> (entry: T)
    requires 0 < old(entries)@.len() <= u64::MAX,
    ensures
        final(entries)@.len() + 1 == old(entries)@.len(),
        ({
            let index = (seed as int * old(entries)@.len()) / 0x1_0000_0000_0000_0000;
            &&& 0 <= index < old(entries)@.len()
            &&& entry == old(entries)@[index]
            &&& final(entries)@ ==
                old(entries)@.update(index, old(entries)@.last()).drop_last()
        }),
{
    let length = entries.len();
    let index = unsigned_multiply_high(seed, length as u64) as usize;
    entries.swap_remove(index)
}

#[inline]
pub(super) fn reclassified_count(count: u64, was_productive: bool, productive: bool) -> (next: u64)
    requires was_productive && !productive ==> count < u64::MAX,
    ensures
        was_productive && !productive ==> next as int == count as int + 1,
        !was_productive && productive && count > 0 ==> next as int == count as int - 1,
        !was_productive && productive && count == 0 ==> next == 0,
        was_productive == productive ==> next == count,
{
    if was_productive && !productive {
        count + 1
    } else if !was_productive && productive {
        count.saturating_sub(1)
    } else {
        count
    }
}

#[inline]
pub(super) fn hold_for_request<T>(
    pending: &mut Option<T>,
    pending_stopped: &mut bool,
    entry: T,
    stopped: bool,
) -> (requeue: Option<T>)
    ensures
        if !stopped && *old(pending_stopped) && old(pending).is_some() {
            &&& *final(pending) == *old(pending)
            &&& *final(pending_stopped)
            &&& requeue == Some(entry)
        } else {
            &&& *final(pending) == Some(entry)
            &&& *final(pending_stopped) == stopped
            &&& requeue == *old(pending)
        },
{
    if !stopped && *pending_stopped && pending.is_some() {
        return Some(entry);
    }
    *pending_stopped = stopped;
    let previous = pending.take();
    *pending = Some(entry);
    previous
}

#[inline]
pub(super) fn release_serviced<T, C>(
    claim: Option<C>,
    release: impl FnOnce(&T, C),
    pending: &mut Option<T>,
    pending_stopped: &mut bool,
    entry: T,
    hold: bool,
    stopped: bool,
) -> (requeue: Option<T>)
    requires claim.is_some() ==> release.requires((&entry, claim.unwrap())),
    ensures
        claim.is_some() ==> release.ensures((&entry, claim.unwrap()), ()),
        if !hold || (!stopped && *old(pending_stopped) && old(pending).is_some()) {
            &&& *final(pending) == *old(pending)
            &&& *final(pending_stopped) == *old(pending_stopped)
            &&& requeue == Some(entry)
        } else {
            &&& *final(pending) == Some(entry)
            &&& *final(pending_stopped) == stopped
            &&& requeue == *old(pending)
        },
{
    if let Some(claim) = claim {
        release(&entry, claim);
    }
    if hold {
        hold_for_request(pending, pending_stopped, entry, stopped)
    } else {
        Some(entry)
    }
}

#[inline]
pub(super) fn take_bucket(limit: u64, bucket: u64) -> (split: (u64, u64))
    ensures
        split.0 == if limit < bucket { limit } else { bucket },
        split.0 as int + split.1 as int == limit as int,
        limit > 0 && bucket > 0 ==> split.1 < limit,
{
    let request = if limit < bucket { limit } else { bucket };
    (request, limit - request)
}

#[inline]
pub(super) fn service_bucket(
    remaining: u64,
    total: u64,
    bucket: u64,
    service: impl FnOnce(u64) -> u64,
) -> (next: (u64, u64))
    requires
        remaining as int + total as int <= u64::MAX,
        forall|request: u64| #[trigger] service.requires((request,)),
        forall|request: u64, pulled: u64|
            #[trigger] service.ensures((request,), pulled) ==> pulled <= request,
    ensures
        next.0 <= remaining,
        remaining > 0 && bucket > 0 ==> next.0 < remaining,
        total <= next.1,
        next.0 as int + next.1 as int <= remaining as int + total as int,
        service.ensures(((remaining - next.0) as u64,), (next.1 - total) as u64),
{
    let (request, remaining) = take_bucket(remaining, bucket);
    let pulled = service(request);
    (remaining, total + pulled)
}

pub(super) enum ServiceCycle {
    Retry,
    Miss,
    Served { remaining: u64, pulled: u64 },
}

#[inline]
#[verifier::exec_allows_no_decreases_clause]
pub(super) fn run_service<State>(
    mut state: State,
    demand: u64,
    handle_count: impl Fn(&State) -> u64,
    step: impl Fn(State, u64) -> (State, ServiceCycle),
) -> (result: (State, u64))
    requires
        forall|s: State| #[trigger] handle_count.requires((&s,)),
        forall|s: State, remaining: u64| #[trigger] step.requires((s, remaining)),
        forall|s: State, remaining: u64, next: (State, ServiceCycle)|
            #[trigger] step.ensures((s, remaining), next)
                ==> (next.1 matches ServiceCycle::Served { remaining: left, pulled } ==>
                    left < remaining && left as int + pulled as int <= remaining as int),
    ensures result.1 <= demand,
{
    let mut remaining = demand;
    let mut total = 0;
    let mut cycles = 0;
    while cycles < handle_count(&state) && remaining > 0
        invariant
            total as int + remaining as int <= demand as int,
            forall|s: State| #[trigger] handle_count.requires((&s,)),
            forall|s: State, left: u64| #[trigger] step.requires((s, left)),
            forall|s: State, left: u64, next: (State, ServiceCycle)|
                #[trigger] step.ensures((s, left), next)
                    ==> (next.1 matches ServiceCycle::Served { remaining: after, pulled } ==>
                        after < left && after as int + pulled as int <= left as int),
    {
        let (next, outcome) = step(state, remaining);
        state = next;
        match outcome {
            ServiceCycle::Retry => {}
            ServiceCycle::Miss => cycles += 1,
            ServiceCycle::Served { remaining: left, pulled } => {
                remaining = left;
                total += pulled;
                cycles = 0;
            }
        }
    }
    (state, total)
}

#[inline]
pub(super) fn scale_acquire_contention(failed: u64, attempts: u64, scale: u64) -> (scaled: u64)
    requires attempts > 0, failed <= attempts,
    ensures
        scaled <= scale,
        scaled as int ==
            (failed as int * scale as int) / attempts as int,
{
    assert(failed as int * scale as int <= u128::MAX as int) by (nonlinear_arith)
        requires 0 <= failed <= u64::MAX, 0 <= scale <= u64::MAX;
    let numerator = failed as u128 * scale as u128;
    assert(numerator as int / attempts as int <= scale as int)
        by (nonlinear_arith)
        requires
            attempts > 0,
            numerator as int == failed as int * scale as int,
            failed <= attempts,
    ;
    (numerator / attempts as u128) as u64
}

} // verus!
