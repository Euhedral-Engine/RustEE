// verus: proven
#[cfg(verus_keep_ghost)]
use super::clock::{added, nanos};
use std::hint;
use std::thread;
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

/// Busy-spins this many checks before yielding.
const SPINS: u32 = 128;
/// Yields until this many checks before parking.
const YIELDS: u32 = 512;

exec const PARK: Duration
    ensures nanos(PARK) == 10_000,
{
    Duration::from_micros(10)
}

exec const FAR_AHEAD: Duration
    ensures nanos(FAR_AHEAD) == 100 * 365 * 24 * 60 * 60 * 1_000_000_000,
{
    Duration::from_secs(100 * 365 * 24 * 60 * 60)
}

/// The instant `timeout` from now, or one about a hundred years from now when that does not fit.
pub fn deadline_after(timeout: Duration) -> (deadline: Instant)
    ensures exists|now: Instant, far: Duration|
        nanos(far) == 100 * 365 * 24 * 60 * 60 * 1_000_000_000
            && deadline == #[trigger] deadline_from(now, timeout, far),
{
    let now = Instant::now();
    let far = FAR_AHEAD;
    let deadline = match now.checked_add(timeout) {
        Some(time) => time,
        None => now.checked_add(far).unwrap_or(now),
    };
    proof { assert(deadline == deadline_from(now, timeout, far)); }
    deadline
}

pub closed spec fn deadline_from(now: Instant, timeout: Duration, far: Duration) -> Instant {
    match added(now, timeout) {
        Some(deadline) => deadline,
        None => match added(now, far) { Some(value) => value, None => now },
    }
}

enum Backoff {
    Spin,
    Yield,
    Park,
}

#[inline]
fn backoff(checks: u32) -> (action: Backoff)
    ensures
        action is Spin == (checks < 128),
        action is Yield == (128 <= checks < 512),
        action is Park == (checks >= 512),
{
    if checks < SPINS {
        Backoff::Spin
    } else if checks < YIELDS {
        Backoff::Yield
    } else {
        Backoff::Park
    }
}

/// Waits while `condition` is true. Spins briefly, then yields, then parks in short naps.
#[verifier::exec_allows_no_decreases_clause]
pub fn await_while(condition: impl FnMut() -> bool)
    requires condition.requires(()),
    ensures condition.ensures((), false),
{
    let mut checks: u32 = 0;
    let ghost mut attempts: nat = 0;
    let mut test = condition;
    loop
        invariant
            test == condition,
            condition.requires(()),
            checks == if attempts < u32::MAX { attempts } else { u32::MAX as nat },
    {
        let again = test();
        proof { assert(test.ensures((), again)); }
        if !again {
            return;
        }
        pause(checks, Ghost(attempts));
        checks = checks.saturating_add(1);
        proof { attempts = attempts + 1; }
    }
}

#[inline]
fn pause(checks: u32, Ghost(attempts): Ghost<nat>)
    requires checks == if attempts < u32::MAX { attempts } else { u32::MAX as nat },
{
    match backoff(checks) {
        Backoff::Spin => {
            proof { assert(attempts < 128); }
            #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
            hint::spin_loop();
        },
        Backoff::Yield => {
            proof { assert(128 <= attempts < 512); }
            #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
            thread::yield_now();
        },
        Backoff::Park => {
            let duration = PARK;
            proof { assert(attempts >= 512 && nanos(duration) == 10_000); }
            #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
            thread::park_timeout(duration);
        },
    }
}

#[inline]
#[verifier::exec_allows_no_decreases_clause]
pub(crate) fn retry<T, U>(value: T, attempt: impl Fn(T) -> Result<U, T>)
    -> ((done, trace): (U, Ghost<Seq<T>>))
    requires forall|pending: T| #[trigger] attempt.requires((pending,)),
    ensures
        trace@.len() > 0,
        trace@[0] == value,
        forall|i: int| 0 <= i < trace@.len() - 1 ==>
            #[trigger] attempt.ensures((trace@[i],), Err(trace@[i + 1])),
        attempt.ensures((trace@.last(),), Ok(done)),
{
    let mut checks = 0u32;
    let mut pending = value;
    let ghost mut trace = seq![value];
    loop
        invariant
            forall|candidate: T| #[trigger] attempt.requires((candidate,)),
            trace.len() > 0,
            trace[0] == value,
            trace.last() == pending,
            checks == if trace.len() - 1 < u32::MAX { trace.len() - 1 } else { u32::MAX as int },
            forall|i: int| 0 <= i < trace.len() - 1 ==>
                #[trigger] attempt.ensures((trace[i],), Err(trace[i + 1])),
    {
        match attempt(pending) {
            Ok(done) => return (done, Ghost(trace)),
            Err(returned) => {
                proof {
                    let next = trace.push(returned);
                    assert forall|i: int| 0 <= i < next.len() - 1 implies
                        #[trigger] attempt.ensures((next[i],), Err(next[i + 1])) by {
                        if i < trace.len() - 1 {
                            assert(next[i] == trace[i] && next[i + 1] == trace[i + 1]);
                        } else {
                            assert(next[i] == pending && next[i + 1] == returned);
                        }
                    }
                    trace = next;
                }
                pending = returned;
            },
        }
        pause(checks, Ghost((trace.len() - 2) as nat));
        checks = checks.saturating_add(1);
    }
}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/utils/spin_wait.rs"]
mod tests;
