// verus: trusted
//! Cold-path thread waiter list backed by [`LifecycleMutex`].
//!
//! Intended for start, stop, and rebalance waits where normal hot-path traffic never touches the
//! list and a cold transition wakes every parked waiter.

use super::LifecycleMutex;
use registrations::Registrations;

mod registrations;
#[cfg(verus_keep_ghost)]
#[path = "waiters/verus/specifications.rs"]
mod specifications;
mod wait;
use std::fmt;
use std::sync::Arc;
use std::thread::{self, Thread};
use std::time::{Duration, Instant};
use vstd::prelude::*;

fn same_thread(left: &Thread, right: &Thread) -> bool {
    left.id() == right.id()
}

fn same_registration(left: &Arc<Thread>, right: &Arc<Thread>) -> bool {
    Arc::ptr_eq(left, right)
}

verus! {
#[verifier::external_body]
fn strong_owners(entry: &Arc<Thread>) -> (count: usize) {
    Arc::strong_count(entry)
}
} // verus!

verus! {
/// Returns the handle observed by the call to the standard unpark primitive.
#[verifier::external_body]
fn unpark(entry: &Arc<Thread>) -> (observed: Ghost<Arc<Thread>>)
    ensures observed@ == *entry,
{
    entry.unpark();
    Ghost::assume_new()
}
} // verus!

verus! {

#[allow(dead_code, reason = "only the proof reads the observation")]
pub ghost struct ConditionObservation {
    satisfied: bool,
}

impl ConditionObservation {
    pub closed spec fn satisfied(&self) -> bool {
        self.satisfied
    }
}

#[allow(dead_code, reason = "only the proof reads the observation")]
pub ghost struct DeadlineObservation {
    deadline: Instant,
    measured_at: Instant,
    remaining: Option<Duration>,
}

impl DeadlineObservation {
    pub closed spec fn deadline(&self) -> Instant {
        self.deadline
    }

    pub closed spec fn elapsed(&self) -> bool {
        clock_tick(self.measured_at) >= clock_tick(self.deadline)
    }

    pub closed spec fn remaining(&self) -> Option<Duration> {
        self.remaining
    }
}

#[allow(dead_code, reason = "only the proof reads the observation")]
pub ghost struct RegistrationObservation {
    listed: bool,
}

impl RegistrationObservation {
    pub closed spec fn listed(&self) -> bool {
        self.listed
    }
}

pub proof fn registration_observation(listed: bool) -> (observed: RegistrationObservation)
    ensures observed.listed() == listed,
{
    RegistrationObservation { listed }
}

#[verifier::external_body]
fn park(Ghost(condition): Ghost<ConditionObservation>, Ghost(registration): Ghost<RegistrationObservation>)
    requires !condition.satisfied(), registration.listed(),
{
    #[allow(
        clippy::disallowed_methods,
        reason = "LIFECYCLE(C16): cold waiter list park"
    )]
    thread::park();
}

#[verifier::external_body]
fn park_timeout(
    left: Duration,
    Ghost(condition): Ghost<ConditionObservation>,
    Ghost(registration): Ghost<RegistrationObservation>,
    Ghost(deadline): Ghost<DeadlineObservation>,
)
    requires
        !condition.satisfied(),
        registration.listed(),
        deadline.remaining() == Some(left),
        !deadline.elapsed(),
{
    #[allow(
        clippy::disallowed_methods,
        reason = "LIFECYCLE(H10): cold waiter list timed park"
    )]
    thread::park_timeout(left);
}

pub uninterp spec fn clock_tick(time: Instant) -> int;

#[verifier::external_body]
fn evaluate<F: FnMut() -> bool>(done: &mut F) -> (observation: (bool, Ghost<ConditionObservation>))
    ensures observation.0 == observation.1@.satisfied(),
{
    (done(), Ghost::assume_new())
}

#[verifier::external_body]
fn remaining(deadline: Instant) -> (observation: (Option<Duration>, Ghost<DeadlineObservation>))
    ensures
        observation.1@.deadline() == deadline,
        observation.0 == observation.1@.remaining(),
        observation.0.is_none() == observation.1@.elapsed(),
{
    let left = deadline.saturating_duration_since(Instant::now());
    (if left.is_zero() { None } else { Some(left) }, Ghost::assume_new())
}

} // verus!

verus! {
/// One active wait's share of the calling thread's registration.
struct WaiterGuard<'a> {
    waiters: &'a Waiters,
    current: Thread,
    registration: Option<Arc<Thread>>,
}

impl WaiterGuard<'_> {
    #[verifier::external_body]
    fn register(&mut self) {
        self.registration = Some(self.waiters.threads.lock().register(&self.current));
    }

    #[verifier::external_body]
    fn release_registration(&mut self) {
        if let Some(registration) = self.registration.take() {
            self.waiters.threads.lock().release(&registration);
        }
    }
}
} // verus!

impl Drop for WaiterGuard<'_> {
    fn drop(&mut self) {
        self.release_registration();
    }
}

verus! {
/// A cold-path list of parked threads waiting for a condition to become true.
///
/// Thread safe. Waiting and waking are cold-path operations. Acquiring the list's
/// [`LifecycleMutex`] inside a [`HotScope`](super::HotScope) triggers a violation in debug builds.
pub struct Waiters {
    threads: LifecycleMutex<Registrations>,
}
} // verus!

impl Waiters {
    /// Creates an empty waiter list.
    pub const fn new() -> Self {
        Self {
            threads: LifecycleMutex::new(Registrations::new()),
        }
    }
}

impl Default for Waiters {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Waiters {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Waiters").finish_non_exhaustive()
    }
}
