// verus: trusted
//! Cold-path thread waiter list backed by [`LifecycleMutex`].
//!
//! Intended for start, stop, and rebalance waits where normal hot-path traffic never touches the
//! list and a cold transition wakes every parked waiter.

use super::LifecycleMutex;
use registrations::{Registrations, RemovalAuthority};

mod attempt;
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
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;

fn same_thread(left: &Thread, right: &Thread) -> bool {
    left.id() == right.id()
}

verus! {
struct Registration {
    #[allow(dead_code, reason = "only the proof reads the live allocation address")]
    address: usize,
    #[allow(dead_code, reason = "the generation is used by the proof")]
    generation: Ghost<Loc>,
    thread: Thread,
}

impl Registration {
    spec fn id(&self) -> usize {
        self.address
    }

    spec fn generation(&self) -> Loc {
        self.generation@
    }

    #[verifier::external_body]
    fn allocate(thread: &Thread, generation: Ghost<Loc>) -> (entry: Arc<Self>)
        ensures entry.thread == *thread, entry.generation() == generation@,
    {
        Arc::<Self>::new_cyclic(|allocation| Self {
            address: allocation.as_ptr().addr(),
            generation,
            thread: thread.clone(),
        })
    }
}

// Both references keep their allocations live. A later allocation can reuse an address only
// after the old registration has no remaining owner.
#[verifier::external_body]
fn same_live_registration(left: &Arc<Registration>, right: &Arc<Registration>) -> (same: bool)
    ensures
        same == (left.id() == right.id()),
        same ==> left.generation() == right.generation(),
        same ==> specifications::same_thread_spec(left.thread, right.thread),
{
    Arc::ptr_eq(left, right)
}
} // verus!

mod notification {
    use super::Registration;
    use super::registrations::WakeOne;
    use std::sync::Arc;
    use vstd::prelude::*;

    verus! {

    #[allow(dead_code, reason = "only the proof reads the unpark observation")]
    pub(super) tracked struct UnparkObservation {
        ghost entry: Arc<Registration>,
    }

    impl UnparkObservation {
        pub(super) closed spec fn entry(&self) -> Arc<Registration> {
            self.entry
        }
    }

    /// Notifies the exact thread named by the wake obligation.
    #[verifier::external_body]
    pub(super) fn unpark(entry: &Arc<Registration>, Tracked(one): Tracked<WakeOne>)
        -> (observed: Tracked<UnparkObservation>)
        requires one.entry() == *entry,
        ensures observed@.entry() == *entry,
    {
        entry.thread.unpark();
        Tracked::assume_new()
    }

    } // verus!
}

verus! {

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

#[verifier::external_body]
#[inline]
fn park<F: FnMut() -> bool>(
    _guard: &WaiterGuard<'_>,
    _callback: &attempt::Callback<F>,
    Ghost(index): Ghost<nat>,
    Tracked(ready): Tracked<attempt::ParkPermission>,
)
    requires ready.for_guard(_guard), ready.index() == index, ready.untimed(),
        ready.callback_revision() == _callback.revision(),
{
    #[allow(
        clippy::disallowed_methods,
        reason = "LIFECYCLE(C16): cold waiter list park"
    )]
    thread::park();
}

#[verifier::external_body]
#[inline]
fn park_timeout<F: FnMut() -> bool>(
    left: Duration,
    _guard: &WaiterGuard<'_>,
    _callback: &attempt::Callback<F>,
    Ghost(index): Ghost<nat>,
    Tracked(ready): Tracked<attempt::ParkPermission>,
)
    requires ready.for_guard(_guard), ready.index() == index, ready.remaining() == Some(left),
        ready.callback_revision() == _callback.revision(),
{
    #[allow(
        clippy::disallowed_methods,
        reason = "LIFECYCLE(H10): cold waiter list timed park"
    )]
    thread::park_timeout(left);
}

pub uninterp spec fn clock_tick(time: Instant) -> int;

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
struct ActiveRegistration {
    entry: Arc<Registration>,
    removes: bool,
    #[allow(dead_code, reason = "only the checked cleanup reads the removal authority")]
    authority: Tracked<Option<RemovalAuthority>>,
}

impl ActiveRegistration {
    #[verifier::type_invariant]
    pub(super) closed spec fn valid(&self) -> bool {
        self.authority@.is_some() == self.removes
        && (self.removes ==> self.authority@.unwrap().generation() == self.entry.generation())
    }
}

/// One active wait's share of the calling thread's registration.
struct WaiterGuard<'a> {
    waiters: &'a Waiters,
    current: Thread,
    registration: Option<ActiveRegistration>,
}

impl WaiterGuard<'_> {
    spec fn generation(&self) -> Option<Loc> {
        match self.registration {
            Some(active) => Some(active.entry.generation()),
            None => None,
        }
    }
}

impl Registrations {
    // Vec owns the allocation. If growth unwinds, the old entries remain in place.
    #[verifier::external_body]
    fn append_storage(&mut self, entry: Arc<Registration>)
        requires Registrations::unique(old(self).entries().push(entry)),
        ensures final(self).entries() == old(self).entries().push(entry),
    {
        self.entries.push(entry);
    }

    #[verifier::external_body]
    fn remove_storage(&mut self, index: usize)
        requires
            index < old(self).entries().len(),
            Registrations::unique(old(self).entries().remove(index as int)),
        ensures final(self).entries() == old(self).entries().remove(index as int),
        no_unwind
    {
        self.entries.remove(index);
    }

    #[verifier::external_body]
    fn drain_storage(&mut self) -> (entries: Vec<Arc<Registration>>)
        ensures entries@ == old(self).entries(), final(self).entries().len() == 0,
        no_unwind
    {
        std::mem::take(&mut self.entries)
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
/// Nested waits on the same thread share a registration. Releasing an inner wait
/// preserves the outer wait's active registration. If a wake drains it, the wait
/// registers again when it still needs to park.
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
