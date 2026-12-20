// verus: proven
#[cfg(verus_keep_ghost)]
use super::registrations::WakeReceipt;
use super::registrations::{JoinReceipt, MembershipObservation, Registrations};
use super::{ActiveRegistration, same_live_registration};
#[cfg(verus_keep_ghost)]
use super::{DeadlineObservation, registration_observation};
use super::{RegistrationObservation, WaiterGuard, Waiters, park, park_timeout, remaining};
use std::thread;
use std::time::Instant;
use vstd::prelude::*;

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

fn evaluate<F: FnMut() -> bool>(mut done: F) -> (after: (F, bool, Ghost<ConditionObservation>))
    requires done.requires(()),
    ensures
        after.0 == done,
        after.0.requires(()),
        done.ensures((), after.1),
        after.1 == after.2@.satisfied(),
{
    let satisfied = done();
    (done, satisfied, Ghost(ConditionObservation { satisfied }))
}

impl<'a> WaiterGuard<'a> {
    fn new(waiters: &'a Waiters) -> (guard: Self)
        ensures guard.waiters == waiters, guard.registration.is_none(),
    {
        Self {
            waiters,
            current: thread::current(),
            registration: None,
        }
    }

    fn register(&mut self) -> (joined: Ghost<JoinReceipt>)
        ensures
            final(self).registration.is_some(),
            final(self).registration.unwrap().entry == joined@.entry(),
            joined@.inserted() && old(self).registration.is_some()
                && old(self).registration.unwrap().removes
                ==> joined@.entry().generation() != old(self).registration.unwrap().entry.generation(),
            final(self).registration.unwrap().removes == (
                joined@.inserted() || match old(self).registration {
                    Some(previous) => previous.removes && previous.entry.id() == joined@.entry().id(),
                    None => false,
                }
            ),
            final(self).waiters == old(self).waiters,
            final(self).current == old(self).current,
    {
        let (mut held, _) = self.waiters.threads.lock_observed();
        let list = &mut *held;
        proof { use_type_invariant(&*list); }
        #[allow(unused_mut, reason = "the proof borrows the fresh authority mutably")]
        let (entry, inserted, joined, mut fresh) = list.register(&self.current);
        let previous = self.registration.take();
        let (removes, authority) = match previous {
            Some(previous) => {
                proof {
                    use_type_invariant(&previous);
                    if inserted && previous.removes {
                        let tracked current = fresh.borrow_mut().tracked_borrow_mut();
                        let tracked prior = previous.authority.borrow().tracked_borrow();
                        current.distinct(prior);
                    }
                }
                if !inserted && previous.removes && same_live_registration(&previous.entry, &entry) {
                    (true, previous.authority)
                } else {
                    (inserted, fresh)
                }
            },
            _absent @ None => (inserted, fresh),
        };
        self.registration = Some(ActiveRegistration { entry, removes, authority });
        joined
    }

    pub(super) fn release_registration(&mut self)
        ensures
            final(self).registration.is_none(),
            final(self).waiters == old(self).waiters,
            final(self).current == old(self).current,
    {
        let active = match self.registration.take() {
            Some(active) => active,
            _absent @ None => return,
        };
        proof { use_type_invariant(&active); }
        if !active.removes {
            return;
        }
        let tracked authority = active.authority.get().tracked_unwrap();
        let (mut held, _) = self.waiters.threads.lock_observed();
        let list = &mut *held;
        proof { use_type_invariant(&*list); }
        list.unregister(&active.entry, Tracked(authority));
    }

    fn observe_registration(&self, Ghost(attempt): Ghost<nat>)
        -> (observation: (bool, Ghost<RegistrationObservation>))
        ensures
            observation.0 == observation.1@.listed(),
            observation.1@.address() == self.address(),
            observation.1@.attempt() == attempt,
    {
        let (listed, _checked): (bool, Ghost<Option<MembershipObservation>>) = match &self.registration {
            Some(active) => {
                let (listed, _membership) = self.waiters.threads.lock_observed().0.contains(&active.entry);
                (listed, Ghost(Some(_membership@)))
            },
            None => (false, Ghost(None)),
        };
        let ghost observed = registration_observation(self, attempt, _checked@);
        (listed, Ghost(observed))
    }

}

} // verus!

#[verus_verify]
impl Waiters {
    /// Drains the current registrations and unparks each registered thread once.
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the wake receipt to the unit return"
    )]
    #[verus_spec(_ =>
        with -> wake: Ghost<WakeReceipt>
        ensures wake@.notified() == wake@.drain().before(), wake@.drain().unique_threads(),
    )]
    pub fn wake_all(&self) {
        let (entries, drain) = self.threads.lock_observed().0.take();
        let _wake = Registrations::wake(entries, drain);
        proof_with! { |= _wake }
        ()
    }

    /// Parks the calling thread until `done()` returns `true`.
    ///
    /// Releases this wait's registration on return or unwind.
    #[allow(
        clippy::unused_unit,
        reason = "the verifier attaches observations to explicit unit expressions"
    )]
    #[verus_spec(_ =>
        with -> completed: Ghost<ConditionObservation>
        requires done.requires(()),
        ensures completed@.satisfied(), done.ensures((), true),
    )]
    #[cfg_attr(
        verus_keep_ghost,
        verifier::loop_isolation(false),
        verifier::exec_allows_no_decreases_clause
    )]
    pub fn park_until(&self, mut done: impl FnMut() -> bool) {
        proof_decl! { let ghost initial = done; }
        let (next, ready, _observed) = evaluate(done);
        done = next;
        if ready {
            return {
                proof_with! { |= _observed }
                ()
            };
        }
        let mut guard = WaiterGuard::new(self);
        proof_decl! { let ghost mut attempt = 0nat; }
        let _completed = verus_exec_expr! { loop
            invariant done == initial, done.requires(()),
        {
            proof { attempt = attempt + 1; }
            guard.register();
            let (next, ready, _observed) = evaluate(done);
            done = next;
            if ready {
                break _observed;
            }
            // A nested wait can consume the wake that drained our registration.
            let (registered, _registration) = guard.observe_registration(Ghost(attempt));
            if !registered {
                continue;
            }
            park(&guard, Ghost(attempt), _observed, _registration);
            let (next, ready, _observed) = evaluate(done);
            done = next;
            if ready {
                break _observed;
            }
        } };
        proof_with! { |= _completed }
        ()
    }

    /// Parks the calling thread until `done()` returns `true` or `Instant::now() >= deadline`.
    ///
    /// Returns `true` when the condition is observed, or `false` when the deadline is observed.
    /// Releases this wait's registration on return or unwind.
    #[verus_spec(found =>
        with -> outcome: Ghost<Result<ConditionObservation, DeadlineObservation>>
        requires done.requires(()),
        ensures
            done.ensures((), found),
            match outcome@ {
                Ok(observed) => found && observed.satisfied(),
                Err(observed) => !found && observed.deadline() == deadline && observed.elapsed(),
            },
    )]
    #[cfg_attr(
        verus_keep_ghost,
        verifier::loop_isolation(false),
        verifier::exec_allows_no_decreases_clause
    )]
    pub fn park_until_deadline(&self, deadline: Instant, mut done: impl FnMut() -> bool) -> bool {
        proof_decl! { let ghost initial = done; }
        let (next, ready, _observed) = evaluate(done);
        done = next;
        if ready {
            proof_decl! { let ghost outcome = Ok(_observed@); }
            return {
                proof_with! { |= Ghost(outcome) }
                true
            };
        }
        let (left, _observed) = remaining(deadline);
        if left.is_none() {
            proof_decl! { let ghost outcome = Err(_observed@); }
            return {
                proof_with! { |= Ghost(outcome) }
                false
            };
        }
        let mut guard = WaiterGuard::new(self);
        proof_decl! { let ghost mut attempt = 0nat; }
        let (found, _outcome) = verus_exec_expr! { loop
            invariant done == initial, done.requires(()),
        {
            proof { attempt = attempt + 1; }
            guard.register();
            let (next, ready, _observed) = evaluate(done);
            done = next;
            if ready {
                break (true, Ghost(Ok(_observed@)));
            }
            let (left, _deadline) = remaining(deadline);
            let Some(left) = left else {
                break (false, Ghost(Err(_deadline@)));
            };
            let (registered, _registration) = guard.observe_registration(Ghost(attempt));
            if !registered {
                continue;
            }
            park_timeout(left, &guard, Ghost(attempt), _observed, _registration, _deadline);
            let (next, ready, _observed) = evaluate(done);
            done = next;
            if ready {
                break (true, Ghost(Ok(_observed@)));
            }
        } };
        proof_with! { |= _outcome }
        found
    }
}
