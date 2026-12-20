// verus: proven
use super::registrations::Registrations;
#[cfg(verus_keep_ghost)]
use super::{ConditionObservation, DeadlineObservation, registration_observation};
use super::{
    RegistrationObservation, WaiterGuard, Waiters, evaluate, park, park_timeout, remaining,
};
use std::thread;
use std::time::Instant;
use vstd::prelude::*;

verus! {

impl<'a> WaiterGuard<'a> {
    fn new(waiters: &'a Waiters) -> Self {
        Self {
            waiters,
            current: thread::current(),
            registration: None,
        }
    }

    fn observe_registration(&self) -> (observation: (bool, Ghost<RegistrationObservation>))
        ensures observation.0 == observation.1@.listed(),
    {
        let listed = match &self.registration {
            Some(registration) => self.waiters.threads.lock().contains(registration),
            None => false,
        };
        let ghost observed = registration_observation(listed);
        (listed, Ghost(observed))
    }


}

impl Waiters {
    /// Drains and unparks every waiting thread.
    pub fn wake_all(&self) {
        let entries = self.threads.lock().take();
        Registrations::wake(entries);
    }
}

} // verus!

#[verus_verify]
impl Waiters {
    /// Parks the calling thread until `done()` returns `true`.
    ///
    /// Releases this wait's registration on return or unwind.
    #[allow(
        clippy::unused_unit,
        reason = "the verifier attaches observations to explicit unit expressions"
    )]
    #[verus_spec(_ =>
        with -> completed: Ghost<ConditionObservation>
        ensures completed@.satisfied(),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub fn park_until(&self, mut done: impl FnMut() -> bool) {
        let (ready, _observed) = evaluate(&mut done);
        if ready {
            return {
                proof_with! { |= _observed }
                ()
            };
        }
        let mut guard = WaiterGuard::new(self);
        loop {
            guard.register();
            let (ready, _observed) = evaluate(&mut done);
            if ready {
                return {
                    proof_with! { |= _observed }
                    ()
                };
            }
            // A nested wait can consume the wake that drained our registration.
            let (registered, _registration) = guard.observe_registration();
            if !registered {
                continue;
            }
            verus_exec_expr! { park(_observed, _registration) };
            let (ready, _observed) = evaluate(&mut done);
            if ready {
                return {
                    proof_with! { |= _observed }
                    ()
                };
            }
        }
    }

    /// Parks the calling thread until `done()` returns `true` or `Instant::now() >= deadline`.
    ///
    /// Returns `true` when the condition is observed, or `false` when the deadline is observed.
    /// Releases this wait's registration on return or unwind.
    #[verus_spec(found =>
        with -> outcome: Ghost<Result<ConditionObservation, DeadlineObservation>>
        ensures
            match outcome@ {
                Ok(observed) => found && observed.satisfied(),
                Err(observed) => !found && observed.deadline() == deadline && observed.elapsed(),
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub fn park_until_deadline(&self, deadline: Instant, mut done: impl FnMut() -> bool) -> bool {
        let (ready, _observed) = evaluate(&mut done);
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
        loop {
            guard.register();
            let (ready, _observed) = evaluate(&mut done);
            if ready {
                proof_decl! { let ghost outcome = Ok(_observed@); }
                return {
                    proof_with! { |= Ghost(outcome) }
                    true
                };
            }
            let (left, _deadline) = remaining(deadline);
            let Some(left) = left else {
                proof_decl! { let ghost outcome = Err(_deadline@); }
                return {
                    proof_with! { |= Ghost(outcome) }
                    false
                };
            };
            let (registered, _registration) = guard.observe_registration();
            if !registered {
                continue;
            }
            park_timeout(left, _observed, _registration, _deadline);
            let (ready, _observed) = evaluate(&mut done);
            if ready {
                proof_decl! { let ghost outcome = Ok(_observed@); }
                return {
                    proof_with! { |= Ghost(outcome) }
                    true
                };
            }
        }
    }
}
