// verus: proven
#[cfg(verus_keep_ghost)]
use super::DeadlineObservation;
#[cfg(verus_keep_ghost)]
use super::attempt::ConditionObservation;
use super::attempt::{RegisteredAttempt, check_deadline, evaluate, evaluate_registered};
#[cfg(verus_keep_ghost)]
use super::registrations::WakeReceipt;
use super::registrations::{JoinReceipt, Registrations, ReleaseReceipt};
use super::{ActiveRegistration, same_live_registration};
use super::{WaiterGuard, Waiters, park, park_timeout, remaining};
use std::thread;
use std::time::Instant;
use vstd::prelude::*;

verus! {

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

    fn register(&mut self, Ghost(index): Ghost<nat>)
        -> (out: (Ghost<JoinReceipt>, Tracked<RegisteredAttempt>))
        ensures
            out.1@.owner() == *final(self).waiters,
            Some(out.1@.generation()) == final(self).generation(),
            out.1@.index() == index,
            out.0@.owner() == Some(*old(self).waiters),
            final(self).registration.is_some(),
            final(self).registration.unwrap().entry == out.0@.entry(),
            out.0@.inserted() && old(self).registration.is_some()
                && old(self).registration.unwrap().removes
                ==> out.0@.entry().generation() != old(self).registration.unwrap().entry.generation(),
            final(self).registration.unwrap().removes == (
                out.0@.inserted() || match old(self).registration {
                    Some(previous) => previous.removes && previous.entry.id() == out.0@.entry().id(),
                    None => false,
                }
            ),
            final(self).waiters == old(self).waiters,
            final(self).current == old(self).current,
    {
        let (mut held, _) = self.waiters.threads.lock_observed();
        #[allow(unused_mut, reason = "the proof borrows the fresh authority mutably")]
        let (entry, inserted, joined, mut fresh) =
            Registrations::register_locked(self.waiters, &mut held, &self.current);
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
        let tracked registered = RegisteredAttempt::from_join(joined@, index);
        self.registration = Some(ActiveRegistration { entry, removes, authority });
        (joined, Tracked(registered))
    }

    pub(super) fn release_registration(&mut self) -> (released: Ghost<Option<ReleaseReceipt>>)
        ensures
            released@.is_some() == (old(self).registration.is_some() && old(self).registration.unwrap().removes),
            released@.is_some() ==> released@.unwrap().owner() == *old(self).waiters
                && released@.unwrap().generation() == old(self).registration.unwrap().entry.generation()
                && released@.unwrap().precise(),
            final(self).registration.is_none(),
            final(self).waiters == old(self).waiters,
            final(self).current == old(self).current,
    {
        let active = match self.registration.take() {
            Some(active) => active,
            _absent @ None => return Ghost(None),
        };
        proof { use_type_invariant(&active); }
        if !active.removes {
            return Ghost(None);
        }
        let tracked authority = active.authority.get().tracked_unwrap();
        let (mut held, _) = self.waiters.threads.lock_observed();
        let _released = Registrations::unregister_locked(
            self.waiters, &mut held, &active.entry, Tracked(authority),
        );
        Ghost(Some(_released@))
    }


}

impl Waiters {
    fn finish_wait(guard: &mut WaiterGuard<'_>)
        requires old(guard).generation().is_some(),
        ensures final(guard).generation().is_none(),
    {
        let _released = guard.release_registration();
        assert(_released@.is_some() == old(guard).registration.unwrap().removes);
        proof {
            if _released@.is_some() {
                assert(_released@.unwrap().precise());
            }
        }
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
        ensures
            wake@.drain().owner() == *self,
            wake@.notified() == wake@.drain().before(),
            wake@.drain().unique_threads(),
    )]
    pub fn wake_all(&self) {
        let (entries, drain, pending) = {
            let (mut held, _) = self.threads.lock_observed();
            Registrations::take_locked(self, &mut held)
        };
        let _wake = Registrations::wake(entries, drain, pending);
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
                attempt > 0 ==> guard.generation().is_some(),
        {
            proof { attempt = attempt + 1; }
            let (_, registered) = guard.register(Ghost(attempt));
            let (next, ready, _observed, checked) = evaluate_registered(done, registered);
            done = next;
            if ready {
                break _observed;
            }
            // A nested wait can consume the wake that drained our registration.
            let (registered, permit) = guard.observe_registration(checked, Ghost(attempt));
            if !registered {
                continue;
            }
            park(&guard, Ghost(attempt), permit);
            let (next, ready, _observed) = evaluate(done);
            done = next;
            if ready {
                break _observed;
            }
        } };
        Self::finish_wait(&mut guard);
        proof! { assert(guard.generation().is_none()); }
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
                attempt > 0 ==> guard.generation().is_some(),
        {
            proof { attempt = attempt + 1; }
            let (_, registered) = guard.register(Ghost(attempt));
            let (next, ready, _observed, checked) = evaluate_registered(done, registered);
            done = next;
            if ready {
                break (true, Ghost(Ok(_observed@)));
            }
            let (left, _deadline, checked) = check_deadline(deadline, checked);
            let Some(left) = left else {
                break (false, Ghost(Err(_deadline@)));
            };
            let (registered, permit) = guard.observe_registration(checked, Ghost(attempt));
            if !registered {
                continue;
            }
            park_timeout(left, &guard, Ghost(attempt), permit);
            let (next, ready, _observed) = evaluate(done);
            done = next;
            if ready {
                break (true, Ghost(Ok(_observed@)));
            }
        } };
        Self::finish_wait(&mut guard);
        proof! { assert(guard.generation().is_none()); }
        proof_with! { |= _outcome }
        found
    }
}
