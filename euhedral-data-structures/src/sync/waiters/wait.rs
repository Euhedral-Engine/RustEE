// verus: proven
use super::DeadlineObservation;
use super::attempt::{
    Callback, ConditionObservation, RegisteredAttempt, check_deadline, evaluate_registered,
};
#[cfg(verus_keep_ghost)]
use super::exit::WaitExit;
use super::registrations::LockedList;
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

    fn register<F: FnMut() -> bool>(
        &mut self, _callback: &Callback<F>, Ghost(index): Ghost<nat>,
        Ghost(prior): Ghost<Option<RegisteredAttempt>>,
    )
        -> (out: Tracked<RegisteredAttempt>)
        requires index > 0, old(self).responsible(prior, (index - 1) as nat),
        ensures
            final(self).responsible(final(self).origin(prior, out@), index),
            out@.owner() == *final(self).waiters,
            out@.join().precise(), out@.join().for_thread(final(self).current),
            out@.join().entry() == out@.entry(), out@.join().inserted() == out@.inserted(),
            Some(out@.generation()) == final(self).generation(),
            out@.index() == index,
            out@.callback_revision() == _callback.revision(),
            final(self).registration.is_some(),
            final(self).registration.unwrap().entry == out@.entry(),
            out@.inserted() && old(self).registration.is_some() && old(self).registration.unwrap().removes
                ==> out@.generation() != old(self).registration.unwrap().entry.generation(),
            final(self).registration.unwrap().removes == (
                out@.inserted() || match old(self).registration {
                    Some(previous) => previous.removes && previous.entry.id() == out@.entry().id(),
                    None => false,
                }
            ),
            final(self).waiters == old(self).waiters,
            final(self).current == old(self).current,
    {
        let held = LockedList::acquire(self.waiters);
        #[allow(unused_mut, reason = "the proof borrows the fresh authority mutably")]
        let (entry, inserted, _joined, mut fresh) =
            held.register(&self.current);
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
        let tracked registered = RegisteredAttempt::from_join(_joined.get(), index, _callback.revision());
        self.registration = Some(ActiveRegistration { entry, removes, authority });
        Tracked(registered)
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
        with -> completed: Ghost<(ConditionObservation, WaitExit)>
        requires done.requires(()),
        ensures
            completed@.0.satisfied(), done.ensures((), true),
            completed@.1.finished(*self),
            completed@.1.checks() == completed@.0.revision(),
            completed@.1.attempts() > 0 ==> done.ensures((), false),
    )]
    #[cfg_attr(
        verus_keep_ghost,
        verifier::loop_isolation(false),
        verifier::exec_allows_no_decreases_clause
    )]
    pub fn park_until(&self, done: impl FnMut() -> bool) {
        proof_decl! { let ghost initial = done; }
        let (mut done, ready, _observed) = Callback::new(done).evaluate();
        if ready {
            return {
                proof_decl! {
                    let ghost exit = WaitExit::immediate(*self);
                    let ghost report = (_observed@, exit);
                }
                proof_with! { |= Ghost(report) }
                ()
            };
        }
        let mut guard = WaiterGuard::new(self);
        proof_decl! {
            let ghost mut attempt = 0nat;
            let ghost mut mine: Option<RegisteredAttempt> = None;
            let ghost mut last: Option<RegisteredAttempt> = None;
        }
        let _completed = verus_exec_expr! { loop
            invariant done.function() == initial, done.function().requires(()),
                attempt + 1 <= done.revision() <= 2 * attempt + 1,
                guard.waiters == self,
                guard.responsible(mine, attempt),
        {
            proof { attempt = attempt + 1; }
            let registered = guard.register(&done, Ghost(attempt), Ghost(mine));
            proof {
                mine = guard.origin(mine, registered@);
                last = Some(registered@);
            }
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
            park(&guard, &done, Ghost(attempt), permit);
            let (next, ready, _observed) = done.evaluate();
            done = next;
            if ready {
                break _observed;
            }
        } };
        let _exit = verus_exec_expr! {
            Self::finish_wait(&mut guard, Ghost(last.unwrap()), Ghost(mine), Ghost(done.revision()))
        };
        proof! { assert(guard.generation().is_none()); }
        proof_decl! { let ghost report = (_completed@, _exit@); }
        proof_with! { |= Ghost(report) }
        ()
    }

    /// Parks the calling thread until `done()` returns `true` or `Instant::now() >= deadline`.
    ///
    /// Returns `true` when the condition is observed, or `false` when the deadline is observed.
    /// Releases this wait's registration on return or unwind.
    #[verus_spec(found =>
        with -> outcome: Ghost<(Result<ConditionObservation, DeadlineObservation>, WaitExit)>
        requires done.requires(()),
        ensures
            done.ensures((), found),
            outcome@.1.finished(*self),
            outcome@.1.attempts() > 0 ==> done.ensures((), false),
            match outcome@.0 {
                Ok(observed) => found && observed.satisfied() && observed.revision() == outcome@.1.checks(),
                Err(observed) => !found && observed.deadline() == deadline && observed.elapsed(),
            },
    )]
    #[cfg_attr(
        verus_keep_ghost,
        verifier::loop_isolation(false),
        verifier::exec_allows_no_decreases_clause
    )]
    pub fn park_until_deadline(&self, deadline: Instant, done: impl FnMut() -> bool) -> bool {
        proof_decl! { let ghost initial = done; }
        let (mut done, ready, _observed) = Callback::new(done).evaluate();
        if ready {
            proof_decl! { let ghost outcome: Result<ConditionObservation, DeadlineObservation> = Ok(_observed@); }
            return {
                proof_decl! {
                    let ghost exit = WaitExit::immediate(*self);
                    let ghost report = (outcome, exit);
                }
                proof_with! { |= Ghost(report) }
                true
            };
        }
        let (left, _observed) = remaining(deadline);
        if left.is_none() {
            proof_decl! { let ghost outcome: Result<ConditionObservation, DeadlineObservation> = Err(_observed@); }
            return {
                proof_decl! {
                    let ghost exit = WaitExit::immediate(*self);
                    let ghost report = (outcome, exit);
                }
                proof_with! { |= Ghost(report) }
                false
            };
        }
        let mut guard = WaiterGuard::new(self);
        proof_decl! {
            let ghost mut attempt = 0nat;
            let ghost mut mine: Option<RegisteredAttempt> = None;
            let ghost mut last: Option<RegisteredAttempt> = None;
        }
        let (found, _outcome): (
            bool,
            Ghost<Result<ConditionObservation, DeadlineObservation>>,
        ) = verus_exec_expr! { loop
            invariant done.function() == initial, done.function().requires(()),
                attempt + 1 <= done.revision() <= 2 * attempt + 1,
                guard.waiters == self,
                guard.responsible(mine, attempt),
        {
            proof { attempt = attempt + 1; }
            let registered = guard.register(&done, Ghost(attempt), Ghost(mine));
            proof {
                mine = guard.origin(mine, registered@);
                last = Some(registered@);
            }
            let (next, ready, _observed, checked) = evaluate_registered(done, registered);
            done = next;
            if ready {
                let ghost response: Result<ConditionObservation, DeadlineObservation> = Ok(_observed@);
                break (true, Ghost(response));
            }
            let (left, _deadline, checked) = check_deadline(deadline, checked);
            let Some(left) = left else {
                let ghost response: Result<ConditionObservation, DeadlineObservation> = Err(_deadline@);
                break (false, Ghost(response));
            };
            let (registered, permit) = guard.observe_registration(checked, Ghost(attempt));
            if !registered {
                continue;
            }
            park_timeout(left, &guard, &done, Ghost(attempt), permit);
            let (next, ready, _observed) = done.evaluate();
            done = next;
            if ready {
                let ghost response: Result<ConditionObservation, DeadlineObservation> = Ok(_observed@);
                break (true, Ghost(response));
            }
        } };
        let _exit = verus_exec_expr! {
            Self::finish_wait(&mut guard, Ghost(last.unwrap()), Ghost(mine), Ghost(done.revision()))
        };
        proof! { assert(guard.generation().is_none()); }
        proof_decl! { let ghost report = (_outcome@, _exit@); }
        proof_with! { |= Ghost(report) }
        found
    }
}
