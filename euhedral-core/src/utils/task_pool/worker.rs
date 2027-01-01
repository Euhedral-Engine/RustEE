// verus: proven
//! A missed claim has one signaled retry. An empty poll rechecks before parking.

use super::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::thread::IsThread;

verus! {

broadcast use group_thread_view_axioms;

impl<T,H> Shared<T,H> {
    pub open spec fn retry_attempt(&self, slot: &WorkerSlot<H>,
        claim: Option<ClaimGuard<'_, Reader<T>>>, a: Retry) -> bool {
        let (signal, mark, event) = a;
        &&& self.needs_poll.exchanged(signal, true)
        &&& slot.parked.written(mark, true, true)
        &&& event.occurred() && event.execution() == execution()
        &&& sequenced_before(signal.0, mark.0) && sequenced_before(mark.0, event)
        &&& sequenced_before(signal.0, event)
        &&& match claim {
            Some(g) => g.cell() == &self.jobs_consumer && g.active()
                && event.kind() == (EventKind::Write { location: self.jobs_consumer.location(), timestamp: g.claim_timestamp(), seq_cst: true }),
            None => event.kind() matches EventKind::FailedCas { location, source: _ }
                && location == self.jobs_consumer.location(),
        }
    }

    #[verifier::prophetic]
    pub open spec fn attempted<P: Fn()>(&self, slot: &WorkerSlot<H>, park: P,
        claim: Option<ClaimGuard<'_, Reader<T>>>, retry: bool, a: Attempt) -> bool {
        let event = if retry { a.1.unwrap().0.2 } else { a.0 };
        &&& a.0.occurred() && a.0.execution() == execution()
        &&& retry == a.1.is_some()
        &&& !retry ==> claim.is_some()
        &&& a.1 matches Some((attempt, clear)) ==> {
            &&& a.0.kind() matches EventKind::FailedCas { location, source: _ }
                && location == self.jobs_consumer.location()
            &&& self.retry_attempt(slot, claim, attempt)
            &&& slot.parked.written(clear, false, true)
            &&& sequenced_before(attempt.2, clear.0)
        }
        &&& match claim {
            Some(g) => g.cell() == &self.jobs_consumer && g.active()
                && event.kind() == (EventKind::Write { location: self.jobs_consumer.location(), timestamp: g.claim_timestamp(), seq_cst: true }),
            None => call_ensures(park, (), ()) && (event.kind() matches EventKind::FailedCas { location, source: _ }
                && location == self.jobs_consumer.location()),
        }
    }
}

} // verus!

#[verus_verify]
impl<T, H> Shared<T, H> {
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> evidence: (Ghost<Retry>, Tracked<IsThread>, Tracked<Observation>)
        requires self.ready(),
        ensures self.retry_attempt(slot, result.0, evidence.0@),
            result.0 matches Some(g) ==> self.acquired(g, final(view)@),
            self.needs_poll.observed(evidence.2@, evidence.0@.0.2.load_timestamp + 1, true),
            result.1.last() == Some(evidence.0@.2), evidence.1@@ == evidence.0@.2.thread(),
            final(view)@.contains(old(view)@),
    )]
    pub fn retry<'a>(
        &'a self,
        slot: &WorkerSlot<H>,
    ) -> (Option<ClaimGuard<'a, Reader<T>>>, LocalOrder) {
        let (mut order, _signal, _signaler, _posted) = {
            proof_with! { Tracked(&mut *view) }
            self.needs_poll.swap(true, Ordering::SeqCst)
        };
        let (_mark, _marker) = verus_exec_expr! {
            slot.parked.mark(true, Ordering::SeqCst, &mut order, Tracked(&mut *view))
        };
        let (guard, _attempt, _claimant, _) = verus_exec_expr! {
            self.jobs_consumer.try_claim_event(&mut order, Tracked(&mut *view))
        };
        proof_decl! {
            _signaler.get().agrees(_marker.get());
            _marker.get().agrees(_claimant.get());
            sequenced_before_transitive(_signal@.0, _mark@.0, _attempt@);
            let ghost retry = (_signal@, _mark@, _attempt@);
        }
        proof_with! { |= (Ghost(retry), _claimant, _posted) }
        (guard, order)
    }

    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> a: Ghost<Attempt>
        requires self.ready(), call_requires(park, ()),
        ensures self.attempted(slot, park, result.0, result.1, a@), final(view)@.contains(old(view)@),
            result.0 matches Some(g) ==> self.acquired(g, final(view)@),
    )]
    #[inline]
    pub fn claim<'a>(
        &'a self,
        slot: &WorkerSlot<H>,
        park: impl Fn(),
    ) -> (Option<ClaimGuard<'a, Reader<T>>>, bool) {
        let (guard, _first, _, _) = verus_exec_expr! {
            self.jobs_consumer.try_claim_event(&mut LocalOrder::begin(), Tracked(&mut *view))
        };
        proof_decl! { let ghost mut retry = None; }
        let result = if guard.is_some() {
            (guard, false)
        } else {
            proof_decl! { let ghost recheck; let tracked claimant; let tracked posted; }
            let (guard, mut order) = {
                proof_with! { Tracked(&mut *view) => (Ghost(recheck), Tracked(claimant), Tracked(posted)) }
                self.retry(slot)
            };
            proof_decl! { let ghost at = view@; }
            if guard.is_none() {
                park();
            }
            let (_clear, _clearer) = verus_exec_expr! {
                slot.parked.mark(false, Ordering::SeqCst, &mut order, Tracked(&mut *view))
            };
            proof! {
                if guard.is_some() { self.jobs_consumer.timestamp_monotone(at, view@); }
                claimant.agrees(_clearer.get());
                retry = Some((recheck, _clear@));
            }
            (guard, true)
        };
        proof_decl! { let ghost attempt = (_first@, retry); }
        proof_with! { |= Ghost(attempt) }
        result
    }

    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> result: Ghost<Idle>
        requires call_requires(park, ())
        ensures
            final(view)@.contains(old(view)@), self.needs_poll.read(result@.0),
            result@.1.is_some() == !result@.0.3,
            result@.1 matches Some((mark, state, sample, clear)) ==> {
                &&& slot.parked.written(mark, true, true) && slot.parked.written(clear, false, true)
                &&& state.0.loc() == self.state.loc() && state.0.hist().get_value(state.2) == Some(state.1)
                &&& self.needs_poll.read(sample)
                &&& sequenced_before(mark.0, sample.0) && sequenced_before(sample.0, clear.0)
                &&& !sample.3 && state.1 != CLOSED ==> call_ensures(park, (), ())
            },
    )]
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "Verus pairs the unit result with an erased receipt"
    )]
    pub fn idle(&self, slot: &WorkerSlot<H>, park: impl Fn()) {
        proof_decl! { let ghost first; let ghost mut checked = None; }
        let pending = {
            proof_with! { Tracked(&mut *view) => Ghost(first) }
            self.needs_poll.load(Ordering::SeqCst)
        };
        if !pending {
            let mut order = LocalOrder::begin();
            let (_mark, _marker) = verus_exec_expr! {
                slot.parked.mark(true, Ordering::SeqCst, &mut order, Tracked(&mut *view))
            };
            let (state, _state) =
                verus_exec_expr! { self.state.read(Ordering::SeqCst, Tracked(&mut *view)) };
            let (pending, _sample, _reader, _) = verus_exec_expr! {
                self.needs_poll.sample(&mut order, Tracked(&mut *view))
            };
            if !pending && !(state & CLOSED != 0 && state & MASK == 0) {
                park();
            }
            let (_clear, _clearer) = verus_exec_expr! {
                slot.parked.mark(false, Ordering::SeqCst, &mut order, Tracked(&mut *view))
            };
            proof! {
                _marker.get().agrees(_reader.get());
                _reader.get().agrees(_clearer.get());
                assert((state & CLOSED != 0 && state & MASK == 0) == (state == CLOSED)) by(bit_vector);
                checked = Some((_mark@, _state@, _sample@, _clear@));
            }
        }
        proof_decl! { let ghost decision = (first, checked); }
        proof_with! { |= Ghost(decision) }
        ()
    }
}

verus! {

impl<T,H> Shared<T,H> {
    #[verifier::prophetic]
    pub open spec fn stepped<'a, F: Fn(&H), R: Fn(T), P: Fn(), C: Fn(ClaimGuard<'a, Reader<T>>) -> PollOutcome<T>>(&self, slot: &WorkerSlot<H>,
        notify: F, run: R, park: P, poll: C, step: Step<'a,T>) -> bool {
        let retried = step.attempt.1.is_some();
        &&& self.attempted(slot, park, step.guard, retried, step.attempt)
        &&& step.guard matches Some(g) ==> self.acquired(g, step.acquired_at)
        &&& step.guard.is_some() == step.poll.is_some()
        &&& step.exit matches Some(w) ==> awakened(&self.workers, notify, w, None)
        &&& step.idle matches Some((first, check)) ==> {
            &&& self.needs_poll.read(first)
            &&& check.is_some() == !first.3
            &&& check matches Some((mark, word, sample, clear)) ==> {
                &&& slot.parked.written(mark, true, true) && slot.parked.written(clear, false, true)
                &&& self.needs_poll.read(sample) && sequenced_before(mark.0, sample.0)
                &&& word.0.loc() == self.state.loc() && word.0.hist().get_value(word.2) == Some(word.1)
                &&& !sample.3 && word.1 != CLOSED ==> call_ensures(park, (), ())
            }
        }
        &&& match step.poll {
            None => step.idle.is_none() && step.exit.is_none(),
            Some(outcome) => {
                &&& call_ensures(poll, (step.guard.unwrap(),), outcome)
                &&& match outcome {
                    PollOutcome::Task(t) => call_ensures(run, (t,), ()) && step.idle.is_none() && step.exit.is_none(),
                    PollOutcome::Empty { shutdown_ready } =>
                        step.exit.is_some() == shutdown_ready && step.idle.is_some() == (!shutdown_ready && !retried),
                }
            },
        }
    }
}

} // verus!

#[verus_verify]
impl<T, H> Shared<T, H> {
    #[inline]
    #[verus_spec(exit =>
        with Tracked(view): Tracked<&mut ViewSeen> -> step: Ghost<Step<'a,T>>
        requires self.ready(), callable(&self.workers, notify), call_requires(park, ()),
            forall|task: T| #[trigger] call_requires(run, (task,)),
            forall|g: ClaimGuard<'a, Reader<T>>, v: ThreadView|
                #[trigger] self.acquired(g, v) ==> poll_claimed.requires((g,)),
        ensures self.stepped(slot, notify, run, park, poll_claimed, step@), exit == step@.exit.is_some(),
            final(view)@.contains(old(view)@),
    )]
    fn step<'a>(
        &'a self,
        slot: &WorkerSlot<H>,
        notify: impl Fn(&H) + Copy,
        run: impl Fn(T),
        park: impl Fn() + Copy,
        poll_claimed: impl Fn(ClaimGuard<'a, Reader<T>>) -> PollOutcome<T> + Copy,
    ) -> bool {
        proof_decl! { let ghost attempt; }
        let (guard, retried) = {
            proof_with! { Tracked(&mut *view) => Ghost(attempt) }
            self.claim(slot, park)
        };
        proof_decl! {
            let ghost claimed = guard;
            let ghost acquired_at = view@;
            let ghost mut poll = None;
            let ghost mut idle = None;
            let ghost mut exit = None;
        }
        let mut done = false;
        if let Some(guard) = guard {
            proof! { assert(self.acquired(guard, acquired_at)); }
            let outcome = poll_claimed(guard);
            proof! { poll = Some(outcome); }
            match outcome {
                PollOutcome::Task(task) => run(task),
                PollOutcome::Empty {
                    shutdown_ready: true,
                } => {
                    let _wake = verus_exec_expr! {
                        wake_all(&self.workers, notify, &mut LocalOrder::begin(), Tracked(None), Tracked(&mut *view))
                    };
                    proof! { exit = Some(_wake@); }
                    done = true;
                }
                PollOutcome::Empty {
                    shutdown_ready: false,
                } => {
                    if !retried {
                        proof_decl! { let ghost check; }
                        proof_with! { Tracked(&mut *view) => Ghost(check) }
                        self.idle(slot, park);
                        proof! { idle = Some(check); }
                    }
                }
            }
        }
        proof_decl! { let ghost step = Step { attempt, acquired_at, guard: claimed, poll, idle, exit }; }
        proof_with! { |= Ghost(step) }
        done
    }

    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> last: Ghost<Step<'a,T>>
        requires self.ready(), index < self.workers.len(), callable(&self.workers, notify),
            call_requires(park, ()), forall|task: T| #[trigger] call_requires(run, (task,)),
            forall|g: ClaimGuard<'a, Reader<T>>, v: ThreadView|
                #[trigger] self.acquired(g, v) ==> poll_claimed.requires((g,)),
        ensures self.stepped(&self.workers[index as int], notify, run, park, poll_claimed, last@),
            last@.exit.is_some(), final(view)@.contains(old(view)@),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus pairs the unit result with an erased receipt"
    )]
    pub fn work<'a>(
        &'a self,
        index: usize,
        notify: impl Fn(&H) + Copy,
        run: impl Fn(T) + Copy,
        park: impl Fn() + Copy,
        poll_claimed: impl Fn(ClaimGuard<'a, Reader<T>>) -> PollOutcome<T> + Copy,
    ) {
        let slot = &self.workers[index];
        proof_decl! { let ghost last: Step<'a, T>; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.ready(), index < self.workers.len(), slot == &self.workers[index as int],
                callable(&self.workers, notify), call_requires(park, ()),
                forall|task: T| #[trigger] call_requires(run, (task,)),
                forall|g: ClaimGuard<'a, Reader<T>>, v: ThreadView|
                    #[trigger] self.acquired(g, v) ==> poll_claimed.requires((g,)),
                view@.contains(old(view)@),
            ensures last.exit.is_some(), self.stepped(slot, notify, run, park, poll_claimed, last), view@.contains(old(view)@),
        ))]
        loop {
            proof_decl! { let ghost step; }
            let exit = {
                proof_with! { Tracked(&mut *view) => Ghost(step) }
                self.step(slot, notify, run, park, poll_claimed)
            };
            if exit {
                proof! { last = step; }
                break;
            }
        }
        proof_with! { |= Ghost(last) }
        ()
    }
}
