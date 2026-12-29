// verus: proven
//! Cohort pop retry loops from admission through detached fallback.

#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::tags::{CohortReady, MarkObservation};
#[cfg(verus_keep_ghost)]
use super::super::trusted::{ActorPhase, BankedReady, RosterInvariant};
use super::super::{BankedLifo, LifoHead};
use super::attempt::{AdmitStep, RetryStep};
#[cfg(verus_keep_ghost)]
use super::proof::{CohortPop, PopUpdate, RetainedPop};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(result =>
        with Tracked(counter): Tracked<super::super::trusted::slot_actors::RecordCounter>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(mark): Tracked<&MarkObservation>,
            Tracked(roster): Tracked<&RosterInvariant>, Ghost(link_ns): Ghost<int>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> outcome: Tracked<CohortPop>
        requires
            counter.valid(self.slot_actor_id()), counter.used() == 0, counter.visits() == 0,
            self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, old(view)@),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
        ensures
            final(view)@.contains(old(view)@),
            outcome@.progress(self, head),
            old(access).private() && result.is_none() ==> outcome@.admissions.0.len() == 0
                && outcome@.attempts == super::super::cohort_admission::progress::no_delays()
                && outcome@.immediate.is_none(),
            outcome@.custody.is_some() == result.is_some(),
            outcome@.empty.is_some() == result.is_none(),
            outcome@.update.is_some() == result.is_some(),
            outcome@.update.is_some() ==> outcome@.update.unwrap().witnessed(
                self, head, result.unwrap(), outcome@.custody.unwrap(), old(view)@, final(view)@),
            match result {
                Some(slot) => {
                    &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0
                    &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, -1int)
                    &&& self.holds_slot(slot, outcome@.custody.unwrap(), ActorPhase::Returning(slot), final(view)@)
                    &&& outcome@.custody.unwrap().0.attached_to(
                        self.attachment(), slot as nat, head.actor_ordinal(), final(view)@)
                },
                None => {
                    &&& *final(access) == *old(access)
                    &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) == 0
                    &&& outcome@.empty.unwrap().witnessed(self, head, old(view)@, final(view)@)
                },
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::pool::banked_lifo) fn pop_cohort(&self, head: &LifoHead) -> Option<u32> {
        proof_decl! {
            let tracked mut cursor = counter;
            let ghost entered = view@;
            let tracked mut pins = super::super::pin::growth::PopJournal::new(self);
            let ghost mut captured = Seq::empty();
            let tracked mut losses = Map::tracked_empty();
            let ghost mut observed = Map::empty();
            let ghost mut admissions = (losses, observed, view@, None);
            let ghost mut immediate = None;
            let tracked mut retained_opt: Option<RetainedPop<'_>> = None;
        }
        let epoch_id;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                entered == old(view)@,
                head.awaiting_admission(losses, view@),
                pins.matches(self, captured),
                old(access).private() && old(access).count(head.fast.tagged.actor_registration().1) == 0
                    ==> losses.len() == 0,
                super::super::cohort_admission::recorded_losses(losses, observed),
                view@.contains(entered),
                self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, view@),
            invariant_except_break
                captured.len() == 0,
                cursor.valid(self.slot_actor_id()), cursor.index() == counter.index(), cursor.used() == 0,
                cursor.visits() == 0,
                *access == *old(access),
                access.valid(), access.id() == self.slot_actor_id(),
            ensures
                pins.matches(self, captured), captured.len() == 1,
                cursor.valid(self.slot_actor_id()), cursor.index() == counter.index(), cursor.used() <= 1,
                cursor.visits() <= 1,
                head.has_admission(admissions, true),
                immediate.is_some() ==> self.reserved_candidate(immediate.unwrap()),
                retained_opt.is_some() && retained_opt.unwrap().valid(self, head, epoch_id, view@),
                old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0,
                old(access).advanced(*access, head.fast.tagged.actor_registration().1, -1int),
        ))]
        loop {
            proof_decl! {
                let ghost before = view@;
                let tracked attempt;
            }
            let step = {
                proof_with! { Tracked(&mut cursor), Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(mark),
                Tracked(roster), Ghost(link_ns), Tracked(&mut *access), Tracked(&mut pins) => Tracked(attempt) }
                self.try_admit_pop(head)
            };
            match step {
                AdmitStep::Empty => {
                    return {
                        proof_decl! {
                            head.project_cohort(self, link_ns);
                            head.project_cohort_location();
                            let ghost trials = pins.report(self, captured);
                            let tracked outcome = CohortPop {
                                journal: pins, trials,
                                admissions: (losses, observed, before, None), immediate: None, installed: None,
                                attempts: super::super::cohort_admission::progress::no_delays(),
                                empty: attempt.empty, custody: None, update: None,
                            };
                        }
                        proof_with! { |= Tracked(outcome) }
                        None
                    };
                }
                AdmitStep::Retry => {
                    proof! {
                        head.project_cohort(self, link_ns);
                        observed = head.append_loss(&mut losses, attempt.loss.tracked_unwrap(), before, view@,
                            super::super::trusted::create_open_invariant_credit());
                        self.carry_cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, before, view@);
                    }
                }
                AdmitStep::Removed(top) => {
                    return {
                        proof_decl! {
                            let ghost trials = pins.report(self, captured.push(attempt.trial));
                            let tracked outcome = CohortPop {
                                journal: pins, trials,
                                admissions: (losses, observed, before, attempt.admission_cas), immediate: None,
                                installed: attempt.candidate, attempts: super::super::cohort_admission::progress::no_delays(),
                                empty: None, custody: attempt.removed, update: attempt.update,
                            };
                        }
                        proof_with! { |= Tracked(outcome) }
                        Some(top)
                    };
                }
                AdmitStep::Retained(id) => {
                    proof! {
                        self.carry_cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, before, view@);
                        head.preserve_losses(losses, before, view@);
                        admissions = (losses, observed, before, attempt.admission_cas);
                        immediate = attempt.candidate;
                        captured = captured.push(attempt.trial);
                        retained_opt = attempt.retained;
                    }
                    epoch_id = id;
                    break;
                }
            }
        }
        proof_decl! {
            let tracked mut state = retained_opt.tracked_unwrap();
            let tracked mut prefix: super::super::cohort_admission::progress::Flights = (Map::tracked_empty(), None);
            let ghost mut attempts = 0nat;
            let ghost mut history = super::super::cohort_admission::progress::no_delays();
            let tracked mut detached_opt: Option<RetainedPop<'_>> = None;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                entered == old(view)@,
                head.has_admission(admissions, true),
                immediate.is_some() ==> self.reserved_candidate(immediate.unwrap()),
                self.bounds_delays(head, history, attempts),
                history.0 == prefix,
                view@.contains(entered),
                self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, view@),
                old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0,
                old(access).advanced(*access, head.fast.tagged.actor_registration().1, -1int),
            invariant_except_break
                pins.matches(self, captured), captured.len() == attempts + 1,
                state.valid(self, head, epoch_id, view@),
                self.ordered_prefix(head, prefix),
                cursor.valid(self.slot_actor_id()), cursor.index() == counter.index(), cursor.used() <= prefix.0.len() + 1,
                cursor.visits() <= attempts + 1,
                super::super::cohort_admission::progress::retries(prefix) == attempts,
            ensures
                pins.matches(self, captured), captured.len() == attempts + 2,
                detached_opt.is_some()
                    && detached_opt.unwrap().valid(self, head, epoch_id, view@)
                    && detached_opt.unwrap().cursor_visible(view@),
        ))]
        loop {
            proof_decl! {
                let ghost before = view@;
                let tracked attempt;
            }
            let step = {
                proof_with! { Tracked(&mut cursor), Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(mark),
                Tracked(roster), Tracked(state), Ghost(link_ns), Tracked(&prefix), Tracked(&mut pins) => Tracked(attempt) }
                self.try_retry_pop(head, epoch_id)
            };
            proof! { captured = captured.push(attempt.trial); }
            match step {
                RetryStep::Retry => {
                    proof! {
                        self.carry_cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, before, view@);
                        head.project_cohort(self, link_ns);
                        self.record_allocation_range(*ready);
                        prefix = self.record_delay(head, prefix, attempt.delay.tracked_unwrap());
                        attempts = attempts + 1;
                        let log = self.count_delays(head, &prefix, super::super::trusted::create_open_invariant_credit());
                        assert(self.bounds_delays(head, (prefix, log), attempts));
                        history = (prefix, log);
                        state = attempt.retained.tracked_unwrap();
                    }
                }
                RetryStep::Detached => {
                    proof! {
                        self.carry_cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, before, view@);
                        detached_opt = attempt.retained;
                    }
                    break;
                }
                RetryStep::Removed(top) => {
                    return {
                        proof_decl! {
                            let ghost trials = pins.report(self, captured);
                            let tracked outcome = CohortPop {
                                journal: pins, trials,
                                admissions, immediate, attempts: history, installed: attempt.candidate,
                                empty: None, custody: attempt.removed, update: attempt.update,
                            };
                        }
                        proof_with! { |= Tracked(outcome) }
                        Some(top)
                    };
                }
            }
        }
        proof_decl! {
            self.record_allocation_range(*ready);
            let tracked RetainedPop { lifetime, pop, actors, direct, floor, epoch_cell: _ } = detached_opt.tracked_unwrap();
            let tracked finished;
        }
        let slot = {
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(lifetime), Tracked(pop),
            Tracked(actors), Ghost(link_ns), Tracked(direct), Tracked(&floor) => Tracked(finished) }
            self.finish_detached_pop(head, epoch_id)
        };
        proof_decl! {
            let tracked custody = (finished.owner, finished.actors.0, finished.actors.1);
            let ghost update = PopUpdate::Cursor(epoch_id, finished.cursor, finished.before_word, finished.after_word);
            let ghost trials = pins.report(self, captured);
            let tracked outcome = CohortPop {
                journal: pins, trials,
                admissions, immediate, attempts: history, installed: None,
                empty: None, custody: Some(custody), update: Some(update),
            };
        }
        proof_with! { |= Tracked(outcome) }
        Some(slot)
    }
}
