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
use super::proof::{CohortPop, RetainedPop};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(mark): Tracked<&MarkObservation>,
            Tracked(roster): Tracked<&RosterInvariant>, Ghost(link_ns): Ghost<int>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> outcome: Tracked<CohortPop>
        requires
            self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, old(view)@),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
        ensures
            final(view)@.contains(old(view)@),
            outcome@.custody.is_some() == result.is_some(),
            outcome@.empty.is_some() == result.is_none(),
            match result {
                Some(slot) => {
                    &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0
                    &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1,
                        (old(access).count(head.fast.tagged.actor_registration().1) - 1) as nat)
                    &&& self.holds_slot(slot, outcome@.custody.unwrap(), ActorPhase::Returning(slot), final(view)@)
                },
                None => {
                    let (sample, id) = outcome@.empty.unwrap();
                    let word = sample.message.value().word;
                    &&& *final(access) == *old(access)
                    &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) == 0
                    &&& sample.before.loc() == head.cohort_location()
                    &&& sample.after.loc() == head.cohort_location()
                    &&& self.encoding.valid(0, id@)
                    &&& word == self.encoding.word(0, id@)
                },
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::pool::banked_lifo) fn pop_cohort(&self, head: &LifoHead) -> Option<u32> {
        proof_decl! {
            let ghost entered = view@;
            let tracked mut retained_opt: Option<RetainedPop<'_>> = None;
        }
        let epoch_id;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                entered == old(view)@,
                view@.contains(entered),
                self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, view@),
            invariant_except_break
                *access == *old(access),
                access.valid(), access.id() == self.slot_actor_id(),
            ensures
                retained_opt.is_some() && retained_opt.unwrap().valid(self, head, epoch_id, view@),
                old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0,
                old(access).advanced(*access, head.fast.tagged.actor_registration().1,
                    (old(access).count(head.fast.tagged.actor_registration().1) - 1) as nat),
        ))]
        loop {
            proof_decl! {
                let ghost before = view@;
                let tracked attempt;
            }
            let step = {
                proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(mark),
                Tracked(roster), Ghost(link_ns), Tracked(&mut *access) => Tracked(attempt) }
                self.try_admit_pop(head)
            };
            match step {
                AdmitStep::Empty => {
                    return {
                        proof_decl! {
                            head.project_cohort(self, link_ns);
                            head.project_cohort_location();
                            let tracked outcome = CohortPop { empty: attempt.empty, custody: None };
                        }
                        proof_with! { |= Tracked(outcome) }
                        None
                    };
                }
                AdmitStep::Retry => {
                    proof! {
                        self.carry_cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, before, view@);
                    }
                }
                AdmitStep::Removed(top) => {
                    return {
                        proof_decl! { let tracked outcome = CohortPop { empty: None, custody: attempt.removed }; }
                        proof_with! { |= Tracked(outcome) }
                        Some(top)
                    };
                }
                AdmitStep::Retained(id) => {
                    proof! {
                        self.carry_cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, before, view@);
                        retained_opt = attempt.retained;
                    }
                    epoch_id = id;
                    break;
                }
            }
        }
        proof_decl! {
            let tracked mut state = retained_opt.tracked_unwrap();
            let tracked mut detached_opt: Option<RetainedPop<'_>> = None;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                entered == old(view)@,
                view@.contains(entered),
                self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, view@),
                old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0,
                old(access).advanced(*access, head.fast.tagged.actor_registration().1,
                    (old(access).count(head.fast.tagged.actor_registration().1) - 1) as nat),
            invariant_except_break
                state.valid(self, head, epoch_id, view@),
            ensures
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
                proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(mark),
                Tracked(roster), Tracked(state), Ghost(link_ns) => Tracked(attempt) }
                self.try_retry_pop(head, epoch_id)
            };
            match step {
                RetryStep::Retry => {
                    proof! {
                        self.carry_cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, before, view@);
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
                        proof_decl! { let tracked outcome = CohortPop { empty: None, custody: attempt.removed }; }
                        proof_with! { |= Tracked(outcome) }
                        Some(top)
                    };
                }
            }
        }
        proof_decl! {
            self.record_allocation_range(*ready);
            let tracked RetainedPop { lifetime, pop, actors, direct, floor: _, epoch_cell: _ } = detached_opt.tracked_unwrap();
            let tracked finished;
        }
        let slot = {
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(lifetime), Tracked(pop),
            Tracked(actors), Ghost(link_ns), Tracked(direct) => Tracked(finished) }
            self.finish_detached_pop(head, epoch_id)
        };
        proof_decl! {
            let tracked custody = (finished.owner, finished.actors.0, finished.actors.1);
            let tracked outcome = CohortPop { empty: None, custody: Some(custody) };
        }
        proof_with! { |= Tracked(outcome) }
        Some(slot)
    }
}
