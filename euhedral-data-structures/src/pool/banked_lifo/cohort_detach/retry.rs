// verus: proven
//! Cohort drain retry loop over checked single-step attempts.

#[cfg(verus_keep_ghost)]
use super::super::trusted::chain::top;
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::tags::{CohortReady, MarkObservation};
#[cfg(verus_keep_ghost)]
use super::super::trusted::{BankedReady, RosterInvariant};
use super::super::word::END;
use super::super::{BankedLifo, LifoHead};
use super::attempt::DetachStep;
#[cfg(verus_keep_ghost)]
use super::proof::{CohortDetach, returning_actors};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(first =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(mark): Tracked<&MarkObservation>,
            Tracked(roster): Tracked<&RosterInvariant>, Ghost(link_ns): Ghost<int>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> outcome: Tracked<CohortDetach>
        requires
            self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, old(view)@),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
        ensures
            final(view)@.contains(old(view)@),
            head.has_admission(outcome@.admissions, first != END),
            outcome@.empty.is_some() == (first == END),
            outcome@.chain.is_some() == (first != END),
            outcome@.actors.is_some() == (first != END),
            if first == END {
                &&& *final(access) == *old(access)
                &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) == 0
                &&& outcome@.empty.unwrap().witnessed(self, head, old(view)@, final(view)@)
            } else {
                let chain = outcome@.chain.unwrap();
                &&& old(access).private() ==> old(access).order(head.fast.tagged.actor_registration().1) == chain.order
                &&& old(access).scoped() ==> final(access).observation().prior[head.fast.tagged.actor_registration().1] == chain.order
                &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) == chain.order.len()
                &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, -(chain.order.len() as int))
                &&& chain.order.len() > 0
                &&& chain.order.len() <= self.capacity()
                &&& top(chain.order) == first
                &&& first < self.capacity()
                &&& chain.valid(self.link_directory(), final(view)@)
                &&& chain.attached(self.attachment(), head.actor_ordinal(), final(view)@)
                &&& returning_actors(chain.order, outcome@.actors.unwrap(), self.slot_actor_id())
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::pool::banked_lifo) fn detach_cohort(&self, head: &LifoHead) -> u32 {
        proof_decl! {
            let ghost entered = view@;
            let tracked mut losses = Map::tracked_empty();
            let ghost mut observed = Map::empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                entered == old(view)@,
                head.awaiting_admission(losses, view@),
                super::super::cohort_admission::recorded_losses(losses, observed),
                view@.contains(entered),
                self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, view@),
                *access == *old(access),
                access.valid(), access.id() == self.slot_actor_id(),
        ))]
        loop {
            proof_decl! {
                let ghost before = view@;
                let tracked attempt;
            }
            let step = {
                proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(mark),
                Tracked(roster), Ghost(link_ns), Tracked(&mut *access) => Tracked(attempt) }
                self.try_detach_cohort(head)
            };
            match step {
                DetachStep::Empty => {
                    return {
                        proof_decl! {
                            let tracked outcome = CohortDetach {
                                admissions: (losses, observed, before, None),
                                empty: attempt.empty, chain: None, actors: None,
                            };
                        }
                        proof_with! { |= Tracked(outcome) }
                        END
                    };
                }
                DetachStep::Retry => {
                    proof! {
                        head.project_cohort(self, link_ns);
                        observed = head.append_loss(&mut losses, attempt.loss.tracked_unwrap(), before, view@,
                            super::super::trusted::create_open_invariant_credit());
                        self.carry_cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, before, view@);
                    }
                }
                DetachStep::Detached(first) => {
                    return {
                        proof_decl! {
                            let tracked outcome = CohortDetach {
                                admissions: (losses, observed, before, attempt.admission_cas),
                                empty: None, chain: attempt.chain, actors: attempt.actors,
                            };
                        }
                        proof_with! { |= Tracked(outcome) }
                        first
                    };
                }
            }
        }
    }
}
