// verus: proven
//! Publishing a proposed cohort root from a reserved slot.

#[cfg(verus_keep_ghost)]
use super::free_ids::CandidateLoan;
#[cfg(verus_keep_ghost)]
use super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::trusted::SlotActorCatalog;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::RootEdit;
#[cfg(verus_keep_ghost)]
use super::trusted::cohort_actors::{CohortActorEdit, CohortActorEffect};
#[cfg(verus_keep_ghost)]
use super::trusted::debt_calls::DebtCommitted;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{DebtAcknowledgment, ReferenceUnits, carries_raw};
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::{
    CohortAction, CohortCas, CohortRecords, RootProposal, candidate_key, debt_on_head,
    has_predecessor, registered_epoch, registered_publication,
};
#[cfg(verus_keep_ghost)]
use super::word::UNINITIALIZED;
use super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering::{AcqRel, Acquire};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, update_fail, update_success};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

mod attempt;
#[cfg(verus_keep_ghost)]
pub(super) use attempt::{PushAttempt, PushHistory};
mod extend;
mod extension;
mod extension_debt;
mod first;
mod retry;
mod sample;
mod settlement;

verus! {

broadcast use group_view_history;

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn push_comparison_input(
        &self, head: &LifoHead, expected: u64, next: u64, view: ThreadView, link_ns: int,
        previous: (u32, usize), following: (u32, usize), proposal: RootProposal, edit: RootEdit,
        pin: Option<(&ReferenceCount, ReferenceUnits)>, catalog: Option<&SlotActorCatalog>,
        actors: CohortActorEdit<'_>, loan: CandidateLoan,
    ) -> bool {
        &&& head.uses(self, link_ns) && self.record_allocation_shape() && self.owns_debt_registry()
        &&& self.backing_namespace() != head.fast.tagged.namespace()
        &&& self.debt_namespace() != self.backing_namespace() && self.debt_namespace() != head.fast.tagged.namespace()
        &&& expected != UNINITIALIZED
        &&& actors.actor.is_none()
        &&& self.free_records.inventory_namespace() != head.fast.tagged.namespace()
        &&& self.free_records.inventory_namespace() != self.backing_namespace()
        &&& loan.belongs_to(self.free_records.inventory_id(), self.free_records.proposal_registry())
        &&& loan.occupation() == proposal.0.value().binding.occupation
        &&& self.encoding.valid(previous.0, previous.1) && self.encoding.word(previous.0, previous.1) == expected
        &&& self.encoding.valid(following.0, following.1) && self.encoding.word(following.0, following.1) == next
        &&& CohortRecords::proposed_root(self.encoding, previous, following, self.free_records.start_id(),
            CohortAction::Push, Some(proposal), view, self.backing_id())
        &&& edit.offered(CohortAction::Push, head.fast.tagged.inline_registration(), previous, self.encoding,
            head.fast.tagged.record_log_id(), self.free_records.start_id(), Some(proposal), view)
        &&& ({
            let slot = proposal.0.value().fields.slot;
            edit.owner.unwrap().attached_to(
                self.attachment(), slot.point.hist().value(slot.last) as nat, head.actor_ordinal(), view)
        })
        &&& edit.fresh.is_some() ==> edit.fresh.unwrap().covered(self.backing_id())
        &&& registered_publication(proposal.0.value(), self.free_records.keys())
        &&& registered_epoch(proposal.0.value(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
        &&& ({
            let slot = proposal.0.value().fields.slot;
            let raw = if pin.is_some() { pin.unwrap().1.raw_actor() } else { None };
            actors.with_actor(Some(loan.actor())).accepts(CohortAction::Push, self.slot_actor_id(), self.capacity(),
                slot.point.hist().value(slot.last), raw, head.fast.tagged.namespace(), self.backing_namespace())
        })
        &&& pin.is_some() == self.encoding.record_id(previous.1)
        &&& catalog.is_some() == pin.is_some()
        &&& pin.is_some() ==> {
            let (count, units) = pin.unwrap();
            let owner = catalog.unwrap();
            &&& owner.id() == self.slot_actor_id()
            &&& count.wf() && count.backing_id() == self.backing_id()
            &&& count.namespace() != head.fast.tagged.namespace() && count.namespace() != self.backing_namespace()
            &&& self.free_records.keys().get(previous.1 as nat) == Some(count.key())
            &&& count.key().index == previous.1 && count.key().registry == self.free_records.start_id()
            &&& units.acquired(count, view, 1)
            &&& units.raw_actor().is_some() && carries_raw(units.token.multiset(), units.raw_actor())
            &&& count.slot_catalog() == (owner.id(), owner.capacity())
            &&& edit.observed.unwrap().value().identity == Some((units.publication.instance_id(), units.birth))
            &&& edit.observed.unwrap().value().publication == Some(units.publication.value())
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(pushed =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>,
            Ghost(previous): Ghost<(u32, usize)>, Ghost(following): Ghost<(u32, usize)>,
            Tracked(proposal): Tracked<RootProposal>, Tracked(edit): Tracked<RootEdit>,
            Tracked(pin): Tracked<Option<(&ReferenceCount, ReferenceUnits)>>,
            Tracked(catalog): Tracked<Option<&SlotActorCatalog>>, Tracked(actors): Tracked<CohortActorEdit<'_>>, Tracked(loan): Tracked<CandidateLoan>,
            Tracked(candidate_count): Tracked<&ReferenceCount>, Tracked(winner): Tracked<Option<&DebtAcknowledgment>>
            -> receipt: Tracked<(CohortCas, Option<RootProposal>, Option<RootEdit>, Option<ReferenceUnits>,
                Option<DebtCommitted>, CohortActorEffect, Option<CandidateLoan>)>
        requires
            next != UNINITIALIZED,
            self.record_at(following.1), following.1 < self.records@.len(),
            candidate_count == self.records@[following.1 as int].ref_count(),
            candidate_count.key() == proposal.0.value().binding.key,
            candidate_count.namespace() != head.fast.tagged.namespace(),
            candidate_count.namespace() != self.free_records.inventory_namespace(),
            pin.is_some() && has_predecessor(pin.unwrap().1.publication.value())
                ==> winner.is_some() && winner.unwrap().matches((pin.unwrap().1.publication.instance_id(), pin.unwrap().1.birth)),
            self.push_comparison_input(head, expected, next, old(view)@, link_ns,
                previous, following, proposal, edit, pin, catalog, actors, loan),
        ensures
            final(view)@.contains(old(view)@),
            receipt@.6 == if pushed { None } else { Some(loan) },
            pushed ==> CandidateLoan::installation_witness(
                loan.occupation(), &head.fast.tagged, receipt@.0, old(view)@, final(view)@),
            ({
                let cas = receipt@.0;
                let tagged = &head.fast.tagged;
                let at = cas.event.load_timestamp;
                let finished = final(view)@;
                &&& cas.before.loc() == tagged.cohort_loc() && cas.after.loc() == tagged.cohort_loc()
                &&& cas.event.success_order == AcqRel && cas.event.failure_order == Some(Acquire) && cas.event.weak == Some(false)
                &&& cas.roots.is_some() == pushed && cas.failed.is_some() == !pushed
                &&& receipt@.5.member.is_none() && receipt@.5.drain.is_none()
                &&& if pushed {
                    let (prior, changed) = cas.roots.unwrap();
                    &&& update_success(cas.before, cas.after, old(view)@, finished, expected, next, AcqRel, cas.event)
                    &&& cas.before.hist().is_max_timestamp(at) && cas.after.hist().is_max_timestamp(at + 1)
                    &&& prior.instance_id() == tagged.record_log_id() && changed.instance_id() == tagged.record_log_id()
                    &&& prior.key() == at && changed.key() == at + 1
                    &&& prior.value().view == cas.event.load_message_view && changed.value().view == cas.event.store_message_view
                    &&& prior.value().describes(self.encoding, self.free_records.start_id(), previous)
                    &&& edit.observed.is_some() ==> {
                        let observed = edit.observed.unwrap().value();
                        let predecessor = prior.value();
                        &&& predecessor.identity == observed.identity
                        &&& predecessor.publication == observed.publication
                        &&& predecessor.tip == observed.tip
                    }
                    &&& changed.value().describes(self.encoding, self.free_records.start_id(), following)
                    &&& changed.value().identity == Some(candidate_key(proposal.0))
                    &&& changed.value().publication == Some(proposal.0.value())
                    &&& changed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), following)
                    &&& changed.value().tip.1 == Some(edit.owner.unwrap().publication())
                    &&& receipt@.1.is_none() && receipt@.2.is_none() && receipt@.3.is_none()
                    &&& receipt@.5.actor.is_none() && receipt@.5.idle.is_none()
                    &&& receipt@.5.access.is_some()
                    &&& actors.access.unwrap().installed(receipt@.5.access.unwrap(),
                        tagged.actor_registration().1, changed.value().tip.0)
                    &&& actors.access.unwrap().advanced(receipt@.5.access.unwrap(),
                        tagged.actor_registration().1,
                        1int)
                    &&& receipt@.4.is_some() == (previous.1 != self.encoding.empty_id())
                    &&& receipt@.4.is_some() ==> {
                        let debt = receipt@.4.unwrap();
                        &&& debt.instance_id() == self.debt_id() && Some(debt.key()) == changed.value().identity
                        &&& Some(debt.value()) == changed.value().debt
                        &&& debt.value().install.before == cas.before && debt.value().install.after == cas.after
                        &&& debt.value().install.event == cas.event
                        &&& ({
                            let old_root = prior.value();
                            debt.value().install.previous_origin == if old_root.identity.is_some() {
                                Some((old_root.identity.unwrap(), old_root.publication.unwrap()))
                            } else { None }
                        })
                        &&& debt_on_head(debt.value(), self.encoding,
                            self.free_records.keys(), self.backing_id(), self.free_epochs.keys(), tagged.inline_registration())
                    }
                } else {
                    let actual = cas.before.hist().value(at);
                    let failed = cas.failed.unwrap();
                    &&& receipt@.1 == Some(proposal) && receipt@.2 == Some(edit)
                    &&& receipt@.3 == if pin.is_some() { Some(pin.unwrap().1) } else { None }
                    &&& receipt@.4.is_none()
                    &&& receipt@.5.actor == actors.actor && receipt@.5.idle == actors.idle
                    &&& receipt@.5.access == actors.access
                    &&& cas.prior_debt.is_none()
                    &&& cas.before == cas.after && actual != expected
                    &&& failed.instance_id() == tagged.record_log_id() && failed.key() == at
                    &&& failed.value().word == actual && failed.value().view == cas.event.load_message_view
                    &&& update_fail(cas.before, cas.after, old(view)@, finished, actual, Acquire, cas.event)
                }
            }),
        no_unwind
    )]
    pub(super) fn claim_push(&self, head: &LifoHead, expected: u64, next: u64) -> bool {
        proof_decl! {
            let ghost prior_access = actors.access;
            head.project_cohort(self, link_ns);
            head.project_actor_ordinal();
            head.project_inline_backing(self, link_ns);
            self.project_record_at(following.1);
            let tracked backing = self.allocator_backing();
            let tracked debts = self.allocator_debts();
            let tracked inventory = self.free_records.inventory();
            let tracked changed;
        }
        let result = {
            proof_with! { Tracked(view), Tracked(Some(proposal)), Tracked(None), Tracked(None),
            Ghost(previous), Ghost(following), Ghost(CohortAction::Push), Tracked(edit),
            Tracked(backing), Tracked(debts), Tracked(pin), Tracked(catalog), Tracked(actors), Tracked(Some((inventory, loan, candidate_count))), Tracked(None), Tracked(winner) => Tracked(changed) }
            head.fast.tagged.compare_cohort(expected, next)
        };
        proof_decl! {
            if result.is_ok() {
                changed.8.project_transition(CohortAction::Push, self.slot_actor_id(), self.capacity(),
                    head.fast.tagged.actor_registration().1, changed.4.unwrap(), previous.0 as nat, prior_access,
                    changed.0.roots.unwrap().1.value().tip.0);
            }
            let tracked receipt = (changed.0, changed.1, changed.3, changed.5, changed.6, changed.8, changed.9);
        }
        proof_with! { |= Tracked(receipt) }
        result.is_ok()
    }
}
