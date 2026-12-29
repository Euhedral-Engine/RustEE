// verus: proven
//! Settling a prepared push at the root comparison and its proposal release.

#[cfg(verus_keep_ghost)]
use super::super::free_ids::CandidateLoan;
#[cfg(verus_keep_ghost)]
use super::super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::super::trusted::active_chain::RootEdit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::cohort_actors::CohortActorEdit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::refs_model::{DebtAcknowledgment, ReferenceUnits};
#[cfg(verus_keep_ghost)]
use super::super::trusted::rejected_records::covers_handoff;
#[cfg(verus_keep_ghost)]
use super::super::trusted::root_records::{
    RootProposal, candidate_key, debt_on_head, has_predecessor,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::startup::BankedReady;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{SlotActor, SlotActorCatalog};
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering::{AcqRel, Acquire};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, update_fail, update_success};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(super) use proof::PushSettlement;

verus! {

broadcast use group_view_history;

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_spec(pushed =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>,
            Ghost(previous): Ghost<(u32, usize)>,
            Tracked(proposal): Tracked<RootProposal>, Tracked(edit): Tracked<RootEdit>,
            Tracked(pin): Tracked<Option<(&ReferenceCount, ReferenceUnits)>>,
            Tracked(catalog): Tracked<Option<&SlotActorCatalog>>,
            Tracked(actors): Tracked<CohortActorEdit<'_>>, Tracked(loan): Tracked<CandidateLoan>,
            Tracked(ready): Tracked<&BankedReady>, Tracked(candidate_count): Tracked<&ReferenceCount>, Tracked(winner): Tracked<Option<&DebtAcknowledgment>>
        -> settled: Tracked<PushSettlement>
        requires
            pin.is_some() && has_predecessor(pin.unwrap().1.publication.value())
                ==> winner.is_some() && winner.unwrap().matches((pin.unwrap().1.publication.instance_id(), pin.unwrap().1.birth)),
            self.push_comparison_input(head, expected, self.encoding.word(available, id), old(view)@,
                link_ns, previous, (available, id), proposal, edit, pin, catalog, actors, loan),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            self.record_at(id), id < self.records@.len(),
            candidate_count == self.records@[id as int].ref_count(),
            head.record_operations_ready(self, *ready),
            proposal.0.value().binding.key == self.records@[id as int].key(),
            proposal.0.instance_id() == proposal.0.value().binding.key.refs.1,
            proposal.0.value().initial_references() == available as nat + 1,
            self.epoch_at(proposal.0.value().epoch.index(), proposal.0.value().epoch),
        ensures
            final(view)@.contains(settled@.compared) && settled@.compared.contains(old(view)@),
            settled@.counted(self),
            settled@.comparison.roots.is_some() == pushed,
            settled@.comparison.failed.is_some() == !pushed,
            settled@.comparison.before.loc() == head.fast.tagged.cohort_loc(),
            settled@.comparison.after.loc() == head.fast.tagged.cohort_loc(),
            settled@.comparison.event.success_order == AcqRel,
            settled@.comparison.event.failure_order == Some(Acquire), settled@.comparison.event.weak == Some(false),
            settled@.release.is_some() == !pushed,
            if pushed {
                &&& final(view)@ == settled@.compared
                &&& CandidateLoan::installation_witness(
                    loan.occupation(), &head.fast.tagged, settled@.comparison, old(view)@, settled@.compared)
                &&& settled@.comparison.roots.unwrap().1.value().publication == Some(proposal.0.value())
                &&& settled@.comparison.roots.unwrap().1.value().identity == Some(candidate_key(proposal.0))
                &&& settled@.comparison.roots.unwrap().1.value().tip_describes(
                    self.encoding, (self.link_directory(), self.capacity()), (available, id))
                &&& settled@.comparison.roots.unwrap().1.value().tip.1 == Some(edit.owner.unwrap().publication())
                &&& ({
                    let cas = settled@.comparison;
                    let (prior, changed) = cas.roots.unwrap();
                    &&& prior.instance_id() == head.fast.tagged.record_log_id() && changed.instance_id() == prior.instance_id()
                    &&& prior.key() == cas.event.load_timestamp && changed.key() == prior.key() + 1
                    &&& update_success(cas.before, cas.after, old(view)@, settled@.compared,
                        expected, self.encoding.word(available, id), AcqRel, cas.event)
                })
                &&& settled@.comparison.before.hist().is_max_timestamp(settled@.comparison.event.load_timestamp)
                &&& settled@.comparison.after.hist().is_max_timestamp(settled@.comparison.event.load_timestamp + 1)
                &&& settled@.retry.is_none() && settled@.raw.is_none()
                &&& settled@.idle.is_none() && settled@.actor.is_none()
                &&& settled@.access.is_some()
                &&& actors.access.unwrap().installed(settled@.access.unwrap(),
                    head.fast.tagged.actor_registration().1, settled@.comparison.roots.unwrap().1.value().tip.0)
                &&& actors.access.unwrap().advanced(settled@.access.unwrap(),
                    head.fast.tagged.actor_registration().1,
                    1int)
                &&& settled@.revision.is_none() && settled@.retainer.is_none() && settled@.handoff.is_none()
                &&& settled@.debt.is_some() == (previous.1 != self.encoding.empty_id())
                &&& settled@.comparison.roots.unwrap().0.value().describes(self.encoding, self.free_records.start_id(), previous)
                &&& edit.observed.is_some() ==> {
                    let observed = edit.observed.unwrap().value();
                    let predecessor = settled@.comparison.roots.unwrap().0.value();
                    &&& predecessor.identity == observed.identity
                    &&& predecessor.publication == observed.publication
                    &&& predecessor.tip == observed.tip
                }
                &&& settled@.comparison.roots.unwrap().1.value().describes(self.encoding, self.free_records.start_id(), (available, id))
                &&& settled@.debt.is_some() ==> {
                    let debt = settled@.debt.unwrap();
                    let current = settled@.comparison.roots.unwrap().1.value();
                    &&& Some(debt.value()) == current.debt && Some(debt.key()) == current.identity
                    &&& debt.instance_id() == self.debt_id()
                    &&& debt.value().install.before == settled@.comparison.before
                    &&& debt.value().install.after == settled@.comparison.after
                    &&& debt.value().install.event == settled@.comparison.event
                    &&& ({
                        let old_root = settled@.comparison.roots.unwrap().0.value();
                        debt.value().install.previous_origin == if old_root.identity.is_some() {
                            Some((old_root.identity.unwrap(), old_root.publication.unwrap()))
                        } else { None }
                    })
                    &&& debt_on_head(debt.value(), self.encoding, self.free_records.keys(),
                        self.backing_id(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
                }
            } else {
                let cas = settled@.comparison;
                let failed = cas.failed.unwrap();
                let (dec, returned) = settled@.release.unwrap();
                &&& failed.instance_id() == head.fast.tagged.record_log_id()
                &&& failed.key() == cas.event.load_timestamp && failed.value().view == cas.event.load_message_view
                &&& cas.before == cas.after
                &&& failed.value().word != expected
                &&& update_fail(cas.before, cas.after, old(view)@, settled@.compared, failed.value().word, Acquire, cas.event)
                &&& settled@.retry == Some(edit) && settled@.idle == actors.idle && settled@.actor == Some(loan.actor())
                &&& settled@.access == actors.access
                &&& settled@.raw == if pin.is_some() { Some(pin.unwrap().1) } else { None }
                &&& pin.is_some() ==> settled@.raw.unwrap().acquired(pin.unwrap().0, final(view)@, 1)
                &&& settled@.debt.is_none()
                &&& dec.subject == ((proposal.0.instance_id(), proposal.0.key()), proposal.0.value())
                &&& dec.witnessed(self.records@[id as int].ref_count(), (available as u64 + 1) as u64, settled@.compared)
                &&& final(view)@.contains(dec.view)
                &&& returned.is_some() == settled@.revision.is_some()
                &&& returned.is_some() == (dec.before == available as u64 + 1)
                &&& returned.is_some() == dec.zero.is_some()
                &&& settled@.retainer.is_some() == returned.is_none()
                &&& settled@.handoff.is_some() == returned.is_none()
                &&& if returned.is_some() {
                    let (bit, entered) = returned.unwrap();
                    &&& bit.occupation == loan.occupation()
                    &&& entered.contains(dec.view)
                    &&& self.free_records.released_at_revision(id, bit, settled@.revision.unwrap(), entered, final(view)@)
                } else {
                    let retainer = settled@.retainer.unwrap();
                    &&& final(view)@ == dec.view
                    &&& retainer.witnessed(dec, (self.slot_actor_id(), self.capacity()), (available as u64 + 1) as u64)
                    &&& covers_handoff(settled@.handoff.unwrap(), self.backing_id(), dec, retainer)
                }
            },
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn settle_push(
        &self,
        head: &LifoHead,
        expected: u64,
        available: u32,
        id: usize,
    ) -> bool {
        proof! {
            head.project_cohort(self, link_ns);
            head.project_record_operations(self, *ready);
            self.record_startup_namespaces(*ready, id);
            self.project_record_at(id);
            reveal(PushSettlement::counted);
        }
        let next = self.encoding.pack(available, id);
        proof_decl! {
            let ghost entered = view@;
            let ghost published = proposal.1.published;
            let ghost original = loan;
            let ghost source = pin;
            let tracked compared;
        }
        let pushed = {
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Ghost(previous), Ghost((available, id)),
            Tracked(proposal), Tracked(edit), Tracked(pin), Tracked(catalog), Tracked(actors), Tracked(loan), Tracked(candidate_count), Tracked(winner) => Tracked(compared) }
            self.claim_push(head, expected, next)
        };
        proof_decl! { let ghost compared_view = view@; }
        if pushed {
            proof_decl! {
                let tracked settled = PushSettlement {
                    published, comparison: compared.0, compared: compared_view, retry: None, raw: None, idle: None, actor: None,
                    access: compared.5.access,
                    debt: compared.4, release: None, revision: None, retainer: None, handoff: None,
                };
            }
            proof_with! { |= Tracked(settled) }
            true
        } else {
            proof_decl! {
                let tracked candidate = compared.1.tracked_unwrap();
                let tracked loan = compared.6.tracked_unwrap();
                let tracked released;
                assert(loan == original);
                candidate.1.forward(candidate.0.value(), candidate.0.key(), self.backing_id(), available, entered, view@);
            }
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(candidate), Tracked(loan) => Tracked(released) }
            self.release_proposed_record(id, available);
            proof_decl! {
                if source.is_some() {
                    compared.3.unwrap().forward(source.unwrap().0, entered, view@, 1);
                }
                let tracked settled = PushSettlement {
                    published, comparison: compared.0, compared: compared_view, retry: compared.2, raw: compared.3,
                    idle: compared.5.idle, actor: Some(released.4), access: compared.5.access, debt: None, release: Some(released.0@),
                    revision: released.1, retainer: released.2@, handoff: released.3,
                };
            }
            proof_with! { |= Tracked(settled) }
            false
        }
    }
}
