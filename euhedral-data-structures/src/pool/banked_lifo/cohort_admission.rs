// verus: proven
//! Admission at the physical cohort root comparison.

#[cfg(verus_keep_ghost)]
use super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::{EpochRegistration, RootEdit, root_epoch};
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{MemberId, MemberKey, MemberMode};
#[cfg(verus_keep_ghost)]
use super::trusted::pending::BackedPop;
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::{
    CohortAction, CohortCas, debt_on_head, exact_debt, registered_epoch, registered_publication,
};
#[cfg(verus_keep_ghost)]
use super::word::UNINITIALIZED;
use super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering::{AcqRel, Acquire};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, update_fail, update_success};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::trusted::ActorPhase;
#[cfg(verus_keep_ghost)]
use super::trusted::cohort_actors::CohortActorEdit;
#[cfg(verus_keep_ghost)]
use super::trusted::slot_actors::RosterInvariant;
#[cfg(verus_keep_ghost)]
use super::trusted::tagged_actors::SlotActors;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(claimed =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Ghost(prior): Ghost<(u32, usize)>,
            Tracked(authority): Tracked<&RosterInvariant> -> receipt: Tracked<(CohortCas, Option<BackedPop>, Option<SlotActors>)>
        requires
            head.uses(self, link_ns), self.record_allocation_shape(), self.owns_debt_registry(),
            head.fast.uses_roster(*authority), authority.namespace() != self.backing_namespace(),
            prior.0 > 0, self.encoding.valid(prior.0, prior.1),
            expected == self.encoding.word(prior.0, prior.1), next == self.encoding.word((prior.0 - 1) as u32, prior.1),
            expected != UNINITIALIZED, next != UNINITIALIZED,
            self.backing_namespace() != head.fast.tagged.namespace(),
            self.debt_namespace() != self.backing_namespace(), self.debt_namespace() != head.fast.tagged.namespace(),
        ensures
            final(view)@.contains(old(view)@), claimed == receipt@.1.is_some(), claimed == receipt@.2.is_some(),
            {
                let cas = receipt@.0;
                let after = ((prior.0 - 1) as u32, prior.1);
                let before = old(view)@;
                let finished = final(view)@;
                &&& cas.before.loc() == head.fast.tagged.cohort_loc() && cas.after.loc() == cas.before.loc()
                &&& cas.event.success_order == AcqRel && cas.event.failure_order == Some(Acquire) && cas.event.weak == Some(false)
                &&& cas.roots.is_some() == claimed
                &&& cas.failed.is_some() == !claimed
                &&& if claimed {
                    let (observed, following) = cas.roots.unwrap();
                    let (ticket, member) = receipt@.1.unwrap();
                    let publication = observed.value().publication;
                    let identity = observed.value().identity;
                    let epoch = root_epoch(head.fast.tagged.inline_registration(), publication);
                    &&& update_success(cas.before, cas.after, before, finished, expected, next, AcqRel, cas.event)
                    &&& observed.instance_id() == head.fast.tagged.record_log_id()
                    &&& observed.instance_id() == following.instance_id()
                    &&& observed.key() == cas.event.load_timestamp && following.key() == observed.key() + 1
                    &&& cas.before.hist().is_max_timestamp(observed.key()) && cas.after.hist().is_max_timestamp(following.key())
                    &&& observed.value().view == cas.event.load_message_view && following.value().view == cas.event.store_message_view
                    &&& observed.value().describes(self.encoding, self.free_records.start_id(), prior)
                    &&& following.value().describes(self.encoding, self.free_records.start_id(), after)
                    &&& observed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), prior)
                    &&& following.value().tip == observed.value().tip
                    &&& following.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), after)
                    &&& finished.contains(observed.value().view) && finished.contains(following.value().view)
                    &&& following.value().publication == publication && following.value().identity == identity
                    &&& following.value().closure_describes(self.encoding, head.fast.tagged.inline_registration(), after)
                    &&& following.value().closure.is_some() ==> following.value().closure.unwrap().cut == 0
                    &&& observed.value().describes_debt(head.fast.tagged.cohort_loc())
                    &&& exact_debt(cas.prior_debt, observed.value(), self.debt_id())
                    &&& cas.prior_debt.is_some() ==> debt_on_head(
                        cas.prior_debt.unwrap().value(), self.encoding, self.free_records.keys(),
                        self.backing_id(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
                    &&& ticket.epoch() == epoch.identity && ticket.domain() == epoch.domain && ticket.instance() == epoch.pending
                    &&& {
                        let (actor, idle) = receipt@.2.unwrap();
                        let catalog = self.slot_actor_id();
                        &&& actor.instance_id() == catalog
                        &&& actor.value() == ActorPhase::Admitted(ticket.instance(), MemberId::Pop(ticket.id()))
                        &&& idle.instance_id() == catalog && idle.key() == actor.key() && idle.value().is_none()
                    }
                    &&& member.instance_id() == self.backing_id()
                    &&& member.key() == (MemberKey { epoch: epoch.identity, pending: epoch.pending, member: MemberId::Pop(ticket.id()) })
                    &&& if publication.is_some() {
                        let record = publication.unwrap();
                        let units = member.value().record().unwrap();
                        &&& member.value().record().is_some()
                        &&& units.acquired_for(record.binding.key, finished, 1) && units.ordinary()
                        &&& units.publication.value() == record
                        &&& identity == Some((units.publication.instance_id(), units.birth))
                        &&& registered_publication(record, self.free_records.keys())
                        &&& registered_epoch(record, self.free_epochs.keys(), head.fast.tagged.inline_registration())
                        &&& EpochRegistration::described_by(record) && record.backed_by(self.backing_id())
                    } else {
                        &&& member.value() == MemberMode::Direct(None)
                        &&& ticket.epoch().birth.is_none() && ticket.epoch().index() == FIRST_EPOCH
                    }
                } else {
                    let actual = cas.before.hist().value(cas.event.load_timestamp);
                    let failed = cas.failed.unwrap();
                    &&& cas.before == cas.after && actual != expected
                    &&& cas.prior_debt.is_none()
                    &&& failed.instance_id() == head.fast.tagged.record_log_id()
                    &&& failed.key() == cas.event.load_timestamp && failed.value().word == actual
                    &&& failed.value().view == cas.event.load_message_view
                    &&& update_fail(cas.before, cas.after, before, finished, actual, Acquire, cas.event)
                }
            },
        no_unwind
    )]
    pub(super) fn claim_pop(&self, head: &LifoHead, expected: u64, next: u64) -> bool {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_inline_backing(self, link_ns);
            let ghost following = ((prior.0 - 1) as u32, prior.1);
            assert(self.encoding.valid(following.0, following.1));
            let tracked edit = RootEdit { owner: None, fresh: None, ticket: None,
                observed: None, link: None, adopted: None, read_view: view@ };
            let tracked backing = self.allocator_backing();
            let tracked debts = self.allocator_debts();
            let tracked actor_edit = CohortActorEdit { authority: Some(authority), actor: None, idle: None };
            let tracked changed;
        }
        let result = {
            proof_with! { Tracked(view), Tracked(None), Tracked(None), Tracked(None), Ghost(prior), Ghost(following),
            Ghost(CohortAction::Admit), Tracked(edit), Tracked(backing), Tracked(debts),
            Tracked(None), Tracked(None), Tracked(actor_edit) => Tracked(changed) }
            head.fast.tagged.compare_cohort(expected, next)
        };
        proof_decl! {
            if result.is_ok() {
                changed.8.project_transition(CohortAction::Admit, self.slot_actor_id(), self.capacity(),
                    changed.4.unwrap(), prior.0 as nat);
            }
            let tracked member = if changed.4.is_some() { changed.4.tracked_unwrap().pop } else { None };
            let tracked observed = (changed.0, member, changed.8.member);
        }
        proof_with! { |= Tracked(observed) }
        result.is_ok()
    }
}
