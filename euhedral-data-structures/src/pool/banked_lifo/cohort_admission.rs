// verus: proven
//! Pop admission and drain closure at the physical cohort root.

#[cfg(verus_keep_ghost)]
use super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::{EpochRegistration, RootEdit, root_epoch};
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{MemberId, MemberKey, MemberMode};
#[cfg(verus_keep_ghost)]
use super::trusted::pending::{BackedDrain, BackedPop};
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::{
    CohortAction, CohortCas, debt_on_head, exact_debt, matches_admission, registered_epoch,
    registered_publication,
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
use super::trusted::cohort_actors::{CohortActorEdit, CohortActorEffect};
#[cfg(verus_keep_ghost)]
use super::trusted::slot_actors::{
    DirectRight, HeadActors, RosterAccess, RosterInvariant, actors_accounted,
};
#[cfg(verus_keep_ghost)]
use super::trusted::tagged_actors::SlotActors;

#[cfg(verus_keep_ghost)]
pub(super) mod proof;

#[cfg(verus_keep_ghost)]
pub(super) use progress::{AdmissionLoss, recorded_losses};
#[cfg(verus_keep_ghost)]
pub(super) use proof::verus::progress;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(claimed =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Ghost(prior): Ghost<(u32, usize)>,
            Tracked(authority): Tracked<&RosterInvariant>, Tracked(access): Tracked<&mut RosterAccess>
            -> receipt: Tracked<(CohortCas, Option<BackedPop>, Option<SlotActors>, Option<DirectRight>)>
        requires
            head.uses(self, link_ns), self.record_allocation_shape(), self.owns_debt_registry(),
            head.fast.uses_roster(*authority), authority.namespace() != self.backing_namespace(),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            prior.0 > 0, self.encoding.valid(prior.0, prior.1),
            expected == self.encoding.word(prior.0, prior.1), next == self.encoding.word((prior.0 - 1) as u32, prior.1),
            expected != UNINITIALIZED, next != UNINITIALIZED,
            self.backing_namespace() != head.fast.tagged.namespace(),
            self.debt_namespace() != self.backing_namespace(), self.debt_namespace() != head.fast.tagged.namespace(),
        ensures
            final(view)@.contains(old(view)@), claimed == receipt@.1.is_some(), claimed == receipt@.2.is_some(),
            claimed == receipt@.3.is_some(),
            if claimed {
                &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0
                &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, -1int)
            } else {
                *final(access) == *old(access)
            },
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
                    &&& following.value().describes_debt(head.fast.tagged.cohort_loc())
                    &&& following.value().debt == observed.value().debt
                    &&& exact_debt(cas.prior_debt, observed.value(), self.debt_id())
                    &&& exact_debt(cas.prior_debt, following.value(), self.debt_id())
                    &&& cas.prior_debt.is_some() ==> debt_on_head(
                        cas.prior_debt.unwrap().value(), self.encoding, self.free_records.keys(),
                        self.backing_id(), self.free_epochs.keys(), head.fast.tagged.inline_registration())
                    &&& ticket.epoch() == epoch.identity && ticket.domain() == epoch.domain && ticket.instance() == epoch.pending
                    &&& {
                        let (actor, idle) = receipt@.2.unwrap();
                        let catalog = self.slot_actor_id();
                        &&& receipt@.3.unwrap().instance_id() == catalog
                        &&& receipt@.3.unwrap().element() == actor.key()
                        &&& actor.key() < self.capacity()
                        &&& actor.instance_id() == catalog
                        &&& actor.value() == CohortActorEffect::appointed_as(
                            head.fast.tagged.actor_registration().1, actor.key(), member.key(),
                            if after.0 == 0 && identity.is_some() {
                                Some((identity.unwrap(), prior.1, (following.key(), following.value().view)))
                            } else { None })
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
            let tracked token = access.take_out();
            let ghost prior_access = Some(token);
            let tracked actor_edit = CohortActorEdit { authority: Some(authority), actor: None, idle: None, access: Some(token) };
            let tracked changed;
        }
        let result = {
            proof_with! { Tracked(view), Tracked(None), Tracked(None), Tracked(None), Ghost(prior), Ghost(following),
            Ghost(CohortAction::Admit), Tracked(edit), Tracked(backing), Tracked(debts),
            Tracked(None), Tracked(None), Tracked(actor_edit), Tracked(None), Tracked(None), Tracked(None) => Tracked(changed) }
            head.fast.tagged.compare_cohort(expected, next)
        };
        proof_decl! {
            if result.is_ok() {
                let current = changed.0.roots.unwrap().1;
                changed.8.project_appointment(CohortAction::Admit, self.slot_actor_id(), self.capacity(),
                    head.fast.tagged.actor_registration().1, changed.4.unwrap(), prior.0 as nat, prior_access,
                    changed.0.roots.unwrap().1.value().tip.0, if prior.0 == 1 && current.value().identity.is_some() {
                        Some((current.value().identity.unwrap(), prior.1, (current.key(), current.value().view)))
                    } else { None });
            }
            let tracked member = if changed.4.is_some() { changed.4.tracked_unwrap().pop } else { None };
            access.put_back(changed.8.access.tracked_unwrap());
            let tracked observed = (changed.0, member, changed.8.member, changed.8.direct);
        }
        proof_with! { |= Tracked(observed) }
        result.is_ok()
    }

    #[inline]
    #[verus_spec(closed =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Ghost(prior): Ghost<(u32, usize)>,
            Tracked(authority): Tracked<&RosterInvariant>, Tracked(access): Tracked<&mut RosterAccess>
            -> receipt: Tracked<(CohortCas, Option<BackedDrain>, Option<HeadActors>)>
        requires
            head.uses(self, link_ns), self.record_allocation_shape(), self.owns_debt_registry(),
            head.fast.uses_roster(*authority), authority.namespace() != self.backing_namespace(),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            prior.0 > 0, self.encoding.valid(prior.0, prior.1),
            expected == self.encoding.word(prior.0, prior.1), next == self.encoding.word(0, prior.1),
            expected != UNINITIALIZED, next != UNINITIALIZED,
            self.backing_namespace() != head.fast.tagged.namespace(),
            self.debt_namespace() != self.backing_namespace(), self.debt_namespace() != head.fast.tagged.namespace(),
        ensures
            final(view)@.contains(old(view)@), closed == receipt@.1.is_some(), closed == receipt@.2.is_some(),
            if closed {
                &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) == prior.0
                &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, -(prior.0 as int))
            } else {
                *final(access) == *old(access)
            },
            ({
                let cas = receipt@.0;
                let tagged = &head.fast.tagged;
                let log = tagged.record_log_id();
                let entered = old(view)@;
                let finished = final(view)@;
                let at = cas.event.load_timestamp;
                &&& cas.before.loc() == tagged.cohort_loc() && cas.after.loc() == cas.before.loc()
                &&& cas.event.success_order == AcqRel && cas.event.failure_order == Some(Acquire) && cas.event.weak == Some(false)
                &&& cas.roots.is_some() == closed && cas.failed.is_some() == !closed
                &&& if closed {
                    let (previous, following) = cas.roots.unwrap();
                    let epoch = root_epoch(tagged.inline_registration(), previous.value().publication);
                    let (entitlement, held) = receipt@.1.unwrap();
                    &&& update_success(cas.before, cas.after, entered, finished, expected, next, AcqRel, cas.event)
                    &&& cas.before.hist().is_max_timestamp(at) && cas.after.hist().is_max_timestamp(at + 1)
                    &&& previous.instance_id() == log && following.instance_id() == log
                    &&& previous.key() == at && following.key() == at + 1
                    &&& previous.value().view == cas.event.load_message_view && following.value().view == cas.event.store_message_view
                    &&& finished.contains(previous.value().view) && finished.contains(following.value().view)
                    &&& previous.value().describes(self.encoding, self.free_records.start_id(), prior)
                    &&& following.value().describes(self.encoding, self.free_records.start_id(), (0u32, prior.1))
                    &&& previous.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), prior)
                    &&& following.value().tip == previous.value().tip
                    &&& following.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()),
                        (0u32, prior.1))
                    &&& following.value().publication == previous.value().publication
                    &&& following.value().identity == previous.value().identity
                    &&& following.value().closure_describes(self.encoding, tagged.inline_registration(), (0u32, prior.1))
                    &&& following.value().closure.unwrap().cut == prior.0
                    &&& entitlement.epoch() == epoch.identity
                    &&& entitlement.domain() == epoch.domain && entitlement.instance() == epoch.pending
                    &&& entitlement.cut() == prior.0
                    &&& old(access).private() ==> entitlement.order() == old(access).order(head.fast.tagged.actor_registration().1)
                    &&& old(access).scoped() ==> entitlement.order() == final(access).observation().prior[head.fast.tagged.actor_registration().1]
                    &&& held.instance_id() == self.backing_id()
                    &&& held.key() == (MemberKey { epoch: epoch.identity, pending: epoch.pending, member: MemberId::Drain })
                    &&& matches_admission(held, previous.value(), finished, prior.0 as u64)
                    &&& receipt@.2.unwrap().dom().len() == prior.0
                    &&& CohortActorEffect::drain_grant(self.slot_actor_id(), self.capacity(), tagged.actor_registration().1,
                        held.key(), receipt@.2.unwrap(), if following.value().identity.is_some() {
                            Some((following.value().identity.unwrap(), prior.1, (following.key(), following.value().view)))
                        } else { None })
                    &&& previous.value().describes_debt(tagged.cohort_loc())
                    &&& following.value().describes_debt(tagged.cohort_loc())
                    &&& following.value().debt == previous.value().debt
                    &&& exact_debt(cas.prior_debt, previous.value(), self.debt_id())
                    &&& exact_debt(cas.prior_debt, following.value(), self.debt_id())
                    &&& cas.prior_debt.is_some() ==> debt_on_head(
                        cas.prior_debt.unwrap().value(), self.encoding, self.free_records.keys(),
                        self.backing_id(), self.free_epochs.keys(), tagged.inline_registration())
                    &&& previous.value().publication.is_some() ==> {
                        let record = previous.value().publication.unwrap();
                        &&& registered_publication(record, self.free_records.keys())
                        &&& registered_epoch(record, self.free_epochs.keys(), tagged.inline_registration())
                        &&& EpochRegistration::described_by(record) && record.backed_by(self.backing_id())
                    }
                } else {
                    let actual = cas.before.hist().value(at);
                    let failed = cas.failed.unwrap();
                    &&& cas.before == cas.after && actual != expected
                    &&& cas.prior_debt.is_none()
                    &&& failed.instance_id() == log && failed.key() == at
                    &&& failed.value().word == actual && failed.value().view == cas.event.load_message_view
                    &&& update_fail(cas.before, cas.after, entered, finished, actual, Acquire, cas.event)
                }
            }),
        no_unwind
    )]
    pub(super) fn claim_drain(&self, head: &LifoHead, expected: u64, next: u64) -> bool {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_inline_backing(self, link_ns);
            let ghost following = (0u32, prior.1);
            assert(self.encoding.valid(following.0, following.1));
            let tracked edit = RootEdit { owner: None, fresh: None, ticket: None,
                observed: None, link: None, adopted: None, read_view: view@ };
            let tracked backing = self.allocator_backing();
            let tracked debts = self.allocator_debts();
            let tracked token = access.take_out();
            let ghost prior_access = Some(token);
            let tracked actor_edit = CohortActorEdit { authority: Some(authority), actor: None, idle: None, access: Some(token) };
            let tracked changed;
        }
        let result = {
            proof_with! { Tracked(view), Tracked(None), Tracked(None), Tracked(None), Ghost(prior), Ghost(following),
            Ghost(CohortAction::Drain), Tracked(edit), Tracked(backing), Tracked(debts),
            Tracked(None), Tracked(None), Tracked(actor_edit), Tracked(None), Tracked(None), Tracked(None) => Tracked(changed) }
            head.fast.tagged.compare_cohort(expected, next)
        };
        proof_decl! {
            if result.is_ok() {
                let current = changed.0.roots.unwrap().1;
                changed.8.project_appointment(CohortAction::Drain, self.slot_actor_id(), self.capacity(),
                    head.fast.tagged.actor_registration().1, changed.4.unwrap(), prior.0 as nat, prior_access,
                    changed.0.roots.unwrap().1.value().tip.0, if current.value().identity.is_some() {
                        Some((current.value().identity.unwrap(), prior.1, (current.key(), current.value().view)))
                    } else { None });
            }
            let tracked drain = if changed.4.is_some() { changed.4.tracked_unwrap().drain } else { None };
            access.put_back(changed.8.access.tracked_unwrap());
            let tracked observed = (changed.0, drain, changed.8.drain);
        }
        proof_with! { |= Tracked(observed) }
        result.is_ok()
    }
}
