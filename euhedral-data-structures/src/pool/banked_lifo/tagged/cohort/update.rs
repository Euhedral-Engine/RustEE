// verus: proven
//! Physical cohort root replacement and ownership transfer.

#[cfg(verus_keep_ghost)]
use super::super::super::free_ids::CandidateLoan;
#[cfg(verus_keep_ghost)]
use super::super::super::references::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::DebtInvariant;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::EpochRegistration;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::Inventory;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::active_chain::{RootEdit, RootEffect, root_epoch};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::backings::RetiringRoot;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::backings::{BackingInvariant, MemberId, MemberKey, released_for};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::chain::owns_write;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::cohort_actors::{CohortActorEdit, CohortActorEffect};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::debt_calls::{DebtCommitted, DebtInstall};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::refs_model::carries_raw;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::refs_model::{DebtAcknowledgment, ReferenceUnits};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::root_records::{
    CohortAction, CohortCas, CohortRecords, RootClosure, RootDependency, RootProposal,
    candidate_key, debt_on_head, exact_debt, has_predecessor, matches_admission, registered_epoch,
    registered_publication,
};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::{RawActorRight, SlotActor, SlotActorCatalog};
#[cfg(verus_keep_ghost)]
use super::super::super::word::{END, UNINITIALIZED};
use super::super::TaggedHead;
#[cfg(verus_keep_ghost)]
use super::super::cohort_encoding;
#[cfg(verus_keep_ghost)]
use super::verus::candidate_install::settle_compared_actors;
#[cfg(verus_keep_ghost)]
use super::verus::chain_edits::apply_comparison_chain;
#[cfg(verus_keep_ghost)]
use super::verus::comparison_history::{preserve_selector, publish_comparison};
#[cfg(verus_keep_ghost)]
use super::verus::departure::follows_root;
#[cfg(verus_keep_ghost)]
use super::verus::predecessor_debt::settle_predecessor;
#[cfg(verus_keep_ghost)]
use super::verus::reference_support::validate_previous_root;
#[cfg(verus_keep_ghost)]
use super::verus::{chain_at_pair, observed_message, recover_chain};
#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, last_of};
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{update_fail, update_success};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verus::project_unreserved;

impl TaggedHead {
    #[inline]
    #[verus_verify(rlimit(50))]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(proposal): Tracked<Option<RootProposal>>,
            Tracked(dependency): Tracked<Option<RootDependency<'_>>>,
            Tracked(member_counter): Tracked<Option<&ReferenceCount>>,
            Ghost(previous): Ghost<(u32, usize)>, Ghost(next): Ghost<(u32, usize)>, Ghost(action): Ghost<CohortAction>,
            Tracked(edit): Tracked<RootEdit>, Tracked(backing): Tracked<&BackingInvariant>,
            Tracked(debts): Tracked<&DebtInvariant>,
            Tracked(push_pin): Tracked<Option<(&ReferenceCount, ReferenceUnits)>>,
            Tracked(catalog): Tracked<Option<&SlotActorCatalog>>, Tracked(actor_edit): Tracked<CohortActorEdit<'_>>,
            Tracked(proposal_loan): Tracked<Option<(&Inventory, CandidateLoan, &ReferenceCount)>>,
            Tracked(clearing): Tracked<Option<SlotActor>>, Tracked(winner): Tracked<Option<&DebtAcknowledgment>>
            -> evidence: Tracked<(CohortCas, Option<RootProposal>, Option<ReferenceUnits>, Option<RootEdit>,
                Option<RootEffect>, Option<ReferenceUnits>, Option<DebtCommitted>, Ghost<Option<RawActorRight>>, CohortActorEffect, Option<CandidateLoan>, Option<RetiringRoot>)>
        requires
            self.wf(), expected != UNINITIALIZED, new != UNINITIALIZED,
            backing.constant().1 == self.backing_id(), backing.namespace() != self.namespace(),
            backing.constant().2 == self.actor_registration().0,
            debts.constant().2 == backing.constant().1,
            matches!(action, CohortAction::Push | CohortAction::Clear | CohortAction::Remove)
                && cohort_encoding(self.capacity()).record_id(previous.1) && has_predecessor(edit.observed.unwrap().value().publication.unwrap())
                ==> winner.is_some() && winner.unwrap().matches(edit.observed.unwrap().value().identity.unwrap()),
            (debts.constant().0, debts.constant().1) == (self.record_registry(), self.debt_id()),
            debts.namespace() != self.namespace() && debts.namespace() != backing.namespace(),
            actor_edit.actor.is_none(),
            clearing.is_some() == (action == CohortAction::Clear),
            clearing.is_some() ==> clearing.unwrap().instance_id() == backing.constant().2 && clearing.unwrap().clearable(self.actor_registration().1, previous.1,
                edit.observed.unwrap().value().identity, old(vs)@),
            proposal_loan.is_some() == matches!(action, CohortAction::Push | CohortAction::Remove),
            proposal_loan.is_some() ==> {
                let (inventory, candidate, count) = proposal_loan.unwrap();
                &&& inventory.valid() && candidate.belongs_to(inventory.id(), inventory.proposal_registry())
                &&& inventory.proposal_registry().unwrap().1 == backing.constant().1
                &&& proposal.is_some()
                &&& candidate.occupation() == proposal.unwrap().0.value().binding.occupation
                &&& count.wf() && count.key() == proposal.unwrap().0.value().binding.key
                &&& count.backing_id() == self.backing_id()
                &&& inventory.namespace() != self.namespace() && inventory.namespace() != backing.namespace()
                &&& count.namespace() != inventory.namespace() && count.namespace() != self.namespace()
                &&& count.namespace() != backing.namespace()
            },
            actor_edit.with_actor(if action == CohortAction::Push { Some(proposal_loan.unwrap().1.actor()) } else { None }).accepts(action, self.actor_registration().0, self.capacity(),
                if proposal.is_some() {
                    let slot = proposal.unwrap().0.value().fields.slot;
                    slot.point.hist().value(slot.last)
                } else { 0u32 },
                if push_pin.is_some() { push_pin.unwrap().1.raw_actor() } else { None }, self.namespace(), backing.namespace()),
            push_pin.is_some() ==> catalog.is_some() && catalog.unwrap().id() == self.actor_registration().0
                && backing.constant().2 == catalog.unwrap().id(),
            edit.fresh.is_some() ==> edit.fresh.unwrap().covered(self.backing_id()),
            edit.ticket.is_some() ==> {
                let (pop, handle) = edit.ticket.unwrap();
                &&& handle.instance_id() == self.backing_id()
                &&& handle.key() == (MemberKey { epoch: pop.epoch(), pending: pop.instance(), member: MemberId::Pop(pop.id()) })
            },
            ({
                let encoding = cohort_encoding(self.capacity());
                &&& encoding.valid(previous.0, previous.1) && encoding.word(previous.0, previous.1) == expected
                &&& encoding.valid(next.0, next.1) && encoding.word(next.0, next.1) == new
                &&& CohortRecords::proposed_root(encoding, previous, next, self.record_registry(), action, proposal, old(vs)@, self.backing_id())
                &&& edit.offered(action, self.inline_registration(), previous, encoding, self.record_log_id(), self.record_registry(), proposal, old(vs)@)
                &&& action == CohortAction::Push ==> {
                    let slot = proposal.unwrap().0.value().fields.slot;
                    edit.owner.unwrap().attached_to(
                        self.attachment(), slot.point.hist().value(slot.last) as nat, self.actor_registration().1, old(vs)@)
                }
                &&& proposal.is_some() ==> {
                    &&& registered_publication(proposal.unwrap().0.value(), self.registered_records())
                    &&& registered_epoch(proposal.unwrap().0.value(), self.registered_epochs(), self.inline_registration())
                }
                &&& (dependency.is_some() || member_counter.is_some()) ==
                    (action != CohortAction::Push && action.dependent(encoding, previous.1))
                &&& !(dependency.is_some() && member_counter.is_some())
                &&& member_counter.is_some() ==> {
                    let counter = member_counter.unwrap();
                    let member = edit.ticket.unwrap().1;
                    let snapshot = member.value().record();
                    &&& action == CohortAction::Remove && edit.ticket.is_some()
                    &&& counter.wf() && counter.backing_id() == self.backing_id()
                    &&& counter.namespace() != self.namespace() && counter.namespace() != backing.namespace()
                    &&& self.registered_records().get(previous.1 as nat) == Some(counter.key())
                    &&& snapshot.is_some() && snapshot.unwrap().acquired(counter, old(vs)@, 1)
                    &&& edit.observed.is_some()
                    &&& edit.observed.unwrap().value().identity ==
                        Some((snapshot.unwrap().publication.instance_id(), snapshot.unwrap().birth))
                    &&& edit.observed.unwrap().value().publication == Some(snapshot.unwrap().publication.value())
                }
                &&& push_pin.is_some() == (action == CohortAction::Push && encoding.record_id(previous.1))
                &&& catalog.is_some() == push_pin.is_some()
                &&& push_pin.is_some() ==> {
                    let (count, units) = push_pin.unwrap();
                    &&& count.wf() && count.backing_id() == self.backing_id()
                    &&& count.namespace() != self.namespace() && count.namespace() != backing.namespace()
                    &&& self.registered_records().dom().contains(previous.1 as nat)
                    &&& self.registered_records()[previous.1 as nat] == count.key()
                    &&& count.key().index == previous.1 && count.key().registry == self.record_registry()
                    &&& units.acquired(count, old(vs)@, 1)
                    &&& units.raw_actor().is_some() && carries_raw(units.token.multiset(), units.raw_actor())
                    &&& count.slot_catalog() == (catalog.unwrap().id(), catalog.unwrap().capacity())
                    &&& edit.observed.is_some()
                    &&& edit.observed.unwrap().value().identity == Some((units.publication.instance_id(), units.birth))
                    &&& edit.observed.unwrap().value().publication == Some(units.publication.value())
                }
                &&& dependency.is_some() ==> {
                    let guarded = dependency.unwrap();
                    &&& guarded.acquired(self.record_registry(), previous.1, old(vs)@)
                    &&& guarded.count.namespace() != self.namespace() && guarded.count.namespace() != backing.namespace()
                    &&& guarded.count.backing_id() == self.backing_id() && guarded.for_backing(self.backing_id())
                    &&& self.registered_records().dom().contains(previous.1 as nat)
                    &&& self.registered_records()[previous.1 as nat] == guarded.count.key()
                    &&& edit.observed.is_some()
                    &&& edit.observed.unwrap().value().identity == Some((guarded.snapshot().unwrap().publication.instance_id(), guarded.snapshot().unwrap().birth))
                    &&& edit.observed.unwrap().value().publication == Some(guarded.snapshot().unwrap().publication.value())
                }
            }),
        ensures
            final(vs)@.contains(old(vs)@),
            evidence@.9 == if result.is_err() && proposal_loan.is_some() { Some(proposal_loan.unwrap().1) } else { None },
            evidence@.10.is_some() == (clearing.is_some() || (result.is_ok() && action == CohortAction::Remove)),
            evidence@.10.is_some() ==> {
                let hold = evidence@.10.unwrap();
                &&& if action == CohortAction::Clear { clearing.unwrap().after_clear(hold.actor()) } else { hold.actor() == proposal_loan.unwrap().1.actor() }
                &&& hold.protects(self.backing_id(), evidence@.2, previous.0 as nat + 1)
            },
            result.is_ok() && proposal_loan.is_some() ==> CandidateLoan::installation_witness(
                proposal_loan.unwrap().1.occupation(), self, evidence@.0, old(vs)@, final(vs)@),
            evidence@.0.before.loc() == self.cohort_loc(), evidence@.0.after.loc() == self.cohort_loc(),
            evidence@.0.event.success_order == Ordering::AcqRel,
            evidence@.0.event.failure_order == Some(Ordering::Acquire), evidence@.0.event.weak == Some(false),
            evidence@.0.before.get_timestamp(old(vs)@).is_some() ==>
                evidence@.0.before.get_timestamp(old(vs)@).unwrap() <= evidence@.0.event.load_timestamp,
            if result.is_ok() {
                &&& evidence@.1.is_none() && evidence@.3.is_none() && evidence@.4.is_some() && evidence@.5.is_none()
                &&& evidence@.8.for_appointment(action, self.actor_registration().0, self.capacity(),
                    self.actor_registration().1, evidence@.4.unwrap(), previous.0 as nat, actor_edit.access,
                    evidence@.0.roots.unwrap().1.value().tip.0, {
                        let current = evidence@.0.roots.unwrap().1;
                        if next.0 == 0 && current.value().identity.is_some() {
                            Some((current.value().identity.unwrap(), next.1, (current.key(), current.value().view)))
                        } else { None }
                    })
                &&& action == CohortAction::Push ==> evidence@.8.for_transition(action, self.actor_registration().0, self.capacity(),
                    self.actor_registration().1, evidence@.4.unwrap(), previous.0 as nat, actor_edit.access,
                    evidence@.0.roots.unwrap().1.value().tip.0)
            } else {
                evidence@.1 == proposal && evidence@.2.is_none() && evidence@.3 == Some(edit) && evidence@.4.is_none()
                    && evidence@.5 == if push_pin.is_some() { Some(push_pin.unwrap().1) } else { None }
                    && evidence@.6.is_none() && evidence@.0.prior_debt.is_none()
                    && evidence@.8.actor == actor_edit.actor && evidence@.8.idle == actor_edit.idle
                    && evidence@.8.access == actor_edit.access
                    && evidence@.8.member.is_none() && evidence@.8.drain.is_none() && evidence@.8.direct.is_none()
            },
            evidence@.7@.is_some() == (result.is_ok() && push_pin.is_some()),
            evidence@.7@.is_some() ==> {
                let permit = evidence@.7@.unwrap();
                permit.instance_id() == catalog.unwrap().id()
                    && permit.key() == push_pin.unwrap().1.raw_actor().unwrap()
                    && permit.value().is_none()
            },
            evidence@.0.roots.is_some() == result.is_ok(),
            evidence@.0.failed.is_some() == result.is_err(),
            evidence@.0.failed.is_some() ==> {
                let failed = evidence@.0.failed.unwrap();
                let event = evidence@.0.event;
                &&& failed.instance_id() == self.record_log_id()
                &&& failed.key() == event.load_timestamp
                &&& failed.value().view == event.load_message_view
                &&& failed.value().word == evidence@.0.before.hist().value(event.load_timestamp)
            },
            result.is_ok() ==> {
                let (prior, following) = evidence@.0.roots.unwrap();
                let roots = (prior.value().publication, following.value().publication);
                let timestamp = evidence@.0.event.load_timestamp;
                let record_log = self.record_log_id();
                let encoding = cohort_encoding(self.capacity());
                &&& prior.instance_id() == record_log && prior.key() == timestamp
                &&& following.instance_id() == record_log && following.key() == timestamp + 1
                &&& prior.value().view == evidence@.0.event.load_message_view
                &&& following.value().view == evidence@.0.event.store_message_view
                &&& prior.value().describes(encoding, self.record_registry(), previous)
                &&& prior.value().publication.is_some() ==> {
                    &&& registered_publication(prior.value().publication.unwrap(), self.registered_records())
                    &&& registered_epoch(prior.value().publication.unwrap(), self.registered_epochs(), self.inline_registration())
                    &&& EpochRegistration::described_by(prior.value().publication.unwrap())
                    &&& prior.value().publication.unwrap().backed_by(self.backing_id())
                }
                &&& following.value().publication.is_some() ==> {
                    &&& registered_publication(following.value().publication.unwrap(), self.registered_records())
                    &&& registered_epoch(following.value().publication.unwrap(), self.registered_epochs(), self.inline_registration())
                    &&& EpochRegistration::described_by(following.value().publication.unwrap())
                    &&& following.value().publication.unwrap().backed_by(self.backing_id())
                }
                &&& (dependency.is_some() || member_counter.is_some() || push_pin.is_some()) ==> {
                    let held = if dependency.is_some() {
                        dependency.unwrap().snapshot().unwrap()
                    } else if member_counter.is_some() {
                        edit.ticket.unwrap().1.value().record().unwrap()
                    } else {
                        push_pin.unwrap().1
                    };
                    &&& prior.value().identity == Some((held.publication.instance_id(), held.birth))
                    &&& prior.value().publication == Some(held.publication.value())
                }
                &&& following.value().describes(encoding, self.record_registry(), next)
                &&& prior.value().closure_describes(encoding, self.inline_registration(), previous)
                &&& following.value().closure_describes(encoding, self.inline_registration(), next)
                &&& following.value().closure.is_some() ==> {
                    following.value().closure.unwrap().cut == if action == CohortAction::Drain { previous.0 } else { 0 }
                }
                &&& prior.value().tip_describes(encoding, (self.directory(), self.capacity()), previous)
                &&& following.value().tip_describes(encoding, (self.directory(), self.capacity()), next)
                &&& edit.observed.is_some() ==> edit.observed.unwrap().value().tip == prior.value().tip
                &&& action == CohortAction::Push ==> following.value().tip.1 == Some(edit.owner.unwrap().publication())
                &&& (action == CohortAction::Admit || action == CohortAction::Drain) ==>
                    following.value().tip == prior.value().tip
                &&& action == CohortAction::Clear ==> following.value().tip == (END, None)
                &&& {
                    let effect = evidence@.4.unwrap();
                    let epoch = root_epoch(self.inline_registration(), prior.value().publication);
                    &&& effect.pop.is_some() == (action == CohortAction::Admit)
                    &&& effect.drain.is_some() == (action == CohortAction::Drain)
                    &&& effect.owner.is_some() == (action == CohortAction::Remove)
                    &&& effect.released.is_some() == (action == CohortAction::Remove)
                    &&& effect.released.is_some() ==> released_for(effect.released.unwrap(), edit.ticket.unwrap().1)
                    &&& effect.pop.is_some() ==> {
                        let (ticket, handle) = effect.pop.unwrap();
                        &&& ticket.epoch() == epoch.identity && ticket.domain() == epoch.domain && ticket.instance() == epoch.pending
                        &&& handle.instance_id() == self.backing_id()
                        &&& handle.key() == (MemberKey { epoch: epoch.identity, pending: epoch.pending, member: MemberId::Pop(ticket.id()) })
                        &&& matches_admission(handle, prior.value(), final(vs)@, 1)
                    }
                    &&& effect.drain.is_some() ==> {
                        let (right, handle) = effect.drain.unwrap();
                        &&& right.epoch() == epoch.identity && right.domain() == epoch.domain && right.instance() == epoch.pending
                        &&& right.cut() == previous.0 && handle.instance_id() == self.backing_id()
                        &&& handle.key() == (MemberKey { epoch: epoch.identity, pending: epoch.pending, member: MemberId::Drain })
                        &&& matches_admission(handle, prior.value(), final(vs)@, previous.0 as u64)
                    }
                    &&& effect.owner.is_some() ==> {
                        &&& owns_write(self.directory(), prior.value().tip.0 as nat, effect.owner.unwrap(), final(vs)@)
                        &&& effect.owner.unwrap().attached_to(
                            self.attachment(), prior.value().tip.0 as nat, self.actor_registration().1, final(vs)@)
                        &&& prior.value().tip.1 == Some(effect.owner.unwrap().publication())
                        &&& effect.owner.unwrap().write.value().at == edit.link.unwrap().load.timestamp
                        &&& effect.owner.unwrap().write.value().successor == following.value().tip.0
                        &&& effect.owner.unwrap().write.value().successor == edit.link.unwrap().receipt.element().1
                    }
                }
                &&& proposal.is_some() ==> {
                    &&& roots.1 == Some(proposal.unwrap().0.value())
                    &&& following.value().identity == Some(candidate_key(proposal.unwrap().0))
                }
                &&& proposal.is_none() && encoding.record_id(next.1) ==>
                    roots.1 == roots.0 && following.value().identity == prior.value().identity
                &&& proposal.is_none() && previous.1 == next.1 ==>
                    following.value().debt == prior.value().debt
                &&& !encoding.record_id(next.1) ==> roots.1.is_none()
                &&& prior.value().describes_debt(self.cohort_loc()) && following.value().describes_debt(self.cohort_loc())
                &&& exact_debt(evidence@.0.prior_debt, prior.value(), self.debt_id())
                &&& evidence@.0.prior_debt.is_some() ==> debt_on_head(evidence@.0.prior_debt.unwrap().value(),
                    encoding, self.registered_records(), self.backing_id(), self.registered_epochs(), self.inline_registration())
                &&& evidence@.6.is_some() == (action == CohortAction::Push && previous.1 != encoding.empty_id())
                &&& evidence@.6.is_some() ==> {
                    let receipt = evidence@.6.unwrap();
                    &&& receipt.instance_id() == self.debt_id()
                    &&& Some(receipt.key()) == following.value().identity
                    &&& Some(receipt.value()) == following.value().debt
                    &&& receipt.value().install.before == evidence@.0.before
                    &&& receipt.value().install.after == evidence@.0.after
                    &&& receipt.value().install.event == evidence@.0.event
                    &&& debt_on_head(receipt.value(), encoding, self.registered_records(), self.backing_id(), self.registered_epochs(), self.inline_registration())
                    &&& receipt.value().install.entered == old(vs)@
                    &&& receipt.value().install.finished == final(vs)@
                    &&& receipt.value().install.previous_origin == if prior.value().identity.is_some() {
                        Some((prior.value().identity.unwrap(), prior.value().publication.unwrap()))
                    } else { None }
                }
                &&& evidence@.2.is_some() == (action != CohortAction::Push && encoding.record_id(previous.1) && previous.1 != next.1)
                &&& evidence@.2.is_some() ==> {
                    let retired = evidence@.2.unwrap();
                    let start = roots.0.unwrap();
                    let amount = previous.0 as u64 + 1;
                    &&& roots.0.is_some()
                    &&& retired.publication.value() == start
                    &&& prior.value().identity == Some((retired.publication.instance_id(), retired.birth))
                    &&& retired.acquired_for(start.binding.key, final(vs)@, amount as u64) && retired.ordinary()
                }
            },
            match result {
                Ok(word) => {
                    &&& word == expected
                    &&& evidence@.0.before.hist().is_max_timestamp(evidence@.0.event.load_timestamp)
                    &&& evidence@.0.after.hist().is_max_timestamp(evidence@.0.event.load_timestamp + 1)
                    &&& update_success(evidence@.0.before, evidence@.0.after, old(vs)@, final(vs)@,
                        expected, new, Ordering::AcqRel, evidence@.0.event)
                    &&& cohort_encoding(self.capacity()).valid_word(word)
                    &&& action == CohortAction::Clear ==> {
                        let (prior, following) = evidence@.0.roots.unwrap();
                        let departing = root_epoch(self.inline_registration(), prior.value().publication);
                        &&& edit.adopted.unwrap().key() == departing
                        &&& departing.cursor_visible(following.value().view)
                    }
                },
                Err(actual) => actual != expected && evidence@.0.before == evidence@.0.after
                    && (actual == UNINITIALIZED || cohort_encoding(self.capacity()).valid_word(actual))
                    && update_fail(evidence@.0.before, evidence@.0.after, old(vs)@, final(vs)@, actual, Ordering::Acquire, evidence@.0.event),
            },
        opens_invariants iset![self.namespace(), backing.namespace(), debts.namespace(),
            if dependency.is_some() { dependency.unwrap().count.namespace() }
                else if member_counter.is_some() { member_counter.unwrap().namespace() }
                else if push_pin.is_some() { push_pin.unwrap().0.namespace() } else { self.namespace() }].union(actor_edit.namespaces())
                .union(if proposal_loan.is_some() { iset![proposal_loan.unwrap().0.namespace(), proposal_loan.unwrap().2.namespace()] } else { iset![] })
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn compare_cohort(
        &self,
        expected: u64,
        new: u64,
    ) -> Result<u64, u64> {
        proof_decl! {
            assert(proposal_loan.is_some() ==> expected != new) by {
                if proposal_loan.is_some() && expected == new {
                    cohort_encoding(self.capacity()).same_word(previous, next);
                }
            }
            let tracked evidence;
        }
        let out = verus_exec_expr! {{
            let tracked credit = create_open_invariant_credit();
            let tracked debt_credit = create_open_invariant_credit();
            let tracked escrow_credit = create_open_invariant_credit();
            let tracked actor_credit = create_open_invariant_credit();
            let tracked proposal_credit = create_open_invariant_credit();
            let tracked candidate_count_credit = create_open_invariant_credit();
            let result;
            open_atomic_invariant!(backing.inner() => registered => {
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let ghost previous_contents = contents;
                let tracked ((tagged, (mut point, ((mut chain, started), mut records))), actors) = contents;
                let ghost before = point;
                let ghost caller = vs@;
                let (word, Ghost(step)) = self.cohort.compare_exchange(
                    expected, new, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut point),
                );
                result = word;
                proof {
                    let observed = if word.is_ok() { expected } else { word.unwrap_err() };
                    assert(before.hist().contains_timestamp(step.load_timestamp));
                    assert(before.hist().value(step.load_timestamp) == observed);
                    if word.is_ok() {
                        let encoding = cohort_encoding(self.capacity());
                        let registry = self.record_registry();
                        let key = self.invariant@.constant();
                        let last = last_of(before, key.8);
                        advance(before, point, key.8, last, expected, new, step);
                        let ghost preceding = ((chain, started), records);
                        records.value().recover_match(encoding, registry, expected, previous);
                        ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
                        ThreadView::contains_strict_contains(vs@, step.intermediate_thread_view);
                        ThreadView::contains_trans(vs@, step.intermediate_thread_view, caller);
                        assert(vs@ == step.store_message_view) by {
                            if vs@ != step.store_message_view {
                                ThreadView::contains_anti_sym(vs@, step.store_message_view);
                            }
                        }
                        records.value().recover_budget(encoding, expected, previous, step.load_message_view);
                        if proposal.is_some() {
                            let (right, budget, _) = proposal.unwrap();
                            budget.forward(right.value(), right.key(), key.13, next.0, caller, step.store_message_view);
                        }
                        if dependency.is_some() || member_counter.is_some() || push_pin.is_some() {
                            validate_previous_root(self.record_roots.borrow(), &records, &registered,
                                &dependency, &member_counter, &edit, &push_pin, credit,
                                previous.0, step.load_message_view, caller, vs@);
                        }
                        let ghost previous_chain = chain.value().unwrap();
                        recover_chain(key, previous_chain, records.value(), expected, previous, step.load_message_view);
                        project_unreserved(key, previous_chain, records.value(), previous, step.load_message_view);
                        let tracked current_chain = self.rooted_chain.borrow().take(previous_chain, &mut chain);
                        if action == CohortAction::Clear {
                            let epoch = root_epoch(key.9, records.value().publication());
                            let tracked adopted = edit.adopted.tracked_borrow();
                            self.record_roots.borrow().observed_adoption(adopted.key(), adopted.value(), &records, adopted);
                            assert(records.value().adoptions.dom().contains(epoch));
                            let seen = root_epoch(key.9, edit.observed.unwrap().value().publication);
                            assert(seen == epoch);
                            epoch.forward_cursor(caller, step.store_message_view);

                        }
                        let tracked (updated, effect) = apply_comparison_chain(key, self.record_roots.borrow(), &mut records,
                            current_chain, edit, proposal, action, previous, next,
                            step.load_message_view, caller, step.store_message_view, &mut registered);
                        let ghost tip = updated.tip();
                        self.rooted_chain.borrow().put(updated, &mut chain, updated);
                        let tracked (mut retired, draft, mut escrow) = self.record_roots.borrow().edit_root(&mut records, encoding, registry,
                            previous, next, action, proposal, tip, step.load_message_view, step.store_message_view, &mut registered);
                        let tracked mut committed = None;
                        let tracked mut successor = None;
                        let tracked mut ready_actor = None;
                        if action == CohortAction::Push && previous.1 != encoding.empty_id() {
                            let tracked proposal = draft.tracked_unwrap();
                            let prior = preceding.1.value();
                            let ghost previous_origin = if prior.root.is_some() {
                                Some((prior.root.unwrap(), prior.publication().unwrap()))
                            } else { None };
                            let install = DebtInstall {
                                encoding, available: previous.0, previous: previous.1, previous_origin,
                                before, after: point, event: step, entered: caller, finished: vs@,
                            };
                            let tracked (receipt, idle, _link) = settle_predecessor(
                                debts, self.record_roots.borrow(), &mut records, &mut registered,
                                proposal, retired, push_pin, escrow, catalog, install, debt_credit, escrow_credit,
                            );
                            ready_actor = idle;
                            retired = None;
                            escrow = None;
                            if prior.publication().is_some() {
                                let publication = prior.publication().unwrap();
                                assert(registered_publication(publication, key.10.1));
                                assert(registered_epoch(publication, key.15, key.9));
                                assert(publication.backed_by(key.13));
                            }
                            records.value().preserve_debts_on_head(prior, receipt, encoding, key.10.1, key.13, key.15, key.9);
                            assert(records.value().snapshot(new, step.store_message_view).describes_debt(key.7));
                            successor = Some((receipt.clone(), _link));
                            committed = Some(receipt);
                        }
                        if next.0 == 0 && next.1 != encoding.empty_id() {
                            let epoch = root_epoch(key.9, records.value().publication());
                            let cut = if action == CohortAction::Drain { previous.0 } else { 0 };
                            let view = step.store_message_view;
                            let closure = RootClosure { epoch, tip, cut, view };
                            self.record_roots.borrow().close(closure, &mut records);
                        }
                        let following = records.value();
                        assert(following.inline_tip == preceding.1.value().inline_tip);
                        assert(following.current_tip() == tip);
                        let prior = preceding.1.value().snapshot(expected, step.load_message_view);
                        if prior.debt.is_some() {
                            ThreadView::contains_trans(step.store_message_view, step.load_message_view, prior.debt.unwrap().view);
                        }
                        if proposal.is_none() && previous.1 == next.1 {
                            assert(following.debts == preceding.1.value().debts);
                            assert(following.root == preceding.1.value().root);
                            assert(following.snapshot(new, step.store_message_view).debt == prior.debt);
                        }
                        assert(following.snapshot(new, step.store_message_view).describes_debt(key.7));
                        if next.1 != encoding.empty_id() {
                            let epoch = root_epoch(key.9, following.publication());
                            assert(updated.ready(epoch, next.0, step.store_message_view));
                            assert(updated.active.is_some());
                            assert(!following.adoptions.dom().contains(epoch));
                        }
                        assert(chain_at_pair(key, updated, following, next, step.store_message_view));
                        let ghost recovered_right = ready_actor;
                        let tracked mut held = ((chain, started), records);
                        assert(follows_root(preceding.1.value().snapshot(expected, step.load_message_view),
                            following.snapshot(new, step.store_message_view), key.9));
                        let tracked comparison = publish_comparison(self.record_roots.borrow(), key,
                            before, &point, &mut held, preceding, previous, next, expected, new, step);
                        let raw_actor = if push_pin.is_some() { push_pin.unwrap().1.raw_actor() } else { None };

                        let tracked (storage, mut roster) = actors;
                        let tracked occupancy = storage.recover(&mut roster, &mut registered, key.13);
                        let tracked (changed_actors, actor_effect, hold) = settle_compared_actors(
                            proposal_loan, actor_edit, self.record_roots.borrow(), &held.1, &mut registered,
                            proposal_credit, candidate_count_credit, self, comparison, caller, vs@, action,
                            key, previous, next, tip.0, raw_actor, backing.constant(), backing.namespace(),
                            effect, previous_chain, updated, (storage, roster), ready_actor, actor_credit, clearing, retired, escrow, occupancy, &effect, successor, winner,
                        );
                        let tracked actors = changed_actors;
                        actors.1.start_closure(point, encoding, next, step.load_timestamp + 1, vs@);
                        if action == CohortAction::Push {
                            actor_effect.project_appointment(action, key.16.0, key.2, key.16.1,
                                effect, previous.0 as nat, actor_edit.access, tip.0, None);
                        }

                        assert(actors.1.roster().unwrap().1.dom().len() == next.0);
                        evidence = (comparison, None, retired, None, Some(effect), None, committed, Ghost(recovered_right), actor_effect, None, hold);
                        contents = ((tagged, (point, held)), actors);
                        preserve_selector(key, previous_contents, contents);
                    } else {
                        assert(observed_message(records.value(), before, step.load_timestamp));
                        let tracked failure = self.record_roots.borrow().read_message(step.load_timestamp, &records);
                        let tracked untouched = CohortActorEffect::unchanged(actor_edit);
                        let tracked retained_loan = if proposal_loan.is_some() { Some(proposal_loan.tracked_unwrap().1) } else { None };
                        let tracked hold = if clearing.is_some() {
                            let key = self.invariant@.constant();
                            let last = last_of(before, key.8);
                            let tracked restored = actors.0.missed_clear(&actors.1, clearing.tracked_unwrap(), before,
                                cohort_encoding(key.2), previous.1, last, step.load_timestamp, caller, edit.observed.unwrap().value().identity);
                            Some(RetiringRoot::idle(restored))
                        } else { None };
                        evidence = (CohortCas { before, after: point, event: step, roots: None, failed: Some(failure), prior_debt: None }, proposal, None, Some(edit), None, if push_pin.is_some() { Some(push_pin.tracked_unwrap().1) } else { None }, None, Ghost(None), untouched, retained_loan, hold);
                        contents = ((tagged, (point, ((chain, started), records))), actors);
                    }
                }
            });
            });
            result
        }};
        proof_with! { |= Tracked(evidence) }
        out
    }
}
