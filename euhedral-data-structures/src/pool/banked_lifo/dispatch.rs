// verus: proven
//! Hand the exact slot between the tagged head and its caller, retaining custody on rollover.

#[cfg(verus_keep_ghost)]
use super::tagged::tag;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::{EpochRegistration, root_epoch};
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::trusted::tags::CohortReady;
#[cfg(verus_keep_ghost)]
use super::trusted::{ActorPhase, BankedReady, LinkOwner, RosterInvariant};
#[cfg(verus_keep_ghost)]
use super::word::{COHORT, END, FROZEN};
use super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use proof::{CohortPopFallback, CohortPublication};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use proof::{
    Popped, Pushed, ReadyOnRollover, SlotCustody, TaggedStep, slot_custody,
};

verus! {

broadcast use group_thread_view_axioms;

/// Read the installed tip from the winning CAS, even when the head has since changed.
pub(in crate::pool) closed spec fn installed_slot(receipt: Pushed) -> u32 {
    if receipt.fallback.is_none() {
        receipt.tagged.0.unwrap().published.element().1.word as u32
    } else {
        let step = receipt.fallback.unwrap().installed;
        if step.first.is_some() {
            step.first.unwrap().settlement.unwrap().comparison.roots.unwrap().1.value().tip.0
        } else {
            step.extension.unwrap().settlement.unwrap().comparison.roots.unwrap().1.value().tip.0
        }
    }
}

proof fn project_installation(
    receipt: Pushed, lifo: &BankedLifo, head: &LifoHead, slot: u32, input: SlotCustody,
    invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_push(receipt, lifo, head, slot, input, invoked, returned),
    ensures installed_slot(receipt) == slot,
{
    if receipt.fallback.is_some() {
        let step = receipt.fallback.unwrap().installed;
        if step.first.is_some() {
            reveal(BankedLifo::first_push_result);
            assert(step.first.unwrap().settlement.is_some());
            assert(step.first.unwrap().settlement.unwrap().comparison.roots.is_some());
        } else {
            reveal(BankedLifo::extended_push_result);
            assert(step.extension.is_some());
            assert(step.extension.unwrap().settlement.is_some());
            assert(step.extension.unwrap().settlement.unwrap().comparison.roots.is_some());
            let installed = step.extension.unwrap().settlement.unwrap().comparison.roots.unwrap().1.value();
            let prior = step.pin.unwrap().sample.unwrap().message.value();
            assert(EpochRegistration::from_record(installed.publication.unwrap())
                == root_epoch(head.fast.tagged.inline_registration(), prior.publication));
        }
    }
}

pub(in crate::pool) closed spec fn witnessed_push(
    receipt: Pushed, lifo: &BankedLifo, head: &LifoHead, slot: u32, input: SlotCustody,
    invoked: ThreadView, returned: ThreadView,
) -> bool {
    &&& receipt.checked.contains(invoked) && returned.contains(receipt.checked)
    &&& lifo.holds_slot(slot, input, ActorPhase::Reserved(slot), invoked)
    &&& if receipt.fallback.is_none() {
        &&& receipt.checked == returned && head.inserted(slot, receipt.tagged, invoked, returned)
    } else {
        let path = receipt.fallback.unwrap();
        &&& head.rolled_over(path.word, receipt.tagged, receipt.checked)
        &&& head.rolled_over(path.word, receipt.tagged, path.entered)
        &&& path.ready.instance_id() == head.selector_identity().1
        &&& path.entered.contains(receipt.checked) && path.before.contains(path.entered)
        &&& lifo.holds_slot(slot, path.input, ActorPhase::Reserved(slot), receipt.checked)
        &&& lifo.holds_slot(slot, path.input, ActorPhase::Reserved(slot), path.entered)
        &&& path.input.1 == input.1 && path.input.2 == input.2
        &&& lifo.push_retries(head, slot, path.input, path.entered, path.retries, path.held, path.before)
        &&& lifo.holds_slot(slot, path.held, ActorPhase::Reserved(slot), path.before)
        &&& path.held.1 == input.1
        &&& path.installed.witnessed(lifo, head, slot, path.held, path.before, returned, true)
    }
}

pub(in crate::pool) closed spec fn witnessed_pop(
    receipt: Popped, lifo: &BankedLifo, head: &LifoHead, result: Option<u32>,
    custody: Option<SlotCustody>, invoked: ThreadView, returned: ThreadView,
) -> bool {
    &&& custody.is_some() == result.is_some()
    &&& returned.contains(receipt.checked) && receipt.checked.contains(invoked)
    &&& match receipt.fallback {
        None => {
            &&& head.popped(result, receipt.tagged, invoked, receipt.checked)
            &&& receipt.checked == returned
            &&& result.is_some() ==> {
                let slot = result.unwrap();
                &&& lifo.holds_slot(slot, custody.unwrap(), ActorPhase::Returning(slot), returned)
                &&& head.installed_successor(receipt.tagged, custody.unwrap().0)
            }
        },
        Some(path) => {
            &&& head.rolled_over(path.word, receipt.tagged, path.entered)
            &&& path.ready.instance_id() == head.selector_identity().1
            &&& returned.contains(path.entered) && path.entered.contains(receipt.checked)
            &&& path.outcome.custody == custody
            &&& path.outcome.empty.is_some() == result.is_none()
            &&& match result {
                Some(slot) => lifo.holds_slot(slot, custody.unwrap(), ActorPhase::Returning(slot), returned),
                None => {
                    let (sample, id) = path.outcome.empty.unwrap();
                    let word = sample.message.value().word;
                    &&& sample.before.loc() == head.cohort_location()
                    &&& sample.after.loc() == head.cohort_location()
                    &&& lifo.encoding.valid(0, id@)
                    &&& word == lifo.encoding.word(0, id@)
                },
            }
        },
    }
}

impl BankedLifo {
    pub(in crate::pool) open spec fn holds_slot(
        &self, slot: u32, held: SlotCustody, phase: ActorPhase, view: ThreadView,
    ) -> bool {
        &&& slot < self.capacity()
        &&& slot_custody(held, self.link_directory(), self.slot_actor_id(), slot as nat, phase, view)
    }
}

impl LifoHead {
    pub(in crate::pool) closed spec fn installed_successor(&self, step: TaggedStep, owner: LinkOwner) -> bool {
        step.0.is_some() && step.0.unwrap().published.element().1.word as u32 == owner.write.value().successor
    }

    pub(in crate::pool) closed spec fn rolled_over(&self, word: u64, step: TaggedStep, view: ThreadView) -> bool {
        &&& step.0.is_none() && step.1.is_none() && step.2.is_some()
        &&& tag(word) == COHORT && self.fast.tagged.observes(word, step.2.unwrap(), view)
    }

    pub(in crate::pool) closed spec fn inserted(
        &self, slot: u32, step: TaggedStep, before: ThreadView, after: ThreadView,
    ) -> bool {
        let mutation = step.0.unwrap();
        &&& step.0.is_some() && step.1.is_none() && step.2.is_none()
        &&& mutation.during(self.fast.tagged.loc(), self.fast.tagged.history_id(), before, after)
        &&& mutation.published.element().1.word as u32 == slot
        &&& mutation.published.element().1.successor.is_some()
        &&& mutation.published.element().1.successor.unwrap().write.successor == mutation.previous.element().1.word as u32
    }

    pub(in crate::pool) closed spec fn popped(
        &self, result: Option<u32>, step: TaggedStep, before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& step.0.is_some() == result.is_some() && step.1.is_some() == result.is_none() && step.2.is_none()
        &&& if result.is_some() {
            let mutation = step.0.unwrap();
            &&& mutation.during(self.fast.tagged.loc(), self.fast.tagged.history_id(), before, after)
            &&& mutation.previous.element().1.word as u32 == result.unwrap()
        } else {
            let empty = step.1.unwrap();
            let word = empty.stamp.element().1.word;
            &&& tag(word) < FROZEN && word as u32 == END
            &&& empty.during(self.fast.tagged.loc(), self.fast.tagged.history_id(), word, before, after)
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Ghost(initial): Ghost<ThreadView>,
            Tracked(ready): Tracked<&BankedReady>, Tracked(roster): Tracked<&RosterInvariant>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> receipt: Tracked<(Option<SlotCustody>, Ghost<Popped>)>
        requires
            head.uses(self, link_ns), head.record_operations_ready(self, *ready), head.census_ready(self, *roster),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            self.storage_ready(*ready), head.inline_visible(initial), old(view)@.contains(initial),
        ensures
            final(view)@.contains(old(view)@),
            receipt@.0.is_some() == result.is_some(),
            result.is_some() ==> {
                &&& old(access).private() ==> old(access).count(head.actor_ordinal()) > 0
                &&& old(access).advanced(*final(access), head.actor_ordinal(),
                    (old(access).count(head.actor_ordinal()) - 1) as nat)
                &&& self.holds_slot(result.unwrap(), receipt@.0.unwrap(),
                    ActorPhase::Returning(result.unwrap()), final(view)@)
            },
            result.is_none() ==> {
                &&& *final(access) == *old(access)
                &&& old(access).private() ==> old(access).count(head.actor_ordinal()) == 0
            },
            witnessed_pop(receipt@.1@, self, head, result, receipt@.0, old(view)@, final(view)@),
    )]
    pub(in crate::pool) fn pop(&self, head: &LifoHead) -> Option<u32> {
        proof_decl! { let tracked selected; }
        let selection = {
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Tracked(roster), Tracked(&mut *access) => Tracked(selected) }
            self.pop_tagged(head)
        };
        let tagged = match selection {
            Ok(result) => {
                proof_decl! {
                    let ghost popped = Popped { tagged: selected.0, checked: view@, fallback: None };
                    let tracked receipt = (selected.1, Ghost(popped));
                }
                return {
                    proof_with! { |= Tracked(receipt) }
                    result
                };
            }
            Err(cohort) => cohort,
        };
        proof_decl! { let ghost checked = view@; let tracked prepared; }
        proof_with! { Tracked(&mut *view), Ghost(link_ns), Tracked(selected), Ghost(None) => Tracked(prepared) }
        self.start_cohort(head, tagged);
        proof_decl! {
            head.project_selector_identity();
            head.project_actor_ordinal();
            head.project_cohort(self, link_ns);
            head.carry_inline(initial, view@);
            let ghost entered = view@;
            let tracked (step, _, active) = prepared;
            let tracked outcome;
        }
        let result = {
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(&active), Tracked(step.2.tracked_borrow()),
            Tracked(roster), Ghost(link_ns), Tracked(access) => Tracked(outcome) }
            self.pop_cohort(head)
        };
        proof_decl! {
            let ghost fallback = CohortPopFallback { word: tagged, ready: active, entered, outcome };
            let ghost popped = Popped { tagged: step, checked, fallback: Some(fallback) };
            let tracked receipt = (outcome.custody, Ghost(popped));
        }
        proof_with! { |= Tracked(receipt) }
        result
    }

    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Ghost(initial): Ghost<ThreadView>,
            Tracked(ready): Tracked<&BankedReady>, Tracked(roster): Tracked<&RosterInvariant>, Tracked(input): Tracked<SlotCustody>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> result: Ghost<Pushed<'a>>
        requires
            head.uses(self, link_ns), head.record_operations_ready(self, *ready), head.census_ready(self, *roster),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            self.storage_ready(*ready), head.inline_visible(initial), old(view)@.contains(initial),
            self.holds_slot(slot, input, ActorPhase::Reserved(slot), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            old(access).advanced(*final(access), head.actor_ordinal(), old(access).count(head.actor_ordinal()) + 1),
            witnessed_push(result@, self, head, slot, input, old(view)@, final(view)@), installed_slot(result@) == slot,
    )]
    #[allow(
        clippy::unused_unit,
        clippy::needless_lifetimes,
        reason = "the proof returns the selector and the complete publication history"
    )]
    pub(in crate::pool) fn push<'a>(&'a self, head: &LifoHead, slot: u32) {
        proof_decl! { let ghost original = input; let ghost invoked = view@; let tracked selected; }
        let selection = {
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Tracked(roster), Tracked(input), Tracked(&mut *access) => Tracked(selected) }
            self.push_tagged(head, slot)
        };
        proof_decl! { let ghost checked = view@; }
        if let Err(cohort) = selection {
            proof_decl! { let tracked prepared; }
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Tracked(selected), Ghost(Some(slot)) => Tracked(prepared) }
            self.start_cohort(head, cohort);
            proof_decl! {
                head.project_selector_identity();
                head.project_actor_ordinal();
                head.carry_inline(initial, view@);
                self.storage_quota(*ready);
                let ghost entered = view@;
                let tracked (tagged, reservation, active) = prepared;
                let tracked held = reservation.tracked_unwrap();
                let tracked pushed;
            }
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(&active), Tracked(tagged.2.tracked_borrow()),
            Tracked(roster), Tracked(held), Ghost(link_ns), Tracked(access) => Tracked(pushed) }
            self.push_cohort(head, slot);
            return {
                proof_decl! {
                    let ghost path = CohortPublication {
                        word: cohort, ready: active, entered, input: held,
                        retries: pushed.0@, before: pushed.1@, held: pushed.2@, installed: pushed.3,
                    };
                }
                proof_decl! { let ghost result = Pushed { tagged, checked, fallback: Some(path) }; }
                proof! { project_installation(result, self, head, slot, original, invoked, view@); }
                proof_with! { |= Ghost(result) }
                ()
            };
        }
        proof_decl! { let ghost result = Pushed { tagged: selected.0, checked, fallback: None }; }
        proof! { project_installation(result, self, head, slot, original, invoked, view@); }
        proof_with! { |= Ghost(result) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>,
            Tracked(rollover): Tracked<(TaggedStep, Option<SlotCustody>)>, Ghost(slot): Ghost<Option<u32>>
            -> prepared: Tracked<(TaggedStep, Option<SlotCustody>, CohortReady)>
        requires
            head.uses(self, link_ns), head.rolled_over(word, rollover.0, old(view)@),
            rollover.1.is_some() == slot.is_some(),
            slot.is_some() ==> self.holds_slot(slot.unwrap(), rollover.1.unwrap(),
                ActorPhase::Reserved(slot.unwrap()), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            prepared@.0 == rollover.0, prepared@.1 == rollover.1,
            prepared@.2.instance_id() == head.selector_identity().1,
            head.rolled_over(word, prepared@.0, final(view)@),
            slot.is_some() ==> self.holds_slot(slot.unwrap(), prepared@.1.unwrap(),
                ActorPhase::Reserved(slot.unwrap()), final(view)@),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the rollover stamp and any reserved slot with cohort readiness"
    )]
    pub(in crate::pool) fn start_cohort(&self, head: &LifoHead, word: u64) {
        proof_decl! {
            let ghost before = view@;
            head.project_selector_identity();
            let tracked (step, held) = rollover;
            let tracked marker = step.2.tracked_borrow().clone();
            let tracked ready;
        }
        proof_with! { Tracked(&mut *view), Tracked(marker), Ghost(link_ns) => Tracked(ready) }
        self.prepare_cohort(head, word);
        proof! {
            step.2.unwrap().element().1.preserve_links(before, view@);
            if held.is_some() {
                held.unwrap().0.point.get_timestamp_monotonic(view@, before);
            }
        }
        proof_with! { |= Tracked((step, held, ready)) }
        ()
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>,
            Tracked(authority): Tracked<&RosterInvariant>, Tracked(input): Tracked<SlotCustody>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> receipt: Tracked<(TaggedStep, Option<SlotCustody>)>
        requires
            head.uses(self, link_ns), self.holds_slot(slot, input, ActorPhase::Reserved(slot), old(view)@),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            authority.constant() == (self.slot_actor_id(), self.capacity()), authority.namespace() != head.cohort_namespace(),
        ensures
            final(view)@.contains(old(view)@),
            receipt@.1.is_some() == out.is_err(),
            match out {
                Ok(()) => {
                    &&& old(access).advanced(*final(access), head.actor_ordinal(), old(access).count(head.actor_ordinal()) + 1)
                    &&& head.inserted(slot, receipt@.0, old(view)@, final(view)@)
                },
                Err(word) => {
                    let returned = receipt@.1.unwrap();
                    &&& *final(access) == *old(access)
                    &&& head.rolled_over(word, receipt@.0, final(view)@)
                    &&& self.holds_slot(slot, returned, ActorPhase::Reserved(slot), final(view)@)
                    &&& returned.1 == input.1 && returned.2 == input.2
                },
            },
        no_unwind
    )]
    pub(in crate::pool) fn push_tagged(&self, head: &LifoHead, slot: u32) -> Result<(), u64> {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_actor_ordinal();
            head.project_links(self, link_ns);
            head.project_link(self, slot, link_ns);
            head.project_cohort_namespace();
            let tracked (owner, actor, idle) = input;
            let tracked issued;
        }
        let node = &self.links[slot as usize];
        let result = {
            proof_with! { Tracked(view), Tracked(owner), Tracked(authority), Tracked((actor, idle)), Tracked(access) => Tracked(issued) }
            head.fast.push_tagged(node, slot)
        };
        proof_decl! {
            let tracked retained = if issued.0.is_some() {
                let tracked (actor, idle) = issued.3.tracked_unwrap();
                Some((issued.0.tracked_unwrap(), actor, idle))
            } else { None };
            let tracked receipt = ((issued.2, None, issued.1), retained);
        }
        proof_with! { |= Tracked(receipt) }
        result
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Tracked(authority): Tracked<&RosterInvariant>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> receipt: Tracked<(TaggedStep, Option<SlotCustody>)>
        requires
            head.uses(self, link_ns),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            authority.constant() == (self.slot_actor_id(), self.capacity()), authority.namespace() != head.cohort_namespace(),
        ensures
            final(view)@.contains(old(view)@),
            receipt@.1.is_some() == (out.is_ok() && out.unwrap().is_some()),
            match out {
                Ok(index) => {
                    &&& head.popped(index, receipt@.0, old(view)@, final(view)@)
                    &&& index.is_some() ==> {
                        let slot = index.unwrap();
                        let owner = receipt@.1.unwrap().0;
                        &&& old(access).private() ==> old(access).count(head.actor_ordinal()) > 0
                        &&& old(access).advanced(*final(access), head.actor_ordinal(),
                            (old(access).count(head.actor_ordinal()) - 1) as nat)
                        &&& self.holds_slot(slot, receipt@.1.unwrap(), ActorPhase::Returning(slot), final(view)@)
                        &&& head.installed_successor(receipt@.0, owner)
                    }
                    &&& index.is_none() ==> {
                        &&& *final(access) == *old(access)
                        &&& old(access).private() ==> old(access).count(head.actor_ordinal()) == 0
                    }
                },
                Err(word) => *final(access) == *old(access) && head.rolled_over(word, receipt@.0, final(view)@),
            },
        no_unwind
    )]
    pub(in crate::pool) fn pop_tagged(&self, head: &LifoHead) -> Result<Option<u32>, u64> {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_actor_ordinal();
            head.project_links(self, link_ns);
            head.project_cohort_namespace();
            let tracked issued;
        }
        let result = {
            proof_with! { Tracked(view), Ghost(link_ns), Tracked(authority), Tracked(access) => Tracked(issued) }
            head.fast.pop_tagged(self.links.as_slice())
        };
        proof_decl! {
            let tracked (mutation, returned) = if issued.0.is_some() {
                let tracked pop = issued.0.tracked_unwrap();
                let tracked (actor, idle) = issued.3.tracked_unwrap();
                (Some(pop.mutation), Some((pop.effect.owner.tracked_unwrap(), actor, idle)))
            } else { (None, None) };
            let tracked receipt = ((mutation, issued.1, issued.2), returned);
        }
        proof_with! { |= Tracked(receipt) }
        result
    }
}
