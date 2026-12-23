// verus: proven
//! Hand the exact slot between the tagged head and its caller, retaining custody on rollover.

#[cfg(verus_keep_ghost)]
use super::tagged::tag;
#[cfg(verus_keep_ghost)]
use super::trusted::tags::CohortReady;
#[cfg(verus_keep_ghost)]
use super::trusted::{ActorPhase, LinkOwner, RosterInvariant};
#[cfg(verus_keep_ghost)]
use super::word::{COHORT, END, FROZEN};
use super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use proof::{SlotCustody, TaggedStep, slot_custody};

verus! {

pub(in crate::pool) type ReadyOnRollover = Option<CohortReady>;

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
            Tracked(authority): Tracked<&RosterInvariant>, Tracked(input): Tracked<SlotCustody>
            -> receipt: Tracked<(TaggedStep, Option<SlotCustody>)>
        requires
            head.uses(self, link_ns), self.holds_slot(slot, input, ActorPhase::Reserved(slot), old(view)@),
            authority.constant() == (self.slot_actor_id(), self.capacity()), authority.namespace() != head.cohort_namespace(),
        ensures
            final(view)@.contains(old(view)@),
            receipt@.1.is_some() == out.is_err(),
            match out {
                Ok(()) => head.inserted(slot, receipt@.0, old(view)@, final(view)@),
                Err(word) => {
                    let returned = receipt@.1.unwrap();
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
            head.project_links(self, link_ns);
            head.project_link(self, slot, link_ns);
            head.project_cohort_namespace();
            let tracked (owner, actor, idle) = input;
            let tracked issued;
        }
        let node = &self.links[slot as usize];
        let result = {
            proof_with! { Tracked(view), Tracked(owner), Tracked(authority), Tracked((actor, idle)) => Tracked(issued) }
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
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Tracked(authority): Tracked<&RosterInvariant>
            -> receipt: Tracked<(TaggedStep, Option<SlotCustody>)>
        requires
            head.uses(self, link_ns),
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
                        &&& self.holds_slot(slot, receipt@.1.unwrap(), ActorPhase::Returning(slot), final(view)@)
                        &&& head.installed_successor(receipt@.0, owner)
                    }
                },
                Err(word) => head.rolled_over(word, receipt@.0, final(view)@),
            },
        no_unwind
    )]
    pub(in crate::pool) fn pop_tagged(&self, head: &LifoHead) -> Result<Option<u32>, u64> {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_links(self, link_ns);
            head.project_cohort_namespace();
            let tracked issued;
        }
        let result = {
            proof_with! { Tracked(view), Ghost(link_ns), Tracked(authority) => Tracked(issued) }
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
