// verus: proven
//! Repeating a cohort push with the same physical slot and the link left by each attempt.

#[cfg(verus_keep_ghost)]
use super::super::cohort_admission::progress::{Flights, retries as count_retries};
#[cfg(verus_keep_ghost)]
use super::super::dispatch::SlotCustody;
#[cfg(verus_keep_ghost)]
use super::super::tagged::tag;
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::tags::CohortReady;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{ActorPhase, BankedReady, MarkObservation, RosterInvariant};
#[cfg(verus_keep_ghost)]
use super::super::word::COHORT;
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use super::attempt::{PushAttempt, PushHistory};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn push_retries(
        &self, head: &LifoHead, slot: u32, input: SlotCustody, entered: ThreadView,
        retries: PushHistory, held: SlotCustody, finished: ThreadView,
    ) -> bool {
        &&& super::super::pin::growth::records(self, super::super::pin::growth::pending(retries))
        &&& if retries.len() == 0 { input == held && entered == finished }
            else { retries[0].0 == entered && retries[0].1 == input }
        &&& forall|i: int| 0 <= i < retries.len() ==> {
            let (before, prior, step) = #[trigger] retries[i];
            let (after, next) = if i + 1 < retries.len() {
                (retries[i + 1].0, retries[i + 1].1)
            } else { (finished, held) };
            &&& step.witnessed(self, head, slot, prior, before, after, false)
            &&& step.retry == Some(next)
        }
    }

    proof fn append_push_retry(
        &self, head: &LifoHead, slot: u32, input: SlotCustody, entered: ThreadView,
        retries: PushHistory, held: SlotCustody, before: ThreadView, step: PushAttempt, after: ThreadView,
    )
        requires
            self.push_retries(head, slot, input, entered, retries, held, before),
            step.witnessed(self, head, slot, held, before, after, false),
        ensures
            self.push_retries(head, slot, input, entered, retries.push((before, held, step)), step.retry.unwrap(), after),
    {
        let extended = retries.push((before, held, step));
        step.check_row(self, head, slot, held, before, after, false);
        super::super::pin::growth::append_pending(self, super::super::pin::growth::pending(retries), step.row());
        assert(super::super::pin::growth::pending(extended)
            =~= super::super::pin::growth::pending(retries).push(step.row()));
        assert forall|i: int| 0 <= i < extended.len() implies {
            let (start, prior, attempt) = #[trigger] extended[i];
            let (end, next) = if i + 1 < extended.len() {
                (extended[i + 1].0, extended[i + 1].1)
            } else { (after, step.retry.unwrap()) };
            &&& attempt.witnessed(self, head, slot, prior, start, end, false)
            &&& attempt.retry == Some(next)
        } by {
            if i < retries.len() {
                assert(extended[i] == retries[i]);
            }
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(
        with Tracked(counter): Tracked<super::super::trusted::slot_actors::RecordCounter>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(mark): Tracked<&MarkObservation>,
            Tracked(roster): Tracked<&RosterInvariant>, Tracked(input): Tracked<SlotCustody>, Ghost(link_ns): Ghost<int>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> result: Tracked<(Ghost<PushHistory<'a>>, Ghost<ThreadView>, Ghost<SlotCustody>, PushAttempt<'a>)>
        requires
            counter.valid(self.slot_actor_id()), counter.used() == 0, counter.visits() == 0,
            head.uses(self, link_ns), head.record_operations_ready(self, *ready), head.census_ready(self, *roster),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            self.storage_ready(*ready), self.quota_layout(self.capacity()),
            cohort.instance_id() == head.fast.tagged.history_id(),
            tag(mark.element().1.word) == COHORT, head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
            head.initial_epoch.initial_seen(old(view)@),
            self.holds_slot(slot, input, ActorPhase::Reserved(slot), old(view)@),
            input.0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), old(view)@),
        ensures
            final(view)@.contains(result@.1@), result@.1@.contains(old(view)@),
            old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, 1int),
            old(access).installed(*final(access), head.fast.tagged.actor_registration().1, slot),
            self.push_retries(head, slot, input, old(view)@, result@.0@, result@.2@, result@.1@),
            self.holds_slot(slot, result@.2@, ActorPhase::Reserved(slot), result@.1@),
            result@.2@.0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), result@.1@),
            result@.2@.1 == input.1,
            self.bounds_delays(head, result@.3.history, result@.0@.len()),
            result@.3.witnessed(self, head, slot, result@.2@, result@.1@, final(view)@, true),
    )]
    #[allow(
        clippy::unused_unit,
        clippy::needless_lifetimes,
        reason = "the proof returns the successful attempt and all earlier observations of the same pool"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::pool::banked_lifo) fn push_cohort<'a>(&'a self, head: &LifoHead, slot: u32) {
        proof_decl! {
            let tracked mut cursor = counter;
            head.project_inline_backing(self, link_ns);
            let ghost entered = view@;
            let ghost original = input;
            let tracked mut held = input;
            let tracked mut prefix: Flights = (Map::tracked_empty(), None);
            let ghost mut retries: PushHistory<'a> = Seq::empty();
        }
        let node = &self.links[slot as usize];
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                head.uses(self, link_ns), head.record_operations_ready(self, *ready), head.census_ready(self, *roster),
                *access == *old(access),
                access.valid(), access.id() == self.slot_actor_id(),
                self.storage_ready(*ready), self.quota_layout(self.capacity()),
                cohort.instance_id() == head.fast.tagged.history_id(),
                tag(mark.element().1.word) == COHORT, head.fast.tagged.observes(mark.element().1.word, *mark, view@),
                head.initial_epoch.initial_seen(view@),
                slot < self.links@.len(), *node == self.links@[slot as int],
                entered == old(view)@, view@.contains(entered), original == input,
                self.holds_slot(slot, held, ActorPhase::Reserved(slot), view@),
                held.0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), view@),
                held.1 == original.1,
                self.ordered_prefix(head, prefix), count_retries(prefix) == retries.len(),
                cursor.valid(self.slot_actor_id()), cursor.index() == counter.index(), cursor.used() <= prefix.0.len(),
                cursor.visits() <= retries.len(),
                self.push_retries(head, slot, original, entered, retries, held, view@),
        ))]
        loop {
            proof_decl! {
                let ghost before = view@;
                let ghost prior = held;
                let tracked attempt;
            }
            let pushed = {
                proof_with! { Tracked(&mut cursor), Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(mark),
                Tracked(roster), Tracked(held), Ghost(link_ns), Tracked(&mut *access), Tracked(&prefix), Ghost(retries) => Tracked(attempt) }
                self.try_push_cohort(head, node, slot)
            };
            if pushed {
                return {
                    proof_with! { |= Tracked((Ghost(retries), Ghost(before), Ghost(prior), attempt)) }
                    ()
                };
            }
            proof! {
                mark.element().1.preserve_links(before, view@);
                head.initial_epoch.forward_initial(before, view@);
                self.append_push_retry(head, slot, original, entered, retries, prior, before, attempt, view@);
                retries = retries.push((before, prior, attempt));
                prefix = self.record_delay(head, prefix, attempt.delay.tracked_unwrap());
                held = attempt.retry.tracked_unwrap();
            }
        }
    }
}
