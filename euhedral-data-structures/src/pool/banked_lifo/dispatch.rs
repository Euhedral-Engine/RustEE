// verus: proven
//! Hand the exact slot between the tagged head and its caller, retaining custody on rollover.

#[cfg(verus_keep_ghost)]
use super::banks::{selectors, turns};
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use super::cohort_detach::returning_actors;
#[cfg(verus_keep_ghost)]
use super::tagged::tag;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::{EpochRegistration, root_epoch};
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use super::trusted::chain::{OwnedChain, successor, top};
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use super::trusted::slot_actors::{
    Balance, OrderObservation, RosterAccess, RosterGroup, add, adjust, total, total_changed,
    total_prefix,
};
#[cfg(verus_keep_ghost)]
use super::trusted::tags::CohortReady;
#[cfg(verus_keep_ghost)]
use super::trusted::{
    ActorPhase, BankedReady, LinkOwner, RawActorRight, RosterInvariant, SlotActor,
    create_open_invariant_credit,
};
#[cfg(verus_keep_ghost)]
use super::word::{COHORT, END, FROZEN};
use super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use proof::{CohortDetachFallback, CohortPopFallback, CohortPublication, checkout_detached_actors};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use proof::progress;
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use proof::{
    Detached, Popped, Pushed, ReadyOnRollover, SlotAttachment, SlotCustody, TaggedStep,
    slot_attachment, slot_custody,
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

pub(in crate::pool) proof fn project_installation(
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

/// The actual number of failed cohort attempts, the edits between
/// the first and last failed selector observations, the occupations
/// present at the first bitmap miss, and new reservations in that interval.
pub(in crate::pool) closed spec fn publication_delays(receipt: Pushed) -> (nat, nat, nat, nat) {
    if receipt.fallback.is_none() {
        (0, 0, 0, 0)
    } else {
        let path = receipt.fallback.unwrap();
        let (prefix, log) = path.installed.history;
        let n = prefix.0.len();
        let changes = if n == 0 { 0nat } else {
            let last = prefix.0[(n - 1) as nat].1.key();
            let first = prefix.0[0nat].0.key();
            (super::cohort_admission::progress::edits_to(log, last)
                - super::cohort_admission::progress::edits_to(log, first)) as nat
        };
        let (initial, claims) = if prefix.1.is_none() { (0nat, 0nat) } else {
            let (first, last, _) = prefix.1.unwrap();
            (first.value().occupied.len(), last.value().new_claims(first.value()).len())
        };
        (path.retries.len(), changes, initial, claims)
    }
}

pub(in crate::pool) proof fn project_delays(
    receipt: Pushed, lifo: &BankedLifo, head: &LifoHead, slot: u32, input: SlotCustody,
    invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_push(receipt, lifo, head, slot, input, invoked, returned),
    ensures ({
        let (attempts, edits, initial, claims) = publication_delays(receipt);
        attempts <= edits + initial + 2 * claims
    }),
{
}

impl LifoHead {
    pub(in crate::pool) closed spec fn read_rank(self, step: TaggedStep, log: super::banks::counts::ReaderHistory) -> bool {
        let mark = if step.0.is_some() { step.0.unwrap().published.element().1 }
            else if step.1.is_some() { step.1.unwrap().stamp.element().1 }
            else { step.2.unwrap().element().1 };
        &&& selectors::authentic(mark, self.fast.tagged.loc())
        &&& log.attempts.len() + log.entries.0.len() + log.ledger.closed <= turns::rank(mark)
    }

    pub(in crate::pool) closed spec fn routed(self, step: TaggedStep, route: turns::Trace, start: ThreadView, end: ThreadView) -> bool {
        let mark = if step.0.is_some() { step.0.unwrap().published.element().1 }
            else if step.1.is_some() { step.1.unwrap().stamp.element().1 }
            else { step.2.unwrap().element().1 };
        &&& selectors::authentic(mark, self.fast.tagged.loc())
        &&& self.fast.path(route, start, end, turns::rank(mark))
    }
}

pub(in crate::pool) closed spec fn witnessed_push(
    receipt: Pushed, lifo: &BankedLifo, head: &LifoHead, slot: u32, input: SlotCustody,
    invoked: ThreadView, returned: ThreadView,
) -> bool {
    &&& head.routed(receipt.tagged, receipt.route, invoked, receipt.checked)
    &&& receipt.checked.contains(invoked) && returned.contains(receipt.checked)
    &&& lifo.holds_slot(slot, input, ActorPhase::Reserved(slot), invoked)
    &&& input.0.attached_to(lifo.attachment(), slot as nat, head.actor_ordinal(), invoked)
    &&& if receipt.fallback.is_none() {
        &&& receipt.checked == returned && head.inserted(slot, receipt.tagged, invoked, returned)
    } else {
        let path = receipt.fallback.unwrap();
        &&& head.rolled_over(path.word, receipt.tagged, receipt.checked)
        &&& head.rolled_over(path.word, receipt.tagged, path.entered)
        &&& path.ready.instance_id() == head.selector_identity().1
        &&& path.entered.contains(receipt.checked) && path.before.contains(path.entered)
        &&& lifo.holds_slot(slot, path.input, ActorPhase::Reserved(slot), receipt.checked)
        &&& path.input.0.attached_to(lifo.attachment(), slot as nat, head.actor_ordinal(), receipt.checked)
        &&& lifo.holds_slot(slot, path.input, ActorPhase::Reserved(slot), path.entered)
        &&& path.input.0.attached_to(lifo.attachment(), slot as nat, head.actor_ordinal(), path.entered)
        &&& path.input.1 == input.1 && path.input.2 == input.2
        &&& lifo.push_retries(head, slot, path.input, path.entered, path.retries, path.held, path.before)
        &&& lifo.bounds_delays(head, path.installed.history, path.retries.len())
        &&& lifo.holds_slot(slot, path.held, ActorPhase::Reserved(slot), path.before)
        &&& path.held.0.attached_to(lifo.attachment(), slot as nat, head.actor_ordinal(), path.before)
        &&& path.held.1 == input.1
        &&& path.installed.witnessed(lifo, head, slot, path.held, path.before, returned, true)
    }
}

pub(in crate::pool) closed spec fn quiet_pop(receipt: Popped) -> bool {
    receipt.fallback.is_some() ==> {
        let outcome = receipt.fallback.unwrap().outcome;
        &&& outcome.admissions.0.len() == 0
        &&& outcome.attempts == super::cohort_admission::progress::no_delays()
        &&& outcome.immediate.is_none()
    }
}

pub(in crate::pool) closed spec fn used_tagged_pop(receipt: Popped) -> bool {
    receipt.fallback.is_none()
}

/// Read both tips from the winning selector, cohort root or cursor transition.
pub(in crate::pool) closed spec fn removed_tips(receipt: Popped) -> (u32, u32) {
    if receipt.fallback.is_none() {
        let mutation = receipt.tagged.0.unwrap();
        (mutation.previous.element().1.word as u32, mutation.published.element().1.word as u32)
    } else {
        receipt.fallback.unwrap().outcome.update.unwrap().tips()
    }
}

pub(in crate::pool) closed spec fn captured_readers(
    head: &LifoHead, history: super::banks::counts::ReaderHistory, invoked: ThreadView, returned: ThreadView, resolved: bool,
) -> bool {
    head.fast.retained(history, invoked, returned, resolved)
}

pub(in crate::pool) closed spec fn witnessed_pop(
    receipt: Popped, lifo: &BankedLifo, head: &LifoHead, result: Option<u32>,
    custody: Option<SlotCustody>, invoked: ThreadView, returned: ThreadView,
) -> bool {
    &&& head.read_rank(receipt.tagged, receipt.readers)
    &&& head.fast.retained(receipt.readers, invoked, receipt.checked, receipt.fallback.is_none())
    &&& custody.is_some() == result.is_some()
    &&& returned.contains(receipt.checked) && receipt.checked.contains(invoked)
    &&& match receipt.fallback {
        None => {
            &&& head.popped(result, receipt.tagged, invoked, receipt.checked)
            &&& receipt.checked == returned
            &&& result.is_some() ==> {
                let slot = result.unwrap();
                &&& lifo.holds_slot(slot, custody.unwrap(), ActorPhase::Returning(slot), returned)
                &&& custody.unwrap().0.attached_to(lifo.attachment(), slot as nat, head.actor_ordinal(), returned)
                &&& head.installed_successor(receipt.tagged, custody.unwrap().0)
            }
        },
        Some(path) => {
            &&& head.rolled_over(path.word, receipt.tagged, path.entered)
            &&& path.ready.instance_id() == head.selector_identity().1
            &&& returned.contains(path.entered) && path.entered.contains(receipt.checked)
            &&& path.outcome.progress(lifo, head)
            &&& path.outcome.custody == custody
            &&& path.outcome.update.is_some() == result.is_some()
            &&& result.is_some() ==> path.outcome.update.unwrap().witnessed(
                lifo, head, result.unwrap(), custody.unwrap(), path.entered, returned)
            &&& path.outcome.empty.is_some() == result.is_none()
            &&& match result {
                Some(slot) => lifo.holds_slot(slot, custody.unwrap(), ActorPhase::Returning(slot), returned)
                    && custody.unwrap().0.attached_to(lifo.attachment(), slot as nat, head.actor_ordinal(), returned),
                None => path.outcome.empty.unwrap().witnessed(lifo, head, path.entered, returned),
            }
        },
    }
}

pub(in crate::pool) closed spec fn witnessed_detach(
    receipt: Detached, lifo: &BankedLifo, head: &LifoHead, first: u32,
    chain: Option<OwnedChain>, actors: Option<Map<nat, (SlotActor, RawActorRight)>>,
    invoked: ThreadView, returned: ThreadView,
) -> bool {
    &&& head.routed(receipt.tagged, receipt.route, invoked, receipt.checked)
    &&& chain.is_some() == (first != END)
    &&& actors.is_some() == (first != END)
    &&& returned.contains(receipt.checked) && receipt.checked.contains(invoked)
    &&& match receipt.fallback {
        None => {
            &&& head.detached(first, receipt.tagged, invoked, receipt.checked)
            &&& receipt.checked == returned
            &&& first != END ==> {
                let detached = chain.unwrap();
                &&& detached.order.len() > 0 && detached.order.len() <= lifo.capacity()
                &&& top(detached.order) == first && first < lifo.capacity()
                &&& detached.valid(lifo.link_directory(), returned)
                &&& detached.attached(lifo.attachment(), head.actor_ordinal(), returned)
                &&& returning_actors(detached.order, actors.unwrap(), lifo.slot_actor_id())
            }
        },
        Some(path) => {
            &&& head.rolled_over(path.word, receipt.tagged, path.entered)
            &&& path.ready.instance_id() == head.selector_identity().1
            &&& returned.contains(path.entered) && path.entered.contains(receipt.checked)
            &&& head.has_admission(path.outcome.admissions, first != END)
            &&& path.outcome.chain == chain
            &&& path.outcome.actors == actors
            &&& path.outcome.empty.is_some() == (first == END)
            &&& if first == END {
                path.outcome.empty.unwrap().witnessed(lifo, head, path.entered, returned)
            } else {
                let detached = chain.unwrap();
                &&& detached.order.len() > 0 && detached.order.len() <= lifo.capacity()
                &&& top(detached.order) == first && first < lifo.capacity()
                &&& detached.valid(lifo.link_directory(), returned)
                &&& detached.attached(lifo.attachment(), head.actor_ordinal(), returned)
                &&& returning_actors(detached.order, actors.unwrap(), lifo.slot_actor_id())
            }
        },
    }
}

pub(in crate::pool) proof fn witnessed_push_views(
    receipt: Pushed, lifo: &BankedLifo, head: &LifoHead, slot: u32, input: SlotCustody,
    invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_push(receipt, lifo, head, slot, input, invoked, returned),
    ensures returned.contains(invoked),
{
    ThreadView::contains_trans(returned, receipt.checked, invoked);
}

pub(in crate::pool) proof fn witnessed_pop_views(
    receipt: Popped, lifo: &BankedLifo, head: &LifoHead, result: Option<u32>,
    custody: Option<SlotCustody>, invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_pop(receipt, lifo, head, result, custody, invoked, returned),
    ensures returned.contains(invoked),
{
    ThreadView::contains_trans(returned, receipt.checked, invoked);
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
    pub(in crate::pool) proof fn inspect_indices(
        tracked &self, lifo: &BankedLifo, link_ns: int, tracked access: &mut RosterAccess,
        slot: u32, tracked held: Option<LinkOwner>, view: ThreadView, tracked credit: OpenInvariantCredit,
    )
        requires
            self.uses(lifo, link_ns), old(access).valid(), old(access).private(),
            old(access).id() == lifo.slot_actor_id(),
            held.is_some() ==> super::trusted::owns_write(lifo.link_directory(), slot as nat, held.unwrap(), view),
        ensures
            *final(access) == *old(access),
            ({
                let order = old(access).order(self.actor_ordinal());
                &&& order.no_duplicates()
                &&& forall|i: int| 0 <= i < order.len() ==> #[trigger] order[i] < lifo.capacity()
                &&& held.is_some() ==> !order.contains(slot)
            }),
        opens_invariants [self.cohort_namespace()]
    {
        self.project_cohort(lifo, link_ns);
        self.project_cohort_namespace();
        self.project_actor_ordinal();
        self.project_links(lifo, link_ns);
        let tracked _ = self.fast.tagged.inspect_removed(access, slot, held, view, credit);
        let order = access.order(self.actor_ordinal());
        assert forall|i: int| 0 <= i < order.len() implies #[trigger] order[i] < lifo.capacity() by {
            assert(lifo.link_directory().dom().contains(order[i] as nat));
        }
    }

    pub(in crate::pool) proof fn project_order(
        tracked &self, lifo: &BankedLifo, link_ns: int, tracked access: &RosterAccess,
        tracked attachment: &slot_attachment::Instance, tracked live: &slot_attachment::attached,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.uses(lifo, link_ns), lifo.attachment() == Some(attachment.id()),
            live.instance_id() == attachment.id(),
            access.valid(), access.private(), access.id() == lifo.slot_actor_id(),
        ensures
            ({
                let head = self.actor_ordinal();
                let order = access.order(head);
                &&& order.no_duplicates()
                &&& order.len() == access.count(head)
                &&& forall|i: int| 0 <= i < order.len() ==> {
                    let slot = (#[trigger] order[i]) as nat;
                    &&& live.value().dom().contains(slot)
                    &&& live.value()[slot].1 == head
                }
            }),
        opens_invariants [self.cohort_namespace()]
    {
        self.project_cohort(lifo, link_ns);
        self.project_cohort_namespace();
        self.project_actor_ordinal();
        self.fast.tagged.project_order(access, attachment, live, credit);
    }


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

    pub(in crate::pool) closed spec fn detached(
        &self, first: u32, step: TaggedStep, before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& step.0.is_some() == (first != END) && step.1.is_some() == (first == END) && step.2.is_none()
        &&& if first != END {
            let mutation = step.0.unwrap();
            &&& mutation.during(self.fast.tagged.loc(), self.fast.tagged.history_id(), before, after)
            &&& mutation.previous.element().1.word as u32 == first
            &&& mutation.published.element().1.word as u32 == END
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
            Tracked(access): Tracked<&mut RosterAccess>, Tracked(counter): Tracked<progress::RecordCounter>
            -> receipt: Tracked<(Option<SlotCustody>, Ghost<Popped>)>
        requires
            counter.valid(self.slot_actor_id()), counter.used() == 0, counter.visits() == 0, counter.fresh_gate(),
            head.uses(self, link_ns), head.record_operations_ready(self, *ready), head.census_ready(self, *roster),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            self.storage_ready(*ready), head.inline_visible(initial), old(view)@.contains(initial),
        ensures
            final(view)@.contains(old(view)@),
            receipt@.0.is_some() == result.is_some(),
            result.is_some() ==> {
                &&& old(access).private() ==> old(access).count(head.actor_ordinal()) > 0
                &&& old(access).advanced(*final(access), head.actor_ordinal(), -1int)
                &&& old(access).scoped() && used_tagged_pop(receipt@.1@) ==>
                    final(access).observation().prior[head.actor_ordinal()][0] == result.unwrap()
                &&& old(access).scoped() && !used_tagged_pop(receipt@.1@)
                    && final(access).observation().revision == final(access).observation().checked ==>
                    !final(access).observation().orders[head.actor_ordinal()].contains(result.unwrap())
                &&& removed_tips(receipt@.1@) == (result.unwrap(), receipt@.0.unwrap().0.write.value().successor)
                &&& self.holds_slot(result.unwrap(), receipt@.0.unwrap(),
                    ActorPhase::Returning(result.unwrap()), final(view)@)
                &&& receipt@.0.unwrap().0.attached_to(
                    self.attachment(), result.unwrap() as nat, head.actor_ordinal(), final(view)@)
            },
            result.is_none() ==> {
                &&& *final(access) == *old(access)
                &&& old(access).private() ==> old(access).count(head.actor_ordinal()) == 0
            },
            old(access).private() && result.is_none() ==> quiet_pop(receipt@.1@),
            witnessed_pop(receipt@.1@, self, head, result, receipt@.0, old(view)@, final(view)@),
    )]
    pub(in crate::pool) fn pop(&self, head: &LifoHead) -> Option<u32> {
        proof_decl! { let tracked selected; }
        proof_decl! {
            let tracked mut counter = counter;
            let tracked ticket = counter.take_gate(self.slot_actor_id());
        }
        let selection = {
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Tracked(roster), Tracked(&mut *access), Tracked(ticket) => Tracked(selected) }
            self.pop_tagged(head)
        };
        proof_decl! { let ghost readers = selected.2@; }
        let tagged = match selection {
            Ok(result) => {
                proof_decl! {
                    let ghost popped = Popped { readers, tagged: selected.0, checked: view@, fallback: None };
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
        proof_with! { Tracked(&mut *view), Ghost(link_ns), Tracked((selected.0, selected.1)), Ghost(None) => Tracked(prepared) }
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
            proof_with! { Tracked(counter), Tracked(&mut *view), Tracked(ready), Tracked(&active), Tracked(step.2.tracked_borrow()),
            Tracked(roster), Ghost(link_ns), Tracked(&mut *access) => Tracked(outcome) }
            self.pop_cohort(head)
        };
        proof_decl! {
            let ghost fallback = CohortPopFallback { word: tagged, ready: active, entered, outcome };
            let ghost popped = Popped { readers, tagged: step, checked, fallback: Some(fallback) };
            let tracked custody = if result.is_some() && access.scoped() {
                let tracked (owner, actor, raw) = outcome.custody.tracked_unwrap();
                let tracked restored = head.fast.tagged.inspect_removed(
                    access, result.unwrap(), Some(owner), view@, create_open_invariant_credit(),
                );
                Some((restored.tracked_unwrap(), actor, raw))
            } else {
                outcome.custody
            };
            let tracked receipt = (custody, Ghost(popped));
        }
        proof_with! { |= Tracked(receipt) }
        result
    }

    #[verus_verify(rlimit(25))]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Ghost(initial): Ghost<ThreadView>,
            Tracked(ready): Tracked<&BankedReady>, Tracked(roster): Tracked<&RosterInvariant>, Tracked(input): Tracked<SlotCustody>,
            Tracked(access): Tracked<&mut RosterAccess>, Tracked(counter): Tracked<progress::RecordCounter>
            -> result: Tracked<(Ghost<Pushed<'a>>, super::trusted::tags::MarkObservation)>
        requires
            counter.valid(self.slot_actor_id()), counter.used() == 0, counter.visits() == 0, counter.fresh_gate(),
            head.uses(self, link_ns), head.record_operations_ready(self, *ready), head.census_ready(self, *roster),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            self.storage_ready(*ready), head.inline_visible(initial), old(view)@.contains(initial),
            self.holds_slot(slot, input, ActorPhase::Reserved(slot), old(view)@),
            input.0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            old(access).advanced(*final(access), head.actor_ordinal(), 1int),
            old(access).installed(*final(access), head.actor_ordinal(), slot),
            witnessed_push(result@.0@, self, head, slot, input, old(view)@, final(view)@),
            installed_slot(result@.0@) == slot, head.progress_mark(result@.0@, result@.1),
    )]
    #[allow(
        clippy::unused_unit,
        clippy::needless_lifetimes,
        reason = "the proof returns the selector and the complete publication history"
    )]
    pub(in crate::pool) fn push<'a>(&'a self, head: &LifoHead, slot: u32) {
        proof_decl! { let ghost original = input; let ghost invoked = view@; let tracked selected; }
        proof_decl! {
            let tracked mut counter = counter;
            let tracked ticket = counter.take_gate(self.slot_actor_id());
        }
        let selection = {
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Tracked(roster), Tracked(input), Tracked(&mut *access), Tracked(ticket) => Tracked(selected) }
            self.push_tagged(head, slot)
        };
        proof_decl! { let ghost checked = view@; let ghost route = selected.2@; }
        if let Err(cohort) = selection {
            proof_decl! { let tracked prepared; }
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Tracked((selected.0, selected.1)), Ghost(Some(slot)) => Tracked(prepared) }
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
            proof_with! { Tracked(counter), Tracked(&mut *view), Tracked(ready), Tracked(&active), Tracked(tagged.2.tracked_borrow()),
            Tracked(roster), Tracked(held), Ghost(link_ns), Tracked(access) => Tracked(pushed) }
            self.push_cohort(head, slot);
            return {
                proof_decl! {
                    let ghost path = CohortPublication {
                        word: cohort, ready: active, entered, input: held,
                        retries: pushed.0@, before: pushed.1@, held: pushed.2@, installed: pushed.3,
                    };
                }
                proof_decl! { let ghost result = Pushed { route, tagged, checked, fallback: Some(path) }; }
                proof_decl! {
                    project_installation(result, self, head, slot, original, invoked, view@);
                    let tracked mark = tagged.2.tracked_unwrap();
                    head.identify_mark(result, mark, invoked);
                }
                proof_with! { |= Tracked((Ghost(result), mark)) }
                ()
            };
        }
        proof_decl! { let ghost result = Pushed { route, tagged: selected.0, checked, fallback: None }; }
        proof_decl! {
            project_installation(result, self, head, slot, original, invoked, view@);
            let tracked mark = selected.0.0.tracked_unwrap().published;
            head.identify_mark(result, mark, invoked);
        }
        proof_with! { |= Tracked((Ghost(result), mark)) }
        ()
    }

    #[verus_spec(first =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Ghost(initial): Ghost<ThreadView>,
            Tracked(ready): Tracked<&BankedReady>, Tracked(roster): Tracked<&RosterInvariant>,
            Tracked(access): Tracked<&mut RosterAccess>,
            Tracked(ticket): Tracked<super::trusted::slot_actors::GateCursor>
            -> receipt: Tracked<(Option<OwnedChain>, Option<Map<nat, (SlotActor, RawActorRight)>>, Ghost<Detached>)>
        requires
            ticket.instance_id() == self.slot_actor_id(), ticket.value() == 0,
            head.uses(self, link_ns), head.record_operations_ready(self, *ready), head.census_ready(self, *roster),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            self.storage_ready(*ready), head.inline_visible(initial), old(view)@.contains(initial),
        ensures
            final(view)@.contains(old(view)@),
            receipt@.0.is_some() == (first != END),
            receipt@.1.is_some() == (first != END),
            if first == END {
                &&& *final(access) == *old(access)
                &&& old(access).private() ==> old(access).count(head.actor_ordinal()) == 0
            } else {
                let chain = receipt@.0.unwrap();
                &&& old(access).private() ==> old(access).order(head.actor_ordinal()) == chain.order
                &&& old(access).scoped() ==> final(access).observation().prior[head.actor_ordinal()] == chain.order
                &&& old(access).private() ==> old(access).count(head.actor_ordinal()) == chain.order.len()
                &&& old(access).advanced(*final(access), head.actor_ordinal(), -(chain.order.len() as int))
                &&& chain.order.len() > 0 && chain.order.len() <= self.capacity()
                &&& chain.order[0] == first && first < self.capacity()
                &&& chain.valid(self.link_directory(), final(view)@)
                &&& chain.attached(self.attachment(), head.actor_ordinal(), final(view)@)
                &&& returning_actors(chain.order, receipt@.1.unwrap(), self.slot_actor_id())
            },
            witnessed_detach(receipt@.2@, self, head, first, receipt@.0, receipt@.1, old(view)@, final(view)@),
    )]
    pub(in crate::pool) fn detach(&self, head: &LifoHead) -> u32 {
        proof_decl! {
            let ghost invoked = view@;
            head.project_cohort(self, link_ns);
            head.project_actor_ordinal();
            head.project_cohort_namespace();
            head.project_links(self, link_ns);
            self.record_allocation_range(*ready);
            let tracked mut counter = turns::Counter::new(ticket);
            let tracked issued;
        }
        let selection = {
            proof_with! { Tracked(&mut *view), Tracked(roster), Tracked(&mut *access), Tracked(&mut counter) => Tracked(issued) }
            head.fast.detach_tagged()
        };
        proof_decl! { let ghost route = issued.5@; }
        let cohort = match selection {
            Ok(slot) => {
                proof_decl! {
                    let tracked (chain_opt, empty_opt, mark_opt, mut_opt, actors_opt, _) = issued;
                    let tracked (chain_out, actors_out) = if chain_opt.is_some() {
                        let tracked chain = chain_opt.tracked_unwrap();
                        let tracked raw_actors = actors_opt.tracked_unwrap();
                        let ghost mutation = mut_opt.unwrap();
                        chain.bound_to_directory(self.link_directory(), view@, self.capacity());
                        let tracked catalog = self.slot_actor_catalog();
                        let tracked converted = checkout_detached_actors(
                            catalog, chain.order, raw_actors, head.actor_ordinal(),
                            head.fast.tagged.history_id(), mutation.event.load_timestamp + 1,
                        );
                        (Some(chain), Some(converted))
                    } else {
                        (None, None)
                    };
                    let ghost step: TaggedStep = (mut_opt, empty_opt, mark_opt);
                    let ghost detached = Detached { route, tagged: step, checked: view@, fallback: None };
                    progress::account_drain(*self, *head, detached, slot, chain_out, actors_out, invoked, view@);
                    let tracked receipt = (chain_out, actors_out, Ghost(detached));
                }
                return {
                    proof_with! { |= Tracked(receipt) }
                    slot
                };
            }
            Err(cohort) => cohort,
        };
        proof_decl! {
            let ghost checked = view@;
            let tracked step: TaggedStep = (issued.3, issued.1, issued.2);
            let tracked prepared;
        }
        proof_with! { Tracked(&mut *view), Ghost(link_ns), Tracked((step, None)), Ghost(None) => Tracked(prepared) }
        self.start_cohort(head, cohort);
        proof_decl! {
            head.project_selector_identity();
            head.carry_inline(initial, view@);
            let ghost entered = view@;
            let tracked (step, _, active) = prepared;
            let tracked outcome;
        }
        let first = {
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(&active), Tracked(step.2.tracked_borrow()),
            Tracked(roster), Ghost(link_ns), Tracked(access) => Tracked(outcome) }
            self.detach_cohort(head)
        };
        proof_decl! {
            let ghost fallback = CohortDetachFallback { word: cohort, ready: active, entered, outcome };
            let ghost detached = Detached { route, tagged: step, checked, fallback: Some(fallback) };
            progress::account_drain(*self, *head, detached, first, outcome.chain, outcome.actors, invoked, view@);
            let tracked receipt = (outcome.chain, outcome.actors, Ghost(detached));
        }
        proof_with! { |= Tracked(receipt) }
        first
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
                ActorPhase::Reserved(slot.unwrap()), old(view)@)
                && rollover.1.unwrap().0.attached_to(
                    self.attachment(), slot.unwrap() as nat, head.actor_ordinal(), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            prepared@.0 == rollover.0, prepared@.1 == rollover.1,
            prepared@.2.instance_id() == head.selector_identity().1,
            head.rolled_over(word, prepared@.0, final(view)@),
            slot.is_some() ==> self.holds_slot(slot.unwrap(), prepared@.1.unwrap(),
                ActorPhase::Reserved(slot.unwrap()), final(view)@)
                && prepared@.1.unwrap().0.attached_to(
                    self.attachment(), slot.unwrap() as nat, head.actor_ordinal(), final(view)@),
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
                held.unwrap().0.preserve_attachment(self.attachment(), slot.unwrap() as nat, head.actor_ordinal(), before, view@);
            }
        }
        proof_with! { |= Tracked((step, held, ready)) }
        ()
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>,
            Tracked(authority): Tracked<&RosterInvariant>, Tracked(input): Tracked<SlotCustody>,
            Tracked(access): Tracked<&mut RosterAccess>,
            Tracked(ticket): Tracked<super::trusted::slot_actors::GateCursor>
            -> receipt: Tracked<(TaggedStep, Option<SlotCustody>, Ghost<turns::Trace>)>
        requires
            ticket.instance_id() == self.slot_actor_id(), ticket.value() == 0,
            head.uses(self, link_ns), self.holds_slot(slot, input, ActorPhase::Reserved(slot), old(view)@),
            input.0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), old(view)@),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            authority.constant() == (self.slot_actor_id(), self.capacity()), authority.namespace() != head.cohort_namespace(),
        ensures
            final(view)@.contains(old(view)@),
            receipt@.1.is_some() == out.is_err(),
            head.routed(receipt@.0, receipt@.2@, old(view)@, final(view)@),
            match out {
                Ok(()) => {
                    &&& old(access).advanced(*final(access), head.actor_ordinal(), 1int)
                    &&& old(access).installed(*final(access), head.actor_ordinal(), slot)
                    &&& head.inserted(slot, receipt@.0, old(view)@, final(view)@)
                },
                Err(word) => {
                    let returned = receipt@.1.unwrap();
                    &&& *final(access) == *old(access)
                    &&& head.rolled_over(word, receipt@.0, final(view)@)
                    &&& self.holds_slot(slot, returned, ActorPhase::Reserved(slot), final(view)@)
                    &&& returned.0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), final(view)@)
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
            let tracked mut counter = turns::Counter::new(ticket);
            let tracked issued;
        }
        let node = &self.links[slot as usize];
        let result = {
            proof_with! { Tracked(view), Tracked(owner), Tracked(authority), Tracked((actor, idle)), Tracked(access), Tracked(&mut counter) => Tracked(issued) }
            head.fast.push_tagged(node, slot)
        };
        proof_decl! {
            let tracked retained = if issued.0.is_some() {
                let tracked (actor, idle) = issued.3.tracked_unwrap();
                Some((issued.0.tracked_unwrap(), actor, idle))
            } else { None };
            let tracked receipt = ((issued.2, None, issued.1), retained, issued.4);
        }
        proof_with! { |= Tracked(receipt) }
        result
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(link_ns): Ghost<int>, Tracked(authority): Tracked<&RosterInvariant>,
            Tracked(access): Tracked<&mut RosterAccess>,
            Tracked(ticket): Tracked<super::trusted::slot_actors::GateCursor>
            -> receipt: Tracked<(TaggedStep, Option<SlotCustody>, Ghost<super::banks::counts::ReaderHistory>)>
        requires
            ticket.instance_id() == self.slot_actor_id(), ticket.value() == 0,
            head.uses(self, link_ns),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            authority.constant() == (self.slot_actor_id(), self.capacity()), authority.namespace() != head.cohort_namespace(),
        ensures
            head.read_rank(receipt@.0, receipt@.2@),
            captured_readers(head, receipt@.2@, old(view)@, final(view)@, out.is_ok()),
            final(view)@.contains(old(view)@),
            receipt@.1.is_some() == (out.is_ok() && out.unwrap().is_some()),
            match out {
                Ok(index) => {
                    &&& head.popped(index, receipt@.0, old(view)@, final(view)@)
                    &&& index.is_some() ==> {
                        let slot = index.unwrap();
                        let owner = receipt@.1.unwrap().0;
                        &&& old(access).private() ==> old(access).count(head.actor_ordinal()) > 0
                        &&& old(access).advanced(*final(access), head.actor_ordinal(), -1int)
                        &&& old(access).scoped() ==> final(access).observation().prior[head.actor_ordinal()][0] == slot
                        &&& self.holds_slot(slot, receipt@.1.unwrap(), ActorPhase::Returning(slot), final(view)@)
                        &&& owner.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), final(view)@)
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
            let tracked mut ledger = super::banks::counts::Ledger::new();
            let tracked mut counter = turns::Counter::new(ticket);
            let tracked issued;
        }
        let result = {
            proof_with! { Tracked(view), Ghost(link_ns), Tracked(authority), Tracked(access), Tracked(&mut ledger), Tracked(&mut counter) => Tracked(issued) }
            head.fast.pop_tagged(self.links.as_slice())
        };
        proof_decl! {
            assert(ledger.explains(issued.4@.losses));
            assert(ledger.covers(issued.4@.entries));
            let tracked (mutation, returned) = if issued.0.is_some() {
                let tracked pop = issued.0.tracked_unwrap();
                let tracked (actor, idle) = issued.3.tracked_unwrap();
                (Some(pop.mutation), Some((pop.effect.owner.tracked_unwrap(), actor, idle)))
            } else { (None, None) };
            let tracked receipt = ((mutation, issued.1, issued.2), returned, issued.4);
        }
        proof_with! { |= Tracked(receipt) }
        result
    }
}
