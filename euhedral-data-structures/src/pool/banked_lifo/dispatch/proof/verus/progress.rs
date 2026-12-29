// verus: proven
//! The invocation counted by each public dispatch receipt.

use super::{Detached, Popped, Pushed, SlotCustody};
use crate::pool::banked_lifo::banks::readers::{changed, missing, recorded, turnover};
pub use crate::pool::banked_lifo::banks::turns::HeadChanges;
use crate::pool::banked_lifo::banks::{selectors, turns};
use crate::pool::banked_lifo::cohort_admission::progress::no_delays;
use crate::pool::banked_lifo::cohort_admission::proof::verus::execution::{
    Call, completed_pair, detached, identify_event, omitted, outside_event, steps, vacancy,
};
use crate::pool::banked_lifo::cohort_admission::proof::verus::system::retry_limit;
pub(in crate::pool) use crate::pool::banked_lifo::cohort_admission::proof::verus::system::{
    count_entries, distinct_entries, outstanding, slots,
};
use crate::pool::banked_lifo::cohort_push::PushAttempt;
use crate::pool::banked_lifo::dispatch::{
    quiet_pop, witnessed_detach, witnessed_pop, witnessed_push,
};
use crate::pool::banked_lifo::free_ids::CandidateLoan;
use crate::pool::banked_lifo::gate::traffic::rises;
use crate::pool::banked_lifo::pin::growth::{self, aggregate};
use crate::pool::banked_lifo::trusted::chain::OwnedChain;
use crate::pool::banked_lifo::trusted::root_records::CohortPin;
pub use crate::pool::banked_lifo::trusted::slot_actors::TransferCounts;
pub(in crate::pool) use crate::pool::banked_lifo::trusted::slot_actors::{
    Invocation, Operation, RecordCounter, slot_actors::invocations as InvocationRight,
    slot_actors::observations as TransferSample,
};
use crate::pool::banked_lifo::trusted::tags::{HeadMark, MarkObservation};
use crate::pool::banked_lifo::trusted::{RawActorRight, SlotActor};
use crate::pool::banked_lifo::word::CLOSED;
use crate::pool::banked_lifo::{BankedLifo, LifoHead};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, update_success,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

impl LifoHead {
    pub(in crate::pool) closed spec fn progress_mark(self, pushed: Pushed, stamp: MarkObservation) -> bool {
        let (switches, losses, rank) = selector_retries(pushed);
        &&& stamp.instance_id() == self.selector_identity().1
        &&& stamp.element().1 == selected(pushed)
        &&& rank > 0 && switches + losses <= rank
    }

    pub(in crate::pool::banked_lifo::dispatch) proof fn identify_mark(
        self, pushed: Pushed, stamp: MarkObservation, entered: ThreadView,
    )
        requires
            self.routed(pushed.tagged, pushed.route, entered, pushed.checked),
            stamp.instance_id() == self.fast.tagged.history_id(),
            stamp == if pushed.fallback.is_some() { pushed.tagged.2.unwrap() } else { pushed.tagged.0.unwrap().published },
            pushed.tagged.0.is_some() == pushed.fallback.is_none(),
            pushed.tagged.1.is_none(),
            stamp.element().1.publication.is_some() || crate::pool::banked_lifo::tagged::tag(stamp.element().1.word)
                == crate::pool::banked_lifo::word::COHORT,
        ensures self.progress_mark(pushed, stamp),
    {
        self.project_selector_identity();
        reveal(crate::pool::banked_lifo::fast::FastHead::path);
        reveal(selectors::authentic);
        turns::positive(stamp.element().1, self.fast.tagged.loc());
    }

    /// Read both physical histories under their shared guard before
    /// the public caller closes its invocation in the actor catalog.
    pub(in crate::pool) proof fn progress(
        tracked &self, lifo: &BankedLifo, ns: int,
        pushed: Pushed, tracked mark: &MarkObservation,
        tracked active: &InvocationRight, tracked credit: vstd::invariant::OpenInvariantCredit,
    ) -> (sample: HeadChanges)
        requires
            self.uses(lifo, ns), self.progress_mark(pushed, *mark),
            active.instance_id() == lifo.slot_actor_id(), active.value().result.is_none(),
        ensures
            sample.selector.loc() == self.selector_identity().0, sample.root.loc() == self.cohort_location(),
            sample.catalog == lifo.slot_actor_id(), sample.ordinal == self.actor_ordinal(),
            sample.charged(lifo.capacity() as nat), sample.invocation == active.key(),
            sample.retries == selector_retries(pushed),
        opens_invariants [self.cohort_namespace()]
    {
        self.project_cohort(lifo, ns);
        self.project_cohort_namespace();
        self.project_selector_identity();
        self.project_cohort_location();
        self.project_actor_ordinal();
        self.fast.tagged.progress(mark, selector_retries(pushed), active, credit)
    }
}

spec fn selected(pushed: Pushed) -> HeadMark {
    if pushed.fallback.is_some() {
        pushed.tagged.2.unwrap().element().1
    } else {
        pushed.tagged.0.unwrap().published.element().1
    }
}

pub(in crate::pool) closed spec fn selector_step(
    head: LifoHead, pushed: Pushed,
) -> (AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData, ThreadView, ThreadView, bool, nat, bool) {
    let mark = selected(pushed);
    let (_, prior, next, step, entered, exited) = mark.publication.unwrap();
    let (n, outside) = selectors::accounted(head.selector_identity(), mark, pushed.tagged.0);
    (prior, next, step, entered, exited, pushed.fallback.is_some(), n, outside)
}

pub(in crate::pool) closed spec fn selector_retries(pushed: Pushed) -> (nat, nat, nat) {
    (pushed.route.0.len(), pushed.route.1.len(), turns::rank(selected(pushed)))
}

pub(in crate::pool) closed spec fn missing_selector(
    head: LifoHead, pushed: Pushed, at: nat,
) -> bool {
    turns::missing(head.selector_identity(), selected(pushed), seq![pushed.tagged.0], at)
}

pub(in crate::pool) proof fn count_selector(
    lifo: BankedLifo, head: LifoHead, pushed: Pushed, idx: u32, input: SlotCustody,
    invoked: ThreadView, returned: ThreadView,
) -> (unreported: Option<nat>)
    requires witnessed_push(pushed, &lifo, &head, idx, input, invoked, returned),
    ensures ({
        let (switches, losses, rank) = selector_retries(pushed);
        &&& switches + losses <= rank
        &&& rank <= 3 || unreported.is_some()
        &&& unreported.is_some() ==> missing_selector(head, pushed, unreported.unwrap())
        &&& unreported.is_none() ==> forall|at: nat| !(#[trigger] missing_selector(head, pushed, at))
    }),
{
    head.project_selector_identity();
    let mark = selected(pushed);
    let id = head.selector_identity();
    reveal(crate::pool::banked_lifo::fast::FastHead::path);
    assert(crate::pool::banked_lifo::cohort_admission::proof::verus::system::outstanding(
        seq![0nat], Map::empty(), 1));
    let gap = turns::account(id, mark, seq![pushed.tagged.0], seq![0nat], Map::empty(), 1);
    if gap.is_none() {
        assert forall|at: nat| !(#[trigger] missing_selector(head, pushed, at)) by {
            assert(!turns::missing(id, mark, seq![pushed.tagged.0], at));
        }
    }
    gap
}

spec fn last_read(popped: Popped) -> HeadMark {
    let step = popped.tagged;
    if step.0.is_some() { step.0.unwrap().published.element().1 }
    else if step.1.is_some() { step.1.unwrap().stamp.element().1 }
    else { step.2.unwrap().element().1 }
}

pub(in crate::pool) closed spec fn reader_rank(popped: Popped) -> (nat, nat, nat) {
    (popped.readers.attempts.len(), popped.readers.ledger.closed, turns::rank(last_read(popped)))
}

pub(in crate::pool) closed spec fn missing_reader(
    head: LifoHead, popped: Popped, at: nat,
) -> bool {
    turns::missing(head.selector_identity(), last_read(popped), seq![popped.tagged.0], at)
}

pub(in crate::pool) proof fn count_reader(
    lifo: BankedLifo, head: LifoHead, popped: Popped, result: Option<u32>, custody: Option<SlotCustody>,
    invoked: ThreadView, returned: ThreadView,
) -> (unreported: Option<nat>)
    requires witnessed_pop(popped, &lifo, &head, result, custody, invoked, returned),
    ensures ({
        let (switches, closed, rank) = reader_rank(popped);
        &&& switches + closed + visits(popped).1 <= rank
        &&& rank <= 3 || unreported.is_some()
        &&& unreported.is_some() ==> missing_reader(head, popped, unreported.unwrap())
        &&& unreported.is_none() ==> forall|at: nat| !(#[trigger] missing_reader(head, popped, at))
    }),
{
    head.project_selector_identity();
    let mark = last_read(popped);
    let id = head.selector_identity();
    assert(crate::pool::banked_lifo::cohort_admission::proof::verus::system::outstanding(
        seq![0nat], Map::empty(), 1));
    let gap = turns::account(id, mark, seq![popped.tagged.0], seq![0nat], Map::empty(), 1);
    if gap.is_none() {
        assert forall|at: nat| !(#[trigger] missing_reader(head, popped, at)) by {
            assert(!turns::missing(id, mark, seq![popped.tagged.0], at));
        }
    }
    gap
}

pub(in crate::pool) proof fn account_selector(
    lifo: BankedLifo, head: LifoHead, pushed: Pushed, idx: u32, input: SlotCustody,
    invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_push(pushed, &lifo, &head, idx, input, invoked, returned),
    ensures ({
        let (before, after, step, entered, exited, fallback, changes, outside) = selector_step(head, pushed);
        let old = before.hist().value(step.load_timestamp);
        let new = after.hist().value(step.load_timestamp + 1);
        &&& changes == 1 && !outside && selector_retries(pushed).2 > 0
        &&& before.loc() == head.selector_identity().0 && after.loc() == head.selector_identity().0
        &&& step.weak == Some(false) && step.success_order == Ordering::AcqRel
        &&& step.failure_order == Some(Ordering::Acquire)
        &&& update_success(before, after, entered, exited, old, new, Ordering::AcqRel, step)
        &&& old != new && after.hist().value(step.load_timestamp) == old
        &&& if fallback {
            (new >> 32) as u32 == u32::MAX && returned.contains(step.store_message_view)
        } else {
            entered.contains(invoked) && returned.contains(exited) && new as u32 == idx
        }
    }),
{
    head.project_selector_identity();
    let mark = selected(pushed);
    let identity = head.selector_identity();
    if pushed.fallback.is_none() {
        let m = pushed.tagged.0.unwrap();
        ThreadView::contains_refl(m.entered);
        ThreadView::contains_refl(m.exited);
        assert(m.during(identity.0, identity.1, m.entered, m.exited));
    }
    selectors::one_change(identity, mark, pushed.tagged.0);
    reveal(selectors::authentic);
    let (_, prior, next, step, entered, exited) = mark.publication.unwrap();
    assert(next.hist().value(step.load_timestamp + 1) == mark.word);
    assert(prior.hist().contains_timestamp(step.load_timestamp));
    turns::positive(mark, identity.0);
    if pushed.fallback.is_some() {
        ThreadView::contains_trans(returned, pushed.checked, step.store_message_view);
    }
}

spec fn push_attempts<'a>(pushed: Pushed<'a>) -> Seq<PushAttempt<'a>> {
    if pushed.fallback.is_none() { Seq::empty() } else {
        let path = pushed.fallback.unwrap();
        Seq::new(path.retries.len(), |i: int| path.retries[i].2).push(path.installed)
    }
}

pub(in crate::pool::banked_lifo::dispatch) closed spec fn proposals(pushed: Pushed) -> growth::Trials {
    let attempts = push_attempts(pushed);
    Seq::new(attempts.len(), |i: int| attempts[i].trial())
}

pub(in crate::pool::banked_lifo::dispatch) closed spec fn issued_count(pushed: Pushed) -> AtomicPointsTo<u64> {
    let step = pushed.fallback.unwrap().installed;
    if step.first.is_some() { step.first.unwrap().settlement.unwrap().published }
    else { step.extension.unwrap().settlement.unwrap().published }
}

pub(in crate::pool) closed spec fn matched_birth(
    stack: BankedLifo, pushed: Pushed,
) -> Option<(AtomicPointsTo<u64>, nat, nat, bool)> {
    if pushed.fallback.is_none() { None } else {
        let rows = proposals(pushed);
        let point = issued_count(pushed);
        let i = pushed.fallback.unwrap().retries.len();
        let birth = rows[i as int].0.unwrap().0.1;
        Some((point, birth, i, growth::matched(&stack, point, rows, i)))
    }
}

pub(in crate::pool) closed spec fn pin_losses(pushed: Pushed, index: nat) -> (nat, nat) {
    let attempts = push_attempts(pushed);
    let pin = attempts[index as int].record_pin();
    (attempts.len(), if index < attempts.len() && pin.is_some() { pin.unwrap().failures } else { 0 })
}

pub(in crate::pool) closed spec fn pin_payment(pushed: Pushed, index: nat) -> Option<TransferCounts> {
    let attempts = push_attempts(pushed);
    let pin = attempts[index as int].record_pin();
    if index < attempts.len() && pin.is_some() { pin.unwrap().history.payment } else { None }
}

pub(in crate::pool) closed spec fn outside_growth(pushed: Pushed, index: nat, event: (bool, nat)) -> bool {
    let attempts = push_attempts(pushed);
    let pin = attempts[index as int].record_pin();
    &&& index < attempts.len() && pin.is_some()
    &&& growth::omitted(pin.unwrap().count, pin.unwrap().terminal.before.hist(), proposals(pushed), event)
}

proof fn pin_ordinal(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, index: nat,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires
        witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
        index < push_attempts(pushed).len(),
    ensures ({
        let step = push_attempts(pushed)[index as int];
        let pin = step.record_pin();
        &&& pin.is_some() ==> {
            let raw = pin.unwrap();
            &&& raw.witnessed(raw.count, step.sampled, raw.terminal.returned)
            &&& raw.count.slot_catalog().1 == stack.capacity()
        }
    }),
{
    reveal(CohortPin::push_validation);
    let path = pushed.fallback.unwrap();
    if index < path.retries.len() {
        assert(push_attempts(pushed)[index as int] == path.retries[index as int].2);
    } else {
        assert(push_attempts(pushed)[index as int] == path.installed);
    }
}

/// The empty encoding and candidate birth are independent inputs to
/// this projection. An epoch can be claimed before another root wins.
pub(in crate::pool) closed spec fn epoch_attempt(
    stack: BankedLifo, pushed: Pushed, index: nat,
) -> (bool, bool, Option<(nat, bool, nat, Option<TransferCounts>)>) {
    let attempts = push_attempts(pushed);
    if index >= attempts.len() { (false, false, None) } else {
        let step = attempts[index as int];
        let empty = step.pair.1 == stack.encoding.empty_id();
        let birth = step.trial().0.is_some();
        let first = step.first.unwrap();
        let epoch = if step.first.is_some() && first.epoch_revision.is_some() {
            Some((first.epoch_revision.unwrap().key(), first.settlement.unwrap().comparison.roots.is_some(),
                first.retries.len(), first.epoch_counts))
        } else { None };
        (empty, birth, epoch)
    }
}

pub(in crate::pool) proof fn account_epoch(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, index: nat,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
    ensures ({
        let attempts = pin_losses(pushed, 0).0;
        let (empty, birth, epoch) = epoch_attempt(stack, pushed, index);
        &&& epoch.is_some() == (empty && birth)
        &&& index + 1 == attempts ==> birth
        &&& index >= attempts ==> !empty && !birth
        &&& epoch.is_some() ==> {
            let (at, installed, misses, counts) = epoch.unwrap();
            &&& at > 0 && installed == (index + 1 == attempts)
            &&& counts.is_some() == (misses > 0)
            &&& counts.is_some() ==> {
                let observed = counts.unwrap();
                let n = observed.entered;
                &&& observed.bounded()
                &&& misses <= 2 * n * (5 * stack.capacity() + 3 + 4 * n)
            }
        }
    }),
{
    if index < push_attempts(pushed).len() {
        let path = pushed.fallback.unwrap();
        let step = push_attempts(pushed)[index as int];
        if index < path.retries.len() {
            assert(step == path.retries[index as int].2);
        } else {
            assert(step == path.installed);
        }
        reveal(BankedLifo::first_push_result);
        reveal(BankedLifo::extended_push_result);
        assert(step.first.is_some() == (step.pair.1 == stack.encoding.empty_id()));
        if step.first.is_some() {
            let first = step.first.unwrap();
            assert(first.epoch_revision.is_some() == first.settlement.is_some());
            assert(first.epoch_revision.is_some() ==> first.epoch_revision.unwrap().key() > 0);
        }
    }
}

pub(in crate::pool) closed spec fn retry_read(pushed: Pushed) -> Option<TransferCounts> {
    if pushed.fallback.is_some() { Some(pushed.fallback.unwrap().installed.counts) } else { None }
}

pub(in crate::pool) proof fn bound_pin(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, index: nat,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
) -> (outside: Option<(bool, nat)>)
    requires witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
    ensures ({
        let (attempts, failures) = pin_losses(pushed, index);
        &&& outside.is_some() == (exists|event: (bool, nat)| #[trigger] outside_growth(pushed, index, event))
        &&& outside.is_some() ==> outside_growth(pushed, index, outside.unwrap())
        &&& failures <= (stack.capacity() + 3) * attempts || outside.is_some()
        &&& index >= attempts ==> failures == 0 && outside.is_none()
        &&& TransferCounts::funds_pin(pin_payment(pushed, index), stack.capacity(), failures)
        &&& retry_read(pushed).is_some() == selector_step(head, pushed).5
        &&& retry_read(pushed).is_some() ==> {
            let counts = retry_read(pushed).unwrap();
            let (_, edits, initial, claims) = crate::pool::banked_lifo::dispatch::publication_delays(pushed);
            &&& counts.bounded()
            &&& edits <= 5 * stack.capacity() + 1 + 4 * counts.entered
            &&& attempts <= edits + initial + 2 * claims + 1
            &&& attempts <= TransferCounts::attempt_bound(stack.capacity() as nat, counts.entered)
        }
        &&& attempts == if selector_step(head, pushed).5 { crate::pool::banked_lifo::dispatch::publication_delays(pushed).0 + 1 } else { 0nat }
    }),
{
    let attempts = push_attempts(pushed);
    assert(attempts.len() == if selector_step(head, pushed).5 {
        crate::pool::banked_lifo::dispatch::publication_delays(pushed).0 + 1
    } else { 0nat });
    if index < attempts.len() {
        pin_ordinal(stack, head, pushed, index, slot, input, invoked, returned);
    }
    bound_trial(stack, pushed, index)
}

proof fn bound_trial(stack: BankedLifo, pushed: Pushed, index: nat) -> (outside: Option<(bool, nat)>)
    requires ({
        let step = push_attempts(pushed)[index as int];
        let pin = step.record_pin();
        &&& index < push_attempts(pushed).len() && pin.is_some() ==> {
            let raw = pin.unwrap();
            &&& raw.witnessed(raw.count, step.sampled, raw.terminal.returned)
            &&& raw.count.slot_catalog().1 == stack.capacity()
        }
    }),
    ensures ({
        let (attempts, failures) = pin_losses(pushed, index);
        &&& outside.is_some() == (exists|event: (bool, nat)| #[trigger] outside_growth(pushed, index, event))
        &&& outside.is_some() ==> outside_growth(pushed, index, outside.unwrap())
        &&& failures <= (stack.capacity() + 3) * attempts || outside.is_some()
        &&& index >= attempts ==> failures == 0 && outside.is_none()
        &&& TransferCounts::funds_pin(pin_payment(pushed, index), stack.capacity(), failures)
    }),
{
    let attempts = push_attempts(pushed);
    let step = attempts[index as int];
    if index >= attempts.len() || step.record_pin().is_none() {
        assert(pin_losses(pushed, index).1 == 0);
        assert forall|e: (bool, nat)| !(#[trigger] outside_growth(pushed, index, e)) by {}
        return None;
    }
    reveal(crate::pool::banked_lifo::trusted::refs_history::PinHistory::funded);
    reveal(crate::pool::banked_lifo::trusted::refs_history::PinHistory::valid);
    let raw = step.record_pin().unwrap();
    let event = growth::bound(raw, proposals(pushed));
    if event.is_some() {
        assert(outside_growth(pushed, index, event.unwrap()));
    } else {
        assert forall|e: (bool, nat)| !(#[trigger] outside_growth(pushed, index, e)) by {
            assert(!growth::omitted(raw.count, raw.terminal.before.hist(), proposals(pushed), e));
        }
        assert(proposals(pushed).len() == attempts.len());
        assert(raw.failures <= (stack.capacity() + 3) * attempts.len());
    }
    event
}

spec fn pop_rows(popped: Popped) -> Seq<growth::TrialRow> {
    if popped.fallback.is_none() { Seq::empty() } else { popped.fallback.unwrap().outcome.trials }
}

pub(in crate::pool) closed spec fn removal_losses(popped: Popped, index: nat) -> (nat, nat) {
    (pop_rows(popped).len(), growth::pop_losses(pop_rows(popped), index))
}

pub(in crate::pool) closed spec fn removal_payment(popped: Popped, index: nat) -> Option<TransferCounts> {
    growth::pop_payment(pop_rows(popped), index)
}

pub(in crate::pool) closed spec fn missing_removal(
    stack: BankedLifo, popped: Popped, index: nat, e: (bool, nat),
) -> bool {
    growth::pop_outside(&stack, pop_rows(popped), index, e)
}

pub(in crate::pool) proof fn bound_removal_pin(
    stack: BankedLifo, head: LifoHead, popped: Popped, index: nat, result: Option<u32>,
    custody: Option<SlotCustody>, invoked: ThreadView, returned: ThreadView,
) -> (outside: Option<(bool, nat)>)
    requires witnessed_pop(popped, &stack, &head, result, custody, invoked, returned),
    ensures ({
        let (n, losses) = removal_losses(popped, index);
        &&& result.is_none() ==> n == 0
        &&& n == 0 <==> result.is_none() || visits(popped).2
        &&& outside.is_some() == (exists|e: (bool, nat)| #[trigger] missing_removal(stack, popped, index, e))
        &&& outside.is_some() ==> missing_removal(stack, popped, index, outside.unwrap())
        &&& TransferCounts::funds_pin(removal_payment(popped, index), stack.capacity(), losses)
        &&& losses <= (stack.capacity() + 3) * n || outside.is_some()
        &&& index >= n ==> losses == 0 && outside.is_none()
    }),
{
    let rows = pop_rows(popped);
    if popped.fallback.is_none() {
        assert(growth::records(&stack, rows));
    }
    let event = growth::pop_limit(&stack, rows, index);
    if event.is_some() {
        assert(missing_removal(stack, popped, index, event.unwrap()));
    } else {
        assert forall|e: (bool, nat)| !(#[trigger] missing_removal(stack, popped, index, e)) by {
            assert(!growth::pop_outside(&stack, rows, index, e));
        }
    }
    event
}

spec fn tagged(head: LifoHead, view: ThreadView) -> Call {
    Call {
        head, trials: Seq::empty(), admission: (Map::empty(), Map::empty(), view, None), attempts: no_delays(),
        immediate: None, current: None, installation: None, returned: true,
    }
}

pub(in crate::pool::banked_lifo) closed spec fn publication(
    head: LifoHead, pushed: Pushed, returned: ThreadView,
) -> Call {
    if pushed.fallback.is_none() { tagged(head, pushed.checked) }
    else {
        let path = pushed.fallback.unwrap();
        let actor = (path.held.1.instance_id(), path.held.1.key());
        let step = path.installed;
        let (candidate, cas, entered) = if step.first.is_some() {
            let first = step.first.unwrap();
            let scans = (first.retries, first.reserved, first.last_scan);
            ((first.allocation.claim.unwrap().revision, first.epoch_revision, actor, Some(scans)),
                first.settlement.unwrap().comparison, first.compared_from)
        } else {
            let extension = step.extension.unwrap();
            ((extension.allocation.claim.unwrap().revision, None, actor, None),
                extension.settlement.unwrap().comparison, extension.compared_from)
        };
        Call {
            head, admission: (Map::empty(), Map::empty(), path.entered, None),
            trials: growth::pending(path.retries).push(step.row()),
            attempts: step.history, immediate: None, current: Some(candidate),
            installation: Some((cas, entered, returned)), returned: true,
        }
    }
}

proof fn account_push_trials(
    stack: BankedLifo, head: LifoHead, pushed: Pushed,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires
        witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
        pushed.fallback.is_some(),
    ensures publication(head, pushed, returned).covers_trials(stack),
{
    let path = pushed.fallback.unwrap();
    path.installed.check_row(&stack, &head, slot, path.held, path.before, returned, true);
    growth::append_pending(&stack, growth::pending(path.retries), path.installed.row());
}

pub(in crate::pool::banked_lifo::dispatch) proof fn account_push(
    stack: BankedLifo, head: LifoHead, pushed: Pushed,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
    ensures
        publication(head, pushed, returned).valid(stack),
        publication(head, pushed, returned).covers_trials(stack),
        publication(head, pushed, returned).returned,
        publication(head, pushed, returned).installation.is_some() == pushed.fallback.is_some(),
        publication(head, pushed, returned).current.is_some() == pushed.fallback.is_some(),

{
    if pushed.fallback.is_some() {
        account_push_trials(stack, head, pushed, slot, input, invoked, returned);
        if pushed.fallback.unwrap().installed.first.is_some() {
            account_first(stack, head, pushed, slot, input, invoked, returned);
        } else {
            account_extension(stack, head, pushed, slot, input, invoked, returned);
        }
    }
}

pub(in crate::pool) proof fn account_birth(
    stack: BankedLifo, head: LifoHead, pushed: Pushed,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
    ensures ({
        let origin = matched_birth(stack, pushed);
        &&& origin.is_some() == selector_step(head, pushed).5
        &&& origin.is_some() ==> {
            let (point, at, i, matched) = origin.unwrap();
            let h = point.hist();
            &&& matched && i + 1 == pin_losses(pushed, 0).0
            &&& h.is_max_timestamp(at) && h.value(at) > 0
            &&& at == 0 || !h.contains_timestamp((at-1) as nat) || h.value((at-1) as nat) == 0
        }
    }),
{
    if pushed.fallback.is_some() {
        let step = pushed.fallback.unwrap().installed;
        let i = pushed.fallback.unwrap().retries.len();
        assert(push_attempts(pushed)[i as int] == step);
        assert(proposals(pushed)[i as int] == step.trial());
        if step.first.is_some() {
            reveal(BankedLifo::first_push_result);
            step.first.unwrap().settlement.unwrap().match_birth(&stack, proposals(pushed), i);
        } else {
            reveal(BankedLifo::extended_push_result);
            step.extension.unwrap().settlement.unwrap().match_birth(&stack, proposals(pushed), i);
        }
        assert(growth::matched(&stack, issued_count(pushed), proposals(pushed), i));
    }
}

proof fn account_first(
    stack: BankedLifo, head: LifoHead, pushed: Pushed,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires
        witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
        pushed.fallback.is_some(), pushed.fallback.unwrap().installed.first.is_some(),
    ensures
        stack.reserved_candidate(publication(head, pushed, returned).current.unwrap()),
        crate::pool::banked_lifo::cohort_admission::proof::verus::system::successful(
            head.fast.tagged.record_log_id(), publication(head, pushed, returned).installation.unwrap()),
{
    let step = pushed.fallback.unwrap().installed;
    reveal(BankedLifo::reserved_candidate);
    reveal(BankedLifo::first_push_result);
    let first = step.first.unwrap();
    assert(first.settlement.is_some());
    CandidateLoan::project_installation(first.allocation.claim.unwrap().bit.occupation_id(),
        &head.fast.tagged, first.settlement.unwrap().comparison, first.compared_from, returned);
}

proof fn account_extension(
    stack: BankedLifo, head: LifoHead, pushed: Pushed,
    slot: u32, input: SlotCustody, invoked: ThreadView, returned: ThreadView,
)
    requires
        witnessed_push(pushed, &stack, &head, slot, input, invoked, returned),
        pushed.fallback.is_some(), !pushed.fallback.unwrap().installed.first.is_some(),
    ensures
        stack.reserved_candidate(publication(head, pushed, returned).current.unwrap()),
        crate::pool::banked_lifo::cohort_admission::proof::verus::system::successful(
            head.fast.tagged.record_log_id(), publication(head, pushed, returned).installation.unwrap()),
{
    let step = pushed.fallback.unwrap().installed;
    reveal(BankedLifo::reserved_candidate);
    reveal(BankedLifo::extended_push_result);
    assert(step.extension.is_some());
    let extension = step.extension.unwrap();
    assert(extension.settlement.is_some());
    CandidateLoan::project_installation(extension.allocation.claim.unwrap().bit.occupation_id(),
        &head.fast.tagged, extension.settlement.unwrap().comparison, extension.compared_from, returned);
}

pub(in crate::pool::banked_lifo) closed spec fn removal(head: LifoHead, popped: Popped) -> Call {
    if popped.fallback.is_none() { tagged(head, popped.checked) }
    else {
        let outcome = popped.fallback.unwrap().outcome;
        Call {
            head, trials: outcome.trials, admission: outcome.admissions, attempts: outcome.attempts, immediate: outcome.immediate,
            current: outcome.installed, returned: true,
            installation: if outcome.update.is_some() { outcome.update.unwrap().comparison() } else { None },
        }
    }
}

pub(in crate::pool::banked_lifo::dispatch) proof fn account_pop(
    stack: BankedLifo, head: LifoHead, popped: Popped,
    result: Option<u32>, custody: Option<SlotCustody>, invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_pop(popped, &stack, &head, result, custody, invoked, returned),
    ensures
        removal(head, popped).valid(stack), removal(head, popped).returned,
        removal(head, popped).covers_trials(stack),
        removal(head, popped).installation.is_some() ==> {
            let update = popped.fallback.unwrap().outcome.update.unwrap();
            let trials = removal(head, popped).trials;
            let retained = update.capture().0;
            &&& update.capture().1 == trials && trials.len() > 0
            &&& update.winner(trials.last(), retained)
            &&& if retained {
                trials.len() == crate::pool::banked_lifo::cohort_admission::progress::retries(
                    removal(head, popped).attempts.0) + 2
            } else { trials.len() == 1 }
            &&& trials.last().1.is_some() ==> {
                let snap = trials.last().1.unwrap();
                &&& growth::confirms(&stack, snap)
                &&& snap.5.is_some() && snap.4 == Some(true)
                &&& growth::generation(stack.records@[snap.0 as int].ref_count(), snap.2, snap.5.unwrap())
            }
        },
        removal(head, popped).admission.3.is_some() == (popped.fallback.is_some() && result.is_some()),
        quiet_pop(popped) && result.is_none() ==> removal(head, popped).quiet(),
{
    if removal(head, popped).installation.is_some() {
        reveal(growth::all_records);
        reveal(growth::confirms);
        let rows = removal(head, popped).trials;
        assert(rows.len() > 0);
        popped.fallback.unwrap().outcome.update.unwrap().identify(rows.last());
        assert(growth::recorded(&stack, rows[rows.len()-1].1));
    }
}

pub(in crate::pool::banked_lifo) closed spec fn drain(head: LifoHead, receipt: Detached) -> Call {
    if receipt.fallback.is_none() { tagged(head, receipt.checked) }
    else {
        Call {
            head, trials: Seq::empty(), admission: receipt.fallback.unwrap().outcome.admissions, attempts: no_delays(),
            immediate: None, current: None, installation: None, returned: true,
        }
    }
}

pub(in crate::pool::banked_lifo::dispatch) proof fn account_drain(
    stack: BankedLifo, head: LifoHead, receipt: Detached, first: u32, chain: Option<OwnedChain>,
    actors: Option<Map<nat, (SlotActor, RawActorRight)>>, invoked: ThreadView, returned: ThreadView,
)
    requires witnessed_detach(receipt, &stack, &head, first, chain, actors, invoked, returned),
    ensures
        drain(head, receipt).valid(stack), drain(head, receipt).returned,
        drain(head, receipt).covers_trials(stack),
        drain(head, receipt).admission.3.is_some() == (receipt.fallback.is_some() && chain.is_some()),
        !omitted(stack, seq![drain(head, receipt)]) ==> steps(stack, seq![drain(head, receipt)]) <= retry_limit(1),
{
    let call = drain(head, receipt);
    assert(call.valid(stack));
    detached(stack, call);
}

spec fn pair(stack: BankedLifo, first: Call, second: Call) -> (nat, nat, bool) {
    let calls = seq![first, second];
    (steps(stack, calls), retry_limit(2), omitted(stack, calls))
}

pub(in crate::pool) closed spec fn bitmap_revisions(
    head: LifoHead, pushed: Pushed, published: ThreadView,
) -> (nat, nat) {
    publication(head, pushed, published).revisions()
}

pub(in crate::pool) closed spec fn publish_then_checkout(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, published: ThreadView, popped: Popped,
) -> (nat, nat, bool) {
    pair(stack, publication(head, pushed, published), removal(head, popped))
}

spec fn pair_rows(head: LifoHead, pushed: Pushed, published: ThreadView, popped: Popped) -> Seq<growth::TrialRow> {
    publication(head, pushed, published).trials + removal(head, popped).trials
}

pub(in crate::pool) closed spec fn pin_totals(
    head: LifoHead, pushed: Pushed, published: ThreadView, popped: Popped,
) -> (nat, nat) {
    let history = pair_rows(head, pushed, published, popped);
    (history.len(), aggregate::losses(history, history.len()))
}

pub(in crate::pool) closed spec fn outside_pair(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, published: ThreadView, popped: Popped, event: (nat, bool, nat),
) -> bool {
    aggregate::missing(stack, pair_rows(head, pushed, published, popped), event)
}

pub(in crate::pool) proof fn account_pins(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, slot: u32, input: SlotCustody,
    invoked: ThreadView, published: ThreadView, popped: Popped, result: Option<u32>,
    custody: Option<SlotCustody>, entered: ThreadView, removed: ThreadView,
) -> (event: Option<(nat, bool, nat)>)
    requires
        witnessed_push(pushed, &stack, &head, slot, input, invoked, published),
        witnessed_pop(popped, &stack, &head, result, custody, entered, removed),
    ensures ({
        let (n, failures) = pin_totals(head, pushed, published, popped);
        &&& n == pin_losses(pushed, 0).0 + removal_losses(popped, 0).0
        &&& n <= publish_then_checkout(stack, head, pushed, published, popped).0 + 4
        &&& event.is_some() == (exists|e: (nat, bool, nat)| #[trigger] outside_pair(stack, head, pushed, published, popped, e))
        &&& event.is_some() ==> event.unwrap().0 < n && outside_pair(stack, head, pushed, published, popped, event.unwrap())
        &&& failures <= (stack.capacity() + 3) * n * n || event.is_some()
    }),
{
    account_push(stack, head, pushed, slot, input, invoked, published);
    account_pop(stack, head, popped, result, custody, entered, removed);
    let first = publication(head, pushed, published);
    let second = removal(head, popped);
    let history = first.trials + second.trials;
    let event = aggregate::pair(stack, first, second);
    if event.is_some() {
        assert(outside_pair(stack, head, pushed, published, popped, event.unwrap()));
    } else {
        assert forall|e: (nat, bool, nat)| !(#[trigger] outside_pair(stack, head, pushed, published, popped, e)) by {
            assert(!aggregate::missing(stack, history, e));
        }
    }
    event
}

pub(in crate::pool) closed spec fn unmatched(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, published: ThreadView, popped: Popped,
    inventory: Option<bool>, at: nat,
) -> bool {
    let calls = seq![publication(head, pushed, published), removal(head, popped)];
    outside_event(stack, calls, inventory, at)
}

pub(in crate::pool) proof fn identify_unmatched(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, published: ThreadView, popped: Popped,
) -> (event: (Option<bool>, nat))
    requires publish_then_checkout(stack, head, pushed, published, popped).2,
    ensures event.1 > 0, unmatched(stack, head, pushed, published, popped, event.0, event.1),
{
    identify_event(stack, seq![publication(head, pushed, published), removal(head, popped)])
}

proof fn charged_pair(stack: BankedLifo, first: Call, second: Call)
    requires first.valid(stack), second.valid(stack), first.returned, second.returned,
    ensures ({
        let (count, limit, outside) = pair(stack, first, second);
        let (record, epoch) = first.revisions();
        &&& (record > 0) == first.current.is_some()
        &&& !first.current.is_some() ==> epoch == 0
        &&& limit == 1_500 && (count <= limit || outside)
        &&& !outside ==> record <= 52 && epoch <= 52
    }),
{
    completed_pair(stack, first, second);
}

pub(in crate::pool) proof fn account_publication_pair(
    stack: BankedLifo, head: LifoHead, pushed: Pushed, slot: u32, input: SlotCustody,
    invoked: ThreadView, published: ThreadView, popped: Popped, result: Option<u32>,
    custody: Option<SlotCustody>, entered: ThreadView, removed: ThreadView,
)
    requires
        witnessed_push(pushed, &stack, &head, slot, input, invoked, published),
        witnessed_pop(popped, &stack, &head, result, custody, entered, removed),
    ensures ({
        let (count, limit, outside) = publish_then_checkout(stack, head, pushed, published, popped);
        let (record, epoch) = bitmap_revisions(head, pushed, published);
        &&& (record > 0) == selector_step(head, pushed).5
        &&& !selector_step(head, pushed).5 ==> epoch == 0
        &&& limit == 1_500 && (count <= limit || outside)
        &&& !outside ==> record <= 52 && epoch <= 52
    }),
{
    account_push(stack, head, pushed, slot, input, invoked, published);
    account_pop(stack, head, popped, result, custody, entered, removed);
    assert(selector_step(head, pushed).5 == pushed.fallback.is_some()) by {}
    charged_pair(stack, publication(head, pushed, published), removal(head, popped));
}

pub(in crate::pool) closed spec fn checkouts(
    stack: BankedLifo, head: LifoHead, first: Popped, second: Popped,
) -> (nat, nat, bool) {
    pair(stack, removal(head, first), removal(head, second))
}

pub(in crate::pool) proof fn account_empty_pair(
    stack: BankedLifo, head: LifoHead, first: Popped, entered: ThreadView, left: ThreadView,
    second: Popped, next: ThreadView, end: ThreadView,
    a: Option<SlotCustody>, b: Option<SlotCustody>,
)
    requires
        witnessed_pop(first, &stack, &head, None, a, entered, left), quiet_pop(first),
        witnessed_pop(second, &stack, &head, None, b, next, end), quiet_pop(second),
    ensures ({
        let (count, limit, outside) = checkouts(stack, head, first, second);
        limit == 1_500 && count <= limit && !outside
    }),
{
    account_pop(stack, head, first, None, a, entered, left);
    account_pop(stack, head, second, None, b, next, end);
    let a = removal(head, first);
    let b = removal(head, second);
    let calls = seq![a, b];
    a.all_accounted(vacancy(stack), calls);
    b.all_accounted(vacancy(stack), calls);
    assert(!omitted(stack, calls)) by {
        if omitted(stack, calls) {
            let i = choose|i: int| 0 <= i < calls.len() && (#[trigger] calls[i]).missing(vacancy(stack),
                crate::pool::banked_lifo::cohort_admission::proof::verus::execution::rows(calls, vacancy(stack)),
                crate::pool::banked_lifo::cohort_admission::proof::verus::execution::wins(calls));
            assert(i == 0 || i == 1);
        }
    }
    completed_pair(stack, a, b);
}

pub(in crate::pool) closed spec fn startup_gate(head: LifoHead) -> (nat, u64, bool) {
    let gate = head.fast.banks[0];
    let first = gate.first();
    let h = gate.origin().hist();
    (rises(h, first, first).len(), h.value(first), missing(Seq::empty(), gate.loc(), h, first, first))
}

pub(in crate::pool) proof fn account_startup(stack: BankedLifo, head: LifoHead, ns: int)
    requires head.uses(&stack, ns),
    ensures startup_gate(head) == (0nat, 0u64, false),
{
    head.project_links(&stack, ns);
    let gate = head.fast.banks[0];
    let first = gate.first();
    let h = gate.origin().hist();
    assert(gate.head_identity().2 == 0);
    gate.initial_open();
    assert(rises(h, first, first) =~= Set::empty());
    turnover(Seq::empty(), Seq::empty(), Map::empty(), 0, gate.loc(), h, first, first, first, first, 0);
}

pub(in crate::pool) closed spec fn visits(popped: Popped) -> (nat, nat, bool) {
    (popped.readers.ledger.visits, popped.readers.entries.0.len(), popped.fallback.is_none())
}

/// The last failed comparison precedes return. Its gate evidence ends
/// there, while a mismatch can come from the whole completed invocation.
pub(in crate::pool) closed spec fn initial_losses(head: LifoHead, popped: Popped) -> (nat, bool) {
    let log = popped.readers.losses[0];
    (popped.readers.ledger.totals.0, log.len() > 0 && head.fast.interference(0, log.last(), None, seq![popped.readers.entries], 0))
}

pub(in crate::pool) closed spec fn reader_event(
    head: LifoHead, popped: Popped, kind: Option<bool>, at: nat,
) -> bool {
    let gate = head.fast.banks[0];
    let log = popped.readers.losses[0];
    let row = popped.readers.entries;
    let h = log.last().1.point.hist();
    let end = log.last().1.at();
    &&& log.len() > 0
    &&& match kind {
        None => {
            &&& at < row.0.len()
            &&& row.0[at as int].1.0 < row.0[at as int].2.0
            &&& row.0[at as int].1.1 != row.0[at as int].2.1
        },
        Some(true) => gate.first() <= at <= end && h.value(at) >= CLOSED,
        Some(false) => {
            &&& rises(h, gate.first(), end).contains(at)
            &&& forall|slot: (nat, nat)| !(#[trigger] recorded(seq![row], gate.loc(), h, at, slot))
        },
    }
}

proof fn identify_reader_event(head: LifoHead, popped: Popped) -> (event: (Option<bool>, nat))
    requires initial_losses(head, popped).1,
    ensures reader_event(head, popped, event.0, event.1),
{
    let gate = head.fast.banks[0];
    let log = popped.readers.losses[0];
    let row = popped.readers.entries;
    let h = log.last().1.point.hist();
    let end = log.last().1.at();
    if changed(row, 0) {
        let i = choose|i: int| 0 <= i < row.0.len() && {
            let (_, first, last, _) = #[trigger] row.0[i];
            0 <= first.0 < last.0 && first.1 != last.1
        };
        return (None, i as nat);
    }
    if exists|at: nat| gate.first() <= at <= end && #[trigger] h.value(at) >= CLOSED {
        let at = choose|at: nat| gate.first() <= at <= end && #[trigger] h.value(at) >= CLOSED;
        return (Some(true), at);
    }
    assert(missing(seq![row], gate.loc(), h, gate.first(), end));
    let at = choose|at: nat| #[trigger] rises(h, gate.first(), end).contains(at)
        && forall|slot: (nat, nat)| !(#[trigger] recorded(seq![row], gate.loc(), h, at, slot));
    (Some(false), at)
}

proof fn one_reader(head: LifoHead, popped: Popped)
    requires head.fast.wf(), head.fast.counted(popped.readers),
    ensures initial_losses(head, popped).0 <= 2 || initial_losses(head, popped).1,
{
    let log = popped.readers.losses[0];
    let row = popped.readers.entries;
    reveal(crate::pool::banked_lifo::banks::counts::matched);
    assert(log.len() == popped.readers.ledger.totals.0);
    assert(popped.readers.losses[1].len() == popped.readers.ledger.totals.1);
    if log.len() > 0 {
        head.fast.order_readers(row);
        head.fast.bound_counts(0, log, log.len()-1, None, popped.readers, 0, seq![row], seq![0nat], Map::empty(), 1, 0);
    }
}

pub(in crate::pool) closed spec fn gate_read(popped: Popped, bank: int) -> (nat, Option<TransferCounts>) {
    let row = popped.readers.losses[bank];
    (row.len(), if row.len() > 0 { row.last().2.payment } else { None })
}

pub(in crate::pool) proof fn account_gate(
    stack: BankedLifo, head: LifoHead, ns: int, popped: Popped, result: Option<u32>,
    custody: Option<SlotCustody>, invoked: ThreadView, returned: ThreadView, bank: int,
)
    requires head.uses(&stack, ns), witnessed_pop(popped, &stack, &head, result, custody, invoked, returned),
        0 <= bank < 2,
    ensures ({
        let (losses, payment) = gate_read(popped, bank);
        &&& bank == 0 ==> losses == initial_losses(head, popped).0
        &&& payment.is_some() == (losses > 0)
        &&& payment.is_some() ==> payment.unwrap().bounded()
            && losses <= TransferCounts::gate_bound(stack.capacity(), payment.unwrap().entered)
    }),
{
    head.project_links(&stack, ns);
    reveal(crate::pool::banked_lifo::banks::counts::matched);
    head.fast.budget(bank, popped.readers.losses);
}

pub(in crate::pool) proof fn account_reader(
    stack: BankedLifo, head: LifoHead, ns: int, popped: Popped, result: Option<u32>,
    custody: Option<SlotCustody>, invoked: ThreadView, returned: ThreadView,
) -> (alternative: Option<(Option<bool>, nat)>)
    requires head.uses(&stack, ns), witnessed_pop(popped, &stack, &head, result, custody, invoked, returned),
    ensures ({
        let (count, retries, tagged) = visits(popped);
        let (losses, outside) = initial_losses(head, popped);
        &&& count == retries + if tagged { 1nat } else { 0nat }
        &&& alternative.is_some() && alternative.unwrap().0.is_none() ==> alternative.unwrap().1 < retries
        &&& losses <= 2 || outside
        &&& alternative.is_some() == outside
        &&& alternative.is_some() ==> reader_event(head, popped, alternative.unwrap().0, alternative.unwrap().1)
    }),
{
    head.project_links(&stack, ns);
    one_reader(head, popped);
    if initial_losses(head, popped).1 { Some(identify_reader_event(head, popped)) } else { None }
}

} // verus!
