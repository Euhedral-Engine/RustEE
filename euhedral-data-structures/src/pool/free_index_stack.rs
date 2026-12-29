// verus: proven
//! Lock-free, fixed-capacity dense `u32` free-index stack with double-push refusal.
//!
//! Thread safe: [`FreeIndexStack`] is `Send + Sync`, and [`pop`](FreeIndexStack::pop) and
//! [`push`](FreeIndexStack::push) may be called concurrently from any thread.

use std::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::PAtomicWeakU64;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub use crate::pool::banked_lifo::dispatch::progress::TransferCounts;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::dispatch::progress::{InvocationRight, Operation};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, UpdateData, group_view_history, update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::range_set_properties;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

mod stack;

#[cfg(verus_keep_ghost)]
pub use super::trusted::free_index_construction::FreeIndexStackInitial;
#[cfg(verus_keep_ghost)]
use super::trusted::free_index_construction::{WordHandles, constructor_namespaces};

#[cfg(verus_keep_ghost)]
use super::trusted::free_index_bitmap as bitmap;

#[cfg(verus_keep_ghost)]
use bitmap::{
    SlotCustody, WordInitialization, WordMutation, bitmap_owners, carry_word, index,
    indexed_owners, initial_bits, initial_owners, initial_value, install_owner, matches_word,
    outside, set_bit, slot_custody, withdraw_owner, word_count, word_width,
};

use crate::atomics::CachePadded;
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;

use super::EMPTY_INDEX;
#[cfg(verus_keep_ghost)]
use super::banked_lifo::dispatch::progress;
#[cfg(verus_keep_ghost)]
use super::banked_lifo::dispatch::{
    project_installation, witnessed_pop, witnessed_pop_views, witnessed_push, witnessed_push_views,
};
#[cfg(verus_keep_ghost)]
pub use super::banked_lifo::trusted::AvailabilityObservation;
#[cfg(verus_keep_ghost)]
use super::banked_lifo::trusted::{ActorPhase, SlotActorCatalog, owns_write};
use super::banked_lifo::{BankedLifo, LifoHead, StorageError};
#[cfg(verus_keep_ghost)]
use super::trusted::history::{advance, contiguous, last_is_unique, last_of};
use super::trusted::{
    FreeIndexBitmapCatalog, FreeIndexBitmapDirectory as LinkDirectory, FreeIndexBitmapHandle,
    FreeIndexBitmapInstance, FreeIndexBitmapKey, FreeIndexBitmapOwners as Owners,
    FreeIndexBitmapState, FreeIndexBitmapView as ViewSeen,
};
#[cfg(verus_keep_ghost)]
pub use bitmap::access::FreeIndexAccess;
#[cfg(verus_keep_ghost)]
pub use bitmap::log::{InterveningCheckout, WordOp, WordStep};
#[cfg(verus_keep_ghost)]
pub use bitmap::{FreeIndexPop, FreeIndexPush};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// Error returned when [`FreeIndexStack::new_full`] or [`FreeIndexStack::new_empty`] receives a
/// capacity above [`FreeIndexStack::MAX_CAPACITY`] or cannot reserve the required storage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreeIndexStackCapacityError {
    /// The rejected capacity argument.
    pub requested: u32,
}

/// Lock-free, fixed-capacity LIFO stack of dense `u32` indices in `0..capacity`.
///
/// Reserves storage at construction and performs zero heap allocations on [`pop`](Self::pop) or
/// [`push`](Self::push). Duplicate pushes of already-free indices and out-of-bounds indices are
/// refused with `false` without corrupting the stack.
///
/// Thread safe (`Send + Sync`).
pub struct FreeIndexStack {
    head: CachePadded<LifoHead>,
    lifo: BankedLifo,
    in_use: Bitmap,
}

impl FreeIndexStack {
    pub closed spec fn push_ready(&self, namespace: int, startup: FreeIndexStackInitial, view: ThreadView) -> bool {
        &&& self.wf(namespace)
        &&& self.identity() == startup.identity()
        &&& self.in_use.registered(startup.access_id().0)
        &&& self.lifo.storage_ready(startup.lifo)
        &&& self.record_operations_ready(startup)
        &&& padded_inner(self.head).inline_visible(startup.headed)
        &&& view.contains(startup.headed)
    }

    /// Check a proposed index against both physical owners. A bit set in
    /// the bitmap owns that link exclusively, so it cannot occur in the chain.
    proof fn inspect_index(
        tracked &self, tracked head: &LifoHead, namespace: int, view: ThreadView,
        tracked access: &mut FreeIndexAccess, tracked start: &FreeIndexStackInitial, idx: u32,
        tracked shape: OpenInvariantCredit, tracked bitmap: OpenInvariantCredit,
        tracked exclude: OpenInvariantCredit,
    )
        requires
            self.wf(namespace), *head == padded_inner(self.head),
            old(access).bitmap_valid(), old(access).private(),
            self.in_use.registered(old(access).bitmap_id()), old(access).roster_id() == self.slot_actor_id(),
            self.in_use.registers_handles(start.handles),
        ensures
            *final(access) == *old(access),
            old(access).order().no_duplicates(),
            forall|i: int| 0 <= i < old(access).order().len() ==> #[trigger] old(access).order()[i] < self.slots(),
            old(access).order().contains(idx) ==> !old(access).checked_out(idx),
        opens_invariants [constructor_namespaces(namespace).head.0, constructor_namespaces(namespace).bitmap]
    {
        let original = *access;
        let names = constructor_namespaces(namespace);
        access.project_bitmap();
        let tracked mut roster = access.take_roster();
        head.inspect_indices(&self.lifo, names.links, &mut roster, idx, None, view, shape);
        access.put_roster(roster);
        access.eq_from_parts(original);
        if original.order().contains(idx) && original.checked_out(idx) {
            let pos = choose|i: int| 0 <= i < original.order().len() && original.order()[i] == idx;
            assert(idx < self.slots());
            let word = (idx as usize) >> 6;
            let bit = idx & 63;
            bitmap::word_for_index(self.slots() as nat, idx, word, bit);
            let cell = self.in_use.words@[word as int];
            assert(start.handles.dom().contains(word as nat));
            let tracked handle = start.handles.tracked_borrow(word as nat);
            let tracked invariant = handle.0.borrow();
            assert(*invariant == cell.invariant@@);
            assert(cell.initial().access == access.bitmap_id());
            assert(cell.word() == word);
            assert(cell.namespace() == names.bitmap);
            let key = invariant.constant();
            open_atomic_invariant_in_proof!(bitmap => invariant.inner() => state => {
                let tracked (point, ((mut owners, right), log)) = state;
                access.observe_bit(idx, &right);
                assert(set_bit(right.value(), bit));
                let last = last_of(point, key.1);
                let message = point.hist().thread_view(last);
                assert(owners.value().dom().contains(bit));
                let tracked owner = handle.1.withdraw_owner(bit, &mut owners);
                assert(owns_write(self.link_directory(), idx as nat, owner.0, message));
                let tracked mut roster = access.take_roster();
                head.inspect_indices(&self.lifo, names.links, &mut roster, idx, Some(owner.0), message, exclude);
                assert(false);
                state = (point, ((owners, right), log));
            });
        }
    }

    /// The caller can use the shared constructor receipt after acquiring its view.
    pub proof fn carry_push_ready(
        &self, namespace: int, startup: FreeIndexStackInitial, created: ThreadView, acquired: ThreadView,
    )
        requires self.push_ready(namespace, startup, created), acquired.contains(created),
        ensures self.push_ready(namespace, startup, acquired),
    {}

    pub closed spec fn pushed(
        &self, idx: u32, accepted: bool, invoked: ThreadView, returned: ThreadView, receipt: FreeIndexPush,
    ) -> bool {
        &&& self.witnessed_return(idx, accepted, invoked, receipt.checked, receipt.bitmap)
        &&& receipt.step.is_some() == (idx < self.slots())
        &&& idx < self.slots() ==> {
            let step = receipt.step.unwrap();
            let mutation = receipt.bitmap.unwrap();
            let bit = idx & 63;
            &&& step.valid(self.word_log_id(idx), self.bitmap_word_location(idx),
                bitmap::log::WordOp::Return, bit, mutation.observed,
                mutation.observed & !(1u64 << bit), mutation.event.load_timestamp + 1)
            &&& step.matches_history(mutation.after.hist())
        }
        &&& accepted == receipt.publication.is_some()
        &&& if accepted {
            let (reserved, pushed) = receipt.publication.unwrap();
            &&& owns_write(self.link_directory(), idx as nat, reserved.0, receipt.bitmap.unwrap().event.load_message_view)
            &&& witnessed_push(pushed, &self.lifo, &padded_inner(self.head), idx, reserved, receipt.checked, returned)
        } else { receipt.checked == returned }
    }

    pub closed spec fn popped(
        &self, result: Option<u32>, invoked: ThreadView, returned: ThreadView, receipt: FreeIndexPop,
    ) -> bool {
        &&& receipt.index == result
        &&& receipt.bitmap.is_some() == result.is_some()
        &&& receipt.step.is_some() == result.is_some()
        &&& witnessed_pop(receipt.popped, &self.lifo, &padded_inner(self.head), result, receipt.custody,
            invoked, receipt.removed_at)
        &&& match result {
            Some(idx) => {
                let mutation = receipt.bitmap.unwrap();
                let step = receipt.step.unwrap();
                let bit = idx & 63;
                &&& idx < self.slots()
                &&& self.witnessed_checkout(idx, receipt.removed_at, returned, mutation)
                &&& owns_write(self.link_directory(), idx as nat, receipt.custody.unwrap().0,
                    mutation.event.store_message_view)
                &&& step.valid(self.word_log_id(idx), self.bitmap_word_location(idx),
                    bitmap::log::WordOp::Checkout, bit, mutation.observed,
                    mutation.observed | (1u64 << bit), mutation.event.load_timestamp + 1)
                &&& step.matches_history(mutation.after.hist())
            },
            None => receipt.removed_at == returned,
        }
    }

    /// Each retry needs a selector edit or a physical bitmap change.
    /// A preexisting occupation permits its return. A new claim permits
    /// at most two changes. Refusal does not enter the publication loop.
    pub proof fn bound_publication_delays(
        &self, idx: u32, accepted: bool, invoked: ThreadView, returned: ThreadView, receipt: FreeIndexPush<'_>,
    )
        requires self.pushed(idx, accepted, invoked, returned, receipt),
        ensures
            !accepted ==> receipt.publication_delays() == (0nat, 0nat, 0nat, 0nat),
            ({
                let (attempts, edits, initial, claims) = receipt.publication_delays();
                attempts <= edits + initial + 2 * claims
            }),
        opens_invariants none
    {
        receipt.identify_delays();
        if accepted {
            let (reserved, pushed) = receipt.publication.unwrap();
            crate::pool::banked_lifo::dispatch::project_delays(
                pushed, &self.lifo, &padded_inner(self.head), idx, reserved, receipt.checked, returned);
        }
    }

    /// Cohort proposal count and failed reference comparisons for the
    /// indexed proposal, including any retry before a completed push.
    pub closed spec fn pin_losses(&self, receipt: FreeIndexPush<'_>, index: nat) -> (nat, nat) {
        progress::pin_losses(receipt.publication.unwrap().1, index)
    }

    /// The same catalog at the indexed attempt's last failed comparison.
    pub closed spec fn pin_read(&self, receipt: FreeIndexPush<'_>, index: nat) -> Option<TransferCounts> {
        progress::pin_payment(receipt.publication.unwrap().1, index)
    }

    /// The fallback proposal's count publication, its timestamp, the
    /// matching proposal ordinal and the checked match against that row.
    pub closed spec fn matched_birth(&self, receipt: FreeIndexPush<'_>)
        -> Option<(AtomicPointsTo<u64>, nat, nat, bool)>
    {
        progress::matched_birth(self.lifo, receipt.publication.unwrap().1)
    }

    pub proof fn account_birth(
        &self, idx: u32, invoked: ThreadView, returned: ThreadView, receipt: FreeIndexPush<'_>,
    )
        requires self.pushed(idx, true, invoked, returned, receipt),
        ensures ({
            let origin = self.matched_birth(receipt);
            &&& origin.is_some() == self.selector_change(receipt).5
            &&& origin.is_some() ==> {
                let (point, at, i, matched) = origin.unwrap();
                let h = point.hist();
                &&& matched && i + 1 == self.pin_losses(receipt, 0).0
                &&& h.is_max_timestamp(at) && h.value(at) > 0
                &&& at == 0 || !h.contains_timestamp((at-1) as nat) || h.value((at-1) as nat) == 0
            }
        }),
    {
        let (input, pushed) = receipt.publication.unwrap();
        progress::account_birth(self.lifo, padded_inner(self.head), pushed, idx, input, receipt.checked, returned);
    }

    /// An unmatched rise in that record's count. The flag separates a
    /// fresh publication from a positive pin at the given timestamp.
    pub closed spec fn outside_growth(&self, receipt: FreeIndexPush<'_>, index: nat, event: (bool, nat)) -> bool {
        progress::outside_growth(receipt.publication.unwrap().1, index, event)
    }

    /// Whether the indexed attempt sampled an empty root and published
    /// a candidate. When both hold, report the epoch revision, installation
    /// outcome, failed scans and catalog totals after the last such scan.
    pub closed spec fn epoch_attempt(
        &self, receipt: FreeIndexPush<'_>, index: nat,
    ) -> (bool, bool, Option<(nat, bool, nat, Option<TransferCounts>)>) {
        progress::epoch_attempt(self.lifo, receipt.publication.unwrap().1, index)
    }

    pub proof fn account_epoch(
        &self, namespace: int, idx: u32, invoked: ThreadView, returned: ThreadView,
        receipt: FreeIndexPush<'_>, index: nat,
    )
        requires self.wf(namespace), self.pushed(idx, true, invoked, returned, receipt),
        ensures ({
            let attempts = self.pin_losses(receipt, 0).0;
            let (empty, birth, epoch) = self.epoch_attempt(receipt, index);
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
                    &&& misses <= 2 * n * (5 * self.slots() + 3 + 4 * n)
                }
            }
        }),
    {
        let (input, pushed) = receipt.publication.unwrap();
        progress::account_epoch(self.lifo, padded_inner(self.head), pushed, index, idx,
            input, receipt.checked, returned);
    }

    /// The catalog read just before the successful cohort attempt.
    pub closed spec fn retry_read(&self, receipt: FreeIndexPush<'_>) -> Option<TransferCounts> {
        progress::retry_read(receipt.publication.unwrap().1)
    }

    pub proof fn account_pin(
        &self, namespace: int, idx: u32, invoked: ThreadView, returned: ThreadView,
        receipt: FreeIndexPush<'_>, index: nat,
    ) -> (outside: Option<(bool, nat)>)
        requires self.wf(namespace), self.pushed(idx, true, invoked, returned, receipt),
        ensures ({
            let (attempts, failures) = self.pin_losses(receipt, index);
            &&& self.retry_read(receipt).is_some() == self.selector_change(receipt).5
            &&& self.retry_read(receipt).is_some() ==> {
                let counts = self.retry_read(receipt).unwrap();
                let (_, edits, initial, claims) = receipt.publication_delays();
                &&& counts.bounded()
                &&& edits <= 5 * self.slots() + 1 + 4 * counts.entered
                &&& attempts <= edits + initial + 2 * claims + 1
                &&& attempts <= TransferCounts::attempt_bound(self.slots() as nat, counts.entered)
            }
            &&& attempts == if self.selector_change(receipt).5 { receipt.publication_delays().0 + 1 } else { 0nat }
            &&& outside.is_some() == (exists|event: (bool, nat)| #[trigger] self.outside_growth(receipt, index, event))
            &&& outside.is_some() ==> self.outside_growth(receipt, index, outside.unwrap())
            &&& TransferCounts::funds_pin(self.pin_read(receipt, index), self.slots(), failures)
            &&& failures <= (self.slots() + 3) * attempts || outside.is_some()
            &&& index >= attempts ==> failures == 0 && outside.is_none()
        }),
    {
        let (input, pushed) = receipt.publication.unwrap();
        receipt.identify_delays();
        let event = progress::bound_pin(self.lifo, padded_inner(self.head), pushed, index, idx,
            input, receipt.checked, returned);
        if event.is_some() {
            assert(self.outside_growth(receipt, index, event.unwrap()));
        } else {
            assert forall|e: (bool, nat)| !(#[trigger] self.outside_growth(receipt, index, e)) by {
                assert(!progress::outside_growth(pushed, index, e));
            }
        }
        let (attempts, failures) = self.pin_losses(receipt, index);
        assert(attempts == if self.selector_change(receipt).5 { receipt.publication_delays().0 + 1 } else { 0nat });
        assert(failures <= (self.slots() + 3) * attempts || event.is_some());
        event
    }

    /// Admission, retry and terminal rows for this pop, and failed
    /// reference comparisons on the indexed row.
    pub closed spec fn pop_pin_losses(&self, checkout: FreeIndexPop, index: nat) -> (nat, nat) {
        progress::removal_losses(checkout.popped, index)
    }

    pub closed spec fn pop_pin_read(&self, checkout: FreeIndexPop, index: nat) -> Option<TransferCounts> {
        progress::removal_payment(checkout.popped, index)
    }

    pub closed spec fn outside_pop_growth(&self, checkout: FreeIndexPop, index: nat, e: (bool, nat)) -> bool {
        progress::missing_removal(self.lifo, checkout.popped, index, e)
    }

    pub proof fn account_pop_pin(
        &self, namespace: int, result: Option<u32>, invoked: ThreadView, returned: ThreadView,
        checkout: FreeIndexPop, index: nat,
    ) -> (outside: Option<(bool, nat)>)
        requires self.wf(namespace), self.popped(result, invoked, returned, checkout),
        ensures ({
            let (n, losses) = self.pop_pin_losses(checkout, index);
            &&& n == 0 <==> result.is_none() || self.reader_visits(checkout).2
            &&& outside.is_some() == (exists|e: (bool, nat)| #[trigger] self.outside_pop_growth(checkout, index, e))
            &&& outside.is_some() ==> self.outside_pop_growth(checkout, index, outside.unwrap())
            &&& TransferCounts::funds_pin(self.pop_pin_read(checkout, index), self.slots(), losses)
            &&& losses <= (self.slots() + 3) * n || outside.is_some()
            &&& index >= n ==> losses == 0 && outside.is_none()
        }),
    {
        let event = progress::bound_removal_pin(self.lifo, padded_inner(self.head), checkout.popped, index,
            result, checkout.custody, invoked, checkout.removed_at);
        if event.is_some() {
            assert(self.outside_pop_growth(checkout, index, event.unwrap()));
        } else {
            assert forall|e: (bool, nat)| !(#[trigger] self.outside_pop_growth(checkout, index, e)) by {
                assert(!progress::missing_removal(self.lifo, checkout.popped, index, e));
            }
        }
        event
    }

    /// Bank switches, failed selector comparisons and total physical
    /// changes through the mark returned to this publisher.
    pub closed spec fn selector_retries(&self, receipt: FreeIndexPush<'_>) -> (nat, nat, nat) {
        progress::selector_retries(receipt.publication.unwrap().1)
    }

    pub closed spec fn missing_selector(&self, receipt: FreeIndexPush<'_>, at: nat) -> bool {
        progress::missing_selector(padded_inner(self.head), receipt.publication.unwrap().1, at)
    }

    pub proof fn count_selector(
        &self, idx: u32, invoked: ThreadView, returned: ThreadView, receipt: FreeIndexPush<'_>,
    ) -> (gap: Option<nat>)
        requires self.pushed(idx, true, invoked, returned, receipt),
        ensures ({
            let (switches, losses, total) = self.selector_retries(receipt);
            &&& switches + losses <= total
            &&& total <= 3 || gap.is_some()
            &&& gap.is_some() ==> self.missing_selector(receipt, gap.unwrap())
            &&& gap.is_none() ==> forall|at: nat| !(#[trigger] self.missing_selector(receipt, at))
        }),
    {
        let (input, pushed) = receipt.publication.unwrap();
        let outside = progress::count_selector(self.lifo, padded_inner(self.head), pushed, idx, input, receipt.checked, returned);
        if outside.is_none() {
            assert forall|at: nat| !(#[trigger] self.missing_selector(receipt, at)) by {
                assert(!progress::missing_selector(padded_inner(self.head), pushed, at));
            }
        }
        outside
    }

    /// Help attempts, closed gate refreshes and physical changes through the checkout's
    /// final selector read, tagged removal or rollover.
    pub closed spec fn reader_rank(&self, receipt: FreeIndexPop) -> (nat, nat, nat) {
        progress::reader_rank(receipt.popped)
    }

    pub closed spec fn missing_reader_edit(&self, receipt: FreeIndexPop, at: nat) -> bool {
        progress::missing_reader(padded_inner(self.head), receipt.popped, at)
    }

    pub proof fn count_reader(
        &self, result: Option<u32>, invoked: ThreadView, returned: ThreadView, receipt: FreeIndexPop,
    ) -> (gap: Option<nat>)
        requires self.popped(result, invoked, returned, receipt),
        ensures ({
            let (switches, closed, total) = self.reader_rank(receipt);
            &&& switches + closed + self.reader_visits(receipt).1 <= total
            &&& total <= 3 || gap.is_some()
            &&& gap.is_some() ==> self.missing_reader_edit(receipt, gap.unwrap())
            &&& gap.is_none() ==> forall|at: nat| !(#[trigger] self.missing_reader_edit(receipt, at))
        }),
    {
        let outside = progress::count_reader(self.lifo, padded_inner(self.head), receipt.popped,
            result, receipt.custody, invoked, receipt.removed_at);
        if outside.is_none() {
            assert forall|at: nat| !(#[trigger] self.missing_reader_edit(receipt, at)) by {
                assert(!progress::missing_reader(padded_inner(self.head), receipt.popped, at));
            }
        }
        outside
    }

    /// The installed tagged edit, or the switch that made fallback
    /// permanent. A switch may predate this invocation. The final two
    /// values count changes and indicate omitted edits for that step.
    pub closed spec fn selector_change(&self, receipt: FreeIndexPush<'_>)
        -> (AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData, ThreadView, ThreadView, bool, nat, bool)
    {
        progress::selector_step(padded_inner(self.head), receipt.publication.unwrap().1)
    }

    pub proof fn account_selector_change(
        &self, idx: u32, invoked: ThreadView, returned: ThreadView, receipt: FreeIndexPush<'_>,
    )
        requires self.pushed(idx, true, invoked, returned, receipt),
        ensures ({
            let (before, after, step, entered, exited, fallback, changes, outside) = self.selector_change(receipt);
            let old = before.hist().value(step.load_timestamp);
            let new = after.hist().value(step.load_timestamp + 1);
            &&& changes == 1 && !outside && self.selector_retries(receipt).2 > 0
            &&& before.loc() == self.identity().0 && after.loc() == self.identity().0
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
        let (input, pushed) = receipt.publication.unwrap();
        progress::account_selector(self.lifo, padded_inner(self.head), pushed, idx, input, receipt.checked, returned);
        let (before, after, step, entered, exited, fallback, _, _) = self.selector_change(receipt);
        if !fallback {
            ThreadView::contains_trans(entered, receipt.checked, invoked);
        }
    }

    /// Measured cohort retries, the two-call bound and an omission flag.
    /// The flag checks unmatched changes to nonvacant selectors through
    /// each prefix's last loss, excluding initialization, and unmatched
    /// births in retained inventory snapshots. Other edits can go unflagged.
    pub closed spec fn publication_checkout_progress(
        &self, pushed: FreeIndexPush<'_>, published: ThreadView, checkout: FreeIndexPop,
    ) -> (nat, nat, bool) {
        progress::publish_then_checkout(self.lifo, padded_inner(self.head),
            pushed.publication.unwrap().1, published, checkout.popped)
    }

    /// Inventory revisions of the record and epoch reserved for
    /// publication. Zero denotes an unused inventory. A positive
    /// revision strictly exceeds the retries on that winning word.
    pub closed spec fn bitmap_revisions(
        &self, pushed: FreeIndexPush<'_>, published: ThreadView,
    ) -> (nat, nat) {
        progress::bitmap_revisions(padded_inner(self.head), pushed.publication.unwrap().1, published)
    }

    /// Proposal rows and failed pin comparisons across a push and pop.
    pub closed spec fn pin_totals(
        &self, pushed: FreeIndexPush<'_>, published: ThreadView, checkout: FreeIndexPop,
    ) -> (nat, nat) {
        progress::pin_totals(padded_inner(self.head), pushed.publication.unwrap().1, published, checkout.popped)
    }

    /// An unmatched rise in the physical count history at a row's last
    /// comparison. The tuple is (proposal index, is a birth, timestamp).
    pub closed spec fn unmatched_growth(
        &self, pushed: FreeIndexPush<'_>, published: ThreadView, checkout: FreeIndexPop, event: (nat, bool, nat),
    ) -> bool {
        progress::outside_pair(self.lifo, padded_inner(self.head), pushed.publication.unwrap().1,
            published, checkout.popped, event)
    }

    pub proof fn account_pins(
        &self, namespace: int, idx: u32, invoked: ThreadView, published: ThreadView, pushed: FreeIndexPush<'_>,
        result: Option<u32>, entered: ThreadView, returned: ThreadView, checkout: FreeIndexPop,
    ) -> (event: Option<(nat, bool, nat)>)
        requires self.wf(namespace), self.pushed(idx, true, invoked, published, pushed),
            self.popped(result, entered, returned, checkout),
        ensures ({
            let (n, failures) = self.pin_totals(pushed, published, checkout);
            &&& n == self.pin_losses(pushed, 0).0 + self.pop_pin_losses(checkout, 0).0
            &&& n <= self.publication_checkout_progress(pushed, published, checkout).0 + 4
            &&& event.is_some() == (exists|e: (nat, bool, nat)| #[trigger] self.unmatched_growth(pushed, published, checkout, e))
            &&& event.is_some() ==> event.unwrap().0 < n && self.unmatched_growth(pushed, published, checkout, event.unwrap())
            &&& failures <= (self.slots() + 3) * n * n || event.is_some()
        }),
    {
        let (input, receipt) = pushed.publication.unwrap();
        let event = progress::account_pins(self.lifo, padded_inner(self.head), receipt, idx, input,
            pushed.checked, published, checkout.popped, result, checkout.custody, entered, checkout.removed_at);
        if event.is_some() {
            assert(self.unmatched_growth(pushed, published, checkout, event.unwrap()));
        } else {
            assert forall|e: (nat, bool, nat)| !(#[trigger] self.unmatched_growth(pushed, published, checkout, e)) by {
                assert(!progress::outside_pair(self.lifo, padded_inner(self.head), receipt, published, checkout.popped, e));
            }
        }
        event
    }

    /// None identifies a selector timestamp. Some(false) and Some(true)
    /// identify record and epoch birth revisions, respectively.
    pub closed spec fn unmatched_event(
        &self, pushed: FreeIndexPush<'_>, published: ThreadView, checkout: FreeIndexPop,
        inventory: Option<bool>, at: nat,
    ) -> bool {
        progress::unmatched(self.lifo, padded_inner(self.head), pushed.publication.unwrap().1,
            published, checkout.popped, inventory, at)
    }

    pub proof fn account_publication_checkout(
        &self, idx: u32, invoked: ThreadView, published: ThreadView, pushed: FreeIndexPush<'_>,
        result: Option<u32>, entered: ThreadView, returned: ThreadView, checkout: FreeIndexPop,
    ) -> (event: Option<(Option<bool>, nat)>)
        requires
            self.pushed(idx, true, invoked, published, pushed),
            self.popped(result, entered, returned, checkout),
        ensures ({
            let (count, limit, outside) = self.publication_checkout_progress(pushed, published, checkout);
            let (record, epoch) = self.bitmap_revisions(pushed, published);
            &&& (record > 0) == self.selector_change(pushed).5
            &&& !self.selector_change(pushed).5 ==> epoch == 0
            &&& !outside ==> record <= 52 && epoch <= 52
            &&& limit == 1_500
            &&& count <= limit || outside
            &&& event.is_some() == outside
            &&& event.is_some() ==> event.unwrap().1 > 0
                && self.unmatched_event(pushed, published, checkout, event.unwrap().0, event.unwrap().1)
        }),
    {
        let (input, receipt) = pushed.publication.unwrap();
        progress::account_publication_pair(self.lifo, padded_inner(self.head), receipt, idx, input,
            pushed.checked, published, checkout.popped, result, checkout.custody, entered, checkout.removed_at);
        if self.publication_checkout_progress(pushed, published, checkout).2 {
            Some(progress::identify_unmatched(self.lifo, padded_inner(self.head), receipt, published, checkout.popped))
        } else {
            None
        }
    }

    /// Initial reader entries, outstanding readers and omitted increments
    /// in the constructor's bank-zero history.
    pub closed spec fn initial_bank(&self) -> (nat, u64, bool) {
        progress::startup_gate(padded_inner(self.head))
    }

    pub proof fn account_initial_bank(&self, namespace: int)
        requires self.wf(namespace),
        ensures self.initial_bank() == (0nat, 0u64, false),
    {
        progress::account_startup(self.lifo, padded_inner(self.head), constructor_namespaces(namespace).links);
    }

    /// Successful gate entries across both banks, rejected validations,
    /// and whether a last reader served the checkout on the tagged head.
    pub closed spec fn reader_visits(&self, checkout: FreeIndexPop) -> (nat, nat, bool) {
        progress::visits(checkout.popped)
    }

    /// One bank's failed comparisons and the catalog sampled at the
    /// last failure. Each bank has its own observation.
    pub closed spec fn gate_read(&self, checkout: FreeIndexPop, bank: int) -> (nat, Option<TransferCounts>) {
        progress::gate_read(checkout.popped, bank)
    }

    pub proof fn account_gate(
        &self, namespace: int, result: Option<u32>, invoked: ThreadView, returned: ThreadView, checkout: FreeIndexPop, bank: int,
    )
        requires self.wf(namespace), self.popped(result, invoked, returned, checkout), 0 <= bank < 2,
        ensures ({
            let (losses, payment) = self.gate_read(checkout, bank);
            &&& bank == 0 ==> losses == self.reader_delays(checkout).0
            &&& payment.is_some() == (losses > 0)
            &&& payment.is_some() ==> payment.unwrap().bounded()
                && losses <= TransferCounts::gate_bound(self.slots(), payment.unwrap().entered)
        }),
    {
        progress::account_gate(self.lifo, padded_inner(self.head), constructor_namespaces(namespace).links,
            checkout.popped, result, checkout.custody, invoked, checkout.removed_at, bank);
    }

    /// Failed bank-zero comparisons in this checkout and whether the
    /// returned evidence includes a change or an unmatched increment.
    pub closed spec fn reader_delays(&self, checkout: FreeIndexPop) -> (nat, bool) {
        progress::initial_losses(padded_inner(self.head), checkout.popped)
    }

    /// None identifies a selector mismatch anywhere in the completed
    /// checkout by entry ordinal. It can follow the last failed comparison.
    /// Some(true) identifies a closed count and Some(false) an unreported
    /// reader increment by gate timestamp, both through the last failure.
    pub closed spec fn reader_interference(&self, checkout: FreeIndexPop, kind: Option<bool>, at: nat) -> bool {
        progress::reader_event(padded_inner(self.head), checkout.popped, kind, at)
    }

    pub proof fn account_reader_delays(
        &self, namespace: int, result: Option<u32>, invoked: ThreadView, returned: ThreadView, checkout: FreeIndexPop,
    ) -> (event: Option<(Option<bool>, nat)>)
        requires self.wf(namespace), self.popped(result, invoked, returned, checkout),
        ensures ({
            let (visits, retries, tagged) = self.reader_visits(checkout);
            let (losses, outside) = self.reader_delays(checkout);
            &&& visits == retries + if tagged { 1nat } else { 0nat }
            &&& event.is_some() && event.unwrap().0.is_none() ==> event.unwrap().1 < retries
            &&& losses <= 2 || outside
            &&& event.is_some() == outside
            &&& event.is_some() ==> self.reader_interference(checkout, event.unwrap().0, event.unwrap().1)
        }),
    {
        progress::account_reader(self.lifo, padded_inner(self.head), constructor_namespaces(namespace).links,
            checkout.popped, result, checkout.custody, invoked, checkout.removed_at)
    }

    pub closed spec fn checkout_progress(&self, first: FreeIndexPop, second: FreeIndexPop) -> (nat, nat, bool) {
        progress::checkouts(self.lifo, padded_inner(self.head), first.popped, second.popped)
    }

    pub proof fn account_empty_checkouts(
        &self, entered: ThreadView, left: ThreadView, first: FreeIndexPop,
        next: ThreadView, end: ThreadView, second: FreeIndexPop,
    )
        requires
            self.popped(None, entered, left, first), first.quiet(),
            self.popped(None, next, end, second), second.quiet(),
        ensures ({
            let (count, limit, outside) = self.checkout_progress(first, second);
            limit == 1_500 && count <= limit && !outside
        }),
    {
        first.project_quiet();
        second.project_quiet();
        progress::account_empty_pair(self.lifo, padded_inner(self.head), first.popped,
            entered, left, second.popped, next, end, first.custody, second.custody);
    }

    /// Projects the public bitmap-log and physical-history fields of a push receipt.
    pub proof fn project_pushed(
        &self, idx: u32, accepted: bool, invoked: ThreadView, returned: ThreadView, receipt: FreeIndexPush<'_>,
    )
        requires self.pushed(idx, accepted, invoked, returned, receipt),
        ensures
            returned.contains(invoked),
            accepted ==> idx < self.slots(),
            receipt.checked_out() == if idx < self.slots() { Some(accepted) } else { None },
            receipt.installed() == if accepted { Some(idx) } else { None },
            receipt.modification_timestamp().is_some() == (idx < self.slots()),
            receipt.word_step().is_some() == (idx < self.slots()),
            receipt.word_steps().is_some() == (idx < self.slots()),
            receipt.word_history().is_some() == (idx < self.slots()),
            idx < self.slots() ==> {
                let t = receipt.modification_timestamp().unwrap();
                let s = receipt.word_step().unwrap();
                let steps = receipt.word_steps().unwrap();
                let hist = receipt.word_history().unwrap();
                &&& receipt.word_location() == Some(self.bitmap_word_location(idx))
                &&& receipt.word_log_id() == Some(self.word_log_id(idx))
                &&& receipt.before_bits() == Some(s.before)
                &&& receipt.after_bits() == Some(s.after)
                &&& s.op == WordOp::Return
                &&& s.bit == (idx & 63)
                &&& s.valid()
                &&& s.after == (s.before & !(1u64 << (idx & 63)))
                &&& accepted == (((s.before >> (idx & 63)) & 1) == 1)
                &&& !accepted ==> s.before == s.after
                &&& steps.dom().contains(t)
                &&& steps[t] == s
                &&& hist.contains_timestamp(t)
                &&& hist.contains_timestamp((t - 1) as nat)
                &&& hist.value((t - 1) as nat) == s.before
                &&& hist.value(t) == s.after
            },
        opens_invariants none
    {
        receipt.project();
        if accepted {
            let (reserved, pushed) = receipt.publication.unwrap();
            project_installation(pushed, &self.lifo, &padded_inner(self.head), idx, reserved, receipt.checked, returned);
            witnessed_push_views(pushed, &self.lifo, &padded_inner(self.head), idx, reserved, receipt.checked, returned);
            ThreadView::contains_trans(returned, receipt.checked, invoked);
            let step = receipt.step.unwrap();
            assert(step.first() < step.timestamp() <= step.timestamp());
            assert(step.steps()[step.timestamp()] == step.step());
        } else {
            if idx < self.slots() {
                let step = receipt.step.unwrap();
                assert(step.first() < step.timestamp() <= step.timestamp());
                assert(step.steps()[step.timestamp()] == step.step());
            } else {
                ThreadView::contains_refl(invoked);
            }
        }
    }

    /// Projects the public bitmap-log and physical-history fields of a pop receipt.
    pub proof fn project_popped(
        &self, result: Option<u32>, invoked: ThreadView, returned: ThreadView, receipt: FreeIndexPop,
    )
        requires self.popped(result, invoked, returned, receipt),
        ensures
            returned.contains(invoked),
            receipt.removed() == result,
            receipt.checked_out_before() == if result.is_some() { Some(false) } else { None },
            receipt.modification_timestamp().is_some() == result.is_some(),
            receipt.word_step().is_some() == result.is_some(),
            receipt.word_steps().is_some() == result.is_some(),
            receipt.word_history().is_some() == result.is_some(),
            result.is_some() ==> {
                let idx = result.unwrap();
                let t = receipt.modification_timestamp().unwrap();
                let s = receipt.word_step().unwrap();
                let steps = receipt.word_steps().unwrap();
                let hist = receipt.word_history().unwrap();
                &&& idx < self.slots()
                &&& receipt.word_location() == Some(self.bitmap_word_location(idx))
                &&& receipt.word_log_id() == Some(self.word_log_id(idx))
                &&& receipt.before_bits() == Some(s.before)
                &&& receipt.after_bits() == Some(s.after)
                &&& s.op == WordOp::Checkout
                &&& s.bit == (idx & 63)
                &&& s.valid()
                &&& ((s.before >> (idx & 63)) & 1) == 0
                &&& s.after == (s.before | (1u64 << (idx & 63)))
                &&& steps.dom().contains(t)
                &&& steps[t] == s
                &&& hist.contains_timestamp(t)
                &&& hist.contains_timestamp((t - 1) as nat)
                &&& hist.value((t - 1) as nat) == s.before
                &&& hist.value(t) == s.after
            },
        opens_invariants none
    {
        receipt.project();
        witnessed_pop_views(
            receipt.popped, &self.lifo, &padded_inner(self.head), result, receipt.custody,
            invoked, receipt.removed_at,
        );
        if result.is_some() {
            ThreadView::contains_trans(returned, receipt.removed_at, invoked);
            let step = receipt.step.unwrap();
            assert(step.first() < step.timestamp() <= step.timestamp());
            assert(step.steps()[step.timestamp()] == step.step());
        }
    }

    /// Physical history witness tying an intervening checkout to the later push's word history.
    pub open spec fn witnessed_intervening_checkout(
        &self, idx: u32, first: FreeIndexPush<'_>, second: FreeIndexPush<'_>, witness: InterveningCheckout,
    ) -> bool {
        &&& idx < self.slots()
        &&& first.word_history().is_some() && second.word_history().is_some()
        &&& first.word_steps().is_some() && second.word_steps().is_some()
        &&& first.modification_timestamp().is_some() && second.modification_timestamp().is_some()
        &&& witness.index() == idx
        &&& witness.location() == self.bitmap_word_location(idx)
        &&& witness.log_id() == self.word_log_id(idx)
        &&& witness.is_checkout_operation()
        &&& witness.sets_exact_bit()
        &&& witness.strictly_between(
            first.modification_timestamp().unwrap(),
            second.modification_timestamp().unwrap(),
        )
        &&& {
            let later = if first.modification_timestamp().unwrap() < second.modification_timestamp().unwrap() {
                second
            } else {
                first
            };
            let hist = later.word_history().unwrap();
            let steps = later.word_steps().unwrap();
            let k = witness.checkout_timestamp();
            &&& steps.dom().contains(k)
            &&& steps[k] == witness.checkout_step()
            &&& hist.contains_timestamp(k)
            &&& hist.contains_timestamp((k - 1) as nat)
            &&& hist.value((k - 1) as nat) == witness.before_bits()
            &&& hist.value(k) == witness.after_bits()
        }
    }

    /// Two distinct successful returns of the same index to one stack imply an intervening
    /// checkout of that exact index in bitmap modification order.
    #[verifier::spinoff_prover]
    pub proof fn intervening_checkout(
        &self, namespace: int, idx: u32,
        first_invoked: ThreadView, first_returned: ThreadView,
        second_invoked: ThreadView, second_returned: ThreadView,
        tracked first: &mut FreeIndexPush<'_>, tracked second: &FreeIndexPush<'_>,
    ) -> (witness: Ghost<InterveningCheckout>)
        requires
            self.wf(namespace),
            self.pushed(idx, true, first_invoked, first_returned, *old(first)),
            self.pushed(idx, true, second_invoked, second_returned, *second),
        ensures
            *final(first) == *old(first),
            old(first).modification_timestamp().is_some(),
            second.modification_timestamp().is_some(),
            old(first).modification_timestamp().unwrap() != second.modification_timestamp().unwrap(),
            witness@.index() == idx,
            witness@.location() == self.bitmap_word_location(idx),
            witness@.log_id() == self.word_log_id(idx),
            witness@.is_checkout_operation(),
            witness@.sets_exact_bit(),
            witness@.strictly_between(
                old(first).modification_timestamp().unwrap(),
                second.modification_timestamp().unwrap(),
            ),
            self.witnessed_intervening_checkout(idx, *old(first), *second, witness@),
        opens_invariants none
    {
        first.project();
        second.project();
        let w = bitmap::log::derive_intervening_checkout(
            idx, self.word_log_id(idx), self.bitmap_word_location(idx),
            first.step.tracked_borrow_mut(), second.step.tracked_borrow(),
        );
        let k = w.checkout_timestamp();
        if first.modification_timestamp().unwrap() < second.modification_timestamp().unwrap() {
            let later_step = second.step.unwrap();
            assert(later_step.first() < k <= later_step.timestamp());
            assert(later_step.steps()[k] == w.step);
        } else {
            let later_step = first.step.unwrap();
            assert(later_step.first() < k <= later_step.timestamp());
            assert(later_step.steps()[k] == w.step);
        }
        Ghost(w)
    }

    /// Whether no checkout of `idx` occurred on this stack's bitmap word strictly between
    /// `earlier` and `later` in bitmap modification order.
    pub open spec fn no_checkout_between(
        &self, idx: u32, earlier: FreeIndexPush<'_>, later: FreeIndexPush<'_>,
    ) -> bool {
        &&& earlier.modification_timestamp().is_some()
        &&& later.modification_timestamp().is_some()
        &&& later.word_steps().is_some()
        &&& earlier.modification_timestamp().unwrap() < later.modification_timestamp().unwrap()
        &&& forall|k: nat|
            earlier.modification_timestamp().unwrap() < k < later.modification_timestamp().unwrap() ==> {
                let s = #[trigger] later.word_steps().unwrap()[k];
                !(s.op == WordOp::Checkout && s.bit == (idx & 63))
            }
    }

    /// Without an intervening checkout of `idx`, a later in-range return must refuse it as a duplicate.
    pub proof fn no_checkout_refuses_duplicate(
        &self, namespace: int, idx: u32,
        first_invoked: ThreadView, first_returned: ThreadView,
        second_invoked: ThreadView, second_returned: ThreadView,
        second_accepted: bool,
        tracked first: &FreeIndexPush<'_>, tracked second: &FreeIndexPush<'_>,
    )
        requires
            self.wf(namespace),
            self.pushed(idx, true, first_invoked, first_returned, *first),
            self.pushed(idx, second_accepted, second_invoked, second_returned, *second),
            self.no_checkout_between(idx, *first, *second),
        ensures
            !second_accepted,
            second.checked_out() == Some(false),
            second.installed().is_none(),
            second.before_bits() == second.after_bits(),
        opens_invariants none
    {
        first.project();
        second.project();
        bitmap::log::no_checkout_means_duplicate(
            idx, self.word_log_id(idx), self.bitmap_word_location(idx),
            first.step.tracked_borrow(), second.step.tracked_borrow(),
        );
    }

    /// Two in-range pushes on the same bitmap word agree on every logged step up to the earlier timestamp.
    pub proof fn agree_push_steps(
        &self, idx1: u32, acc1: bool, in1: ThreadView, out1: ThreadView,
        idx2: u32, acc2: bool, in2: ThreadView, out2: ThreadView,
        tracked first: &FreeIndexPush<'_>, tracked second: &FreeIndexPush<'_>,
    )
        requires
            idx1 < self.slots(), idx2 < self.slots(), idx1 / 64 == idx2 / 64,
            self.pushed(idx1, acc1, in1, out1, *first),
            self.pushed(idx2, acc2, in2, out2, *second),
        ensures
            first.modification_timestamp().is_some(),
            second.modification_timestamp().is_some(),
            first.word_step().is_some(),
            second.word_step().is_some(),
            first.word_steps().is_some(),
            second.word_steps().is_some(),
            first.modification_timestamp().unwrap() <= second.modification_timestamp().unwrap() ==> {
                let t1 = first.modification_timestamp().unwrap();
                let s1 = first.word_steps().unwrap();
                let s2 = second.word_steps().unwrap();
                &&& s2.dom().contains(t1)
                &&& s2[t1] == first.word_step().unwrap()
                &&& forall|k: nat| #[trigger] s1.dom().contains(k) ==> s2.dom().contains(k) && s2[k] == s1[k]
            },
            second.modification_timestamp().unwrap() <= first.modification_timestamp().unwrap() ==> {
                let t2 = second.modification_timestamp().unwrap();
                let s1 = first.word_steps().unwrap();
                let s2 = second.word_steps().unwrap();
                &&& s1.dom().contains(t2)
                &&& s1[t2] == second.word_step().unwrap()
                &&& forall|k: nat| #[trigger] s2.dom().contains(k) ==> s1.dom().contains(k) && s1[k] == s2[k]
            },
        opens_invariants none
    {
        first.project();
        second.project();
        bitmap::log::agree_prefix_steps(first.step.tracked_borrow(), second.step.tracked_borrow());
    }

    /// A winning pop and an in-range push on the same bitmap word agree on every logged step up to the earlier timestamp.
    pub proof fn agree_pop_push_steps(
        &self, idx1: u32, in1: ThreadView, out1: ThreadView,
        idx2: u32, acc2: bool, in2: ThreadView, out2: ThreadView,
        tracked first: &FreeIndexPop, tracked second: &FreeIndexPush<'_>,
    )
        requires
            idx2 < self.slots(), idx1 / 64 == idx2 / 64,
            self.popped(Some(idx1), in1, out1, *first),
            self.pushed(idx2, acc2, in2, out2, *second),
        ensures
            first.modification_timestamp().is_some(),
            second.modification_timestamp().is_some(),
            first.word_step().is_some(),
            second.word_step().is_some(),
            first.word_steps().is_some(),
            second.word_steps().is_some(),
            first.modification_timestamp().unwrap() <= second.modification_timestamp().unwrap() ==> {
                let t1 = first.modification_timestamp().unwrap();
                let s1 = first.word_steps().unwrap();
                let s2 = second.word_steps().unwrap();
                &&& s2.dom().contains(t1)
                &&& s2[t1] == first.word_step().unwrap()
                &&& forall|k: nat| #[trigger] s1.dom().contains(k) ==> s2.dom().contains(k) && s2[k] == s1[k]
            },
            second.modification_timestamp().unwrap() <= first.modification_timestamp().unwrap() ==> {
                let t2 = second.modification_timestamp().unwrap();
                let s1 = first.word_steps().unwrap();
                let s2 = second.word_steps().unwrap();
                &&& s1.dom().contains(t2)
                &&& s1[t2] == second.word_step().unwrap()
                &&& forall|k: nat| #[trigger] s2.dom().contains(k) ==> s1.dom().contains(k) && s1[k] == s2[k]
            },
        opens_invariants none
    {
        first.project();
        second.project();
        bitmap::log::agree_prefix_steps(first.step.tracked_borrow(), second.step.tracked_borrow());
    }

    /// Two winning pops on the same bitmap word agree on every logged step up to the earlier timestamp.
    pub proof fn agree_pop_steps(
        &self, idx1: u32, in1: ThreadView, out1: ThreadView,
        idx2: u32, in2: ThreadView, out2: ThreadView,
        tracked first: &FreeIndexPop, tracked second: &FreeIndexPop,
    )
        requires
            idx1 / 64 == idx2 / 64,
            self.popped(Some(idx1), in1, out1, *first),
            self.popped(Some(idx2), in2, out2, *second),
        ensures
            first.modification_timestamp().is_some(),
            second.modification_timestamp().is_some(),
            first.word_step().is_some(),
            second.word_step().is_some(),
            first.word_steps().is_some(),
            second.word_steps().is_some(),
            first.modification_timestamp().unwrap() <= second.modification_timestamp().unwrap() ==> {
                let t1 = first.modification_timestamp().unwrap();
                let s1 = first.word_steps().unwrap();
                let s2 = second.word_steps().unwrap();
                &&& s2.dom().contains(t1)
                &&& s2[t1] == first.word_step().unwrap()
                &&& forall|k: nat| #[trigger] s1.dom().contains(k) ==> s2.dom().contains(k) && s2[k] == s1[k]
            },
            second.modification_timestamp().unwrap() <= first.modification_timestamp().unwrap() ==> {
                let t2 = second.modification_timestamp().unwrap();
                let s1 = first.word_steps().unwrap();
                let s2 = second.word_steps().unwrap();
                &&& s1.dom().contains(t2)
                &&& s1[t2] == second.word_step().unwrap()
                &&& forall|k: nat| #[trigger] s2.dom().contains(k) ==> s1.dom().contains(k) && s1[k] == s2[k]
            },
        opens_invariants none
    {
        first.project();
        second.project();
        bitmap::log::agree_prefix_steps(first.step.tracked_borrow(), second.step.tracked_borrow());
    }

    proof fn word_mutation_hb_order(
        loc: CellId,
        m1: WordMutation, enter1: ThreadView, exit1: ThreadView, res1: u64, ord1: Ordering,
        m2: WordMutation, enter2: ThreadView, exit2: ThreadView, res2: u64, ord2: Ordering,
    )
        requires
            m1.checks(loc, enter1, exit1, res1, ord1),
            m2.checks(loc, enter2, exit2, res2, ord2),
            ord1 == Ordering::AcqRel || ord1 == Ordering::Release,
            ord2 == Ordering::AcqRel || ord2 == Ordering::Release,
            enter2.contains(exit1),
        ensures
            m1.event.load_timestamp + 1 < m2.event.load_timestamp + 1,
    {
        let t1 = m1.event.load_timestamp + 1;
        let t2_load = m2.event.load_timestamp;
        assert(m1.after.get_timestamp(exit1).is_some());
        assert(t1 <= m1.after.get_timestamp(exit1).unwrap());
        m1.after.get_timestamp_monotonic(enter2, exit1);
        m1.after.get_timestamp_loc(m2.before, enter2);
        assert(m2.before.get_timestamp(enter2).is_some());
        assert(t1 <= m2.before.get_timestamp(enter2).unwrap());
        assert(m2.before.get_timestamp(enter2).unwrap() <= t2_load);
    }

    /// Happens-before between two in-range pushes on one bitmap word strictly orders their timestamps.
    pub proof fn push_before_push_timestamp(
        &self, idx1: u32, acc1: bool, in1: ThreadView, out1: ThreadView, ret1: FreeIndexPush<'_>,
        idx2: u32, acc2: bool, in2: ThreadView, out2: ThreadView, ret2: FreeIndexPush<'_>,
    )
        requires
            idx1 < self.slots(), idx2 < self.slots(), idx1 / 64 == idx2 / 64,
            self.pushed(idx1, acc1, in1, out1, ret1),
            self.pushed(idx2, acc2, in2, out2, ret2),
            in2.contains(out1),
        ensures
            ret1.modification_timestamp().is_some(),
            ret2.modification_timestamp().is_some(),
            ret1.modification_timestamp().unwrap() < ret2.modification_timestamp().unwrap(),
        opens_invariants none
    {
        ret1.project();
        ret2.project();
        if acc1 {
            let (reserved, pushed) = ret1.publication.unwrap();
            witnessed_push_views(pushed, &self.lifo, &padded_inner(self.head), idx1, reserved, ret1.checked, out1);
            ThreadView::contains_trans(in2, out1, ret1.checked);
        }
        let m1 = ret1.bitmap.unwrap();
        let m2 = ret2.bitmap.unwrap();
        Self::word_mutation_hb_order(
            self.bitmap_word_location(idx1),
            m1, in1, ret1.checked, m1.observed & !(1u64 << (idx1 & 63)), Ordering::AcqRel,
            m2, in2, ret2.checked, m2.observed & !(1u64 << (idx2 & 63)), Ordering::AcqRel,
        );
    }

    /// Happens-before from an in-range push to a winning pop on one bitmap word strictly orders their timestamps.
    pub proof fn push_before_pop_timestamp(
        &self, idx1: u32, acc1: bool, in1: ThreadView, out1: ThreadView, ret1: FreeIndexPush<'_>,
        idx2: u32, in2: ThreadView, out2: ThreadView, pop2: FreeIndexPop,
    )
        requires
            idx1 < self.slots(), idx1 / 64 == idx2 / 64,
            self.pushed(idx1, acc1, in1, out1, ret1),
            self.popped(Some(idx2), in2, out2, pop2),
            in2.contains(out1),
        ensures
            ret1.modification_timestamp().is_some(),
            pop2.modification_timestamp().is_some(),
            ret1.modification_timestamp().unwrap() < pop2.modification_timestamp().unwrap(),
        opens_invariants none
    {
        ret1.project();
        pop2.project();
        if acc1 {
            let (reserved, pushed) = ret1.publication.unwrap();
            witnessed_push_views(pushed, &self.lifo, &padded_inner(self.head), idx1, reserved, ret1.checked, out1);
            ThreadView::contains_trans(in2, out1, ret1.checked);
        }
        witnessed_pop_views(
            pop2.popped, &self.lifo, &padded_inner(self.head), Some(idx2), pop2.custody,
            in2, pop2.removed_at,
        );
        ThreadView::contains_trans(pop2.removed_at, in2, ret1.checked);
        let m1 = ret1.bitmap.unwrap();
        let m2 = pop2.bitmap.unwrap();
        Self::word_mutation_hb_order(
            self.bitmap_word_location(idx1),
            m1, in1, ret1.checked, m1.observed & !(1u64 << (idx1 & 63)), Ordering::AcqRel,
            m2, pop2.removed_at, out2, m2.observed | (1u64 << (idx2 & 63)), Ordering::Release,
        );
    }

    /// Happens-before from a winning pop to an in-range push on one bitmap word strictly orders their timestamps.
    pub proof fn pop_before_push_timestamp(
        &self, idx1: u32, in1: ThreadView, out1: ThreadView, pop1: FreeIndexPop,
        idx2: u32, acc2: bool, in2: ThreadView, out2: ThreadView, ret2: FreeIndexPush<'_>,
    )
        requires
            idx2 < self.slots(), idx1 / 64 == idx2 / 64,
            self.popped(Some(idx1), in1, out1, pop1),
            self.pushed(idx2, acc2, in2, out2, ret2),
            in2.contains(out1),
        ensures
            pop1.modification_timestamp().is_some(),
            ret2.modification_timestamp().is_some(),
            pop1.modification_timestamp().unwrap() < ret2.modification_timestamp().unwrap(),
        opens_invariants none
    {
        pop1.project();
        ret2.project();
        let m1 = pop1.bitmap.unwrap();
        let m2 = ret2.bitmap.unwrap();
        Self::word_mutation_hb_order(
            self.bitmap_word_location(idx1),
            m1, pop1.removed_at, out1, m1.observed | (1u64 << (idx1 & 63)), Ordering::Release,
            m2, in2, ret2.checked, m2.observed & !(1u64 << (idx2 & 63)), Ordering::AcqRel,
        );
    }

    /// Happens-before between two winning pops on one bitmap word strictly orders their timestamps.
    pub proof fn pop_before_pop_timestamp(
        &self, idx1: u32, in1: ThreadView, out1: ThreadView, pop1: FreeIndexPop,
        idx2: u32, in2: ThreadView, out2: ThreadView, pop2: FreeIndexPop,
    )
        requires
            idx1 / 64 == idx2 / 64,
            self.popped(Some(idx1), in1, out1, pop1),
            self.popped(Some(idx2), in2, out2, pop2),
            in2.contains(out1),
        ensures
            pop1.modification_timestamp().is_some(),
            pop2.modification_timestamp().is_some(),
            pop1.modification_timestamp().unwrap() < pop2.modification_timestamp().unwrap(),
        opens_invariants none
    {
        pop1.project();
        pop2.project();
        witnessed_pop_views(
            pop2.popped, &self.lifo, &padded_inner(self.head), Some(idx2), pop2.custody,
            in2, pop2.removed_at,
        );
        ThreadView::contains_trans(pop2.removed_at, in2, out1);
        let m1 = pop1.bitmap.unwrap();
        let m2 = pop2.bitmap.unwrap();
        Self::word_mutation_hb_order(
            self.bitmap_word_location(idx1),
            m1, pop1.removed_at, out1, m1.observed | (1u64 << (idx1 & 63)), Ordering::Release,
            m2, pop2.removed_at, out2, m2.observed | (1u64 << (idx2 & 63)), Ordering::Release,
        );
    }

    /// Two distinct successful pops updating the same bitmap word have distinct timestamps.
    pub proof fn distinct_checkouts(
        &self, namespace: int, idx1: u32, idx2: u32,
        first_invoked: ThreadView, first_returned: ThreadView,
        second_invoked: ThreadView, second_returned: ThreadView,
        tracked first: &mut FreeIndexPop, tracked second: &FreeIndexPop,
    )
        requires
            self.wf(namespace),
            idx1 / 64 == idx2 / 64,
            self.popped(Some(idx1), first_invoked, first_returned, *old(first)),
            self.popped(Some(idx2), second_invoked, second_returned, *second),
        ensures
            *final(first) == *old(first),
            old(first).modification_timestamp().is_some(),
            second.modification_timestamp().is_some(),
            old(first).modification_timestamp().unwrap() != second.modification_timestamp().unwrap(),
        opens_invariants none
    {
        first.project();
        second.project();
        first.distinct_checkouts(second);
    }

    /// Largest logical index count supported by the stack.
    pub const MAX_CAPACITY: u32 = EMPTY_INDEX - 1;

    pub closed spec fn slots(&self) -> u32 {
        self.in_use.capacity
    }

    /// The head and bitmap refer to the same allocated links and invariant namespaces.
    pub closed spec fn wf(&self, namespace: int) -> bool {
        let namespaces = constructor_namespaces(namespace);
        let head = padded_inner(self.head);
        &&& self.slots() <= Self::MAX_CAPACITY
        &&& self.lifo.capacity() == self.slots()
        &&& self.lifo.attachment().is_none()
        &&& self.lifo.slot_actor_capacity() == self.slots()
        &&& head.actor_ordinal() == 0
        &&& head.uses(&self.lifo, namespaces.links)
        &&& head.cohort_namespace() == namespaces.head.0
        &&& self.lifo.debt_namespace() == namespaces.debt
        &&& head.links() == self.link_directory()
        &&& self.in_use.wf(namespaces.bitmap, self.link_directory(), self.slot_actor_id())
    }

    /// The stack's storage can be used for a cohort record operation.
    pub closed spec fn record_operations_ready(&self, startup: FreeIndexStackInitial) -> bool {
        let head = padded_inner(self.head);
        &&& head.record_operations_ready(&self.lifo, startup.lifo)
        &&& head.census_ready(&self.lifo, startup.actor_census)
        &&& self.in_use.registers_handles(startup.handles)
    }

    /// The physical selector and its history identify this stack.
    pub closed spec fn identity(&self) -> (CellId, InstanceId) {
        padded_inner(self.head).selector_identity()
    }

    /// The physical count observed when the selector uses the cohort.
    pub closed spec fn cohort_location(&self) -> CellId {
        padded_inner(self.head).cohort_location()
    }

    pub closed spec fn completed_pop(&self, result: Option<u32>, receipt: FreeIndexPop) -> bool {
        &&& receipt.done.instance_id() == self.slot_actor_id()
        &&& receipt.done.value().operation == Operation::IndexPop
        &&& receipt.done.value().banked
        &&& receipt.done.value().result.is_some()
        &&& receipt.done.value().result.unwrap().0 == if result.is_some() { 1nat } else { 0nat }
    }

    pub closed spec fn completed_push(&self, idx: u32, accepted: bool, receipt: FreeIndexPush) -> bool {
        &&& receipt.done.instance_id() == self.slot_actor_id()
        &&& receipt.done.value().operation == Operation::IndexPush(idx)
        &&& receipt.done.value().banked == accepted
        &&& receipt.done.value().result.is_some()
        &&& receipt.done.value().result.unwrap().0 == if accepted { 1nat } else { 0nat }
    }

    /// A fixed upper bound on initialization credits for this catalog.
    pub closed spec fn startup_limit(&self) -> nat {
        self.lifo.slot_head_count() * (self.lifo.slot_actor_capacity() as nat)
    }

    /// Read the catalog now. Other callers may have advanced it since
    /// a particular result was returned.
    pub proof fn transfer_counts(tracked &self) -> (counts: TransferCounts)
        ensures counts.bounded(), counts.startup <= self.startup_limit(),
    {
        self.lifo.slot_actor_catalog().census()
    }

    pub(super) proof fn begin_return(
        tracked &self, idx: u32, namespace: int, tracked access: &FreeIndexAccess,
        tracked start: &FreeIndexStackInitial, entered: ThreadView,
    ) -> (tracked opened: InvocationRight)
        requires self.push_ready(namespace, *start, entered), access.valid(), access.id() == start.access_id(),
        ensures opened.instance_id() == self.slot_actor_id(),
            opened.value().result.is_none(), !opened.value().banked,
            opened.value().operation == Operation::IndexPush(idx),
    {
        self.lifo.slot_actor_catalog().public_call(Operation::IndexPush(idx))
    }

    pub(super) proof fn during_return(
        tracked &self, tracked pending: &InvocationRight, idx: u32, accepted: bool, tracked receipt: &FreeIndexPush<'_>,
    ) -> (counts: TransferCounts)
        requires
            pending.instance_id() == self.slot_actor_id(), pending.value().result.is_none(),
            self.completed_push(idx, accepted, *receipt),
        ensures counts.bounded(), counts.unfinished > 0, counts.returned > 0,
            counts.startup <= self.startup_limit(),
            pending.key() != receipt.done.key(), receipt.done.value().banked == accepted,
    {
        pending.while_active(self.lifo.slot_actor_catalog(), &receipt.done)
    }

    /// The actor catalog allocated for this stack.
    pub closed spec fn slot_actor_id(&self) -> InstanceId {
        self.lifo.slot_actor_id()
    }

    pub(super) closed spec fn link_directory(&self) -> LinkDirectory {
        self.lifo.link_directory()
    }

    /// The physical bitmap word location backing `idx`.
    pub closed spec fn bitmap_word_location(&self, idx: u32) -> CellId {
        self.in_use.word_location(idx)
    }

    /// The per-word modification log identity backing `idx`.
    pub closed spec fn word_log_id(&self, idx: u32) -> InstanceId {
        self.in_use.word_log_id(idx)
    }

    pub(super) open spec fn witnessed_checkout(
        &self, idx: u32, entered: ThreadView, returned: ThreadView, mutation: WordMutation,
    ) -> bool {
        let bit = idx & 63;
        &&& idx < self.slots()
        &&& mutation.bit == bit
        &&& !set_bit(mutation.observed, bit)
        &&& mutation.checks(self.bitmap_word_location(idx), entered, returned,
            mutation.observed | (1u64 << bit), Ordering::Release)
    }

    pub(super) open spec fn witnessed_return(
        &self, idx: u32, accepted: bool, entered: ThreadView, returned: ThreadView, event: Option<WordMutation>,
    ) -> bool {
        if idx >= self.slots() {
            !accepted && event.is_none() && returned == entered
        } else {
            let mutation = event.unwrap();
            let bit = idx & 63;
            &&& event.is_some()
            &&& mutation.bit == bit
            &&& accepted == set_bit(mutation.observed, bit)
            &&& mutation.checks(self.bitmap_word_location(idx), entered, returned,
                mutation.observed & !(1u64 << bit), Ordering::AcqRel)
            &&& !accepted ==> mutation.observed & !(1u64 << bit) == mutation.observed
        }
    }

    /// Returns the fixed capacity of the stack.
    #[inline]
    pub fn capacity(&self) -> (capacity: u32)
        ensures capacity == self.slots(),
    {
        self.in_use.capacity
    }

    /// Whether the request passes the checks before linked storage construction.
    pub closed spec fn requests_storage(capacity: u32) -> bool {
        &&& capacity <= Self::MAX_CAPACITY
        &&& capacity <= usize::MAX
        &&& word_count(capacity as nat) * size_of::<Word>() as nat <= isize::MAX as nat
    }

    pub closed spec fn construction_result(
        result: Result<Self, FreeIndexStackCapacityError>, capacity: u32, full: bool, namespace: int,
        initial_view: ThreadView, state: (ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>, Option<FreeIndexAccess>),
    ) -> bool {
        &&& state.0@.contains(initial_view)
        &&& state.1.is_some() == result.is_ok()
        &&& state.3.is_some() == result.is_ok()
        &&& result.is_ok() ==> state.3.unwrap().starts(state.1.unwrap().access_id(), capacity, full)
        &&& state.2@ == Self::requests_storage(capacity)
        &&& match result {
            Ok(stack) => capacity <= Self::MAX_CAPACITY && stack.initialized(capacity, full, namespace, state.0@, state.1.unwrap()),
            Err(error) => error.requested == capacity,
        }
    }

    pub closed spec fn actor_startup(
        &self, namespace: int, full: bool, startup: FreeIndexStackInitial, view: ThreadView,
    ) -> bool {
        &&& self.lifo.capacity() == self.slots()
        &&& !self.lifo.has_initial_slot_actors(startup.lifo)
        &&& startup.keeps_initial_slot_actors() == full
        &&& padded_inner(self.head).actor_ordinal() == 0
        &&& startup.initial_actors.bound(self.slot_actor_id(), 0, startup.identity.1,
            if full { self.slots() as nat } else { 0nat })
        &&& startup.initial_actors.members() == if full { Set::<nat>::range(0, self.slots() as nat) } else { Set::<nat>::empty() }
        &&& startup.head_rosters.catalog() == self.slot_actor_id()
        &&& startup.head_rosters.unbound() && startup.head_rosters.pending().is_empty()
        &&& startup.actor_census.constant() == (self.slot_actor_id(), self.slots())
        &&& startup.actor_census.namespace() == constructor_namespaces(namespace).actor_census
        &&& forall|idx: nat| #[trigger] startup.bitmap_owners.dom().contains(idx) <==> !full && idx < self.slots()
        &&& forall|idx: nat| #[trigger] startup.bitmap_owners.dom().contains(idx) ==> {
            &&& startup.bitmap_owners[idx].0 == startup.owners[idx]
            &&& startup.bitmap_owners[idx].1.key() == idx
        }
        &&& self.in_use.wf(constructor_namespaces(namespace).bitmap, self.link_directory(), self.slot_actor_id())
        &&& self.in_use.initialized(constructor_namespaces(namespace).bitmap, self.link_directory(),
            self.slot_actor_id(), full, startup.bitmap_owners, view)
    }

    pub(in crate::pool) proof fn project_full_actor_startup(
        &self, namespace: int, startup: FreeIndexStackInitial, view: ThreadView,
    )
        requires self.actor_startup(namespace, true, startup, view),
        ensures
            startup.initial_actors.bound(self.slot_actor_id(), 0, startup.identity().1, self.slots() as nat),
            startup.initial_actors.members() == Set::<nat>::range(0, self.slots() as nat),
            startup.head_rosters.unbound() && startup.head_rosters.pending().is_empty(),
            startup.head_rosters.catalog() == self.slot_actor_id(),
    {
        startup.project_receipt();
    }

    pub(in crate::pool) closed spec fn initial_slot_custody(&self, idx: u32) -> Option<SlotCustody> {
        let word = self.in_use.words@[(idx / 64) as int];
        let bit = idx & 63;
        if idx < self.slots() && word.initial().owners.dom().contains(bit) {
            Some(word.initial().owners[bit])
        } else {
            None
        }
    }

    pub(in crate::pool) proof fn project_initial_bitmap_slot(
        &self, namespace: int, full: bool, startup: FreeIndexStackInitial, view: ThreadView, idx: u32,
    )
        requires self.actor_startup(namespace, full, startup, view), idx < self.slots(),
        ensures
            self.initial_slot_custody(idx).is_some() == !full,
            !full ==> {
                let owner = self.initial_slot_custody(idx).unwrap();
                &&& owner == startup.bitmap_owners[idx as nat]
                &&& owner.0 == startup.owners[idx as nat]
                &&& owner.1.key() == idx
                &&& outside(owner, self.link_directory(), self.slot_actor_id(), idx as nat, view)
            },
    {
        let index = (idx as usize) >> 6;
        let bit = idx & 63;
        bitmap::word_for_index(self.slots() as nat, idx, index, bit);
        let word = self.in_use.words@[index as int];
        assert(word.initial().owners.dom().contains(bit) == !full);
        if !full {
            bitmap::carry_link(self.link_directory(), idx as nat, word.initial().owners[bit].0,
                word.initial().view, view);
        }
    }

    spec fn initialized(
        &self, capacity: u32, full: bool, namespace: int, view: ThreadView, startup: FreeIndexStackInitial,
    ) -> bool {
        let namespaces = constructor_namespaces(namespace);
        let head = padded_inner(self.head);

        &&& self.in_use.capacity == capacity
        &&& self.wf(namespace)
        &&& self.identity() == startup.identity()
        &&& BankedLifo::storage_fits(capacity)
        &&& self.lifo.storage_ready(startup.lifo)
        &&& self.record_operations_ready(startup)
        &&& self.push_ready(namespace, startup, view)
        &&& self.actor_startup(namespace, full, startup, view)
        &&& word_count(capacity as nat) * size_of::<Word>() as nat <= isize::MAX as nat
        &&& view.contains(startup.headed)
        &&& startup.headed.contains(startup.allocated)
        &&& head.started(&self.lifo, startup.headed, startup.owners,
            namespaces.links, namespaces.head, namespaces.inline_epoch, full)
    }
}

} // verus!

#[verus_verify]
impl FreeIndexStack {
    /// Creates a stack containing indices `0..capacity` in ascending order (`0` pops first).
    ///
    /// A `capacity` of `0` succeeds with an empty stack.
    ///
    /// # Errors
    ///
    /// Returns [`FreeIndexStackCapacityError`] if the capacity exceeds the logical limit or
    /// the required storage cannot be reserved.
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<ViewSeen>
            -> publication: Tracked<(ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>, Option<FreeIndexAccess>)>
        ensures
            Self::construction_result(result, capacity, true, namespace, view@, publication@),
            result.is_ok() ==> publication@.3.unwrap().starts(publication@.1.unwrap().access_id(), capacity, true),
            publication@.0@.contains(view@),
            publication@.1.is_some() == result.is_ok(),
            publication@.3.is_some() == result.is_ok(),
            result.is_ok() ==> {
                &&& result.unwrap().slots() == capacity && result.unwrap().wf(namespace)
                &&& result.unwrap().identity() == publication@.1.unwrap().identity()
                &&& result.unwrap().record_operations_ready(publication@.1.unwrap())
                &&& result.unwrap().push_ready(namespace, publication@.1.unwrap(), publication@.0@)
                &&& publication@.1.unwrap().keeps_initial_slot_actors() == true
                &&& result.unwrap().actor_startup(namespace, true, publication@.1.unwrap(), publication@.0@)
            },
            result.is_err() ==> result.unwrap_err().requested == capacity,
            capacity > Self::MAX_CAPACITY ==> result.is_err() && !publication@.2@,
            capacity == 0 ==> publication@.2@,
            publication@.2@ == Self::requests_storage(capacity),
    )]
    pub fn new_full(capacity: u32) -> Result<Self, FreeIndexStackCapacityError> {
        proof_decl! { let tracked state; }
        let result = {
            proof_with! { Ghost(namespace), Tracked(view) => Tracked(state) }
            Self::new(capacity, true)
        };
        proof_with! { |= Tracked(state) }
        result
    }

    /// Creates an empty stack with all indices `0..capacity` marked checked out so callers may
    /// [`push`](Self::push) each index as it becomes free.
    ///
    /// A `capacity` of `0` succeeds with an empty stack.
    ///
    /// # Errors
    ///
    /// Returns [`FreeIndexStackCapacityError`] if the capacity exceeds the logical limit or
    /// the required storage cannot be reserved.
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<ViewSeen>
            -> publication: Tracked<(ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>, Option<FreeIndexAccess>)>
        ensures
            Self::construction_result(result, capacity, false, namespace, view@, publication@),
            result.is_ok() ==> publication@.3.unwrap().starts(publication@.1.unwrap().access_id(), capacity, false),
            publication@.0@.contains(view@),
            publication@.1.is_some() == result.is_ok(),
            publication@.3.is_some() == result.is_ok(),
            result.is_ok() ==> {
                &&& result.unwrap().slots() == capacity && result.unwrap().wf(namespace)
                &&& result.unwrap().identity() == publication@.1.unwrap().identity()
                &&& result.unwrap().record_operations_ready(publication@.1.unwrap())
                &&& result.unwrap().push_ready(namespace, publication@.1.unwrap(), publication@.0@)
                &&& publication@.1.unwrap().keeps_initial_slot_actors() == false
                &&& result.unwrap().actor_startup(namespace, false, publication@.1.unwrap(), publication@.0@)
            },
            result.is_err() ==> result.unwrap_err().requested == capacity,
            capacity > Self::MAX_CAPACITY ==> result.is_err() && !publication@.2@,
            capacity == 0 ==> publication@.2@,
            publication@.2@ == Self::requests_storage(capacity),
    )]
    pub fn new_empty(capacity: u32) -> Result<Self, FreeIndexStackCapacityError> {
        proof_decl! { let tracked state; }
        let result = {
            proof_with! { Ghost(namespace), Tracked(view) => Tracked(state) }
            Self::new(capacity, false)
        };
        proof_with! { |= Tracked(state) }
        result
    }

    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<ViewSeen>
            -> publication: Tracked<(ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>, Option<FreeIndexAccess>)>
        ensures Self::construction_result(result, capacity, full, namespace, view@, publication@),
            capacity == 0 ==> publication@.2@,
    )]
    fn new(capacity: u32, full: bool) -> Result<Self, FreeIndexStackCapacityError> {
        proof! {
            assert(word_count(0) == 0);
            assert(Self::requests_storage(0));
        }
        let rejected = FreeIndexStackCapacityError {
            requested: capacity,
        };
        if capacity > Self::MAX_CAPACITY {
            return {
                proof_with! { |= Tracked((view, None, Ghost(false), None)) }
                Err(rejected)
            };
        }
        proof_decl! { let tracked publication; }
        let stack = {
            proof_with! { Ghost(namespace), Tracked(view) => Tracked(publication) }
            Self::allocate(capacity, full)
        };
        let reject = verus_exec_expr! {
            |_: StorageError| -> (error: FreeIndexStackCapacityError)
                ensures error == rejected,
            { rejected }
        };
        proof_with! { |= Tracked(publication) }
        stack.map_err(reject)
    }

    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<ViewSeen>
            -> publication: Tracked<(ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>, Option<FreeIndexAccess>)>
        requires capacity <= Self::MAX_CAPACITY,
        ensures publication@.0@.contains(view@),
            publication@.1.is_some() == result.is_ok(),
            publication@.3.is_some() == result.is_ok(),
            publication@.2@ == Self::requests_storage(capacity),
            result.is_ok() ==> result.unwrap().initialized(capacity, full, namespace, publication@.0@, publication@.1.unwrap()),
            result.is_ok() ==> publication@.3.unwrap().starts(publication@.1.unwrap().access_id(), capacity, full),
    )]
    #[allow(
        clippy::question_mark,
        reason = "construction failures return the proof view"
    )]
    fn allocate(capacity: u32, full: bool) -> Result<Self, StorageError> {
        let len = match usize::try_from(capacity) {
            Ok(len) => len,
            Err(_) => {
                return {
                    proof_with! { |= Tracked((view, None, Ghost(false), None)) }
                    Err(StorageError)
                };
            }
        };
        let words = words_for(len);
        if !BankedLifo::array_fits::<Word>(words) {
            return {
                proof_with! { |= Tracked((view, None, Ghost(false), None)) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let ghost ns = constructor_namespaces(namespace);
            let tracked built;
        }
        let lifo = {
            proof_with! { Ghost(ns.records), Ghost(ns.epochs), Ghost(ns.links), Ghost(ns.debt), Ghost(1nat), Ghost(None), Tracked(view) => Tracked(built) }
            BankedLifo::new(capacity, full)
        };
        proof_decl! { let ghost storage_requested = true; }
        if lifo.is_err() {
            return {
                proof_decl! { let tracked failed = (built.0, None::<FreeIndexStackInitial>, Ghost(storage_requested), None::<FreeIndexAccess>); }
                proof_with! { |= Tracked(failed) }
                Err(StorageError)
            };
        }
        let lifo = lifo.unwrap();
        proof_decl! {
            let tracked (lifo_view, startup) = built;
            let tracked startup = startup.tracked_unwrap();
            let ghost original = startup.owners();
            let ghost allocated = lifo_view@;
            let ghost directory = lifo.link_directory();
            let tracked (owners, mut ready) = lifo.split_initial(
                startup, allocated, ns.records, ns.epochs, ns.links, capacity, full,
            );
            let tracked permits = lifo.take_slot_actors(&mut ready);
            let tracked (head_actors, bitmap_actors) = if full { (Some(permits), None) } else { (None, Some(permits)) };
            let tracked mut rosters = lifo.take_head_startup(&mut ready);
            let ghost catalog = lifo.slot_actor_id();
            let tracked headed;
        }
        let head = {
            proof_with! {
                Ghost(ns.links), Ghost(ns.head), Ghost(ns.inline_epoch), Tracked(owners),
                Tracked(lifo_view), Ghost(0nat), Tracked(&mut rosters), Tracked(head_actors) => Tracked(headed)
            }
            lifo.head(full)
        };
        let head = CachePadded::new(head);
        proof_decl! {
            let ghost head_view = headed.1@;
            range_set_properties(0nat, 1nat);
            assert(rosters.pending() =~= Set::<nat>::empty());
            assert(headed.2@.bound(catalog, 0, padded_inner(head).selector_identity().1,
                if full { capacity as nat } else { 0nat }));
            if !full {
                range_set_properties(0nat, capacity as nat);
                assert(headed.0.dom() =~= Set::<nat>::range(0, capacity as nat));
            }
            let tracked bitmap_owners = if full {
                Map::tracked_empty()
            } else {
                bitmap::join_initial_owners(headed.0, bitmap_actors.tracked_unwrap(), catalog)
            };
            let ghost installed = bitmap_owners;
            assert(bitmap::pending_owners(installed, installed, directory, catalog, 0, len as nat, full, head_view));
            let tracked initialized;
        }
        let in_use = {
            proof_with! { Ghost(ns.bitmap), Ghost(directory), Ghost(catalog), Tracked(bitmap_owners), Tracked(headed.1) => Tracked(initialized) }
            Bitmap::allocate(capacity, len, words, full)
        };
        proof_decl! { let tracked (initialized, rights) = initialized; }
        if in_use.is_err() {
            return {
                proof_with! { |= Tracked((initialized, None, Ghost(storage_requested), None)) }
                Err(StorageError)
            };
        }
        let in_use = in_use.unwrap();
        proof_decl! {
            let tracked (bitmap_instance, bitmap_private, handles) = rights.tracked_unwrap();
            let ghost head_rosters = rosters;
            let tracked (actor_census, roster_access) = lifo.activate_actor_census_with_access(rosters, ns.actor_census);
            let tracked access = FreeIndexAccess::start(bitmap_instance, bitmap_private, roster_access, capacity, full);
            let tracked startup = FreeIndexStackInitial {
                lifo: ready, owners: original, allocated, headed: head_view, handles,
                identity: padded_inner(head).selector_identity(), bitmap: access.bitmap_id(),
                initial_actors: headed.2@, full, head_rosters, actor_census, bitmap_owners: installed,
            };
            startup.project_receipt();
            padded_inner(head).project_started_cohort_namespace(&lifo, head_view, original, ns.links, ns.head, ns.inline_epoch, full);
            let ghost stack = Self { head, lifo, in_use };
            assert(startup.head_rosters.catalog() == lifo.slot_actor_id());
            assert(startup.head_rosters.pending().is_empty());
            assert(startup.initial_actors.bound(lifo.slot_actor_id(), 0, startup.identity.1,
                if full { capacity as nat } else { 0nat }));
            assert(padded_inner(head).record_operations_ready(&lifo, startup.lifo));
            assert(padded_inner(head).census_ready(&lifo, startup.actor_census));
            assert(stack.record_operations_ready(startup));
            assert(stack.actor_startup(namespace, full, startup, initialized@));
            assert(stack.initialized(capacity, full, namespace, initialized@, startup));
            let tracked publication = (initialized, Some(startup), Ghost(storage_requested), Some(access));
        }
        proof_with! { |= Tracked(publication) }
        Ok(Self { head, lifo, in_use })
    }
}

verus! {

pub(super) type WordInvariant = ObjectiveInvariant<FreeIndexBitmapKey, FreeIndexBitmapState, WordPred>;

pub(super) struct WordPred;

impl InvariantPredicate<FreeIndexBitmapKey, FreeIndexBitmapState> for WordPred {
    closed spec fn inv(key: FreeIndexBitmapKey, state: FreeIndexBitmapState) -> bool {
        let (point, ((owners, rights), (log_inst, log))) = state;
        let last = last_of(point, key.1);
        &&& point.loc() == key.0
        &&& owners.instance_id() == key.5
        &&& rights.instance_id() == key.6.access && rights.key() == key.2
        &&& rights.value() == point.hist().value(last)
        &&& log_inst.id() == key.6.log
        &&& log_inst.loc() == key.0
        &&& log_inst.first() == key.1
        &&& log_inst.initial() == key.6.bits
        &&& log.instance_id() == key.6.log
        &&& log.value().0 == last
        &&& log.value().1 == point.hist().value(last)
        &&& forall|k: nat| key.1 < k <= last ==> {
            let step = #[trigger] log.value().2[k];
            &&& point.hist().value(k) == step.after
            &&& point.hist().value((k - 1) as nat) == step.before
        }
        &&& contiguous(point.hist(), key.1, last)
        &&& point.hist().get(key.1) == Some((key.6.bits, key.6.view))
        &&& (last == key.1 ==> owners.value() == key.6.owners)
        &&& matches_word(owners.value(), key.4, key.7, key.2, key.3, point.hist().value(last),
                point.hist().thread_view(last))
    }
}

struct Word {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "the bitmap invariant is used only in proofs")]
    invariant: Tracked<FreeIndexBitmapHandle<WordInvariant>>,
    #[allow(dead_code, reason = "the link custody is used only in proofs")]
    owners: Tracked<FreeIndexBitmapInstance>,
}

impl Word {
    closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    closed spec fn log_id(&self) -> InstanceId {
        self.initial().log
    }

    closed spec fn initial(&self) -> WordInitialization {
        self.invariant@@.constant().6
    }

    closed spec fn initialized(&self, full: bool) -> bool {
        let receipt = self.initial();
        &&& receipt.full == full
        &&& receipt.first == self.invariant@@.constant().1
        &&& receipt.point.loc() == self.loc()
        &&& receipt.point.hist().is_singleton(self.invariant@@.constant().1, (receipt.bits, receipt.view))
        &&& receipt.bits == initial_value(self.width(), full)
        &&& initial_owners(receipt.owners, self.directory(), self.catalog(), self.word(), self.width(), full, receipt.view)
    }

    closed spec fn word(&self) -> nat {
        self.invariant@@.constant().2
    }

    closed spec fn width(&self) -> u32 {
        self.invariant@@.constant().3
    }

    closed spec fn directory(&self) -> LinkDirectory {
        self.invariant@@.constant().4
    }

    closed spec fn catalog(&self) -> InstanceId {
        self.invariant@@.constant().7
    }

    closed spec fn namespace(&self) -> int {
        self.invariant@@.namespace()
    }

    closed spec fn wf(&self) -> bool {
        &&& self.invariant@@.constant().0 == self.loc()
        &&& self.invariant@@.constant().5 == self.owners@.id()
        &&& self.invariant@@.constant().6.first == self.invariant@@.constant().1
    }
}

impl Word {
    fn new(
        width: usize, full: bool, Ghost(namespace): Ghost<int>, Ghost(word): Ghost<nat>,
        Ghost(directory_and_catalog): Ghost<(LinkDirectory, FreeIndexBitmapCatalog)>,
        Tracked(owners): Tracked<Owners>, Tracked(view): Tracked<ViewSeen>,
    ) -> ((result, initialized): (Self, Tracked<ViewSeen>))
        requires 0 < width <= 64,
            owners.1.key() == word, owners.1.value() == initial_value(width as u32, full),
            initial_owners(owners.0, directory_and_catalog.0, directory_and_catalog.1, word, width as u32, full, view@),
        ensures result.wf(), result.namespace() == namespace, result.word() == word,
            result.width() == width, result.directory() == directory_and_catalog.0,
            result.catalog() == directory_and_catalog.1,
            result.initialized(full), result.initial().owners == owners.0, result.initial().access == owners.1.instance_id(),
            result.initial().view == initialized@@, initialized@@.contains(view@),
    {
        let tracked (owners, rights) = owners;
        let ghost (directory, catalog) = directory_and_catalog;
        let bits = if full { 0 } else { u64::MAX >> (64 - width) };
        let (atomic, Tracked(point), Tracked(initial_view), Ghost(first)) =
            PAtomicWeakU64::new_incl(bits, Tracked(view));
        let tracked (Tracked(storage), Tracked(resident)) =
            bitmap_owners::Instance::initialize(owners, owners);
        let tracked (Tracked(log_inst), Tracked(log_latest), Tracked(_tickets), Tracked(_prefixes)) =
            bitmap::log::bitmap_log::Instance::initialize(atomic.loc(), first, bits);
        let ghost initialization = WordInitialization {
            point, first, bits, view: initial_view@, owners, full, access: rights.instance_id(), log: log_inst.id(),
        };
        let ghost key = (atomic.loc(), first, word, width as u32, directory, storage.id(), initialization, catalog);
        proof {
            assert(contiguous(point.hist(), first, first));
            last_is_unique(point, first, first);
            initial_bits(bits, width as u32, full);
            carry_word(owners, directory, catalog, word, width as u32, view@, initial_view@);
            assert(matches_word(owners, directory, catalog, word, width as u32, bits, initial_view@));
        }
        let tracked invariant = WordInvariant::new(key, (point, ((resident, rights), (log_inst, log_latest))), namespace);
        let tracked shared = FreeIndexBitmapHandle::new(invariant);
        (Self { atomic, invariant: Tracked(shared), owners: Tracked(storage) }, Tracked(initial_view))
    }
}

} // verus!

#[verus_verify]
impl Word {
    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(owner): Tracked<SlotCustody>,
            Tracked(catalog): Tracked<&SlotActorCatalog>, Tracked(access): Tracked<&mut FreeIndexAccess>
            -> result: Tracked<(bitmap::log::BitmapStep, Ghost<WordMutation>)>
        requires self.wf(), bit < self.width() <= 64,
            old(access).bitmap_valid(), old(access).bitmap_id() == self.initial().access,
            catalog.id() == self.catalog(), index(self.word(), bit) < catalog.capacity(),
            slot_custody(owner, self.directory(), self.catalog(), index(self.word(), bit),
                ActorPhase::Returning(index(self.word(), bit) as u32), old(view)@),
            owner.0.payload.is_none(),
        ensures
            final(view)@.contains(old(view)@),
            old(access).advanced(*final(access), self.word(), result@.1@.observed, result@.1@.observed | (1u64 << bit)),
            result@.1@.bit == bit,
            !set_bit(result@.1@.observed, bit),
            owns_write(self.directory(), index(self.word(), bit), owner.0, result@.1@.event.store_message_view),
            result@.1@.checks(self.loc(), old(view)@, final(view)@,
                result@.1@.observed | (1u64 << bit), Ordering::Release),
            result@.0.valid(self.log_id(), self.loc(), bitmap::log::WordOp::Checkout, bit,
                result@.1@.observed, result@.1@.observed | (1u64 << bit), result@.1@.event.load_timestamp + 1),
            result@.0.matches_history(result@.1@.after.hist()),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the physical update to the unit return"
    )]
    fn checkout(&self, bit: u32) {
        let mask = 1u64 << bit;
        proof_decl! { let ghost mutation; let tracked logged; }
        verus_exec_expr! {{
            open_atomic_invariant!(self.invariant.borrow().borrow().inner() => state => {
                let tracked (mut point, ((mut owners, rights), (log_inst, mut log))) = state;
                let ghost before = point;
                let (_old_bits, Ghost(event)) = self.atomic.fetch_or(mask, Ordering::Release, Tracked(view), Tracked(&mut point));
                proof {
                    let ghost first = self.invariant@@.constant().1;
                    let ghost last = last_of(before, first);
                    let ghost prev_steps = log.value().2;
                    advance(before, point, first, last, _old_bits, _old_bits | mask, event);
                    last_is_unique(point, first, last + 1);
                    assert(event.store_message_view.contains(old(view)@));
                    let ghost slot = index(self.word(), bit) as u32;
                    let tracked (link, actor, raw) = owner;
                    bitmap::carry_link(self.directory(), index(self.word(), bit), link,
                        old(view)@, event.store_message_view);
                    let tracked actor = catalog.recycle(actor.key(), slot, actor, &raw);
                    install_owner(self.owners.borrow(), &mut owners, (link, actor, raw), self.directory(), self.catalog(), self.word(), self.width(),
                        bit, _old_bits, event.load_message_view, event.store_message_view);
                    bitmap::log::clear_bit_is_zero(_old_bits, bit);
                    let ghost step = bitmap::log::WordStep {
                        op: bitmap::log::WordOp::Checkout,
                        bit,
                        before: _old_bits,
                        after: _old_bits | mask,
                    };
                    let tracked (Tracked(ticket), Tracked(prefix)) = log_inst.append(step, &mut log);
                    log_inst.prefix_valid(last + 1, prefix.value(), &prefix);
                    bitmap::log::extend_history_steps(
                        before.hist(), point.hist(), first, last, prev_steps, log.value().2, step,
                    );
                    logged = bitmap::log::BitmapStep { instance: log_inst.clone(), ticket, prefix };
                    mutation = WordMutation { before, after: point, event, bit, observed: _old_bits };
                    let tracked next = access.advance(rights, _old_bits | mask);
                    state = (point, ((owners, next), (log_inst, log)));
                }
            });
        }};
        proof_with! { |= Tracked((logged, Ghost(mutation))) }
        ()
    }

    #[inline]
    #[verus_spec(returned_bit =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(catalog): Tracked<&SlotActorCatalog>, Tracked(access): Tracked<&mut FreeIndexAccess>
            -> evidence: Tracked<(Option<SlotCustody>, bitmap::log::BitmapStep, Ghost<WordMutation>)>
        requires self.wf(), bit < self.width() <= 64,
            old(access).bitmap_valid(), old(access).bitmap_id() == self.initial().access,
            catalog.id() == self.catalog(), index(self.word(), bit) < catalog.capacity(),
        ensures
            final(view)@.contains(old(view)@),
            old(access).advanced(*final(access), self.word(), evidence@.2@.observed, evidence@.2@.observed & !(1u64 << bit)),
            evidence@.2@.bit == bit,
            returned_bit == set_bit(evidence@.2@.observed, bit),
            returned_bit == evidence@.0.is_some(),
            returned_bit ==> {
                &&& slot_custody(evidence@.0.unwrap(), self.directory(), self.catalog(), index(self.word(), bit),
                    ActorPhase::Outside(index(self.word(), bit) as u32), final(view)@)
                &&& evidence@.0.unwrap().0.payload.is_none()
                &&& owns_write(self.directory(), index(self.word(), bit), evidence@.0.unwrap().0,
                    evidence@.2@.event.load_message_view)
            },
            evidence@.2@.checks(self.loc(), old(view)@, final(view)@,
                evidence@.2@.observed & !(1u64 << bit), Ordering::AcqRel),
            !returned_bit ==> evidence@.2@.observed & !(1u64 << bit) == evidence@.2@.observed,
            evidence@.1.valid(self.log_id(), self.loc(), bitmap::log::WordOp::Return, bit,
                evidence@.2@.observed, evidence@.2@.observed & !(1u64 << bit), evidence@.2@.event.load_timestamp + 1),
            evidence@.1.matches_history(evidence@.2@.after.hist()),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    fn try_return(&self, bit: u32) -> bool {
        let mask = 1u64 << bit;
        proof_decl! { let ghost mutation; let tracked returned; let tracked logged; }
        let old_bits = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().borrow().inner() => state => {
                let tracked (mut point, ((mut owners, rights), (log_inst, mut log))) = state;
                let ghost before = point;
                let (old_bits, Ghost(event)) = self.atomic.fetch_and(!mask, Ordering::AcqRel, Tracked(view), Tracked(&mut point));
                result = old_bits;
                proof {
                    let ghost first = self.invariant@@.constant().1;
                    let ghost last = last_of(before, first);
                    let ghost prev_steps = log.value().2;
                    advance(before, point, first, last, old_bits, old_bits & !mask, event);
                    last_is_unique(point, first, last + 1);
                    let tracked outside = withdraw_owner(self.owners.borrow(), &mut owners, self.directory(),
                        self.catalog(), self.word(), self.width(), bit, old_bits, event.load_message_view, event.store_message_view, view@);
                    returned = if set_bit(old_bits, bit) {
                        let tracked (link, actor, raw) = outside.tracked_unwrap();
                        Some((link, actor, raw))
                    } else {
                        None
                    };
                    let ghost step = bitmap::log::WordStep {
                        op: bitmap::log::WordOp::Return,
                        bit,
                        before: old_bits,
                        after: old_bits & !mask,
                    };
                    let tracked (Tracked(ticket), Tracked(prefix)) = log_inst.append(step, &mut log);
                    log_inst.prefix_valid(last + 1, prefix.value(), &prefix);
                    bitmap::log::extend_history_steps(
                        before.hist(), point.hist(), first, last, prev_steps, log.value().2, step,
                    );
                    logged = bitmap::log::BitmapStep { instance: log_inst.clone(), ticket, prefix };
                    mutation = WordMutation { before, after: point, event, bit, observed: old_bits };
                    let tracked next = access.advance(rights, old_bits & !mask);
                    state = (point, ((owners, next), (log_inst, log)));
                }
            });
            result
        }};
        proof! {
            assert((old_bits & mask != 0) == set_bit(old_bits, bit)) by (bit_vector)
                requires bit < 64, mask == 1u64 << bit;
            assert(!set_bit(old_bits, bit) ==> old_bits & !mask == old_bits) by (bit_vector)
                requires bit < 64, mask == 1u64 << bit;
        }
        proof_with! { |= Tracked((returned, logged, Ghost(mutation))) }
        old_bits & mask != 0
    }
}

verus! {

pub(super) struct Bitmap {
    words: Vec<Word>,
    capacity: u32,
}

impl Bitmap {
    closed spec fn registers_handles(&self, handles: WordHandles) -> bool {
        forall|i: nat| i < self.words@.len() ==> {
            &&& #[trigger] handles.dom().contains(i)
            &&& handles[i].0@ == self.words@[i as int].invariant@@
            &&& handles[i].1 == self.words@[i as int].owners@
        }
    }

    closed spec fn registered(&self, id: InstanceId) -> bool {
        forall|i: int| 0 <= i < self.words@.len() ==> #[trigger] self.words@[i].initial().access == id
    }

    closed spec fn wf(&self, namespace: int, directory: LinkDirectory, catalog: InstanceId) -> bool {
        bitmap_wf(self.words@, self.capacity as nat, namespace, directory, catalog)
    }

    closed spec fn initialized(
        &self, namespace: int, directory: LinkDirectory, catalog: InstanceId, full: bool,
        owners: Map<nat, SlotCustody>, view: ThreadView,
    ) -> bool {
        initialized_prefix(self.words@, self.capacity as nat, namespace, directory, catalog, full, owners, view)
    }

    closed spec fn word_location(&self, idx: u32) -> CellId {
        self.words@[(idx / 64) as int].loc()
    }

    closed spec fn word_log_id(&self, idx: u32) -> InstanceId {
        self.words@[(idx / 64) as int].log_id()
    }
}

spec fn bitmap_wf(words: Seq<Word>, capacity: nat, namespace: int, directory: LinkDirectory, catalog: InstanceId) -> bool {
    words.len() == word_count(capacity) && shaped_words(words, capacity, namespace, directory, catalog)
}

spec fn initialized_prefix(
    words: Seq<Word>, capacity: nat, namespace: int, directory: LinkDirectory, catalog: InstanceId, full: bool,
    owners: Map<nat, SlotCustody>, view: ThreadView,
) -> bool {
    &&& shaped_words(words, capacity, namespace, directory, catalog)
    &&& forall|i: int| 0 <= i < words.len() ==> {
        let cell = #[trigger] words[i];
        &&& cell.initialized(full)
        &&& indexed_owners(cell.initial().owners, owners, i as nat)
        &&& view.contains(cell.initial().view)
    }
}

spec fn shaped_words(words: Seq<Word>, capacity: nat, namespace: int, directory: LinkDirectory, catalog: InstanceId) -> bool {
    forall|i: int| 0 <= i < words.len() ==> {
        let cell = #[trigger] words[i];
        &&& cell.wf()
        &&& cell.word() == i
        &&& cell.width() == word_width(capacity, i as nat)
        &&& cell.namespace() == namespace
        &&& cell.directory() == directory
        &&& cell.catalog() == catalog
    }
}

} // verus!

#[verus_spec(count =>
    ensures count == word_count(len as nat),
    opens_invariants none
    no_unwind
)]
fn words_for(len: usize) -> usize {
    let whole = len / 64;
    let remainder = len & 63;
    proof! {
        assert(remainder == len % 64) by (bit_vector) requires remainder == len & 63;
    }
    if remainder == 0 { whole } else { whole + 1 }
}

#[verus_verify]
impl Bitmap {
    #[verus_spec(result =>
    with Ghost(namespace): Ghost<int>, Ghost(directory): Ghost<LinkDirectory>, Ghost(catalog): Ghost<InstanceId>,
        Tracked(owners): Tracked<Map<nat, SlotCustody>>, Tracked(initial): Tracked<ViewSeen>
        -> initialized: Tracked<(ViewSeen, Option<(bitmap::access::bitmap_access::Instance, Option<bitmap::access::bitmap_access::private>, WordHandles)>)>
    requires words == word_count(len as nat), len == capacity,
        bitmap::pending_owners(owners, owners, directory, catalog, 0, len as nat, full, initial@),
    ensures initialized@.0@.contains(initial@),
        initialized@.1.is_some() == result.is_ok(),
        result.is_ok() ==> {
            let (instance, private, handles) = initialized@.1.unwrap();
            &&& result.unwrap().registers_handles(handles)
            &&& private.is_some()
            &&& private.unwrap().instance_id() == instance.id()
            &&& result.unwrap().registered(instance.id())
            &&& private.unwrap().value() == bitmap::access::initial_words(capacity as nat, full)
        },
        result.is_ok() ==> result.unwrap().wf(namespace, directory, catalog)
            && result.unwrap().capacity == capacity
            && result.unwrap().initialized(namespace, directory, catalog, full, owners, initialized@.0@),
)]
    #[allow(
        clippy::question_mark,
        reason = "a reservation failure returns the original proof view"
    )]
    fn allocate(capacity: u32, len: usize, words: usize, full: bool) -> Result<Self, StorageError> {
        let mut in_use = Vec::new();
        if in_use.try_reserve_exact(words).is_err() {
            return {
                proof_with! { |= Tracked((initial, None)) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let tracked mut view = initial;
            let tracked mut remaining = owners;
            let ghost layout = bitmap::access::initial_words(len as nat, full);
            let tracked (Tracked(instance), Tracked(rights), Tracked(private), Tracked(_shared)) =
                bitmap::access::bitmap_access::Instance::initialize(layout);
            let tracked mut tokens = rights;
            let tracked mut handles: WordHandles = Map::tracked_empty();
            range_set_properties(0, word_count(len as nat));
        }
        let mut word = 0;
        verus_exec_expr! {
            while word < words
                invariant
                    words == word_count(len as nat), word <= words, in_use@.len() == word,
                    private.is_some(), private.unwrap().instance_id() == instance.id(),
                    private.unwrap().value() == bitmap::access::initial_words(len as nat, full),
                    tokens.instance_id() == instance.id(),
                    forall|i: nat| i < word ==> {
                        &&& #[trigger] handles.dom().contains(i)
                        &&& handles[i].0@ == in_use@[i as int].invariant@@
                        &&& handles[i].1 == in_use@[i as int].owners@
                    },
                    forall|i: nat| word <= i < words ==> #[trigger] tokens.dom().contains(i),
                    forall|i: nat| word <= i < words ==> #[trigger] tokens[i] == initial_value(word_width(len as nat, i), full),
                    forall|i: int| 0 <= i < word ==> #[trigger] in_use@[i].initial().access == instance.id(),
                    initialized_prefix(in_use@, len as nat, namespace, directory, catalog, full, owners, view@),
                    view@.contains(initial@),
                    bitmap::pending_owners(remaining, owners, directory, catalog, index(word as nat, 0), len as nat, full, initial@),
                decreases words - word,
            {
                proof {
                    assert(word * 64 < len) by (nonlinear_arith)
                        requires word < words, words == word_count(len as nat);
                }
                let available = len - word * 64;
                let valid_bits = if available < 64 { available } else { 64 };
                let ghost before = in_use@;
                let ghost previous_view = view@;
                let tracked local = bitmap::extract_owners(
                    &mut remaining, owners, directory, catalog, word as nat, len as nat, full, initial@, view@,
                );
                proof { assert(valid_bits == word_width(len as nat, word as nat)); }
                let tracked right = tokens.remove(word as nat);
                let (cell, Tracked(updated)) = Word::new(
                    valid_bits, full, Ghost(namespace), Ghost(word as nat), Ghost((directory, catalog)),
                    Tracked((local, right)), Tracked(view),
                );
                let ghost prior = handles;
                proof {
                    let tracked handle = cell.invariant.borrow().clone();
                    handles.tracked_insert(word as nat, (handle, cell.owners.borrow().clone()));
                }
                in_use.push(cell);
                proof {
                    view = updated;
                    assert forall|i: nat| i <= word implies {
                        &&& #[trigger] handles.dom().contains(i)
                        &&& handles[i].0@ == in_use@[i as int].invariant@@
                        &&& handles[i].1 == in_use@[i as int].owners@
                    } by {
                        if i < word {
                            assert(prior.dom().contains(i));
                            assert(handles[i] == prior[i]);
                            assert(in_use@[i as int] == before[i as int]);
                        } else {
                            assert(in_use@[i as int] == cell);
                        }
                    }
                    assert forall|i: int| 0 <= i < in_use@.len() implies {
                        let entry = #[trigger] in_use@[i];
                        &&& entry.wf() && entry.word() == i && entry.width() == word_width(len as nat, i as nat)
                        &&& entry.namespace() == namespace && entry.directory() == directory && entry.catalog() == catalog
                        &&& entry.initial().access == instance.id()
                        &&& entry.initialized(full)
                        &&& indexed_owners(entry.initial().owners, owners, i as nat)
                        &&& view@.contains(entry.initial().view)
                    } by {
                        if i < word {
                            assert(in_use@[i] == before[i]);
                            let installed_view = in_use@[i].initial().view;
                            assert(previous_view.contains(installed_view));
                            ThreadView::contains_trans(view@, previous_view, installed_view);
                        }
                    }
                }
                word += 1;
            }
        };
        proof_with! { |= Tracked((view, Some((instance, private, handles)))) }
        Ok(Self {
            words: in_use,
            capacity,
        })
    }
}

#[verus_verify]
impl FreeIndexStack {
    /// Returns `true` if no free index is currently available.
    #[inline]
    #[verus_spec(empty =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>
            -> observation: Ghost<AvailabilityObservation>
        requires self.wf(namespace),
        ensures final(view)@.contains(old(view)@),
            observation@.during(self.identity(), self.cohort_location(), empty, old(view)@, final(view)@),
            observation@.cohort_decodes(self.slots()),
    )]
    pub fn is_empty(&self) -> bool {
        let head = padded_get(&self.head);
        proof_decl! {
            let ghost invoked = view@;
            let ghost namespaces = constructor_namespaces(namespace);
            let ghost observation;
        }
        let empty = {
            proof_with! { Tracked(view), Ghost(namespaces.links) => Ghost(observation) }
            self.lifo.is_empty(head)
        };
        proof! {
            head.project_emptiness(&self.lifo, empty, invoked, view@, observation);
        }
        proof_with! { |= Ghost(observation) }
        empty
    }

    /// Pops one free index in LIFO order, or returns `None` if the stack is empty.
    #[inline]
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(access): Tracked<&mut FreeIndexAccess>, Tracked(start): Tracked<&FreeIndexStackInitial>
            -> receipt: Tracked<FreeIndexPop>
        requires
            self.push_ready(namespace, *start, old(view)@),
            old(access).valid(), old(access).id() == start.access_id(),
        ensures
            final(view)@.contains(old(view)@),
            self.push_ready(namespace, *start, final(view)@),
            self.popped(result, old(view)@, final(view)@, receipt@),
            self.completed_pop(result, receipt@),
            old(access).private() && result.is_none() ==> receipt@.quiet(),
            result.is_some() ==> {
                let idx = result.unwrap();
                &&& idx < self.slots()
                &&& old(access).after_checkout(*final(access), idx, self.slots())
                &&& receipt@.removed() == Some(idx)
                &&& receipt@.checked_out_before() == Some(false)
                &&& receipt@.modification_timestamp().is_some()
                &&& receipt@.word_location() == Some(self.bitmap_word_location(idx))
                &&& receipt@.word_log_id() == Some(self.word_log_id(idx))
            },
            result.is_none() ==> {
                &&& *final(access) == *old(access)
                &&& old(access).private() ==> old(access).order().len() == 0
                &&& old(access).private() ==> old(access).all_checked_out(self.slots())
                &&& receipt@.removed().is_none()
                &&& receipt@.checked_out_before().is_none()
                &&& receipt@.modification_timestamp().is_none()
            },
            old(access).private() ==> (result.is_some() <==> !old(access).all_checked_out(self.slots())),
    )]
    pub fn pop(&self) -> Option<u32> {
        let head = padded_get(&self.head);
        proof_decl! {
            let tracked calls = self.lifo.slot_actor_catalog();
            let tracked invocation = calls.public_call(Operation::IndexPop);
            let tracked (launched, counter) = invocation.launch(calls);
            access.project_valid();
            start.project_receipt();
            let ghost initial_access = *access;
            let tracked mut roster_access = access.take_roster();
            let tracked popped_receipt;
        }
        let removed = {
            proof_with! { Tracked(&mut *view), Ghost(constructor_namespaces(namespace).links), Ghost(start.headed),
            Tracked(&start.lifo), Tracked(&start.actor_census), Tracked(&mut roster_access), Tracked(counter) => Tracked(popped_receipt) }
            self.lifo.pop(head)
        };
        proof_decl! {
            access.put_roster(roster_access);
            let ghost mid_access = *access;
            let ghost removed_at = view@;
            let tracked (custody_opt, Ghost(popped)) = popped_receipt;
            let ghost custody = custody_opt;
            let tracked checked_out;
        }
        let out = {
            proof_with! { Ghost(namespace), Tracked(view), Tracked(&mut *access), Tracked(custody_opt) => Tracked(checked_out) }
            self.finish_checkout(removed)
        };
        proof_decl! {
            let tracked (step_opt, Ghost(bitmap)) = checked_out;
            if let Some(idx) = out {
                if initial_access.private() {
                    access.project_bitmap();
                    self.inspect_index(head, namespace, removed_at, access, start, idx,
                        create_open_invariant_credit(), create_open_invariant_credit(), create_open_invariant_credit());
                }
                initial_access.rebalance_after_checkout(mid_access, *access, idx);
            } else {
                if initial_access.private() {
                    initial_access.empty_implies_all_checked_out();
                }
                access.eq_from_parts(initial_access);
                assert(*access == initial_access);
            }
            let tracked done = launched.close(calls, if out.is_some() { 1 } else { 0 });
            let tracked receipt = FreeIndexPop {
                done,
                popped, custody, removed_at, index: out, bitmap, step: step_opt,
            };
            receipt.project();
        }
        proof_with! { |= Tracked(receipt) }
        out
    }

    /// Publish the exact removed slot to the return bitmap before handing it to the caller.
    #[inline]
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&mut FreeIndexAccess>, Tracked(held): Tracked<Option<SlotCustody>>
            -> receipt: Tracked<(Option<bitmap::log::BitmapStep>, Ghost<Option<WordMutation>>)>
        requires self.wf(namespace), old(access).bitmap_valid(), self.in_use.registered(old(access).bitmap_id()), removed.is_some() == held.is_some(),
            removed.is_some() ==> self.lifo.holds_slot(removed.unwrap(), held.unwrap(),
                ActorPhase::Returning(removed.unwrap()), old(view)@)
                && held.unwrap().0.payload.is_none(),
        ensures result == removed, final(view)@.contains(old(view)@),
            result.is_none() ==> *final(access) == *old(access),
            result.is_some() ==> old(access).bitmap_after_checkout(*final(access), result.unwrap(), self.slots()),
            receipt@.0.is_some() == result.is_some(),
            receipt@.1@.is_some() == result.is_some(),
            result.is_none() ==> final(view)@ == old(view)@,
            result.is_some() ==> {
                let idx = result.unwrap();
                let mutation = receipt@.1@.unwrap();
                let step = receipt@.0.unwrap();
                let bit = idx & 63;
                &&& self.witnessed_checkout(idx, old(view)@, final(view)@, mutation)
                &&& owns_write(self.link_directory(), idx as nat, held.unwrap().0, mutation.event.store_message_view)
                &&& step.valid(self.word_log_id(idx), self.bitmap_word_location(idx),
                    bitmap::log::WordOp::Checkout, bit, mutation.observed,
                    mutation.observed | (1u64 << bit), mutation.event.load_timestamp + 1)
                &&& step.matches_history(mutation.after.hist())
            },
        no_unwind
    )]
    fn finish_checkout(&self, removed: Option<u32>) -> Option<u32> {
        if let Some(idx) = removed {
            proof_decl! { let tracked checked; }
            proof_with! { Ghost(namespace), Tracked(view), Tracked(access), Tracked(held.tracked_unwrap()) => Tracked(checked) }
            self.check_out(idx);
            return {
                proof_decl! { let tracked (step, Ghost(mutation)) = checked; }
                proof_with! { |= Tracked((Some(step), Ghost(Some(mutation)))) }
                Some(idx)
            };
        }
        proof_with! { |= Tracked((None, Ghost(None))) }
        None
    }

    #[inline]
    #[verus_spec(
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&mut FreeIndexAccess>, Tracked(owner): Tracked<SlotCustody>
            -> result: Tracked<(bitmap::log::BitmapStep, Ghost<WordMutation>)>
        requires self.wf(namespace), old(access).bitmap_valid(), self.in_use.registered(old(access).bitmap_id()), idx < self.slots(),
            slot_custody(owner, self.link_directory(), self.slot_actor_id(), idx as nat,
                ActorPhase::Returning(idx), old(view)@),
            owner.0.payload.is_none(),
        ensures final(view)@.contains(old(view)@),
            old(access).bitmap_after_checkout(*final(access), idx, self.slots()),
            self.witnessed_checkout(idx, old(view)@, final(view)@, result@.1@),
            owns_write(self.link_directory(), idx as nat, owner.0, result@.1@.event.store_message_view),
            result@.0.valid(self.word_log_id(idx), self.bitmap_word_location(idx),
                bitmap::log::WordOp::Checkout, idx & 63, result@.1@.observed,
                result@.1@.observed | (1u64 << (idx & 63)), result@.1@.event.load_timestamp + 1),
            result@.0.matches_history(result@.1@.after.hist()),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the physical update to the unit return"
    )]
    fn check_out(&self, idx: u32) {
        let word = (idx as usize) >> 6;
        let bit = idx & 63;
        proof! {
            bitmap::word_for_index(self.in_use.capacity as nat, idx, word, bit);
            assert(self.in_use.words@[word as int].word() == word);
            assert(self.in_use.words@[word as int].initial().access == access.bitmap_id());
        }
        proof_decl! { let tracked result; let tracked catalog = self.lifo.slot_actor_catalog(); let ghost previous = *access; }
        proof_with! { Tracked(view), Tracked(owner), Tracked(catalog), Tracked(&mut *access) => Tracked(result) }
        self.in_use.words[word].checkout(bit);
        proof! {
            if previous.private() {
                previous.updated_index(*access, idx, result.1@.observed, true);
            }
        }
        proof_with! { |= Tracked(result) }
        ()
    }

    /// Returns `idx` to the stack.
    ///
    /// Returns `true` if this call reserved a checked-out index and published it. A concurrent
    /// [`pop`](Self::pop) may already have removed it by the time this call returns.
    /// An out-of-range or already returned index gives `false` and leaves the stack unchanged.
    #[inline]
    #[verus_spec(accepted =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&mut FreeIndexAccess>, Tracked(start): Tracked<&FreeIndexStackInitial>
            -> receipt: Tracked<FreeIndexPush<'a>>
        requires self.push_ready(namespace, *start, old(view)@),
            old(access).valid(), old(access).id() == start.access_id(),
        ensures
            final(view)@.contains(old(view)@), self.push_ready(namespace, *start, final(view)@),
            self.pushed(idx, accepted, old(view)@, final(view)@, receipt@),
            self.completed_push(idx, accepted, receipt@),
            receipt@.head().is_some() == accepted,
            accepted ==> {
                let sample = receipt@.head().unwrap();
                &&& sample.catalog == self.slot_actor_id() && sample.ordinal == 0
                &&& sample.selector.loc() == self.identity().0 && sample.root.loc() == self.cohort_location()
                &&& sample.charged(self.slots() as nat)
                &&& sample.invocation == receipt@.entry()
                &&& sample.retries == self.selector_retries(receipt@)
            },
            old(access).after_return(*final(access), idx, self.slots(), accepted),
            accepted ==> idx < self.slots(),
            receipt@.checked_out() == if idx < self.slots() { Some(accepted) } else { None },
            receipt@.installed() == if accepted { Some(idx) } else { None },
            receipt@.modification_timestamp().is_some() == (idx < self.slots()),
            idx < self.slots() ==> {
                &&& receipt@.word_location() == Some(self.bitmap_word_location(idx))
                &&& receipt@.word_log_id() == Some(self.word_log_id(idx))
                &&& !accepted ==> receipt@.before_bits() == receipt@.after_bits()
            },
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof retains the successful push observation"
    )]
    pub fn push<'a>(&'a self, idx: u32) -> bool {
        proof_decl! {
            let tracked calls = self.lifo.slot_actor_catalog();
            let tracked invocation = self.begin_return(idx, namespace, access, start, view@);
            access.project_valid();
            start.project_receipt();
            let ghost initial_access = *access;
            let tracked reserved;
        }
        let accepted = {
            proof_with! { Ghost(namespace), Tracked(&mut *view), Tracked(&mut *access) => Tracked(reserved) }
            self.try_return(idx)
        };
        proof_decl! {
            let tracked (held_opt, step_opt, Ghost(bitmap)) = reserved;
            let ghost mid_access = *access;
            let ghost checked = view@;
        }
        if !accepted {
            return {
                proof_decl! {
                    initial_access.rebalance_after_return(mid_access, *access, idx, false);
                    let tracked done = invocation.close(calls, 0);
                    let tracked failed = FreeIndexPush { progress: None, done, bitmap, step: step_opt, checked, publication: None };
                }
                proof! { failed.project(); }
                proof_with! { |= Tracked(failed) }
                false
            };
        }
        let head = padded_get(&self.head);
        proof_decl! {
            let tracked (link, actor, raw) = held_opt.tracked_unwrap();
            let tracked (launched, reserved_actor, counter) = invocation.authorize_push(calls, actor, idx);
            let tracked held = (link, reserved_actor, raw);
            let ghost input = held;
            let tracked mut roster_access = access.take_roster();
            let tracked pushed;
        }
        proof_with! { Tracked(view), Ghost(constructor_namespaces(namespace).links), Ghost(start.headed),
        Tracked(&start.lifo), Tracked(&start.actor_census), Tracked(held), Tracked(&mut roster_access), Tracked(counter) => Tracked(pushed) }
        self.lifo.push(head, idx);
        proof_decl! {
            let ghost sample = head.progress(
                &self.lifo, constructor_namespaces(namespace).links, pushed.0@, &pushed.1, &launched, create_open_invariant_credit(),
            );
            access.put_roster(roster_access);
            if initial_access.private() {
                access.project_bitmap();
                let ghost first = access.order()[0];
                self.inspect_index(head, namespace, start.headed, access, start, first,
                    create_open_invariant_credit(), create_open_invariant_credit(), create_open_invariant_credit());
            }
            initial_access.rebalance_after_return(mid_access, *access, idx, true);
            let tracked done = launched.close(calls, 1);
            let ghost publication = pushed.0@;
            let tracked result = FreeIndexPush { progress: Some(sample), done, bitmap, step: step_opt, checked, publication: Some((input, publication)) };
        }
        proof! { result.project(); }
        proof_with! { |= Tracked(result) }
        true
    }

    #[inline]
    #[verus_spec(returned_bit =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&mut FreeIndexAccess>
            -> evidence: Tracked<(Option<SlotCustody>, Option<bitmap::log::BitmapStep>, Ghost<Option<WordMutation>>)>
        requires self.wf(namespace), old(access).bitmap_valid(), self.in_use.registered(old(access).bitmap_id()),
        ensures final(view)@.contains(old(view)@),
            old(access).bitmap_after_return(*final(access), idx, self.slots(), returned_bit),
            evidence@.0.is_some() == returned_bit,
            evidence@.1.is_some() == (idx < self.slots()),
            idx < self.slots() ==> {
                let mutation = evidence@.2@.unwrap();
                let step = evidence@.1.unwrap();
                let bit = idx & 63;
                &&& step.valid(self.word_log_id(idx), self.bitmap_word_location(idx),
                    bitmap::log::WordOp::Return, bit, mutation.observed,
                    mutation.observed & !(1u64 << bit), mutation.event.load_timestamp + 1)
                &&& step.matches_history(mutation.after.hist())
            },
            returned_bit ==> {
                &&& self.lifo.holds_slot(idx, evidence@.0.unwrap(), ActorPhase::Outside(idx), final(view)@)
                &&& evidence@.0.unwrap().0.payload.is_none()
                &&& slot_custody(evidence@.0.unwrap(), self.link_directory(), self.slot_actor_id(), idx as nat,
                    ActorPhase::Outside(idx), final(view)@)
                &&& owns_write(self.link_directory(), idx as nat, evidence@.0.unwrap().0,
                    evidence@.2@.unwrap().event.load_message_view)
            },
            self.witnessed_return(idx, returned_bit, old(view)@, final(view)@, evidence@.2@),
        no_unwind
    )]
    fn try_return(&self, idx: u32) -> bool {
        if idx >= self.in_use.capacity {
            return {
                proof_with! { |= Tracked((None, None, Ghost(None))) }
                false
            };
        }
        let word = (idx as usize) >> 6;
        let bit = idx & 63;
        proof! {
            bitmap::word_for_index(self.in_use.capacity as nat, idx, word, bit);
            assert(self.in_use.words@[word as int].word() == word);
            assert(self.in_use.words@[word as int].initial().access == access.bitmap_id());
        }
        proof_decl! { let tracked evidence; let tracked catalog = self.lifo.slot_actor_catalog(); let ghost previous = *access; }
        let returned_bit = {
            proof_with! { Tracked(view), Tracked(catalog), Tracked(&mut *access) => Tracked(evidence) }
            self.in_use.words[word].try_return(bit)
        };
        proof_decl! { let tracked (slot_opt, step, Ghost(mutation)) = evidence; let tracked result; }
        proof! {
            if previous.private() {
                previous.updated_index(*access, idx, mutation.observed, false);
            }
            result = (slot_opt, Some(step), Ghost(Some(mutation)));
        }
        proof_with! { |= Tracked(result) }
        returned_bit
    }
}
