// verus: proven
//! Clearing and releasing a root pinned by push or pop retry.

#[cfg(verus_keep_ghost)]
use super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::RecordSupport;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::EpochLifetime;
#[cfg(verus_keep_ghost)]
use super::trusted::pending::BackedPop;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::carries_raw_single;
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::CohortPin;
#[cfg(verus_keep_ghost)]
use super::trusted::tags::MarkObservation;
#[cfg(verus_keep_ghost)]
use super::trusted::{BankedReady, SlotActor};
use super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(super) use proof::{PinnedClear, PinnedClearEffects};

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(stamp): Tracked<&MarkObservation>, Tracked(pin): Tracked<CohortPin<'_>>,
            Tracked(actor): Tracked<SlotActor>, Tracked(retry): Tracked<Option<(BackedPop, EpochLifetime)>>,
            Ghost(push_slot): Ghost<Option<u32>>, Ghost(link_ns): Ghost<int>
            -> outcome: Tracked<PinnedClear>
        requires self.pinned_clear_input(head, expected, id, ready, stamp, pin, actor, retry, push_slot, link_ns, old(view)@),
        ensures outcome@.witnessed(self, head, expected, id, pin, actor, retry, old(view)@, final(view)@),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the retiring reference and restored actor rights"
    )]
    pub(super) fn clear_pinned(&self, head: &LifoHead, expected: u64, id: usize) {
        proof_decl! {
            let ghost entered = view@;
            let tracked sample = pin.sample.tracked_unwrap();
            let tracked observed = &sample.message;
            let tracked commit = if sample.debt.is_some() { Some(sample.debt.tracked_borrow()) } else { None };
            let tracked units = if pin.pin.is_some() { pin.pin.tracked_unwrap().units } else { None };
            let tracked held = RecordSupport { raw: units, member: None };
            let tracked retained = if retry.is_some() { Some(&retry.tracked_borrow().1) } else { None };
            let tracked cleared;
        }
        proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(stamp), Tracked(observed), Tracked(held),
        Tracked(commit), Ghost(1u64), Ghost(link_ns), Tracked(actor), Tracked(retained) => Tracked(cleared) }
        self.clear(head, expected, id);
        proof_decl! {
            let tracked (support, adopted, root, reset, settlement, actor) = cleared;
            let ghost after_clear = view@;
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            self.epoch_allocation_range(*ready);
            let ghost raw_actor = if id == FIRST_EPOCH { None } else { Some(actor.key()) };
            if support.raw.is_some() {
                let tracked units = support.raw.tracked_borrow();
                let epoch = units.publication.value().epoch;
                if epoch.birth.is_some() {
                    self.confirm_counted_epoch_at(*ready, epoch);
                } else {
                    self.permanent_epoch_at(epoch);
                }
                carries_raw_single(units.token.multiset(), raw_actor);
            }
            let tracked released;
        }
        proof_with! { Tracked(&mut *view), Tracked(support.raw), Tracked(records), Tracked(epochs),
        Ghost(raw_actor), Tracked(None), Tracked(None), Tracked(None), Tracked(None) => Tracked(released) }
        self.release_record(id, 1);
        proof_decl! {
            ThreadView::contains_trans(view@, after_clear, entered);
            if retry.is_some() {
                retry.unwrap().1.forward(entered, view@);
            }
            let tracked idle = if id == FIRST_EPOCH { pin.idle.tracked_unwrap() } else { released.1.tracked_unwrap() };
            reset@.cursor.point.get_timestamp_monotonic(view@, after_clear);
            let tracked effects = PinnedClearEffects {
                adopted, reset, root, settlement, release: released.0@, vacancy: released.2, after_clear,
            };
            let tracked outcome = PinnedClear { actors: (actor, idle), retry, effects };
        }
        proof_with! { |= Tracked(outcome) }
        ()
    }
}
