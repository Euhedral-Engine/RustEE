// verus: proven
//! Settling the previous root before reserving a push proposal.

use super::super::BankedLifo;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::RecordSupport;
#[cfg(verus_keep_ghost)]
use super::super::trusted::root_records::CohortPin;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{BankedReady, SlotActor};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
use proof::ExtensionSettlement;

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(pin): Tracked<CohortPin<'a>>, Tracked(actor): Tracked<SlotActor>, Ghost(slot): Ghost<u32>,
            Ghost(available): Ghost<u32>
            -> result: Tracked<ExtensionSettlement<'a>>
        requires self.extension_settlement_input(id, ready, pin, actor, slot, available, old(view)@),
        ensures result@.witnessed(self, id, pin, actor, old(view)@, final(view)@),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        clippy::needless_lifetimes,
        reason = "the proof returns the rooted record pin and the reserved actor"
    )]
    pub(in crate::pool::banked_lifo) fn settle_extension_debt<'a>(&'a self, id: usize) {
        proof_decl! {
            let tracked observed = pin.sample.tracked_unwrap();
            let tracked commit = if observed.debt.is_some() { Some(observed.debt.tracked_borrow()) } else { None };
            let tracked (raw, count) = if pin.pin.is_some() {
                let tracked live = pin.pin.tracked_unwrap();
                (live.units, Some(live.count))
            } else { (None, None) };
            let tracked held = RecordSupport { raw, member: None };
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            self.epoch_allocation_range(*ready);
            let tracked settled;
        }
        proof_with! { Tracked(view), Tracked(held), Ghost(1u64), Tracked(commit),
        Tracked(records), Tracked(epochs), Tracked(actor) => Tracked(settled) }
        self.settle_debt(id);
        proof_decl! {
            let tracked (support, payment, actor) = settled;
            let tracked result = ExtensionSettlement { observed, support, count, actor, idle: pin.idle, payment };
        }
        proof_with! { |= Tracked(result) }
        ()
    }
}
