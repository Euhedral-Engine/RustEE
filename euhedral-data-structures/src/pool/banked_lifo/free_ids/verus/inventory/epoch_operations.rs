// verus: proven
//! Reservation, retirement, and charge transfers for epoch bitmap slots.

use crate::pool::banked_lifo::trusted::epoch_anchors::{
    self, EpochAnchorLease, EpochAnchorNumber, accepts_anchor,
};
use crate::pool::banked_lifo::trusted::epoch_charges::epoch_charges;
use crate::pool::banked_lifo::trusted::id_model::{IdLease, OccupationId};
use crate::pool::banked_lifo::trusted::slot_actors::EpochGrant;
use euhedral_weak_memory::atomic_weak::group_view_history;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

use super::{Inventory, InventoryChange, bitmap_inventory};

verus! {

broadcast use group_view_history;

impl Inventory {
    pub proof fn reserve_epoch(
        tracked &self, tracked credit: OpenInvariantCredit, tracked word: bitmap_inventory::words,
        change: InventoryChange, tracked charge: epoch_charges::slots, tracked grant: EpochGrant,
    ) -> (tracked claimed: (
        bitmap_inventory::words, bitmap_inventory::samples, bitmap_inventory::occupations, bitmap_inventory::census, EpochAnchorLease,
        EpochAnchorNumber,
    ))
        requires
            self.valid(), change.valid(), !change.available, change.registered(self.capacity(), self.locations()),
            self.anchor_budget().is_some(), change.record_sponsor.is_none(),
            grant.instance_id() == self.claim_catalog(), grant.count() == 1,
            accepts_anchor(charge, self.anchor_budget().unwrap().0, self.anchor_budget().unwrap().1),
            word.instance_id() == self.id(), word.key() == change.word,
            word.value() == (Some(change.before.loc()), change.prior, change.event.load_timestamp, word.value().3),
        ensures
            claimed.0.instance_id() == self.id(), claimed.0.key() == change.word,
            claimed.0.value() == (Some(change.after.loc()), change.next_bits(), change.event.load_timestamp + 1, word.value().3 + 1),
            claimed.1.value().counted(), word.value().3 < claimed.1.key(),
            claimed.1.instance_id() == self.id() && claimed.1.key() == claimed.1.value().revision,
            claimed.1.value().valid() && claimed.1.value().change == Some(change),
            claimed.2.instance_id() == self.id() && claimed.2.key() == change.index(),
            claimed.2.value() == claimed.1.key(),
            claimed.1.value().occupations[change.index()] == claimed.2.value(),
            claimed.3.instance_id() == self.id() && claimed.3.key() == claimed.2.key()
                && claimed.3.value() == claimed.2.value(),
            claimed.4.instance_id() == self.anchor_budget().unwrap().2
                && claimed.4.key() == claimed.2.key() && claimed.4.value() == claimed.2.value(),
            claimed.5.instance_id() == claimed.4.instance_id() && claimed.5.key() == claimed.4.key(),
            claimed.5.value() == charge.element(),
        opens_invariants [self.namespace()]
    {
        let tracked result;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            state.0.value().advance_directory(change, self.capacity(), self.locations());
            state.0.value().record_issue(self.proposal_registry(), self.capacity(), self.locations(), change);
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            let tracked prior = self.machine.sample_current(&state.0);
            assert(!prior.value().occupied.contains(change.index()));
            let tracked (Tracked(word), Tracked(bit), Tracked(census), Tracked(observed), _) =
                self.machine.reserve(change, word.value().3, word, &mut state.0);
            let before = prior.value();
            assert(!before.births.dom().contains(before.revision + 1));
            assert(state.0.value().births.len() == before.births.len() + 1);
            if state.1.1.1.1.is_some() {
                let tracked mut held = state.1.1.1.1.tracked_take();
                held.join(grant);
                state.1.1.1.1 = Some(held);
            } else {
                state.1.1.1.1 = Some(grant);
            }
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            let occupation = OccupationId { inventory: self.id(), index: bit.key(), birth: bit.value() };
            let tracked mut anchors = state.1.0.0.tracked_take();
            let tracked (lease, number) = epoch_anchors::claim(&mut anchors, &prior, &observed, occupation, charge);
            state.1.0.0 = Some(anchors);
            result = (word, observed, bit, census, lease, number);
        });
        result
    }

    pub proof fn retire_epoch(
        tracked &self, tracked credit: OpenInvariantCredit, tracked word: bitmap_inventory::words,
        change: InventoryChange, tracked occupation: bitmap_inventory::occupations, tracked census: bitmap_inventory::census,
        tracked lease: EpochAnchorLease,
        tracked number: EpochAnchorNumber,
    ) -> (tracked result: (bitmap_inventory::words, bitmap_inventory::samples, epoch_charges::slots))
        requires
            self.valid(), change.valid(), change.available, change.registered(self.capacity(), self.locations()),
            self.anchor_budget().is_some(),
            word.instance_id() == self.id() && word.key() == change.word,
            occupation.instance_id() == self.id() && occupation.key() == change.index(),
            census.instance_id() == self.id() && census.key() == occupation.key() && census.value() == occupation.value(),
            lease.instance_id() == self.anchor_budget().unwrap().2
                && lease.key() == occupation.key() && lease.value() == occupation.value(),
            number.instance_id() == lease.instance_id() && number.key() == lease.key(),
            word.value() == (Some(change.before.loc()), change.prior, change.event.load_timestamp, word.value().3),
        ensures
            result.0.instance_id() == self.id() && result.0.key() == change.word,
            result.0.value() == (Some(change.after.loc()), change.next_bits(), change.event.load_timestamp + 1, word.value().3 + 1),
            result.1.instance_id() == self.id() && result.1.key() == result.1.value().revision,
            result.1.value().valid() && result.1.value().change == Some(change),
            result.1.value().changed_birth == Some(occupation.value()),
            !result.1.value().occupied.contains(change.index()),
            accepts_anchor(result.2, self.anchor_budget().unwrap().0, self.anchor_budget().unwrap().1),
            result.2.element() == number.value(),
        opens_invariants [self.namespace()]
    {
        let tracked result;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            state.0.value().advance_directory(change, self.capacity(), self.locations());
            state.0.value().record_issue(self.proposal_registry(), self.capacity(), self.locations(), change);
            self.machine.census_at(census.key(), census.value(), &census, &state.0);
            let tracked prior = self.machine.sample_current(&state.0);
            let id = OccupationId { inventory: self.id(), index: occupation.key(), birth: occupation.value() };
            let tracked (Tracked(word), Tracked(observed)) =
                self.machine.retire(change, occupation.value(), word.value().3, word, occupation, census, &mut state.0);
            self.machine.word_agrees(word.key(), word.value(), &word, &state.0);
            let tracked mut anchors = state.1.0.0.tracked_take();
            let tracked charge = epoch_anchors::retire(&mut anchors, &prior, &observed, id, lease, number);
            state.1.0.0 = Some(anchors);
            result = (word, observed, charge);
        });
        result
    }

    pub(in crate::pool::banked_lifo) proof fn sample_epoch_charges(
        tracked &self, tracked credit: OpenInvariantCredit, tracked requester: &mut epoch_charges::slots,
    ) -> (tracked observed: (bitmap_inventory::samples, Ghost<Map<nat, nat>>))
        requires self.valid(), self.accepts_charge(Some(*old(requester))),
        ensures
            *final(requester) == *old(requester),
            observed.0.instance_id() == self.id() && observed.0.key() == observed.0.value().revision,
            observed.0.value().valid(),
            observed.1@.dom() == observed.0.value().occupied && observed.1@.is_injective(),
            observed.1@.values().subset_of(Set::<nat>::range(0, self.anchor_budget().unwrap().1 as nat)),
            !observed.1@.values().contains(old(requester).element() as nat),
        opens_invariants [self.namespace()]
    {
        let tracked result;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked sample = self.machine.sample_current(&state.0);
            let tracked anchors = state.1.0.0.tracked_borrow();
            let charges = epoch_anchors::charge_map(anchors, &sample, requester);
            result = (sample, Ghost(charges));
        });
        result
    }

    pub(in crate::pool::banked_lifo) proof fn distinguish_epoch_charge(
        tracked &self, tracked credit: OpenInvariantCredit, tracked bit: &IdLease,
        tracked number: &EpochAnchorNumber, tracked incoming: &mut epoch_charges::slots,
    )
        requires self.valid(), self.owns_number(*bit, Some(*number)), self.accepts_charge(Some(*old(incoming))),
        ensures *final(incoming) == *old(incoming), final(incoming).element() != number.value(),
        opens_invariants [self.namespace()]
    {
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked anchors = state.1.0.0.tracked_borrow();
            epoch_anchors::distinguish(anchors, bit.anchor.tracked_borrow(), number, incoming);
        });
    }

    pub(in crate::pool::banked_lifo) proof fn exchange_epoch_anchor(
        tracked &self, tracked credit: OpenInvariantCredit, tracked bit: &IdLease,
        tracked number: EpochAnchorNumber, tracked replacement: epoch_charges::slots,
    ) -> (tracked transferred: (epoch_charges::slots, EpochAnchorNumber))
        requires
            self.valid(), self.owns_number(*bit, Some(number)),
            self.accepts_charge(Some(replacement)),
        ensures
            self.accepts_charge(Some(transferred.0)), transferred.0.element() == number.value(),
            self.owns_number(*bit, Some(transferred.1)), transferred.1.value() == replacement.element(),
        opens_invariants [self.namespace()]
    {
        let tracked result;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked mut anchors = state.1.0.0.tracked_take();
            result = epoch_anchors::transfer(&mut anchors, bit.anchor.tracked_borrow(), number, replacement);
            state.1.0.0 = Some(anchors);
        });
        result
    }
}

} // verus!
