// verus: proven
//! Shared occupancy coverage for a rejected proposal held by raw pins.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::UniqueKeyValueToken;
use super::backings::{BackingLedger, backings};
use super::inventory::bitmap_inventory;
use super::metadata::MetadataBinding;
use super::refs_model::{
    CoverageUpdate, RawRetainer, RecordDecrement, RejectedBirth, RejectedCoverage, ref_model,
};

verus! {

pub ghost struct RejectedRecord {
    pub binding: MetadataBinding,
    pub birth: nat,
    pub at: nat,
    // An absent raw map means the last decrement has occurred and the bitmap
    // still owns the occupation until its release.
    pub raw: Option<Set<nat>>,
    pub retiring_actor: Option<nat>,
}

pub type RejectedKey = (InstanceId, nat);
pub type RejectedRow = backings::rejected_rows;
pub type RejectedHandoff = backings::rejected_handoffs;

pub(in crate::pool::banked_lifo) open spec fn covers_handoff(
    handoff: RejectedHandoff, registry: InstanceId, decrement: RecordDecrement, retained: RawRetainer,
) -> bool {
    let recorded = handoff.value();
    &&& handoff.instance_id() == registry
    &&& handoff.key() == decrement.subject.0
    &&& recorded.binding == decrement.subject.1.binding && recorded.birth == decrement.subject.0.1
    &&& recorded.at == decrement.event.load_timestamp + 1
    &&& recorded.raw == Some(retained.raw_units().dom())
    &&& !recorded.raw.unwrap().is_empty()
}
pub type RejectedRetirement = backings::rejected_retirements;

impl RejectedRecord {
    pub open spec fn from_update(update: RejectedCoverage) -> Self {
        Self { binding: update.binding, birth: update.birth, at: update.at, raw: update.raw,
            retiring_actor: update.retiring_actor }
    }

    pub open spec fn valid(self, key: RejectedKey) -> bool {
        &&& self.binding.key.refs.1 == key.0 && self.birth == key.1
        &&& !self.binding.key.is_epoch
        &&& self.binding.key.index == self.binding.occupation.index
        &&& self.raw.is_some() != self.retiring_actor.is_some()
        &&& self.raw.is_some() ==> {
            !self.raw.unwrap().is_empty()
        }
    }

    pub open spec fn describes(self, update: RejectedCoverage) -> bool {
        &&& self.binding == update.binding && self.birth == update.birth
        &&& self.at == update.at && self.raw == update.raw && self.retiring_actor == update.retiring_actor
    }

    pub open spec fn returned_by(self, returned: bitmap_inventory::samples) -> bool {
        let id = self.binding.occupation;
        &&& returned.instance_id() == id.inventory && returned.value().valid()
        &&& returned.value().changed_birth == Some(id.birth)
        &&& returned.value().change.is_some() && returned.value().change.unwrap().available
        &&& returned.value().change.unwrap().index() == id.index
    }

}

impl backings::Instance {
    pub(in crate::pool::banked_lifo) proof fn apply_coverage(
        tracked &self, tracked state: &mut backings::state, tracked row: RejectedRow, tracked update: CoverageUpdate,
    ) -> (tracked next: RejectedRow)
        requires
            old(state).instance_id() == self.id(), row.instance_id() == self.id(),
            row.value().raw.is_some() && row.value().binding == update.value().binding,
            row.key() == (update.instance_id(), update.value().birth),
            row.value().at < update.value().at && update.key() == update.value().at,
            RejectedRecord::from_update(update.value()).valid(row.key()),
        ensures
            final(state).instance_id() == self.id(), next.instance_id() == self.id(),
            next.key() == row.key() && next.value() == RejectedRecord::from_update(update.value()),
            final(state).value() == (BackingLedger {
                rejected: old(state).value().rejected.insert(row.key(), next.value()),
                rejected_edits: old(state).value().rejected_edits.insert((row.key(), update.key()), update),
                ..old(state).value()
            }),
    {
        self.update_rejected_raw(row.key(), row.value(), RejectedRecord::from_update(update.value()), update,
            state, row, update)
    }

    pub(in crate::pool::banked_lifo) proof fn hand_off(
        tracked &self, tracked current: &mut backings::state,
        tracked mut birth: RejectedBirth,
        tracked model: &ref_model::Instance, tracked refs: &ref_model::state,
    ) -> (tracked outcome: (RejectedRow, RejectedHandoff))
        requires
            old(current).instance_id() == self.id(),
            model.id() == birth.instance_id() && refs.instance_id() == model.id(),
            refs.value().rejected && refs.value().region.first == birth.key(),
            refs.value().publication.is_some() && refs.value().publication.unwrap().binding == birth.value().binding,
            birth.value().birth == birth.key(), birth.value().at == refs.value().region.last,
            birth.value().raw == Some(refs.value().raw_units.dom()), birth.value().retiring_actor.is_none(),
            birth.value().binding.key.refs.1 == model.id(), !birth.value().binding.key.is_epoch,
            birth.value().binding.key.index == birth.value().binding.occupation.index,
            birth.value().binding.key.budget.0 == self.budget(),
        ensures
            final(current).instance_id() == self.id(), outcome.0.instance_id() == self.id(),
            outcome.0.key() == (birth.instance_id(), birth.key()),
            outcome.0.value().describes(birth.value()), outcome.0.value().raw == Some(refs.value().raw.dom()),
            outcome.1.instance_id() == self.id() && outcome.1.key() == outcome.0.key(),
            outcome.1.value() == birth.value(),
            final(current).value() == (BackingLedger {
                rejected: old(current).value().rejected.insert(outcome.0.key(), outcome.0.value()),
                rejected_origins: old(current).value().rejected_origins.insert(outcome.0.key(), birth),
                ..old(current).value()
            }),
    {
        let key = (birth.instance_id(), birth.key());
        if current.value().rejected_origins.dom().contains(key) {
            let tracked prior = self.borrow_rejection(key, current);
            birth.unique(prior);
            assert(false);
        }
        model.observe_rejected_raw(refs);
        let update = birth.value();
        let record = RejectedRecord::from_update(update);
        let tracked (Tracked(row), Tracked(handoff)) = self.transfer_rejected(key, record, birth, current, birth);
        (row, handoff)
    }
}

} // verus!
