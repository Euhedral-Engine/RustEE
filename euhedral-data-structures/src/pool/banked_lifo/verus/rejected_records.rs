// verus: proven
//! Shared occupancy coverage for a rejected proposal held by raw pins.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::UniqueKeyValueToken;
use super::backings::backings;
use super::metadata::MetadataBinding;
use super::refs_model::{RejectedBirth, ref_model};

verus! {

pub ghost struct RejectedRecord {
    pub binding: MetadataBinding,
    // An absent raw map means the last decrement has occurred and the bitmap
    // still owns the occupation until its release.
    pub raw: Option<Set<nat>>,
}

pub type RejectedKey = (InstanceId, nat);
pub type RejectedRow = backings::rejected_rows;

impl RejectedRecord {
    pub open spec fn valid(self, key: RejectedKey) -> bool {
        &&& self.binding.key.refs.1 == key.0
        &&& !self.binding.key.is_epoch
        &&& self.binding.key.index == self.binding.occupation.index
        &&& self.raw.is_some() ==> {
            !self.raw.unwrap().is_empty()
        }
    }
}

impl backings::Instance {
    pub(in crate::pool::banked_lifo) proof fn hand_off(
        tracked &self, tracked current: &mut backings::state,
        tracked mut birth: RejectedBirth,
        tracked model: &ref_model::Instance, tracked refs: &ref_model::state,
    ) -> (tracked row: RejectedRow)
        requires
            old(current).instance_id() == self.id(),
            model.id() == birth.instance_id() && refs.instance_id() == model.id(),
            refs.value().rejected && refs.value().region.first == birth.key(),
            refs.value().publication.is_some() && refs.value().publication.unwrap().binding == birth.value(),
            birth.value().key.refs.1 == model.id(), !birth.value().key.is_epoch,
            birth.value().key.index == birth.value().occupation.index,
        ensures
            final(current).instance_id() == self.id(), row.instance_id() == self.id(),
            row.key() == (birth.instance_id(), birth.key()),
            row.value() == (RejectedRecord { binding: birth.value(), raw: Some(refs.value().raw_units.dom()) }),
            final(current).value().rejected == old(current).value().rejected.insert(row.key(), (row.value(), birth)),
    {
        let key = (birth.instance_id(), birth.key());
        if current.value().rejected.dom().contains(key) {
            let tracked prior = self.borrow_rejection(key, current);
            birth.unique(prior);
            assert(false);
        }
        model.observe_rejected_raw(refs);
        let record = RejectedRecord { binding: birth.value(), raw: Some(refs.value().raw_units.dom()) };
        self.transfer_rejected(key, record, birth, current, birth)
    }
}

} // verus!
