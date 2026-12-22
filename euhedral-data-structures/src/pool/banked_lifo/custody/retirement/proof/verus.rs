// verus: proven
//! Proof that the helper released the exact predecessor occupation.

use crate::pool::banked_lifo::BankedLifo;
use crate::pool::banked_lifo::trusted::debt_calls::DebtKey;
use crate::pool::banked_lifo::trusted::id_model::IdRelease;
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::refs_model::{RecordDecrement, ReferenceUnits};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

/// The actual predecessor release completed, including the bitmap return when it was the last reference.
pub(in crate::pool::banked_lifo) ghost struct DebtPaymentDone {
    key: DebtKey,
    units: ReferenceUnits,
    entered: ThreadView,
    decrement: RecordDecrement,
    bitmap: Option<(IdRelease, ThreadView, bitmap_inventory::samples)>,
}

impl DebtPaymentDone {
    pub(in crate::pool::banked_lifo::custody::retirement) proof fn from_release(
        lifo: &BankedLifo, key: DebtKey, units: ReferenceUnits, entered: ThreadView, decrement: RecordDecrement,
        returned: Option<(IdRelease, ThreadView)>, bitmap: Option<(IdRelease, ThreadView, bitmap_inventory::samples)>,
        finished: ThreadView,
    ) -> (done: Self)
        requires
            decrement.subject == ((units.publication.instance_id(), units.birth), units.publication.value()),
            bitmap.is_some() == decrement.zero.is_some(),
            returned.is_some() == bitmap.is_some(),
            bitmap.is_some() ==> {
                let (physical, observed, sample) = bitmap.unwrap();
                &&& returned == Some((physical, observed))
                &&& physical.occupation == units.publication.value().binding.occupation
                &&& observed.contains(decrement.view)
                &&& lifo.free_records.released_at_revision(units.publication.value().binding.key.index, physical,
                    sample, observed, finished)
            },
        ensures done.witnessed(lifo, key, units, entered, decrement, returned, finished),
    {
        Self { key, units, entered, decrement, bitmap }
    }

    pub closed spec fn key(self) -> DebtKey { self.key }

    pub closed spec fn units(self) -> ReferenceUnits { self.units }

    pub(in crate::pool::banked_lifo) closed spec fn bitmap_receipt(self) -> Option<bitmap_inventory::samples> {
        if self.bitmap.is_some() { Some(self.bitmap.unwrap().2) } else { None }
    }

    pub(in crate::pool::banked_lifo) proof fn project_bitmap(
        self, lifo: &BankedLifo, key: DebtKey, units: ReferenceUnits, entered: ThreadView, decrement: RecordDecrement,
        returned: Option<(IdRelease, ThreadView)>, finished: ThreadView,
    )
        requires self.witnessed(lifo, key, units, entered, decrement, returned, finished),
        ensures
            self.bitmap_receipt().is_some() == returned.is_some(),
            returned.is_some() ==> {
                let (physical, observed) = returned.unwrap();
                &&& physical.occupation == units.publication.value().binding.occupation
                &&& lifo.free_records.released_at_revision(physical.occupation.index as usize, physical,
                    self.bitmap_receipt().unwrap(), observed, finished)
            },
    {
        if returned.is_some() {
            let (physical, observed) = returned.unwrap();
            assert(lifo.free_records.released_at_revision(units.publication.value().binding.key.index, physical,
                self.bitmap_receipt().unwrap(), observed, finished));
            assert(physical.occupation.index == units.publication.value().binding.key.index);
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn witnessed(
        self, lifo: &BankedLifo, key: DebtKey, units: ReferenceUnits,
        entered: ThreadView, decrement: RecordDecrement, returned: Option<(IdRelease, ThreadView)>, finished: ThreadView,
    ) -> bool {
        let index = units.publication.value().binding.key.index;
        &&& self.key == key && self.units == units && self.entered == entered && self.decrement == decrement
        &&& returned.is_some() == self.bitmap.is_some()
        &&& self.bitmap.is_some() ==> {
            let (physical, observed, sample) = self.bitmap.unwrap();
            &&& returned == Some((physical, observed))
            &&& physical.occupation == units.publication.value().binding.occupation
            &&& observed.contains(decrement.view)
            &&& lifo.free_records.released_at_revision(index, physical, sample, observed, finished)
        }
    }
}

} // verus!
