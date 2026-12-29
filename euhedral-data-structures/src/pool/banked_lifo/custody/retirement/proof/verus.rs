// verus: proven
//! Proof that the helper released the exact predecessor occupation.

use crate::pool::banked_lifo::BankedLifo;
use crate::pool::banked_lifo::references::DebtCountRelease;
use crate::pool::banked_lifo::trusted::SlotActor;
use crate::pool::banked_lifo::trusted::debt_calls::{DebtKey, DebtPayment};
use crate::pool::banked_lifo::trusted::id_model::IdRelease;
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::refs_model::{RecordDecrement, ReferenceUnits};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

/// The actual predecessor release completed, including the bitmap return when it was the last reference.
pub(in crate::pool::banked_lifo) ghost struct DebtPaymentDone {
    key: DebtKey,
    units: ReferenceUnits,
    actor: Option<SlotActor>,
    entered: ThreadView,
    decrement: RecordDecrement,
    bitmap: Option<(IdRelease, ThreadView, bitmap_inventory::samples)>,
}

/// Affine evidence issued only after releasing the checkout's original units.
pub(in crate::pool::banked_lifo) tracked struct DebtReleaseSeal {
    ghost instance: InstanceId,
    ghost done: DebtPaymentDone,
    tracked sample: Option<bitmap_inventory::samples>,
}

impl DebtReleaseSeal {
    pub closed spec fn instance_id(self) -> InstanceId { self.instance }

    pub closed spec fn done(self) -> DebtPaymentDone { self.done }

    pub closed spec fn bitmap_sample(self) -> Option<bitmap_inventory::samples> { self.sample }

    pub(in crate::pool::banked_lifo) proof fn clone_bitmap_sample(tracked &self)
        -> (tracked sample: Option<bitmap_inventory::samples>)
        ensures sample == self.bitmap_sample(),
    {
        if self.sample.is_some() {
            Some(self.sample.tracked_borrow().clone())
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo::custody::retirement) proof fn from_release(
        lifo: &BankedLifo, tracked count: DebtCountRelease, returned: Option<(IdRelease, ThreadView)>,
        tracked sample: Option<bitmap_inventory::samples>, finished: ThreadView,
    ) -> (tracked completion: (DebtPayment, Self))
        requires
            sample.is_some() == count.decrement().zero.is_some(),
            returned.is_some() == sample.is_some(),
            returned.is_some() ==> {
                let (physical, observed) = returned.unwrap();
                &&& physical.occupation == count.units().publication.value().binding.occupation
                &&& observed.contains(count.decrement().view)
                &&& lifo.free_records.released_at_revision(count.units().publication.value().binding.key.index, physical,
                    sample.unwrap(), observed, finished)
            },
        ensures
            completion.0.instance_id() == count.instance_id() && completion.0.key() == count.key(),
            completion.0.value().units == count.units() && completion.1.instance_id() == count.instance_id(),
            completion.0.value().actor == count.actor(),
            completion.1.done().key() == count.key(), completion.1.done().units() == count.units(),
            completion.1.done().actor() == count.actor(),
            completion.1.bitmap_sample() == sample,
            completion.1.bitmap_sample() == completion.1.done().bitmap_receipt(),
            completion.1.done().witnessed(lifo, count.key(), count.units(), count.entered(), count.decrement(), returned, finished),
    {
        let ghost bitmap = if let Some((physical, observed)) = returned {
            Some((physical, observed, sample.unwrap()))
        } else { None };
        let ghost done = DebtPaymentDone {
            key: count.key(), units: count.units(), actor: count.actor(), entered: count.entered(), decrement: count.decrement(), bitmap,
        };
        let ghost instance = count.instance_id();
        (count.into_payment(), Self { instance, done, sample })
    }

}

impl DebtPaymentDone {
    pub closed spec fn key(self) -> DebtKey { self.key }

    pub closed spec fn units(self) -> ReferenceUnits { self.units }

    pub closed spec fn actor(self) -> Option<SlotActor> { self.actor }

    pub closed spec fn bitmap_receipt(self) -> Option<bitmap_inventory::samples> {
        if self.bitmap.is_some() { Some(self.bitmap.unwrap().2) } else { None }
    }

    pub(in crate::pool::banked_lifo) proof fn project_bitmap(
        self, lifo: &BankedLifo, key: DebtKey, units: ReferenceUnits, entered: ThreadView, decrement: RecordDecrement,
        returned: Option<(IdRelease, ThreadView)>, finished: ThreadView,
    )
        requires self.witnessed(lifo, key, units, entered, decrement, returned, finished),
        ensures
            self.bitmap_receipt().is_some() == returned.is_some(),
            returned.is_some() == decrement.zero.is_some(),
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
        &&& returned.is_some() == decrement.zero.is_some()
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
