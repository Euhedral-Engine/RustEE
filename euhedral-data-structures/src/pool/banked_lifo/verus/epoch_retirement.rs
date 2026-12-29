// verus: proven
//! Evidence returned after releasing a counted epoch pin.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, UpdateData, update_success};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::super::epoch::{Epoch, FieldInvariant};
use super::super::free_ids::FreeIds;
use super::super::trusted::EpochRefs;
use super::super::trusted::epoch_charges::epoch_charges;
use super::super::trusted::id_model::IdRelease;

use super::super::trusted::epoch_refs::EpochIdentity;

verus! {

pub(in crate::pool::banked_lifo) tracked struct EpochRetirement {
    tracked charge: epoch_charges::slots,
    tracked origin: EpochRefs::publications,
    ghost before: u64,
    ghost update: (AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData),
    ghost returned: Option<(IdRelease, ThreadView)>,
}

impl EpochRetirement {
    pub(in crate::pool::banked_lifo) closed spec fn origin(self) -> EpochRefs::publications { self.origin }

    pub(in crate::pool::banked_lifo) closed spec fn charge(self) -> epoch_charges::slots { self.charge }

    pub(in crate::pool::banked_lifo) open spec fn matches(self, epoch: EpochIdentity, charge: int) -> bool {
        epoch.birth == Some(self.origin().key()) && self.origin().value().key == epoch.key
            && self.charge().element() == charge && epoch.key.accepts_charge(self.charge())
    }

    pub(in crate::pool::banked_lifo) proof fn into_charge(tracked self) -> (tracked charge: epoch_charges::slots)
        ensures charge == self.charge(),
    {
        self.charge
    }

    pub(in crate::pool::banked_lifo) closed spec fn returned_slot(self) -> Option<(IdRelease, ThreadView)> {
        self.returned
    }

    pub(in crate::pool::banked_lifo) open spec fn returned_occupation(
        origin: EpochRefs::publications, returned: Option<(IdRelease, ThreadView)>,
    ) -> bool {
        returned.is_some() ==> {
            &&& origin.value().binding.is_some()
            &&& returned.unwrap().0.occupation == origin.value().binding.unwrap().occupation
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn witnessed(
        self, loc: CellId, ids: &FreeIds, id: usize, entered: ThreadView, finished: ThreadView,
    ) -> bool {
        &&& valid(loc, ids, id, entered, finished, self.before, self.update, self.returned)
        &&& Self::returned_occupation(self.origin, self.returned)
    }

    pub(in crate::pool::banked_lifo) proof fn new(
        epoch: &Epoch, tracked authority: &FieldInvariant,
        tracked charge: epoch_charges::slots, tracked origin: EpochRefs::publications,
        ids: &FreeIds, id: usize, entered: ThreadView, finished: ThreadView,
        before: u64, update: (AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData),
        returned: Option<(IdRelease, ThreadView)>,
    ) -> (tracked result: Self)
        requires
            epoch.wf(), epoch.owns_fields(*authority), epoch.ref_count().accepts(charge),
            origin.value().key == epoch.key(),
            valid(epoch.key().refs.0, ids, id, entered, finished, before, update, returned),
            Self::returned_occupation(origin, returned),
        ensures
            result.charge() == charge, result.origin() == origin, result.returned_slot() == returned,
            Self::returned_occupation(result.origin(), result.returned_slot()),
            result.witnessed(epoch.key().refs.0, ids, id, entered, finished),
    {
        Self { charge, origin, before, update, returned }
    }
}

pub(in crate::pool::banked_lifo) open spec fn valid(
    loc: CellId, ids: &FreeIds, id: usize, entered: ThreadView, finished: ThreadView,
    before: u64, update: (AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData),
    returned: Option<(IdRelease, ThreadView)>,
) -> bool {
    let (prior, after, event) = update;
    &&& before > 0
    &&& returned.is_some() == (before == 1)
    &&& prior.loc() == loc && after.loc() == loc
    &&& prior.hist().is_max_timestamp(event.load_timestamp)
    &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
    &&& event.success_order == Ordering::AcqRel
    &&& event.failure_order.is_none() && event.weak.is_none()
    &&& if returned.is_some() {
        let (released, cleaned) = returned.unwrap();
        &&& update_success(prior, after, entered, cleaned, before, 0, Ordering::AcqRel, event)
        &&& ids.released(id, released, cleaned, finished)
    } else {
        update_success(prior, after, entered, finished, before, (before - 1) as u64, Ordering::AcqRel, event)
    }
}

} // verus!
