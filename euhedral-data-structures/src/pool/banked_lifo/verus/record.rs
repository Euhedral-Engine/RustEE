// verus: proven
//! Publication receipts for the atomic fields of a head record.

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::super::record::Record;

verus! {

pub ghost struct FieldWrites {
    pub debt: (AtomicPointsTo<u64>, StoreData),
    pub slot: (AtomicPointsTo<u32>, StoreData),
    pub birth: (AtomicPointsTo<u32>, StoreData),
    pub epoch: (AtomicPointsTo<u64>, StoreData),
}

impl FieldWrites {
    pub(in crate::pool::banked_lifo) open spec fn published(
        self, record: &Record, view: ThreadView, slot: u32, born: u32, epoch: usize, debt: usize,
    ) -> bool {
        &&& write_visible(self.debt, record.debt_loc(), debt as u64, view)
        &&& write_visible(self.slot, record.slot_loc(), slot, view)
        &&& write_visible(self.birth, record.birth_loc(), born, view)
        &&& write_visible(self.epoch, record.epoch_loc(), epoch as u64, view)
    }
}

pub(in crate::pool::banked_lifo) open spec fn write_visible<T>(write: (AtomicPointsTo<T>, StoreData), loc: CellId, value: T, view: ThreadView) -> bool {
    &&& write.0.loc() == loc
    &&& write.0.hist().get(write.1.timestamp) == Some((value, write.1.message_view))
    &&& write.0.get_timestamp(view).is_some()
    &&& write.0.get_timestamp(view).unwrap() >= write.1.timestamp
}

} // verus!
