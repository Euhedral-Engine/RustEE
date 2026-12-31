// verus: proven

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, StoreData};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

pub ghost struct SwitchRead {
    pub location: CellId,
    pub stopped: bool,
    pub before: ThreadView,
    pub after: ThreadView,
    pub load: LoadData,
}

pub ghost struct SwitchWrite {
    pub location: CellId,
    pub before: ThreadView,
    pub after: ThreadView,
    pub store: StoreData,
}

impl SwitchRead {
    pub open spec fn recorded_in(self, history: AtomicPointsTo<bool>) -> bool {
        self.location == history.loc() &&
            history.hist().get(self.load.timestamp) == Some((self.stopped, self.load.message_view))
    }
}

impl SwitchWrite {
    pub open spec fn recorded_in(self, history: AtomicPointsTo<bool>) -> bool {
        self.location == history.loc() &&
            history.hist().get(self.store.timestamp) == Some((true, self.store.message_view))
    }
}

pub proof fn acquire_observes_release(read: SwitchRead, write: SwitchWrite, history: AtomicPointsTo<bool>)
    requires
        read.load.order == Ordering::Acquire, write.store.order == Ordering::Release,
        read.load.timestamp == write.store.timestamp,
        read.recorded_in(history), write.recorded_in(history),
        read.after.contains(read.load.message_view), write.store.message_view == write.after,
    ensures read.after.contains(write.after),
{
}

pub ghost struct SeedDraw {
    pub location: CellId,
    pub sampled: u64,
    pub inserted: u64,
    pub before: ThreadView,
    pub after_load: ThreadView,
    pub after_store: ThreadView,
    pub load: LoadData,
    pub store: StoreData,
}

} // verus!
