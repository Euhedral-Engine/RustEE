// verus: proven
//! Initial ownership of the allocated link and metadata directories.

use vstd::prelude::*;

use super::super::link::initial_links;
use super::super::trusted::epoch_charges::epoch_charges;
use super::super::trusted::{IdStart, LinkOwner};
use super::super::{epoch, record};
use super::BankedLifo;
use euhedral_weak_memory::thread_view::ThreadView;

verus! {

pub(in crate::pool) tracked struct BankedInitial {
    pub(super) tracked owners: Map<nat, LinkOwner>,
    pub(in crate::pool::banked_lifo) tracked charges: epoch_charges::slots_set,
    pub(in crate::pool::banked_lifo) tracked record_start: IdStart::unstarted,
    pub(in crate::pool::banked_lifo) tracked epoch_start: IdStart::unstarted,
}

impl BankedInitial {
    pub(in crate::pool) closed spec fn owners(self) -> Map<nat, LinkOwner> { self.owners }
}

impl BankedLifo {
    pub(in crate::pool) closed spec fn prepared(
        &self, initial: BankedInitial, view: ThreadView,
        record_ns: (int, int, int, int), epoch_ns: (int, int, int), link_ns: int,
        capacity: u32, full: bool,
    ) -> bool {
        self.has_initialized_storage(initial, view, record_ns, epoch_ns, link_ns, capacity, full)
    }

    pub(super) proof fn confirm_prepared(
        &self, initial: BankedInitial, view: ThreadView,
        record_ns: (int, int, int, int), epoch_ns: (int, int, int), link_ns: int,
        capacity: u32, full: bool,
    )
        requires self.has_initialized_storage(initial, view, record_ns, epoch_ns, link_ns, capacity, full),
        ensures
            self.prepared(initial, view, record_ns, epoch_ns, link_ns, capacity, full),
            self.head_input(initial.owners(), view, link_ns, full),
    {
        self.confirm_head_input(initial.owners(), view, link_ns, full);
    }

    pub(super) open spec fn has_initialized_storage(
        &self, initial: BankedInitial, view: ThreadView,
        record_ns: (int, int, int, int), epoch_ns: (int, int, int), link_ns: int,
        capacity: u32, full: bool,
    ) -> bool {
        let record_count = 2 * (capacity as int);
        let epoch_count = 3 * (capacity as int);
        &&& self.encoding.wf() && self.encoding.capacity() == capacity
        &&& self.records@.len() == record_count && self.epochs@.len() == epoch_count
        &&& self.links@.len() == capacity
        &&& initial_links(self.links@, initial.owners, view, capacity, full, link_ns)
        &&& self.free_records.wf() && self.free_records.capacity() == record_count
        &&& self.free_epochs.wf() && self.free_epochs.capacity() == epoch_count
        &&& self.free_records.namespace() == record_ns.3 && self.free_epochs.namespace() == epoch_ns.2
        &&& record::directory(self.records@, self.free_records.keys(), record_ns.0, record_ns.1, record_ns.2)
        &&& epoch::directory(self.epochs@, self.free_epochs.keys(), epoch_ns.0, epoch_ns.1,
            initial.charges.instance_id(), epoch_count)
        &&& initial.record_start.instance_id() == self.free_records.start_id()
        &&& initial.epoch_start.instance_id() == self.free_epochs.start_id()
        &&& initial.charges.set() == Set::<int>::range(0, epoch_count)
    }
}

} // verus!
