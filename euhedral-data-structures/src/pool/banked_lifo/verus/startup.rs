// verus: proven
//! Initial ownership of the allocated link and metadata directories.

use vstd::prelude::*;

use super::super::BankedLifo;
use super::super::link::initial_links;
use super::super::trusted::epoch_charges::epoch_charges;
use super::super::trusted::{IdStart, LinkOwner};
use super::super::{epoch, record};
use euhedral_weak_memory::thread_view::ThreadView;

verus! {

pub(in crate::pool) open spec fn backing_namespace(
    records: (int, int, int, int), epochs: (int, int, int),
) -> int {
    let epoch_max = if epochs.0 > epochs.1 { epochs.0 } else { epochs.1 };
    if records.1 > epoch_max { records.1 + 1 } else { epoch_max + 1 }
}

pub(in crate::pool) tracked struct BankedInitial {
    pub(in crate::pool::banked_lifo) tracked owners: Map<nat, LinkOwner>,
    pub(in crate::pool::banked_lifo) tracked charges: epoch_charges::slots_set,
    pub(in crate::pool::banked_lifo) tracked record_start: IdStart::unstarted,
    pub(in crate::pool::banked_lifo) tracked epoch_start: IdStart::unstarted,
}

pub(in crate::pool) tracked struct BankedReady {
    pub(in crate::pool::banked_lifo) tracked records: IdStart::ready,
    pub(in crate::pool::banked_lifo) tracked epochs: IdStart::ready,
    pub(in crate::pool::banked_lifo) tracked charges: epoch_charges::slots_set,
    ghost epoch_ns: (int, int),
    ghost record_ns: (int, int, int),
}

impl BankedInitial {
    pub(in crate::pool) closed spec fn owners(self) -> Map<nat, LinkOwner> { self.owners }
}

impl BankedLifo {
    pub(in crate::pool) closed spec fn storage_ready(&self, ready: BankedReady) -> bool {
        &&& self.free_records.started(ready.records)
        &&& self.debt_custody@.constant().0 == self.free_records.start_id()
        &&& self.free_epochs.started(ready.epochs)
        &&& ready.charges.set() == Set::<int>::range(self.records@.len() as int, self.epochs@.len() as int)
        &&& record::directory(self.records@, self.free_records.keys(), ready.record_ns.0, ready.record_ns.1, ready.record_ns.2,
            (ready.charges.instance_id(), self.epochs@.len() as int), self.backing_id())
        &&& epoch::directory(self.epochs@, self.free_epochs.keys(), ready.epoch_ns.0, ready.epoch_ns.1,
            ready.charges.instance_id(), self.epochs@.len() as int, self.backing_id())
        &&& self.backing_budget() == ready.charges.instance_id()
        &&& self.backing_namespace() != ready.epoch_ns.0
        &&& self.backing_namespace() != ready.epoch_ns.1
        &&& self.backing_namespace() != ready.record_ns.1
    }

    pub(in crate::pool) proof fn split_initial(
        tracked &self, tracked initial: BankedInitial, view: ThreadView,
        record_ns: (int, int, int, int), epoch_ns: (int, int, int), link_ns: int,
        capacity: u32, full: bool,
    ) -> (tracked result: (Map<nat, LinkOwner>, BankedReady))
        requires self.prepared(initial, view, record_ns, epoch_ns, link_ns, capacity, full),
        ensures
            result.0 == initial.owners(), self.head_input(result.0, view, link_ns, full),
            !full ==> self.initial_loose_links(result.0, view, false),
            self.storage_ready(result.1), self.backing_namespace() == backing_namespace(record_ns, epoch_ns),
    {
        self.confirm_head_input(initial.owners(), view, link_ns, full);
        let tracked records = self.free_records.start(initial.record_start);
        let tracked epochs = self.free_epochs.start(initial.epoch_start);
        (initial.owners, BankedReady { records, epochs, charges: initial.charges, epoch_ns: (epoch_ns.0, epoch_ns.1),
            record_ns: (record_ns.0, record_ns.1, record_ns.2) })
    }

    pub(in crate::pool) closed spec fn prepared(
        &self, initial: BankedInitial, view: ThreadView,
        record_ns: (int, int, int, int), epoch_ns: (int, int, int), link_ns: int,
        capacity: u32, full: bool,
    ) -> bool {
        self.has_initialized_storage(initial, view, record_ns, epoch_ns, link_ns, capacity, full)
    }

    pub(in crate::pool::banked_lifo) proof fn confirm_prepared(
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

    pub(in crate::pool::banked_lifo) open spec fn has_initialized_storage(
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
        &&& self.debt_custody@.constant().0 == self.free_records.start_id()
        &&& self.free_epochs.wf() && self.free_epochs.capacity() == epoch_count
        &&& self.free_records.namespace() == record_ns.3 && self.free_epochs.namespace() == epoch_ns.2
        &&& record::directory(self.records@, self.free_records.keys(), record_ns.0, record_ns.1, record_ns.2,
            (initial.charges.instance_id(), epoch_count), self.backing_id())
        &&& epoch::directory(self.epochs@, self.free_epochs.keys(), epoch_ns.0, epoch_ns.1,
            initial.charges.instance_id(), epoch_count, self.backing_id())
        &&& self.backing_budget() == initial.charges.instance_id()
        &&& self.backing_namespace() == backing_namespace(record_ns, epoch_ns)
        &&& initial.record_start.instance_id() == self.free_records.start_id()
        &&& initial.epoch_start.instance_id() == self.free_epochs.start_id()
        &&& initial.charges.set() == Set::<int>::range(record_count, epoch_count)
    }
}

} // verus!
