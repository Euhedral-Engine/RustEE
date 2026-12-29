// verus: proven
//! Publication receipts for the atomic fields of a head record.

use core::sync::atomic::Ordering::AcqRel;

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, UpdateData, group_view_history, store_relaxed, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::tokens::InstanceId;

use super::backings::{BackingInvariant, RecordSupport};
use super::metadata::MetadataKey;
use super::refs_model::{RecordLease, ZeroReferenceCount};

use super::super::record::{NO_DEBT, Record};

use super::epoch_charges::epoch_charges;
use super::epoch_refs::EpochIdentity;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::pool::banked_lifo) type FieldWriter = GhostVar<FieldState>;

pub tracked struct VacantRecord {
    pub(in crate::pool::banked_lifo) tracked zero: ZeroReferenceCount,
    pub(in crate::pool::banked_lifo) tracked writer: FieldWriter,
    pub(in crate::pool::banked_lifo) tracked charge: Option<epoch_charges::slots>,
}

impl VacantRecord {
    pub(in crate::pool::banked_lifo) open spec fn fields_ready(self, key: MetadataKey, view: ThreadView) -> bool {
        &&& !key.is_epoch
        &&& self.zero.ready_at(key.refs, view)
        &&& self.writer.id() == key.writer
        &&& self.writer@.seen(view)
    }

    pub(in crate::pool::banked_lifo) open spec fn ready_at(self, key: MetadataKey, view: ThreadView) -> bool {
        self.returning_at(key, view) && self.zero.bitmap_ready()
    }

    pub(in crate::pool::banked_lifo) open spec fn returning_at(self, key: MetadataKey, view: ThreadView) -> bool {
        self.fields_ready(key, view) && self.charge.is_some() && key.record_charge(self.charge.unwrap())
    }

    pub(in crate::pool::banked_lifo) proof fn take_charge(
        tracked &mut self, key: MetadataKey, view: ThreadView,
    ) -> (tracked charge: epoch_charges::slots)
        requires old(self).ready_at(key, view),
        ensures key.record_charge(charge), final(self).fields_ready(key, view), final(self).charge.is_none(),
            final(self).zero.bitmap_ready(),
    {
        self.charge.tracked_take()
    }

    pub(in crate::pool::banked_lifo) proof fn forward_fields(&self, key: MetadataKey, before: ThreadView, after: ThreadView)
        requires self.fields_ready(key, before), after.contains(before),
        ensures self.fields_ready(key, after),
    {
        self.zero.forward(key.refs, before, after);
        self.writer@.forward(before, after);
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, key: MetadataKey, before: ThreadView, after: ThreadView)
        requires self.ready_at(key, before), after.contains(before),
        ensures self.ready_at(key, after),
    {
        self.forward_fields(key, before, after);
    }
}

pub(in crate::pool::banked_lifo) tracked enum EpochRead<'a> {
    Live(tracked &'a RecordSupport, tracked &'a BackingInvariant),
    Retired(tracked &'a RecordLease, tracked &'a ZeroReferenceCount),
}

impl<'a> EpochRead<'a> {
    pub(in crate::pool::banked_lifo) open spec fn allows(self, record: &Record, view: ThreadView, amount: u64) -> bool {
        match self {
            Self::Live(held, backing) => {
                &&& held.snapshot().is_some() && held.for_registry(backing.constant().1)
                &&& record.ref_count().backing_id() == backing.constant().1
                &&& backing.namespace() != record.namespace() && backing.namespace() != record.ref_count().namespace()
                &&& held.snapshot().unwrap().acquired(record.ref_count(), view, amount)
            },
            Self::Retired(lease, zero) => {
                &&& lease.key() == record.key()
                &&& lease.writer_matches()
                &&& lease.fields().seen(view)
                &&& lease.epoch_id_matches()
                &&& zero.ready(record.ref_count(), view)
            },
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn identity(self) -> EpochIdentity {
        match self {
            Self::Live(held, _) => held.snapshot().unwrap().publication.value().epoch,
            Self::Retired(lease, _) => lease.epoch_identity(),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn backing_namespace(self, fallback: int) -> int {
        match self {
            Self::Live(_, backing) => backing.namespace(),
            Self::Retired(_, _) => fallback,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn stamp(self) -> FieldStamp<u64> {
        match self {
            Self::Live(held, _) => held.snapshot().unwrap().publication.value().fields.epoch,
            Self::Retired(lease, _) => lease.fields().epoch,
        }
    }
}

pub ghost struct FieldStamp<T> {
    pub point: AtomicPointsTo<T>,
    pub last: nat,
}

impl<T> FieldStamp<T> {
    pub(in crate::pool::banked_lifo) open spec fn seen(self, view: ThreadView) -> bool {
        self.point.get_timestamp(view).is_some() && self.point.get_timestamp(view).unwrap() >= self.last
    }

    pub(in crate::pool::banked_lifo) proof fn forward(self, prior: ThreadView, later: ThreadView)
        requires self.seen(prior), later.contains(prior),
        ensures self.seen(later),
    {
        self.point.get_timestamp_monotonic(later, prior);
    }
}

pub ghost struct FieldState {
    pub debt: FieldStamp<u64>,
    pub first_debt: nat,
    pub slot: FieldStamp<u32>,
    pub birth: FieldStamp<u32>,
    pub epoch: FieldStamp<u64>,
}

impl FieldState {
    pub(in crate::pool::banked_lifo) open spec fn debt_suffix(self) -> bool {
        &&& self.first_debt <= self.debt.last
        &&& self.debt.point.hist().is_max_timestamp(self.debt.last)
        &&& forall|at: nat| self.first_debt <= at <= self.debt.last
            ==> #[trigger] self.debt.point.hist().contains_timestamp(at)
        &&& forall|at: nat| self.first_debt < at <= self.debt.last
            ==> #[trigger] self.debt.point.hist().value(at) == NO_DEBT as u64
    }

    pub(in crate::pool::banked_lifo) proof fn extend_debt_suffix(
        self, point: AtomicPointsTo<u64>, entered: ThreadView, returned: ThreadView, value: u64, event: UpdateData,
    ) -> (updated: Self)
        requires
            self.debt_suffix(), event.load_timestamp == self.debt.last,
            update_success(self.debt.point, point, entered, returned, value, NO_DEBT as u64, AcqRel, event),
        ensures
            updated == (Self { debt: FieldStamp { point, last: event.load_timestamp + 1 }, ..self }),
            updated.debt_suffix(),
    {
        let before = self.debt.point;
        let last = event.load_timestamp + 1;
        assert(point.hist().contains_timestamp(last));
        assert forall|at: nat| #[trigger] point.hist().contains_timestamp(at) implies at <= last by {
            if at != last { assert(before.hist().contains_timestamp(at)); }
        }
        assert forall|at: nat| self.first_debt <= at <= last implies #[trigger] point.hist().contains_timestamp(at) by {
            if at != last { assert(before.hist().contains_timestamp(at)); }
        }
        assert forall|at: nat| self.first_debt < at <= last implies #[trigger] point.hist().value(at) == NO_DEBT as u64 by {
            if at != last { assert(before.hist().value(at) == NO_DEBT as u64); }
        }
        Self { debt: FieldStamp { point, last }, ..self }
    }

    pub(in crate::pool::banked_lifo) open spec fn same_publication(self, original: Self) -> bool {
        &&& self.slot == original.slot
        &&& self.birth == original.birth
        &&& self.epoch == original.epoch
        &&& self.first_debt == original.debt.last
        &&& self.debt.point.loc() == original.debt.point.loc()
        &&& self.debt.point.hist().get(self.first_debt) == original.debt.point.hist().get(original.debt.last)
    }

    pub(in crate::pool::banked_lifo) open spec fn seen(self, view: ThreadView) -> bool {
        &&& self.debt.seen(view)
        &&& self.slot.seen(view)
        &&& self.birth.seen(view)
        &&& self.epoch.seen(view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(self, prior: ThreadView, later: ThreadView)
        requires self.seen(prior), later.contains(prior),
        ensures self.seen(later),
    {
        self.debt.forward(prior, later);
        self.slot.forward(prior, later);
        self.birth.forward(prior, later);
        self.epoch.forward(prior, later);
    }
}

pub(in crate::pool::banked_lifo) proof fn newest_store<T>(
    prior: FieldStamp<T>, after: AtomicPointsTo<T>, entered: ThreadView, exited: ThreadView,
    value: T, store: StoreData,
) -> (next: FieldStamp<T>)
    requires
        prior.point.hist().is_max_timestamp(prior.last), prior.seen(entered),
        store_relaxed(prior.point, after, entered, exited, value, store.timestamp, store.message_view),
    ensures
        next.point == after, next.last == store.timestamp,
        next.point.hist().is_max_timestamp(next.last), next.seen(exited),
{
    assert(store.timestamp > prior.last);
    assert(after.hist().contains_timestamp(store.timestamp));
    assert forall|at: nat| #[trigger] after.hist().contains_timestamp(at) implies at <= store.timestamp by {
        if at != store.timestamp {
            assert(prior.point.hist().contains_timestamp(at));
        }
    }
    FieldStamp { point: after, last: store.timestamp }
}

pub ghost struct FieldWrites {
    pub debt: (AtomicPointsTo<u64>, StoreData),
    pub slot: (AtomicPointsTo<u32>, StoreData),
    pub birth: (AtomicPointsTo<u32>, StoreData),
    pub epoch: (AtomicPointsTo<u64>, StoreData),
}

impl FieldWrites {
    pub(in crate::pool::banked_lifo) open spec fn published(
        self, record: &Record, before: ThreadView, view: ThreadView, slot: u32, born: u32, epoch: usize, debt: usize,
    ) -> bool {
        &&& fresh_write_visible(self.debt, record.debt_loc(), debt as u64, before, view)
        &&& fresh_write_visible(self.slot, record.slot_loc(), slot, before, view)
        &&& fresh_write_visible(self.birth, record.birth_loc(), born, before, view)
        &&& fresh_write_visible(self.epoch, record.epoch_loc(), epoch as u64, before, view)
    }

    pub(in crate::pool::banked_lifo) open spec fn current(self, state: FieldState) -> bool {
        &&& state.debt == (FieldStamp { point: self.debt.0, last: self.debt.1.timestamp })
        &&& state.slot == (FieldStamp { point: self.slot.0, last: self.slot.1.timestamp })
        &&& state.birth == (FieldStamp { point: self.birth.0, last: self.birth.1.timestamp })
        &&& state.epoch == (FieldStamp { point: self.epoch.0, last: self.epoch.1.timestamp })
    }
}

pub(in crate::pool::banked_lifo) open spec fn fresh_write_visible<T>(
    write: (AtomicPointsTo<T>, StoreData), loc: CellId, value: T, before: ThreadView, view: ThreadView,
) -> bool {
    &&& write.0.loc() == loc
    &&& write.0.hist().get(write.1.timestamp) == Some((value, write.1.message_view))
    &&& write.0.hist().is_max_timestamp(write.1.timestamp)
    &&& (write.0.get_timestamp(before).is_none() || write.0.get_timestamp(before).unwrap() < write.1.timestamp)
    &&& write.0.get_timestamp(view).is_some()
    &&& write.0.get_timestamp(view).unwrap() >= write.1.timestamp
}

} // verus!
