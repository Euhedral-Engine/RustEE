// verus: proven
//! Callback-local owners retain values by epoch.

use self::native::CellContents;
use self::native::{
    ErasedPtr, Value, WeakValue, clone_strong, data_ptr, downgrade, duplicate_weak, erased_ptr,
    project_data, upgrade,
};
use self::native::{
    ManagedRefCell, borrow_contents, borrow_shared_contents, release_shared, return_contents,
};
#[cfg(verus_keep_ghost)]
use self::native::{
    data_address, exclusive_owner, exclusive_value, pointer_allocation, shared_owner, shared_value,
    stored_type, stored_value, strong_allocation, weak_allocation,
};
#[cfg(verus_keep_ghost)]
use std::cell::Ref;
use std::cell::{RefCell, RefMut};
use std::mem::MaybeUninit;
use std::sync::Arc;
use vstd::prelude::*;

#[path = "view_read.rs"]
pub(super) mod read;

#[path = "view_epoch.rs"]
pub(super) mod epoch;
use super::identity::{AllocationReceipt, IdentityAllocator};
use epoch::{CellEpoch, EpochFact, EpochLabel};
use vstd::resource::Loc;

#[path = "view_cold.rs"]
pub(super) mod cold;

#[path = "verus/view_native.rs"]
pub(super) mod native;

verus! {

pub(super) const HELD_INLINE: usize = 8;

pub(super) struct Slots<T> {
    values: Vec<Option<T>>,
    epochs: Vec<u64>,
    free: Vec<usize>,
    #[allow(dead_code, reason = "erased persistent slot type facts")]
    stamps: Tracked<Map<u64, EpochFact>>,
    #[allow(dead_code, reason = "erased epoch allocator domain")]
    domain: Ghost<Option<Loc>>,
}

impl<T> Slots<T> {
    pub(super) closed spec fn epoch_list(&self) -> Seq<u64> { self.epochs@ }

    pub(super) closed spec fn value_list(&self) -> Seq<Option<T>> { self.values@ }

    pub(super) closed spec fn stamps(&self) -> Map<u64, EpochFact> { self.stamps@ }

    pub(super) closed spec fn domain(&self) -> Option<Loc> { self.domain@ }

    pub(super) closed spec fn has_stamps(&self) -> bool {
        &&& forall|number: u64| #[trigger] self.stamps().contains_key(number)
            ==> self.stamps()[number]@ == number
                && self.domain() == Some(self.stamps()[number].id())
        &&& forall|i: int| 0 <= i < self.epoch_list().len()
            && (#[trigger] self.epoch_list()[i]) > 0
            ==> self.stamps().contains_key(self.epoch_list()[i])
    }

    proof fn stamp_at(&self, id: usize)
        requires self.has_stamps(), id < self.epoch_list().len(), self.epoch_list()[id as int] > 0,
        ensures
            self.stamps().contains_key(self.epoch_list()[id as int]),
            self.stamps()[self.epoch_list()[id as int]]@ == self.epoch_list()[id as int],
    {}

    pub(super) closed spec fn free_list(&self) -> Seq<usize> { self.free@ }

    pub(super) closed spec fn has_epoch(&self, id: usize, epoch: u64) -> bool {
        &&& epoch > 0
        &&& id < self.epochs@.len()
        &&& self.epochs@[id as int] == epoch
    }

    pub(super) closed spec fn valid(&self) -> bool {
        &&& self.values@.len() == self.epochs@.len()
        &&& self.free@.no_duplicates()
        &&& forall|i: int| 0 <= i < self.free@.len()
            ==> (#[trigger] self.free@[i]) < self.epochs@.len()
                && self.epochs@[self.free@[i] as int] == 0
                && self.values@[self.free@[i] as int].is_none()
        &&& forall|id: usize| id < self.epochs@.len() && #[trigger] self.epochs@[id as int] == 0
            ==> self.free@.contains(id)
    }

    pub(super) const fn new() -> (slots: Self)
        ensures slots.valid(), slots.has_stamps(), slots.stamps() == Map::<u64, EpochFact>::empty(),
            slots.epoch_list().len() == 0, slots.value_list().len() == 0,
            slots.epoch_list().len() == 0,
    {
        Self {
            values: Vec::new(),
            epochs: Vec::new(),
            free: Vec::new(),
            stamps: Tracked(Map::tracked_empty()),
            domain: Ghost(None),
        }
    }

    pub(super) fn allocate(&mut self, epoch: u64) -> (id: usize)
        requires old(self).valid(), epoch > 0,
        ensures
            final(self).valid(),
            final(self).stamps() == old(self).stamps(),
            final(self).domain() == old(self).domain(),
            final(self).has_epoch(id, epoch),
            final(self).value_list()[id as int].is_none(),
            if old(self).free_list().len() == 0 {
                &&& id as int == old(self).epoch_list().len()
                &&& final(self).free_list() == old(self).free_list()
                &&& final(self).epoch_list() == old(self).epoch_list().push(epoch)
                &&& final(self).value_list() == old(self).value_list().push(None)
            } else {
                &&& id == old(self).free_list().last()
                &&& old(self).epoch_list()[id as int] == 0
                &&& final(self).free_list() == old(self).free_list().drop_last()
                &&& final(self).epoch_list() == old(self).epoch_list().update(id as int, epoch)
                &&& final(self).value_list() == old(self).value_list()
            },

    {
        match self.free.pop() {
            Some(id) => {
                self.epochs.set(id, epoch);
                proof {
                    let before = old(self).free@;
                    assert forall|other: usize| other < self.epochs@.len()
                        && #[trigger] self.epochs@[other as int] == 0
                        implies self.free@.contains(other) by {
                        assert(other != id);
                        assert(old(self).epochs@[other as int] == 0);
                        assert(before.contains(other));
                        let position = choose|i: int| 0 <= i < before.len() && before[i] == other;
                        assert(position < self.free@.len());
                        assert(self.free@[position] == other);
                    }
                }
                id
            }
            None => {
                let id = self.values.len();
                self.values.push(None);
                self.epochs.push(epoch);
                proof {
                    assert forall|other: usize| other < self.epochs@.len()
                        && #[trigger] self.epochs@[other as int] == 0
                        implies self.free@.contains(other) by {
                        assert(other != id);
                        assert(old(self).epochs@[other as int] == 0);
                    }
                }
                id
            }
        }
    }

    pub(super) fn get(&self, id: usize, epoch: u64) -> (value: Option<&T>)
        requires self.valid(),
        ensures
            value.is_some() <==> self.has_epoch(id, epoch) && self.value_list()[id as int].is_some(),
            value.is_some() ==> *value.unwrap() == self.value_list()[id as int].unwrap(),
    {
        if epoch == 0 || id >= self.epochs.len() || self.epochs[id] != epoch {
            return None;
        }
        self.values[id].as_ref()
    }

    pub(super) fn values(&self) -> (values: &[Option<T>])
        ensures values@ == self.value_list(),
    {
        &self.values
    }

    pub(super) fn epochs(&self) -> (epochs: &[u64])
        ensures epochs@ == self.epoch_list(),
    {
        &self.epochs
    }

    pub(super) fn replace(&mut self, id: usize, value: Option<T>) -> (previous: Option<T>)
        requires old(self).valid(), id < old(self).epoch_list().len(), old(self).epoch_list()[id as int] > 0,
        ensures
            final(self).valid(),
            final(self).stamps() == old(self).stamps(),
            final(self).domain() == old(self).domain(),
            final(self).epoch_list() == old(self).epoch_list(),
            final(self).free_list() == old(self).free_list(),
            final(self).value_list() == old(self).value_list().update(id as int, value),
            previous == old(self).value_list()[id as int],
    {
        let mut exchanged = value;
        self.values.set_and_swap(id, &mut exchanged);
        exchanged
    }

    pub(super) fn retire(&mut self, id: usize) -> (value: Option<T>)
        requires old(self).valid(), id < old(self).epoch_list().len(), old(self).epoch_list()[id as int] > 0,
        ensures
            final(self).valid(),
            final(self).stamps() == old(self).stamps(),
            final(self).domain() == old(self).domain(),
            value == old(self).value_list()[id as int],
            final(self).epoch_list() == old(self).epoch_list().update(id as int, 0),
            final(self).value_list() == old(self).value_list().update(id as int, None),
            final(self).free_list() == old(self).free_list().push(id),

    {
        self.epochs.set(id, 0);
        let mut value = None;
        self.values.set_and_swap(id, &mut value);
        self.free.push(id);
        proof {
            let before = old(self).free@;
            assert forall|other: usize| other < self.epochs@.len()
                && #[trigger] self.epochs@[other as int] == 0
                implies self.free@.contains(other) by {
                let position = if other == id {
                    before.len() as int
                } else {
                    assert(old(self).epochs@[other as int] == 0);
                    assert(before.contains(other));
                    choose|i: int| 0 <= i < before.len() && before[i] == other
                };
                assert(self.free@[position] == other);
            }
        }
        value
    }
}


impl Slots<Value> {
    pub(super) closed spec fn values_typed(&self) -> bool {
        forall|i: int| 0 <= i < self.value_list().len()
            && (#[trigger] self.value_list()[i]).is_some()
            ==> self.epoch_list()[i] > 0
                && self.stamps()[self.epoch_list()[i]].label()(strong_allocation(&self.value_list()[i].unwrap()))
    }

    pub(super) fn new_values(_allocator: &IdentityAllocator<EpochLabel>) -> (slots: Self)
        ensures slots.valid(), slots.has_stamps(), slots.values_typed(),
            slots.domain() == Some(_allocator.receipt_domain()),
    {
        let mut slots = Self::new();
        slots.domain = Ghost(Some(_allocator.receipt_domain()));
        slots
    }


    pub(super) fn allocate_typed<T>(
        &mut self,
        number: u64,
        Tracked(receipt): Tracked<Option<AllocationReceipt<EpochLabel>>>,
    ) -> (issued: (usize, CellEpoch<T>))
        requires old(self).valid(), old(self).has_stamps(), old(self).values_typed(),
            receipt.is_some(), receipt.unwrap()@ == number, number > 0,
            old(self).domain() == Some(receipt.unwrap().id()),
        ensures
            final(self).valid(), final(self).has_stamps(), final(self).values_typed(),
            issued.1.number() == number,
            final(self).has_epoch(issued.0, number),
            final(self).domain() == old(self).domain(),
            !old(self).stamps().contains_key(number),
            final(self).stamps() == old(self).stamps().insert(number, final(self).stamps()[number]),
            final(self).stamps()[number]@ == number,
            final(self).stamps()[number].id() == issued.1.publication().id(),
            final(self).stamps()[number].label() == (|allocation: nat| stored_type::<T>(allocation)),
            final(self).value_list()[issued.0 as int].is_none(),
            if old(self).free_list().len() == 0 {
                &&& issued.0 as int == old(self).epoch_list().len()
                &&& final(self).free_list() == old(self).free_list()
                &&& final(self).epoch_list() == old(self).epoch_list().push(number)
                &&& final(self).value_list() == old(self).value_list().push(None)
            } else {
                &&& issued.0 == old(self).free_list().last()
                &&& old(self).epoch_list()[issued.0 as int] == 0
                &&& final(self).free_list() == old(self).free_list().drop_last()
                &&& final(self).epoch_list() == old(self).epoch_list().update(issued.0 as int, number)
                &&& final(self).value_list() == old(self).value_list()
            },
    {
        let tracked mut receipt = receipt.tracked_unwrap();
        proof {
            if self.stamps().contains_key(number) {
                let tracked previous = self.stamps.borrow().tracked_borrow(number);
                receipt.distinct_from_publication(previous);
            }
        }
        let epoch = CellEpoch::bind(number, Tracked(receipt));
        let id = self.allocate(number);
        proof {
            let tracked fact = epoch.duplicate();
            self.stamps.borrow_mut().tracked_insert(number, fact);
        }
        (id, epoch)
    }

    #[inline]
    pub(super) fn epoch_fact(&self, id: usize) -> (stamp: (u64, Tracked<Option<EpochFact>>))
        requires self.valid(), self.has_stamps(), id < self.epoch_list().len(),
        ensures stamp.0 == self.epoch_list()[id as int],
            stamp.1@.is_some() <==> stamp.0 != 0,
            stamp.1@.is_some() ==> stamp.1@.unwrap()@ == stamp.0,
            stamp.1@.is_some() ==> stamp.1@.unwrap().label() == self.stamps()[stamp.0].label(),
            stamp.1@.is_some() ==> stamp.1@.unwrap().id() == self.stamps()[stamp.0].id(),
    {
        let epoch = self.epochs[id];
        let tracked mut fact = None;
        proof {
            if epoch != 0 {
                fact = Some(self.stamps.borrow().tracked_borrow(epoch).duplicate());
            }
        }
        (epoch, Tracked(fact))
    }

    pub(super) closed spec fn typed_at<T>(&self, id: usize, epoch: u64) -> bool {
        &&& self.has_epoch(id, epoch)
        &&& self.value_list()[id as int].is_some()
        &&& stored_type::<T>(self.allocation(id))
    }

    pub(super) closed spec fn allocation(&self, id: usize) -> nat {
        strong_allocation(&self.value_list()[id as int].unwrap())
    }

    pub(super) fn retire_typed(&mut self, id: usize) -> (owner: Option<Value>)
        requires old(self).valid(), old(self).values_typed(), old(self).has_stamps(),
            id < old(self).epoch_list().len(), old(self).epoch_list()[id as int] > 0,
        ensures final(self).valid(), final(self).values_typed(), final(self).has_stamps(),
            final(self).domain() == old(self).domain(),
            final(self).stamps() == old(self).stamps(),
            final(self).epoch_list() == old(self).epoch_list().update(id as int, 0),
            final(self).value_list() == old(self).value_list().update(id as int, None),
            final(self).free_list() == old(self).free_list().push(id),
            owner == old(self).value_list()[id as int],
    {
        self.retire(id)
    }

    /// Installs the typed owner and returns the displaced owner.
    pub(super) fn set_typed<T: Send + Sync + 'static>(
        &mut self,
        id: usize,
        _epoch: &CellEpoch<T>,
        value: Option<Arc<T>>,
    ) -> (previous: Option<Value>)
        requires
            old(self).valid(),
            old(self).has_epoch(id, _epoch.number()),
            old(self).has_stamps(),
            old(self).values_typed(),
            old(self).stamps()[_epoch.number()].id() == _epoch.publication().id(),
        ensures
            final(self).valid(),
            final(self).has_epoch(id, _epoch.number()),
            final(self).has_stamps(),
            final(self).values_typed(),
            final(self).stamps() == old(self).stamps(),
            final(self).domain() == old(self).domain(),
            final(self).epoch_list() == old(self).epoch_list(),
            final(self).free_list() == old(self).free_list(),
            previous == old(self).value_list()[id as int],
            final(self).value_list()[id as int].is_some() == value.is_some(),
            value.is_some() ==> {
                let allocation = final(self).allocation(id);
                &&& stored_type::<T>(allocation)
                &&& stored_value::<T>(allocation) == *value.unwrap()
            },
            forall|other: int| 0 <= other < old(self).value_list().len() && other != id
                ==> (#[trigger] final(self).value_list()[other]) == old(self).value_list()[other],
    {
        proof {
            self.stamp_at(id);
            assert(self.epoch_list()[id as int] == _epoch.number());
            let tracked fact = self.stamps.borrow().tracked_borrow(_epoch.number());
            _epoch.matches_publication(fact);
        }
        self.replace(id, value.map(Value::erase))
    }

    pub(super) fn project<T: Send + Sync + 'static>(&self, id: usize, epoch: u64)
        -> (value: Option<&T>)
        requires self.valid(),
        ensures
            value.is_some() <==> self.typed_at::<T>(id, epoch),
            value.is_some() ==> *value.unwrap() == stored_value::<T>(self.allocation(id)),
    {
        self.get(id, epoch)?.project()
    }

    pub(super) fn clone_typed<T: Send + Sync + 'static>(&self, id: usize, epoch: u64)
        -> (value: Option<Arc<T>>)
        requires self.valid(),
        ensures
            value.is_some() <==> self.typed_at::<T>(id, epoch),
            value.is_some() ==> *value.unwrap() == stored_value::<T>(self.allocation(id)),
    {
        clone_strong(self.get(id, epoch)?).downcast()
    }
}

pub(super) enum SnapshotSlot {
    Empty,
    Full(Value),
    Light(WeakValue),
}

pub(super) struct PublishedSlot {
    epoch: u64,
    slot: SnapshotSlot,
    #[allow(dead_code, reason = "erased published type fact")]
    fact: Tracked<Option<EpochFact>>,
}

impl PublishedSlot {
    pub(super) closed spec fn number(&self) -> u64 { self.epoch }

    pub(super) closed spec fn owner(&self) -> SnapshotSlot { self.slot }

    pub(super) closed spec fn publication(&self) -> Option<EpochFact> { self.fact@ }

    pub(super) closed spec fn well_typed(&self) -> bool {
        &&& self.fact@.is_some() <==> self.epoch > 0
        &&& self.fact@.is_some() ==> self.fact@.unwrap()@ == self.epoch
        &&& match &self.slot {
            SnapshotSlot::Empty => true,
            SnapshotSlot::Full(owner) => self.fact@.is_some()
                && self.fact@.unwrap().label()(strong_allocation(owner)),
            SnapshotSlot::Light(owner) => self.fact@.is_some()
                && self.fact@.unwrap().label()(weak_allocation(owner)),
        }
    }
}

impl Slots<Value> {
    pub(super) fn publish(&self, id: usize, light: bool) -> (published: PublishedSlot)
        requires
            self.valid(), self.has_stamps(), self.values_typed(), id < self.epoch_list().len(),
        ensures
            published.well_typed(),
            published.number() == self.epoch_list()[id as int],
            published.publication().is_some() ==> {
                &&& published.publication().unwrap().id() == self.stamps()[published.number()].id()
                &&& published.publication().unwrap().label() == self.stamps()[published.number()].label()
            },
            !light ==> !(published.owner() is Light),
            light ==> !(published.owner() is Full),
            match self.value_list()[id as int] {
                None => published.owner() is Empty,
                Some(owner) if light => published.owner() is Light
                    && weak_allocation(&published.owner()->Light_0) == strong_allocation(&owner),
                Some(owner) => published.owner() is Full
                    && strong_allocation(&published.owner()->Full_0) == strong_allocation(&owner),
            },
    {
        let (epoch, fact) = self.epoch_fact(id);
        let slot = SnapshotSlot::for_reader(self.values[id].as_ref(), light);
        PublishedSlot { epoch, slot, fact }
    }

    pub(super) fn snapshot(&self, light: bool) -> (entries: Vec<SnapshotEntry<EntryValue>>)
        requires self.valid(), self.has_stamps(), self.values_typed(),
        ensures
            snapshot_valid(entries@, self.domain(), !light),
            entries@.len() == self.epoch_list().len(),
    {
        let epochs = self.epochs();
        let mut entries = Vec::with_capacity(epochs.len());
        let mut id = 0;
        while id < epochs.len()
            invariant
                self.valid(), self.has_stamps(), self.values_typed(),
                epochs@ == self.epoch_list(), id <= epochs.len(),
                entries@.len() == id,
                snapshot_valid(entries@, self.domain(), !light),
            decreases epochs.len() - id,
        {
            entries.push(SnapshotEntry::from_published(self.publish(id, light)));
            id += 1;
        }
        entries
    }

}

pub(super) struct EntryValue {
    raw_ptr: *const (),
    pub(super) slot: SnapshotSlot,
    #[allow(dead_code, reason = "erased snapshot type fact")]
    fact: Tracked<Option<EpochFact>>,
}

impl EntryValue {
    pub(super) closed spec fn owned_slot(&self) -> SnapshotSlot { self.slot }

    pub(super) closed spec fn valid(&self) -> bool {
        match &self.slot {
            SnapshotSlot::Full(owner) => self.raw_ptr == data_address(owner) && self.raw_ptr.addr() != 0,
            _ => self.raw_ptr.addr() == 0,
        }
    }

    pub(super) const fn empty() -> (entry: Self)
        ensures entry.valid(), entry.owned_slot() is Empty,
    {
        Self { raw_ptr: core::ptr::null(), slot: SnapshotSlot::Empty, fact: Tracked(None) }
    }

    #[inline]
    fn new(published: PublishedSlot) -> (entry: Self)
        requires published.well_typed(),
        ensures
            entry.valid(), entry.owned_slot() == published.owner(),
            entry.publication() == published.publication(),
            entry.typed_owner(),
    {
        let raw_ptr = match &published.slot {
            SnapshotSlot::Full(owner) => data_ptr(owner),
            _ => core::ptr::null(),
        };
        Self { raw_ptr, slot: published.slot, fact: published.fact }
    }

    pub(super) closed spec fn publication(&self) -> Option<EpochFact> { self.fact@ }

    pub(super) closed spec fn typed_owner(&self) -> bool {
        match &self.slot {
            SnapshotSlot::Full(owner) => self.fact@.is_some()
                && self.fact@.unwrap().label()(strong_allocation(owner)),
            SnapshotSlot::Light(owner) => self.fact@.is_some()
                && self.fact@.unwrap().label()(weak_allocation(owner)),
            SnapshotSlot::Empty => true,
        }
    }

    /// Projects an entry whose matching epoch has established the payload type.
    #[inline]
    pub(super) unsafe fn project_full<T: Send + Sync + 'static>(&self) -> (value: Option<&T>)
        requires
            self.valid(),
            self.owned_slot() is Full ==> stored_type::<T>(strong_allocation(&self.owned_slot()->Full_0)),
        ensures
            value.is_some() <==> self.owned_slot() is Full,
            value.is_some() ==> *value.unwrap() == stored_value::<T>(strong_allocation(&self.owned_slot()->Full_0)),
    {
        match &self.slot {
            // SAFETY: a real borrow retains the Arc with the selected epoch's type.
            SnapshotSlot::Full(owner) => Some(unsafe { project_data(self.raw_ptr, owner) }),
            _ => None,
        }
    }
}

pub(super) enum FullRead<'a, T> {
    Missing,
    Present(Option<&'a T>),
}

pub(super) closed spec fn snapshot_entry(
    entry: SnapshotEntry<EntryValue>, domain: Option<Loc>, full: bool,
) -> bool {
    &&& entry.value.valid()
    &&& entry.value.typed_owner()
    &&& full ==> !(entry.value.owned_slot() is Light)
    &&& entry.value.publication().is_some() <==> entry.epoch > 0
    &&& entry.value.publication().is_some() ==> {
        &&& entry.value.publication().unwrap()@ == entry.epoch
        &&& domain == Some(entry.value.publication().unwrap().id())
    }
}

pub(super) closed spec fn snapshot_valid(
    entries: Seq<SnapshotEntry<EntryValue>>, domain: Option<Loc>, full: bool,
) -> bool {
    forall|i: int| 0 <= i < entries.len() ==> snapshot_entry(#[trigger] entries[i], domain, full)
}

pub(super) closed spec fn typed_entry<T>(
    entries: &[SnapshotEntry<EntryValue>], id: usize, cell: &CellEpoch<T>,
) -> bool {
    id < entries@.len() && entries@[id as int].epoch == cell.number() ==> {
        let entry = entries@[id as int].value;
        &&& entry.valid()
        &&& entry.typed_owner()
        &&& !(entry.owned_slot() is Light)
        &&& entry.publication().is_some() ==> {
            &&& entry.publication().unwrap()@ == cell.number()
            &&& entry.publication().unwrap().id() == cell.publication().id()
        }
    }
}

#[inline]
pub(super) unsafe fn read_full<'entries, T: Send + Sync + 'static>(
    entries: &'entries [SnapshotEntry<EntryValue>], id: usize, cell: &CellEpoch<T>,
) -> (read: FullRead<'entries, T>)
    requires snapshot_valid(entries@, Some(cell.publication().id()), true),

    ensures
        read is Missing <==> !(id < entries@.len() && entries@[id as int].epoch == cell.number()),
        read is Present ==> {
            let slot = entries@[id as int].value.owned_slot();
            &&& read->Present_0.is_some() <==> slot is Full
            &&& read->Present_0.is_some()
                ==> *read->Present_0.unwrap() == stored_value::<T>(strong_allocation(&slot->Full_0))
        },
{
    match snapshot_value(entries, id, cell.id()) {
        Some(entry) => {
            proof {
                assert(typed_entry(entries, id, cell));
                if entry.publication().is_some() {
                    let tracked stamp = entry.fact.borrow().tracked_borrow();
                    cell.matches_publication(stamp);
                }
            }
            // SAFETY: the live cell's type agrees with the persistent type of this entry.
            FullRead::Present(unsafe { entry.project_full() })
        }
        None => FullRead::Missing,
    }
}

pub(super) closed spec fn published_full(
    entry: SnapshotEntry<EntryValue>, source: Option<Value>, epoch: u64,
) -> bool {
    &&& entry.epoch == epoch
    &&& entry.value.valid()
    &&& match source {
        Some(value) => entry.value.owned_slot() is Full
            && strong_allocation(&entry.value.owned_slot()->Full_0) == strong_allocation(&value),
        None => entry.value.owned_slot() is Empty,
    }
}

pub(super) fn promote_snapshot(guard: &mut RefMut<'_, Vec<SnapshotEntry<EntryValue>>>, slots: &Slots<Value>)
    requires
        slots.valid(), slots.has_stamps(), slots.values_typed(),
        exclusive_value(old(guard))@.len() >= slots.epoch_list().len(),
        forall|i: int| slots.epoch_list().len() <= i < exclusive_value(old(guard))@.len()
            ==> snapshot_entry(#[trigger] exclusive_value(old(guard))@[i], slots.domain(), true),
    ensures
        snapshot_valid(exclusive_value(final(guard))@, slots.domain(), true),
        exclusive_owner(final(guard)) == exclusive_owner(old(guard)),
        exclusive_value(final(guard))@.len() == exclusive_value(old(guard))@.len(),
        forall|i: int| 0 <= i < slots.epoch_list().len()
            ==> published_full(#[trigger] exclusive_value(final(guard))@[i], slots.value_list()[i], slots.epoch_list()[i]),
        forall|i: int| slots.epoch_list().len() <= i < exclusive_value(old(guard))@.len()
            ==> (#[trigger] exclusive_value(final(guard))@[i]) == exclusive_value(old(guard))@[i],
{
    let entries = &mut **guard;
    let ghost before = entries@;
    let epochs = slots.epochs();
    let _values = slots.values();
    let mut i = 0;
    while i < epochs.len()
        invariant
            i <= epochs.len(),
            slots.valid(), slots.has_stamps(), slots.values_typed(),
            epochs@ == slots.epoch_list(),
            _values@ == slots.value_list(),
            epochs.len() == _values.len(),
            epochs.len() <= entries@.len(),
            entries@.len() == before.len(),
            forall|j: int| 0 <= j < i ==> snapshot_entry(#[trigger] entries@[j], slots.domain(), true),
            forall|j: int| 0 <= j < i ==> published_full(#[trigger] entries@[j], _values@[j], epochs@[j]),
            forall|j: int| i <= j < entries@.len() ==> (#[trigger] entries@[j]) == before[j],
        decreases epochs.len() - i,
    {
        let entry = SnapshotEntry::from_published(slots.publish(i, false));
        proof { assert(published_full(entry, _values@[i as int], epochs@[i as int])); }
        entries.set(i, entry);
        i += 1;
    }
}

pub(super) enum SlotRead<'a> {
    Empty,
    Pinned(Value),
    Expired(&'a WeakValue),
}

impl SnapshotSlot {
    pub(super) fn for_reader(value: Option<&Value>, light: bool) -> (slot: Self)
        ensures
            match value {
                None => slot is Empty,
                Some(owner) if light => slot is Light
                    && weak_allocation(&slot->Light_0) == strong_allocation(owner),
                Some(owner) => slot is Full
                    && strong_allocation(&slot->Full_0) == strong_allocation(owner),
            },
    {
        match value {
            None => Self::Empty,
            Some(owner) if light => Self::Light(downgrade(owner)),
            Some(owner) => Self::Full(clone_strong(owner)),
        }
    }

    pub(super) fn read(&self) -> (read: SlotRead<'_>)
        ensures
            match self {
                Self::Empty => read is Empty,
                Self::Full(owner) => read is Pinned
                    && strong_allocation(&read->Pinned_0) == strong_allocation(owner),
                Self::Light(weak) => match read {
                    SlotRead::Empty => false,
                    SlotRead::Pinned(owner) => strong_allocation(&owner) == weak_allocation(weak),
                    SlotRead::Expired(expired) => expired == weak,
                },
            },
    {
        match self {
            Self::Empty => SlotRead::Empty,
            Self::Full(owner) => SlotRead::Pinned(clone_strong(owner)),
            Self::Light(weak) => match upgrade(weak) {
                Some(owner) => SlotRead::Pinned(owner),
                None => SlotRead::Expired(weak),
            },
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(super) struct SnapshotEntry<T> {
    pub(super) epoch: u64,
    pub(super) value: T,
}

impl SnapshotEntry<EntryValue> {
    #[inline]
    pub(super) fn from_published(published: PublishedSlot) -> (entry: Self)
        requires published.well_typed(),
        ensures
            entry.epoch == published.number(),
            entry.value.owned_slot() == published.owner(),
            entry.value.publication() == published.publication(),
            entry.value.valid(), entry.value.typed_owner(),
            forall|domain: Option<Loc>, full: bool|
                (published.publication().is_some() ==> domain == Some(published.publication().unwrap().id()))
                && (full ==> !(published.owner() is Light))
                ==> snapshot_entry(entry, domain, full),
            entry.value.publication().is_some() ==> entry.value.publication().unwrap()@ == entry.epoch,
    {
        let epoch = published.epoch;
        Self { epoch, value: EntryValue::new(published) }
    }
}

/// Installs a published entry and returns the displaced owner.
#[inline]
pub(super) fn install_snapshot(
    guard: &mut RefMut<'_, Vec<SnapshotEntry<EntryValue>>>,
    id: usize,
    publication: PublishedSlot,
) -> (previous: SnapshotEntry<EntryValue>)
    requires id < exclusive_value(old(guard))@.len(), publication.well_typed(),
    ensures
        exclusive_owner(final(guard)) == exclusive_owner(old(guard)),
        exclusive_value(final(guard))@.len() == exclusive_value(old(guard))@.len(),
        previous == exclusive_value(old(guard))@[id as int],
        forall|other: int| 0 <= other < exclusive_value(final(guard))@.len() && other != id
            ==> (#[trigger] exclusive_value(final(guard))@[other]) == exclusive_value(old(guard))@[other],
        forall|domain: Option<Loc>, full: bool|
            snapshot_valid(exclusive_value(old(guard))@, domain, full)
                && (publication.publication().is_some() ==> domain == Some(publication.publication().unwrap().id()))
                && (full ==> !(publication.owner() is Light))
                ==> snapshot_valid(exclusive_value(final(guard))@, domain, full),
{
    let entries = &mut **guard;
    let mut previous = SnapshotEntry::from_published(publication);
    entries.set_and_swap(id, &mut previous);
    previous
}

#[inline]
pub(super) fn snapshot_value<T>(entries: &[SnapshotEntry<T>], id: usize, epoch: u64)
    -> (value: Option<&T>)
    ensures
        value.is_some() <==> id < entries@.len() && entries@[id as int].epoch == epoch,
        value.is_some() ==> *value.unwrap() == entries@[id as int].value,
{
    if id >= entries.len() {
        return None;
    }
    let entry = &entries[id];
    if entry.epoch == epoch {
        Some(&entry.value)
    } else {
        None
    }
}

pub(super) struct Held<T> {
    inline: [MaybeUninit<(u64, T)>; HELD_INLINE],
    used: usize,
    spill: Vec<(u64, T)>,
}

impl<T> Held<T> {
    pub(super) closed spec fn initialized(&self) -> bool {
        &&& self.used <= HELD_INLINE
        &&& forall|i: int| 0 <= i < self.used ==> #[trigger] self.inline@[i].mem_contents().is_init()
    }

    pub(super) closed spec fn appendable(&self) -> bool {
        self.initialized() && (self.used < HELD_INLINE ==> self.spill@.len() == 0)
    }

    pub(super) closed spec fn entries(&self) -> Seq<(u64, T)> {
        Seq::new(self.used as nat, |i: int| self.inline@[i].mem_contents().value()) + self.spill@
    }

    #[inline]
    pub(super) fn new() -> (held: Self)
        ensures held.appendable(), held.entries() == Seq::<(u64, T)>::empty(),
    {
        Self {
            inline: [
                MaybeUninit::uninit(),
                MaybeUninit::uninit(),
                MaybeUninit::uninit(),
                MaybeUninit::uninit(),
                MaybeUninit::uninit(),
                MaybeUninit::uninit(),
                MaybeUninit::uninit(),
                MaybeUninit::uninit(),
            ],
            used: 0,
            spill: Vec::new(),
        }
    }

    #[inline]
    pub(super) fn find(&self, epoch: u64) -> (value: Option<&T>)
        requires self.initialized(),
        ensures retained_value(self.entries(), epoch, value),
    {
        let mut i = 0;
        while i < self.used
            invariant
                self.initialized(),
                i <= self.used,
                forall|j: int| 0 <= j < i ==> (#[trigger] self.entries()[j]).0 != epoch,
            decreases self.used - i,
        {
            // SAFETY: push initializes every slot below used.
            let entry = unsafe { self.inline[i].assume_init_ref() };
            if entry.0 == epoch {
                proof {
                    assert(self.entries()[i as int] == *entry);
                    assert(retained_value(self.entries(), epoch, Some(&entry.1)));
                }
                return Some(&entry.1);
            }
            i += 1;
        }
        let result = retained(&self.spill, epoch);
        proof {
            assert(self.entries().skip(self.used as int) =~= self.spill@);
        }
        result
    }

    #[inline]
    pub(super) fn push(&mut self, epoch: u64, value: T)
        requires old(self).appendable(),
        ensures final(self).appendable(), final(self).entries() == old(self).entries().push((epoch, value)),
    {
        if self.used < HELD_INLINE {
            self.inline[self.used] = MaybeUninit::new((epoch, value));
            self.used += 1;
        } else {
            self.spill.push((epoch, value));
        }
        proof {
            assert(self.entries() =~= old(self).entries().push((epoch, value)));
        }
    }

    #[inline]
    fn release_inline(&mut self)
        requires old(self).initialized(),
        ensures final(self).initialized(),
            final(self).used == 0,
            final(self).spill@ == old(self).spill@,
            forall|i: int| 0 <= i < old(self).used
                ==> (#[trigger] final(self).inline@[i]).as_option().is_none(),
    {
        let ghost before = self.inline@;
        let mut i = 0;
        while i < self.used
            invariant
                i <= self.used <= HELD_INLINE,
                self.used == old(self).used,
                self.spill@ == old(self).spill@,
                before == old(self).inline@,
                forall|j: int| 0 <= j < i
                    ==> (#[trigger] self.inline@[j]).as_option().is_none(),
                forall|j: int| i <= j < self.used
                    ==> (#[trigger] self.inline@[j]) == before[j]
                        && self.inline@[j].mem_contents().is_init(),
            decreases self.used - i,
        {
            let mut slot = MaybeUninit::uninit();
            std::mem::swap(&mut self.inline[i], &mut slot);
            // SAFETY: the slot removed from the initialized prefix holds a value.
            let _value = unsafe { slot.assume_init() };
            i += 1;
        }
        self.used = 0;
    }

}

#[cfg(verus_keep_ghost)]
pub(super) type LightContents = CellContents<Held<Value>>;

pub(super) enum CacheFetch {
    Value(Value),
    Cold,
    Nothing,
}

pub(super) enum CacheRead<'a, T> {
    Answer(Option<&'a T>),
    Cold,
}

/// The light callback owns this cache until its references expire.
#[repr(transparent)]
pub(super) struct RetainedCache {
    cell: ManagedRefCell<Held<Value>>,
}

impl RetainedCache {
    pub(super) closed spec fn owns(&self, contents: &CellContents<Held<Value>>) -> bool {
        contents.matches(&self.cell) && contents.value().appendable()
    }
}

impl Held<Value> {
    #[inline]
    pub(super) fn pin(&self, epoch: u64) -> (pointer: Option<ErasedPtr>)
        requires self.initialized(),
        ensures retained_pointer(self.entries(), epoch, pointer),
    {
        let owner = self.find(epoch)?;
        Some(erased_ptr(owner))
    }

    #[inline]
    pub(super) fn retain(&mut self, epoch: u64, owner: Value) -> (pointer: ErasedPtr)
        requires old(self).appendable(),
        ensures
            final(self).appendable(),
            final(self).entries() == old(self).entries().push((epoch, owner)),
            pointer_allocation(&pointer) == strong_allocation(&owner),
    {
        let pointer = erased_ptr(&owner);
        self.push(epoch, owner);
        pointer
    }
}

pub(super) open spec fn retained_projection<T>(
    entries: Seq<(u64, Value)>, epoch: u64, read: Option<Option<&T>>,
) -> bool {
    match read {
        Some(value) => exists|i: int| {
            let owner = (#[trigger] entries[i]).1;
            let allocation = strong_allocation(&owner);
            &&& 0 <= i < entries.len()
            &&& entries[i].0 == epoch
            &&& forall|j: int| 0 <= j < i ==> (#[trigger] entries[j]).0 != epoch
            &&& value.is_some() <==> stored_type::<T>(allocation)
            &&& value.is_some() ==> *value.unwrap() == stored_value::<T>(allocation)
        },
        None => forall|i: int| 0 <= i < entries.len() ==> (#[trigger] entries[i]).0 != epoch,
    }
}

pub(super) open spec fn retained_pointer(
    entries: Seq<(u64, Value)>, epoch: u64, pointer: Option<ErasedPtr>,
) -> bool {
    match pointer {
        Some(pointer) => exists|i: int| 0 <= i < entries.len()
            && (#[trigger] entries[i]).0 == epoch
            && pointer_allocation(&pointer) == strong_allocation(&entries[i].1)
            && forall|j: int| 0 <= j < i ==> (#[trigger] entries[j]).0 != epoch,
        None => forall|i: int| 0 <= i < entries.len() ==> (#[trigger] entries[i]).0 != epoch,
    }
}

#[inline]
pub(super) fn cold_pin(entries: &[(u64, Value)], epoch: u64) -> (pointer: Option<ErasedPtr>)
    ensures retained_pointer(entries@, epoch, pointer),
{
    let owner = retained(entries, epoch)?;
    Some(erased_ptr(owner))
}

#[inline]
pub(super) fn retain_cold(entries: &mut Vec<(u64, Value)>, epoch: u64, owner: Value)
    -> (pointer: ErasedPtr)
    ensures
        final(entries)@ == old(entries)@.push((epoch, owner)),
        pointer_allocation(&pointer) == strong_allocation(&owner),
{
    let pointer = erased_ptr(&owner);
    entries.push((epoch, owner));
    pointer
}

pub(super) closed spec fn retained_value<T>(entries: Seq<(u64, T)>, epoch: u64, value: Option<&T>) -> bool {
    match value {
        Some(value) => exists|i: int| 0 <= i < entries.len()
            && (#[trigger] entries[i]) == (epoch, *value)
            && forall|j: int| 0 <= j < i ==> (#[trigger] entries[j]).0 != epoch,
        None => forall|i: int| 0 <= i < entries.len() ==> (#[trigger] entries[i]).0 != epoch,
    }
}

#[inline]
pub(super) fn retained<T>(entries: &[(u64, T)], epoch: u64) -> (value: Option<&T>)
    ensures retained_value(entries@, epoch, value),
{
    let mut i = 0;
    while i < entries.len()
        invariant
            i <= entries.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] entries@[j]).0 != epoch,
        decreases entries.len() - i,
    {
        let entry = &entries[i];
        if entry.0 == epoch {
            return Some(&entry.1);
        }
        i += 1;
    }
    None
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl<T> Drop for Held<T> {
    #[inline]
    fn drop(&mut self) {
        self.release_inline();
    }
}

verus! {

impl Clone for SnapshotSlot {
    fn clone(&self) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::Full(owner) => Self::Full(clone_strong(owner)),
            Self::Light(weak) => Self::Light(duplicate_weak(weak)),
        }
    }
}

impl Clone for EntryValue {
    fn clone(&self) -> Self {
        let tracked fact = match self.fact.borrow() {
            Some(fact) => Some(fact.duplicate()),
            None => None,
        };
        Self { raw_ptr: self.raw_ptr, slot: self.slot.clone(), fact: Tracked(fact) }
    }
}

} // verus!

#[verus_verify]
impl RetainedCache {
    #[inline]
    #[verus_spec(cache =>
        with -> contents: Tracked<CellContents<Held<Value>>>
        ensures cache.owns(&contents@), contents@.value().entries().len() == 0,
    )]
    pub(super) fn new() -> Self {
        proof_decl! { let tracked contents; }
        let cell = {
            proof_with! { => Tracked(contents) }
            native::new_contents(Held::new())
        };
        proof_with! { |= Tracked(contents) }
        Self { cell }
    }

    #[inline]
    #[verus_spec(pointer =>
        with Tracked(contents): Tracked<&CellContents<Held<Value>>>
        requires self.owns(contents),
        ensures retained_pointer(contents.value().entries(), epoch, pointer),
    )]
    pub(super) fn pin(&self, epoch: u64) -> Option<ErasedPtr> {
        let guard = verus_exec_expr! { borrow_shared_contents(&self.cell, Tracked(contents)) };
        let pointer = guard.pin(epoch);
        release_shared(guard);
        pointer
    }

    #[inline]
    #[verus_spec(pointer =>
        with Tracked(contents): Tracked<CellContents<Held<Value>>>
            -> after: Tracked<CellContents<Held<Value>>>
        requires self.owns(&contents),
        ensures
            self.owns(&after@),
            after@.value().entries() == contents.value().entries().push((epoch, value)),
            pointer_allocation(&pointer) == strong_allocation(&value),
    )]
    pub(super) fn retain(&self, epoch: u64, value: Value) -> ErasedPtr {
        let mut guard = verus_exec_expr! { borrow_contents(&self.cell, Tracked(contents)) };
        let pointer = guard.get_mut().retain(epoch, value);
        let _after = return_contents(&self.cell, guard);
        proof_with! { |= _after }
        pointer
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(contents): Tracked<&CellContents<Held<Value>>>
        requires self.owns(contents),
        ensures retained_projection(contents.value().entries(), epoch, value),
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the return borrows the cache, not the proof permission"
    )]
    pub(super) fn get<'cache, T: Send + Sync + 'static>(
        &'cache self,
        epoch: u64,
    ) -> Option<Option<&'cache T>> {
        proof_with! { Tracked(contents) }
        let found = self.pin(epoch);
        let pointer = found?;
        // SAFETY: the successful lookup identifies an owner that the borrowed cache retains.
        let value = unsafe {
            proof_with! { Tracked(contents) }
            native::project_cached(pointer, self)
        };
        Some(value)
    }

    #[inline]
    #[verus_spec(projected =>
        with Tracked(contents): Tracked<CellContents<Held<Value>>>
            -> after: Tracked<CellContents<Held<Value>>>
        requires self.owns(&contents),
        ensures
            self.owns(&after@),
            after@.value().entries() == contents.value().entries().push((epoch, value)),
            projected.is_some() <==> stored_type::<T>(strong_allocation(&value)),
            projected.is_some() ==> *projected.unwrap() == stored_value::<T>(strong_allocation(&value)),
    )]
    pub(super) fn keep<T: Send + Sync + 'static>(&self, epoch: u64, value: Value) -> Option<&T> {
        proof_decl! { let tracked after; let ghost retained_owner = value; }
        let pointer = {
            proof_with! { Tracked(contents) => Tracked(after) }
            self.retain(epoch, value)
        };
        proof! {
            let entries = after.value().entries();
            let last = entries.len() as int - 1;
            assert(entries[last] == (epoch, retained_owner));
            assert(strong_allocation(&entries[last].1) == pointer_allocation(&pointer));
        }
        // SAFETY: retain transfers the matching strong owner into this borrowed cache.
        let projected = unsafe {
            proof_with! { Tracked(&after) }
            native::project_cached(pointer, self)
        };
        proof_with! { |= Tracked(after) }
        projected
    }

    #[inline]
    #[verus_spec(output =>
        with Tracked(contents): Tracked<CellContents<Held<Value>>>
            -> after: Tracked<CellContents<Held<Value>>>
        requires self.owns(&contents), fetch.requires(()),
        ensures
            self.owns(&after@),
            ({
                let before = contents.value().entries();
                let entries = after@.value().entries();
                &&& before.len() <= entries.len()
                &&& entries.take(before.len() as int) =~= before
                &&& if retained_projection::<T>(before, epoch, None) {
                    exists|fetched: CacheFetch| #[trigger] fetch.ensures((), fetched)
                        && match fetched {
                            CacheFetch::Value(owner) => entries == before.push((epoch, owner))
                                && match output {
                                    CacheRead::Answer(value) =>
                                        {
                                            let allocation = strong_allocation(&owner);
                                            &&& value.is_some() <==> stored_type::<T>(allocation)
                                            &&& value.is_some() ==> *value.unwrap() == stored_value::<T>(allocation)
                                        },
                                    CacheRead::Cold => false,
                                },
                            CacheFetch::Cold => entries == before && output is Cold,
                            CacheFetch::Nothing => entries == before && match output {
                                CacheRead::Answer(value) => value.is_none(),
                                CacheRead::Cold => false,
                            },
                        }
                } else {
                    entries == before && match output {
                        CacheRead::Answer(value) => retained_projection(before, epoch, Some(value)),
                        CacheRead::Cold => false,
                    }
                }
            }),
    )]
    pub(super) fn read<T: Send + Sync + 'static>(
        &self,
        epoch: u64,
        fetch: &impl Fn() -> CacheFetch,
    ) -> CacheRead<'_, T> {
        let cached = {
            proof_with! { Tracked(&contents) }
            self.get(epoch)
        };
        let result = match cached {
            Some(value) => {
                proof! {
                    let entries = contents.value().entries();
                    let i = choose|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).0 == epoch;
                    assert(!retained_projection::<T>(entries, epoch, None));
                }
                (
                    CacheRead::Answer(value),
                    verus_exec_expr! { Tracked(contents) },
                )
            }
            None => match fetch() {
                CacheFetch::Value(owner) => {
                    proof_decl! { let tracked after; }
                    let value = {
                        proof_with! { Tracked(contents) => Tracked(after) }
                        self.keep(epoch, owner)
                    };
                    (
                        CacheRead::Answer(value),
                        verus_exec_expr! { Tracked(after) },
                    )
                }
                CacheFetch::Cold => (CacheRead::Cold, verus_exec_expr! { Tracked(contents) }),
                CacheFetch::Nothing => (
                    CacheRead::Answer(None),
                    verus_exec_expr! { Tracked(contents) },
                ),
            },
        };
        let (read, _after) = result;
        proof_with! { |= _after }
        read
    }
}

#[verus_verify]
#[inline]
#[verus_spec(
    requires forall|cache: &RetainedCache, contents: Tracked<CellContents<Held<Value>>>|
        cache.owns(&contents@) && contents@.value().entries().len() == 0
            ==> run.requires((cache, contents)),
)]
pub(super) fn with_retained_cache<R>(
    run: impl FnOnce(&RetainedCache, Tracked<CellContents<Held<Value>>>) -> R,
) -> R {
    proof_decl! { let tracked contents; }
    let cache = {
        proof_with! { => Tracked(contents) }
        RetainedCache::new()
    };
    verus_exec_expr! { run(&cache, Tracked(contents)) }
}

#[verus_verify]
#[inline]
#[verus_spec(result =>
    with Ghost(domain): Ghost<Option<Loc>>
    requires
        forall|guard: Ref<'_, Vec<SnapshotEntry<EntryValue>>>| shared_owner(&guard) == entries
            ==> snapshot_valid(shared_value(&guard)@, domain, true),
        forall|snapshot: &[SnapshotEntry<EntryValue>]| snapshot_valid(snapshot@, domain, true)
            ==> guarded.requires((snapshot,)),
    ensures exists|guard: Ref<'_, Vec<SnapshotEntry<EntryValue>>>, snapshot: &[SnapshotEntry<EntryValue>]| {
        &&& shared_owner(&guard) == entries
        &&& snapshot@ == shared_value(&guard)@
        &&& snapshot_valid(snapshot@, domain, true)
        &&& guarded.ensures((snapshot,), result)
    },
)]
pub(super) fn with_snapshot<R>(
    entries: &RefCell<Vec<SnapshotEntry<EntryValue>>>,
    guarded: impl FnOnce(&[SnapshotEntry<EntryValue>]) -> R,
) -> R {
    let held = entries.borrow();
    let snapshot = held.as_slice();
    proof! { assert(snapshot@ == shared_value(&held)@); }
    guarded(snapshot)
}
