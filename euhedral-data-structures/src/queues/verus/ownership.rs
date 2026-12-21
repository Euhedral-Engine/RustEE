// verus: proven
//! Transfer of object occurrences through a bounded return queue.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

pub ghost struct Occurrence<T> {
    pub id: Loc,
    pub value: T,
}

/// The unique permission identifies one occurrence independently of its contents.
pub tracked struct OwnsOccurrence<T> {
    permission: GhostVar<()>,
    ghost value: T,
}

impl<T> OwnsOccurrence<T> {
    pub closed spec fn occurrence(&self) -> Occurrence<T> {
        Occurrence { id: self.permission.id(), value: self.value }
    }

    pub proof fn new(value: T) -> (tracked owned: Self)
        ensures owned.occurrence().value == value,
    {
        let tracked (_, permission) = GhostVarAuth::new(());
        Self { permission, value }
    }

    pub proof fn update(tracked &mut self, value: T)
        ensures
            final(self).occurrence().id == old(self).occurrence().id,
            final(self).occurrence().value == value,
    {
        self.value = value;
    }
}

pub ghost struct Slot<T> {
    pub item: Occurrence<T>,
    pub published: bool,
}

pub ghost struct Window<T> {
    pub queue: Loc,
    pub capacity: usize,
    pub head: nat,
    pub slots: Seq<Slot<T>>,
}

impl<T> Window<T> {
    pub open spec fn valid(self) -> bool {
        &&& 0 < self.capacity
        &&& self.slots.len() <= self.capacity
        &&& self.slots.map_values(|s: Slot<T>| s.item.id).no_duplicates()
    }

    pub open spec fn same_queue(self, other: Self) -> bool {
        self.queue == other.queue && self.capacity == other.capacity
    }

    pub open spec fn tail(self) -> nat {
        self.head + self.slots.len()
    }

    /// Intervening operations may retire a prefix, append new reservations, and publish retained slots.
    pub open spec fn advances(self, after: Self) -> bool {
        &&& self.same_queue(after) && self.head <= after.head && self.tail() <= after.tail()
        &&& forall|i: int| 0 <= i < self.slots.len() && after.head <= self.head + i ==> {
            let later = #[trigger] after.slots[(self.head + i - after.head) as int];
            let earlier = self.slots[i];
            later.item == earlier.item && (earlier.published ==> later.published)
        }
    }

    /// Producer progress under one exclusive or claimed consumer.
    pub open spec fn producers_advance(self, after: Self) -> bool {
        self.head == after.head && self.advances(after)
    }

    pub open spec fn blocks_read(self) -> bool {
        self.slots.len() == 0 || !self.slots.first().published
    }
}

struct Occupancy;

type QueueKey = (Loc, usize);
type QueueWindow = Window<()>;
type Ledger = (GhostVarAuth<QueueWindow>, GhostVar<QueueWindow>);
type Invariant = ObjectiveInvariant<QueueKey, Ledger, Occupancy>;

impl InvariantPredicate<QueueKey, Ledger> for Occupancy {
    closed spec fn inv(key: QueueKey, ledger: Ledger) -> bool {
        &&& ledger.0.id() == ledger.1.id()
        &&& ledger.0@ == ledger.1@
        &&& ledger.1@.queue == key.0 && ledger.1@.capacity == key.1
        &&& ledger.1@.valid()
    }
}

/// Proof authority for the one queue shared by its producer and consumer roles.
pub tracked struct QueueAuthority {
    invariant: Invariant,
}

impl QueueAuthority {
    pub closed spec fn id(&self) -> Loc { self.invariant.constant().0 }

    pub closed spec fn capacity(&self) -> usize { self.invariant.constant().1 }

    pub closed spec fn namespace(&self) -> int { self.invariant.namespace() }

    pub proof fn new(queue: Loc, capacity: usize, namespace: int) -> (tracked authority: Self)
        requires capacity > 0,
        ensures
            authority.id() == queue,
            authority.capacity() == capacity,
            authority.namespace() == namespace,
    {
        let empty = Window { queue, capacity, head: 0, slots: Seq::<Slot<()>>::empty() };
        assert(empty.slots.map_values(|s: Slot<()>| s.item.id) =~= Seq::<Loc>::empty());
        let tracked (authoritative, known) = GhostVarAuth::new(empty);
        Self { invariant: ObjectiveInvariant::new((queue, capacity), (authoritative, known), namespace) }
    }
}

pub ghost struct Reservation<T> {
    pub before: Window<T>,
    pub reserved: Window<T>,
    pub publishing: Window<T>,
    pub published: Window<T>,
}

impl<T> Reservation<T> {
    pub open spec fn transfers(self, queue: Loc, capacity: usize, item: Occurrence<T>) -> bool {
        let offset = (self.before.tail() - self.publishing.head) as int;
        &&& self.before.queue == queue && self.before.capacity == capacity
        &&& self.before.valid() && self.reserved.valid() && self.publishing.valid() && self.published.valid()
        &&& self.before.same_queue(self.reserved) && self.before.same_queue(self.publishing)
        &&& self.before.same_queue(self.published)
        &&& self.before.slots.len() < capacity
        &&& self.reserved.head == self.before.head
        &&& self.reserved.slots == self.before.slots.push(Slot { item, published: false })
        &&& self.reserved.advances(self.publishing)
        &&& 0 <= offset < self.publishing.slots.len()
        &&& self.publishing.slots[offset] == (Slot { item, published: false })
        &&& self.published.head == self.publishing.head
        &&& self.published.slots == self.publishing.slots.update(offset, Slot { item, published: true })
    }
}

/// The full comparison can observe an older head than the current queue window.
pub ghost struct Refusal<T> {
    pub at_check: Window<T>,
    pub head_read: nat,
    pub tail_read: nat,
    pub epoch_read: nat,
}

impl<T> Refusal<T> {
    pub open spec fn observes(self, queue: Loc, capacity: usize) -> bool {
        &&& self.at_check.valid()
        &&& self.at_check.queue == queue && self.at_check.capacity == capacity
        &&& self.head_read <= self.at_check.head && self.tail_read <= self.at_check.tail()
        &&& self.epoch_read <= self.tail_read
        &&& self.head_read + capacity <= self.tail_read
    }
}

pub ghost struct Removal<T> {
    pub before: Window<T>,
    pub after: Window<T>,
}

impl<T> Removal<T> {
    pub open spec fn item(self) -> Occurrence<T> {
        self.before.slots.first().item
    }

    pub open spec fn transfers(self, queue: Loc, capacity: usize) -> bool {
        &&& self.before.queue == queue && self.before.capacity == capacity
        &&& self.before.valid() && self.after.valid() && self.before.same_queue(self.after)
        &&& !self.before.blocks_read()
        &&& self.after.head == self.before.head + 1
        &&& self.after.slots == self.before.slots.drop_first()
    }
}

/// The items transferred during one consumer claim, or by the exclusive consumer.
pub ghost struct ReadBatch<T> {
    pub entered: Window<T>,
    pub steps: Seq<Removal<T>>,
    pub stopped: Window<T>,
}

impl<T> ReadBatch<T> {
    pub open spec fn items(self) -> Seq<Occurrence<T>> {
        self.steps.map_values(|step: Removal<T>| step.item())
    }

    pub open spec fn observes(self, queue: Loc, capacity: usize, limit: nat) -> bool {
        &&& self.steps.len() <= limit
        &&& self.entered.valid() && self.entered.queue == queue && self.entered.capacity == capacity
        &&& self.stopped.valid() && self.stopped.queue == queue && self.stopped.capacity == capacity
        &&& forall|i: int| 0 <= i < self.steps.len() ==> {
            let step = #[trigger] self.steps[i];
            &&& step.transfers(queue, capacity)
            &&& if i == 0 {
                self.entered.producers_advance(step.before)
            } else {
                self.steps[i - 1].after.producers_advance(step.before)
            }
        }
        &&& if self.steps.len() == 0 {
            self.entered.producers_advance(self.stopped)
        } else {
            self.steps.last().after.producers_advance(self.stopped)
        }
        &&& self.steps.len() < limit ==> self.stopped.blocks_read()
    }
}

} // verus!
