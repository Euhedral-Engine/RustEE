// verus: proven
//! Transfer of object occurrences through a bounded return queue.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::InvariantPredicate;
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;
use vstd::shared::Shared;
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
use vstd::tokens::ValueToken;

verus! {

pub ghost struct Occurrence<T> {
    pub id: Loc,
    pub value: T,
}

/// The unique permission identifies one occurrence independently of its contents.
pub tracked struct OwnsOccurrence<T> {
    permission: FracGhost<()>,
    ghost value: T,
}

impl<T> OwnsOccurrence<T> {
    pub closed spec fn occurrence(&self) -> Occurrence<T> {
        Occurrence { id: self.permission.id(), value: self.value }
    }

    pub proof fn new(value: T) -> (tracked owned: Self)
        ensures owned.occurrence().value == value,
    {
        let tracked permission = FracGhost::new(());
        Self { permission, value }
    }

    #[verifier::type_invariant]
    spec fn exclusive(&self) -> bool {
        self.permission.frac() == 1 as real
    }

    /// Two simultaneously held occurrence permissions identify different objects.
    pub proof fn distinct(tracked &mut self, tracked other: &mut Self)
        ensures
            *final(self) == *old(self), *final(other) == *old(other),
            final(self).occurrence().id != final(other).occurrence().id,
    {
        use_type_invariant(&*self);
        use_type_invariant(&*other);
        if self.permission.id() == other.permission.id() {
            let tracked mut mine = Self::new(self.value);
            let tracked mut theirs = Self::new(other.value);
            tracked_swap(self, &mut mine);
            tracked_swap(other, &mut theirs);
            use_type_invariant(&mine);
            use_type_invariant(&theirs);
            let tracked mut permission = mine.permission;
            permission.combine(theirs.permission);
            permission.bounded();
            assert(false);
        }
    }

    pub proof fn update(tracked &mut self, value: T)
        ensures
            final(self).occurrence().id == old(self).occurrence().id,
            final(self).occurrence().value == value,
    {
        use_type_invariant(&*self);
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

impl<T> Window<T> {
    pub open spec fn identities(self) -> Set<Loc> {
        self.slots.map_values(|slot: Slot<T>| slot.item.id).to_set()
    }
}

impl<T> Window<T> {
    pub open spec fn identities_only(self) -> Window<()> {
        Window {
            queue: self.queue, capacity: self.capacity, head: self.head,
            slots: self.slots.map_values(|slot: Slot<T>| Slot {
                item: Occurrence { id: slot.item.id, value: () },
                published: slot.published,
            }),
        }
    }
}

pub ghost enum LedgerEvent {
    Reserved { before_reserve: Window<()>, reserved: Window<()> },
    Published { before_publish: Window<()>, published: Window<()> },
    Removed { before_remove: Window<()>, removed: Window<()> },
    Read { observed: Window<()> },
}

type QueueWindow = Window<()>;

tokenized_state_machine! { queue_ledger {
    fields {
        #[sharding(constant)]
        pub queue: Loc,
        #[sharding(constant)]
        pub capacity: usize,
        #[sharding(variable)]
        pub window: QueueWindow,
        #[sharding(storage_map)]
        pub rights: Map<Loc, FracGhost<()>>,
        #[sharding(persistent_set)]
        pub events: Set<LedgerEvent>,
    }

    init! {
        initialize(queue: Loc, capacity: usize, window: QueueWindow) {
            require capacity > 0;
            require window.queue == queue && window.capacity == capacity;
            require window.head == 0 && window.slots.len() == 0;
            require window.valid() && window.identities() == Set::empty();
            init queue = queue;
            init capacity = capacity;
            init window = window;
            init rights = Map::empty();
            init events = Set::empty();
        }
    }

    transition! {
        reserve(next: QueueWindow, permission: FracGhost<()>) {
            let id = permission.id();
            require next.valid() && pre.window.same_queue(next);
            require next.head == pre.window.head;
            require next.slots == pre.window.slots.push(Slot {
                item: Occurrence { id, value: () }, published: false,
            });
            require !pre.window.identities().contains(id) && permission.frac() == 1 as real;
            require next.identities() == pre.window.identities().insert(id);
            deposit rights += [id => permission] by { assert(!pre.rights.dom().contains(id)); };
            add events (union)= set { LedgerEvent::Reserved { before_reserve: pre.window, reserved: next } };
            update window = next;
        }
    }

    transition! {
        publish(next: QueueWindow, index: int) {
            require next.valid() && pre.window.same_queue(next);
            require next.head == pre.window.head && 0 <= index < pre.window.slots.len();
            require !pre.window.slots[index].published;
            require next.slots == pre.window.slots.update(index, Slot {
                item: pre.window.slots[index].item, published: true,
            });
            require next.identities() == pre.window.identities();
            add events (union)= set { LedgerEvent::Published { before_publish: pre.window, published: next } };
            update window = next;
        }
    }

    transition! {
        remove(next: QueueWindow, id: Loc) {
            require next.valid() && pre.window.same_queue(next);
            require !pre.window.blocks_read() && pre.window.slots.first().item.id == id;
            require next.head == pre.window.head + 1 && next.slots == pre.window.slots.drop_first();
            require next.identities() == pre.window.identities().remove(id);
            require pre.window.identities().contains(id);
            withdraw rights -= [id => let permission] by { assert(pre.rights.dom().contains(id)); };
            assert permission.id() == id && permission.frac() == 1 as real by { assert(pre.rights[id].id() == id); };
            add events (union)= set { LedgerEvent::Removed { before_remove: pre.window, removed: next } };
            update window = next;
        }
    }

    transition! {
        observe() {
            add events (union)= set { LedgerEvent::Read { observed: pre.window } };
        }
    }

    #[invariant]
    pub fn agrees(&self) -> bool {
        &&& self.window.queue == self.queue && self.window.capacity == self.capacity
        &&& self.window.valid()
        &&& self.window.identities() == self.rights.dom()
        &&& forall |id: Loc| self.rights.dom().contains(id) ==> (#[trigger] self.rights[id].id() == id && self.rights[id].frac() == 1 as real)
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, queue: Loc, capacity: usize, window: QueueWindow) { }

    #[inductive(reserve)]
    fn reserve_inductive(pre: Self, post: Self, next: QueueWindow, permission: FracGhost<()>) { }

    #[inductive(publish)]
    fn publish_inductive(pre: Self, post: Self, next: QueueWindow, index: int) { }

    #[inductive(remove)]
    fn remove_inductive(pre: Self, post: Self, next: QueueWindow, id: Loc) { }

    #[inductive(observe)]
    fn observe_inductive(pre: Self, post: Self) { }
} }

struct Occupancy;

type QueueKey = (Loc, usize, queue_ledger::Instance);
type Invariant = ObjectiveInvariant<QueueKey, queue_ledger::window, Occupancy>;

impl InvariantPredicate<QueueKey, queue_ledger::window> for Occupancy {
    closed spec fn inv(key: QueueKey, ledger: queue_ledger::window) -> bool {
        &&& ledger.instance_id() == key.2.id()
        &&& ledger.value().queue == key.0 && ledger.value().capacity == key.1
        &&& ledger.value().valid()
    }
}

/// The linear right to observe a fresh, still-empty queue.
pub tracked struct QueueFresh {
    permission: FracGhost<()>,
}

/// Shared operations borrow a clone of this credential after the fresh right is spent.
pub tracked struct QueueShared {
    permission: Shared<FracGhost<()>>,
}

pub tracked enum QueueRead<'a> {
    Fresh(&'a QueueFresh),
    Shared(&'a QueueShared),
}

impl QueueFresh {
    pub closed spec fn id(&self) -> Loc { self.permission.id() }

    pub proof fn share(tracked self) -> (tracked shared: QueueShared)
        ensures shared.id() == self.id(),
    {
        QueueShared { permission: Shared::new(self.permission) }
    }
}

impl QueueShared {
    pub closed spec fn id(&self) -> Loc { self.permission@.id() }

    pub proof fn duplicate(tracked &self) -> (tracked shared: Self)
        ensures shared.id() == self.id(),
    {
        Self { permission: self.permission.clone() }
    }
}

impl<'a> QueueRead<'a> {
    pub open spec fn id(self) -> Loc {
        match self {
            QueueRead::Fresh(token) => token.id(),
            QueueRead::Shared(token) => token.id(),
        }
    }
}

/// Proof authority for the one queue shared by its producer and consumer roles.
pub tracked struct QueueAuthority {
    invariant: Invariant,
    ghost credential: Loc,
}

impl QueueAuthority {
    pub closed spec fn id(&self) -> Loc { self.invariant.constant().0 }

    pub closed spec fn capacity(&self) -> usize { self.invariant.constant().1 }

    pub closed spec fn namespace(&self) -> int { self.invariant.namespace() }

    pub closed spec fn ledger_id(&self) -> InstanceId { self.invariant.constant().2.id() }

    pub closed spec fn credential(&self) -> Loc { self.credential }

    pub proof fn new(queue: Loc, capacity: usize, namespace: int) -> (tracked result: (Self, QueueFresh))
        requires capacity > 0,
        ensures
            result.0.id() == queue,
            result.0.capacity() == capacity,
            result.0.namespace() == namespace,
            result.0.credential() == result.1.id(),
    {
        let empty = Window { queue, capacity, head: 0, slots: Seq::<Slot<()>>::empty() };
        assert(empty.slots.map_values(|s: Slot<()>| s.item.id) =~= Seq::<Loc>::empty());
        assert(empty.identities() =~= Set::empty());
        let tracked (Tracked(ledger), Tracked(window), _) = queue_ledger::Instance::initialize(queue, capacity, empty, Map::tracked_empty());
        let tracked permission = FracGhost::new(());
        let tracked fresh = QueueFresh { permission };
        (Self {
            invariant: ObjectiveInvariant::new((queue, capacity, ledger), window, namespace),
            credential: fresh.id(),
        }, fresh)
    }
}

/// A certificate issued by an actual transition of the queue ledger.
pub tracked struct QueueEvent {
    event: queue_ledger::events,
}

impl QueueEvent {
    pub closed spec fn attests(self, ledger: InstanceId, event: LedgerEvent) -> bool {
        self.event.instance_id() == ledger && self.event.element() == event
    }
}

pub ghost struct Reservation<T> {
    pub before: Window<T>,
    pub reserved: Window<T>,
    pub publishing: Window<T>,
    pub published: Window<T>,
    pub reservation: QueueEvent,
    pub publication: QueueEvent,
}

impl<T> Reservation<T> {
    pub open spec fn transfers(self, ledger: InstanceId, queue: Loc, capacity: usize, item: Occurrence<T>) -> bool {
        let offset = (self.before.tail() - self.publishing.head) as int;
        &&& self.reservation.attests(ledger, LedgerEvent::Reserved { before_reserve: self.before.identities_only(), reserved: self.reserved.identities_only() })
        &&& self.publication.attests(ledger, LedgerEvent::Published { before_publish: self.publishing.identities_only(), published: self.published.identities_only() })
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
    pub observed: QueueEvent,
}

impl<T> Refusal<T> {
    pub open spec fn observes(self, ledger: InstanceId, queue: Loc, capacity: usize) -> bool {
        &&& self.observed.attests(ledger, LedgerEvent::Read { observed: self.at_check.identities_only() })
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
    pub removal: QueueEvent,
}

impl<T> Removal<T> {
    pub open spec fn item(self) -> Occurrence<T> {
        self.before.slots.first().item
    }

    pub open spec fn transfers(self, ledger: InstanceId, queue: Loc, capacity: usize) -> bool {
        &&& self.removal.attests(ledger, LedgerEvent::Removed { before_remove: self.before.identities_only(), removed: self.after.identities_only() })
        &&& self.before.queue == queue && self.before.capacity == capacity
        &&& self.before.valid() && self.after.valid() && self.before.same_queue(self.after)
        &&& !self.before.blocks_read()
        &&& self.after.head == self.before.head + 1
        &&& self.after.slots == self.before.slots.drop_first()
    }
}

/// The items transferred during one consumer claim, or by the exclusive consumer.
pub ghost struct ReadBatch<T> {
    pub ledger: InstanceId,
    pub entered: Window<T>,
    pub entry: QueueEvent,
    pub steps: Seq<Removal<T>>,
    pub stopped: Window<T>,
    pub stop: Option<QueueEvent>,
}

impl<T> ReadBatch<T> {
    pub open spec fn items(self) -> Seq<Occurrence<T>> {
        self.steps.map_values(|step: Removal<T>| step.item())
    }

    pub open spec fn observes(self, queue: Loc, capacity: usize, limit: nat) -> bool {
        &&& self.steps.len() <= limit
        &&& self.entry.attests(self.ledger, LedgerEvent::Read { observed: self.entered.identities_only() })
        &&& self.entered.valid() && self.entered.queue == queue && self.entered.capacity == capacity
        &&& self.stopped.valid() && self.stopped.queue == queue && self.stopped.capacity == capacity
        &&& forall|i: int| 0 <= i < self.steps.len() ==> {
            let step = #[trigger] self.steps[i];
            &&& step.transfers(self.ledger, queue, capacity)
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
            && self.stop.is_some()
        &&& self.stop matches Some(stop) ==> stop.attests(self.ledger, LedgerEvent::Read { observed: self.stopped.identities_only() })
    }
}

} // verus!

euhedral_weak_memory::objective_tokens!(queue_ledger { window });
