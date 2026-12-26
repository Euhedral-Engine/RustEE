// verus: proven
//! Transfer of object occurrences through a bounded return queue.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;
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

    pub(in crate::queues) proof fn into_permission(tracked self) -> (tracked perm: FracGhost<()>)
        ensures perm.id() == self.occurrence().id, perm.frac() == 1 as real,
    {
        use_type_invariant(&self);
        self.permission
    }

    pub(in crate::queues) proof fn from_permission(tracked permission: FracGhost<()>, value: T)
        -> (tracked owned: Self)
        requires permission.frac() == 1 as real,
        ensures owned.occurrence() == (Occurrence { id: permission.id(), value }),
    {
        Self { permission, value }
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
    ObservedEmpty { empty_observed: Window<()> },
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
        #[sharding(variable)]
        pub right_specs: Map<Loc, FracGhost<()>>,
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
            init right_specs = Map::empty();
            init rights = Map::empty();
            init events = Set::empty();
        }
    }

    property! {
        borrow_right(id: Loc) {
            require pre.window.identities().contains(id);
            guard rights >= [id => pre.right_specs[id]] by {
                assert(pre.rights.dom().contains(id));
            };
            assert(pre.right_specs[id].id() == id && pre.right_specs[id].frac() == 1 as real) by {
                assert(pre.rights[id].id() == id && pre.rights[id].frac() == 1 as real);
            };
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
            update right_specs = pre.right_specs.insert(id, permission);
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
            update right_specs = pre.right_specs.remove(id);
            update window = next;
        }
    }

    transition! {
        observe() {
            add events (union)= set { LedgerEvent::Read { observed: pre.window } };
        }
    }

    transition! {
        observe_empty() {
            add events (union)= set { LedgerEvent::ObservedEmpty { empty_observed: pre.window } };
        }
    }

    #[invariant]
    pub fn agrees(&self) -> bool {
        &&& self.window.queue == self.queue && self.window.capacity == self.capacity
        &&& self.window.valid()
        &&& self.right_specs == self.rights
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

    #[inductive(observe_empty)]
    fn observe_empty_inductive(pre: Self, post: Self) { }
} }

tokenized_state_machine! { queue_credential {
    fields {
        #[sharding(variable)]
        pub shared: bool,
        #[sharding(persistent_set)]
        pub activated: Set<()>,
    }

    init! {
        initialize() {
            init shared = false;
            init activated = Set::empty();
        }
    }

    transition! {
        share() {
            require !pre.shared;
            update shared = true;
            add activated (union)= set { () };
        }
    }

    property! {
        fresh_excludes_activated() {
            have activated >= set { () };
            assert pre.shared;
        }
    }

    #[invariant]
    pub fn agrees(&self) -> bool {
        self.activated.contains(()) ==> self.shared
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self) { }

    #[inductive(share)]
    fn share_inductive(pre: Self, post: Self) { }
} }

/// The linear right to observe a fresh, still-empty queue.
pub tracked struct QueueFresh {
    instance: queue_credential::Instance,
    state: queue_credential::shared,
}

/// Shared operations borrow a clone of this credential after the fresh right is spent.
pub tracked struct QueueShared {
    instance: queue_credential::Instance,
    activated: queue_credential::activated,
}

pub tracked enum QueueRead<'a> {
    Fresh(&'a QueueFresh),
    Shared(&'a QueueShared),
}

impl QueueFresh {
    #[verifier::type_invariant]
    spec fn exclusive(&self) -> bool {
        self.state.instance_id() == self.instance.id() && !self.state.value()
    }

    pub closed spec fn id(&self) -> Loc { self.instance.id() }

    pub(in crate::queues) closed spec fn credential_instance(&self) -> InstanceId { self.instance.id() }

    pub proof fn share(tracked self) -> (tracked shared: QueueShared)
        ensures shared.id() == self.id(),
    {
        use_type_invariant(&self);
        let tracked QueueFresh { instance, mut state } = self;
        let tracked activated = instance.share(&mut state);
        QueueShared { instance, activated }
    }
}

impl QueueShared {
    #[verifier::type_invariant]
    spec fn shared_activated(&self) -> bool {
        self.activated.instance_id() == self.instance.id() && self.activated.element() == ()
    }

    pub closed spec fn id(&self) -> Loc { self.instance.id() }

    pub(in crate::queues) closed spec fn credential_instance(&self) -> InstanceId { self.instance.id() }

    pub proof fn duplicate(tracked &self) -> (tracked shared: Self)
        ensures shared.id() == self.id(),
    {
        use_type_invariant(self);
        Self { instance: self.instance.clone(), activated: self.activated.clone() }
    }

    pub(in crate::queues) proof fn share_permission(tracked &self) -> (tracked token: queue_credential::activated)
        ensures token.instance_id() == self.credential_instance() && token.element() == (),
    {
        use_type_invariant(self);
        self.activated.clone()
    }

    pub(in crate::queues) proof fn id_is_instance(&self)
        ensures self.id() == self.credential_instance(),
    {}
}

impl QueueFresh {
    pub(in crate::queues) proof fn id_is_instance(&self)
        ensures self.id() == self.credential_instance(),
    {}
}

pub(in crate::queues) proof fn fresh_contradicts_shared(
    tracked fresh: &QueueFresh,
    tracked activated: &queue_credential::activated,
)
    requires fresh.credential_instance() == activated.instance_id() && activated.element() == (),
    ensures false,
{
    use_type_invariant(fresh);
    fresh.instance.fresh_excludes_activated(&fresh.state, activated);
}

pub(in crate::queues) proof fn new_fresh_credential() -> (tracked fresh: QueueFresh) {
    let tracked (Tracked(instance), Tracked(state), _) = queue_credential::Instance::initialize();
    QueueFresh { instance, state }
}

pub(in crate::queues) proof fn new_ledger(queue: Loc, capacity: usize)
    -> (tracked out: (queue_ledger::Instance, queue_ledger::window, queue_ledger::right_specs))
    requires capacity > 0,
    ensures
        out.0.queue() == queue,
        out.0.capacity() == capacity,
        out.1.instance_id() == out.0.id(),
        out.2.instance_id() == out.0.id(),
        out.1.value() == (Window::<()> { queue, capacity, head: 0, slots: Seq::empty() }),
        out.1.value().valid(),
{
    let empty = Window { queue, capacity, head: 0, slots: Seq::<Slot<()>>::empty() };
    assert(empty.slots.map_values(|s: Slot<()>| s.item.id) =~= Seq::<Loc>::empty());
    assert(empty.identities() =~= Set::empty());
    let tracked (Tracked(ledger), Tracked(window), Tracked(right_specs), _) =
        queue_ledger::Instance::initialize(queue, capacity, empty, Map::tracked_empty());
    (ledger, window, right_specs)
}

pub(in crate::queues) proof fn prove_permission_absent(
    tracked ledger: &queue_ledger::Instance,
    tracked window: &queue_ledger::window,
    tracked right_specs: &queue_ledger::right_specs,
    tracked permission: &mut FracGhost<()>,
)
    requires
        window.instance_id() == ledger.id(),
        right_specs.instance_id() == ledger.id(),
        old(permission).frac() == 1 as real,
    ensures
        *final(permission) == *old(permission),
        !window.value().identities().contains(old(permission).id()),
{
    if window.value().identities().contains(permission.id()) {
        let tracked existing = ledger.borrow_right(permission.id(), window, right_specs);
        permission.bounded_with(existing);
        assert(false);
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

/// Ghost summary of the one queue shared by its producer and consumer roles.
pub ghost struct QueueAuthority {
    pub id: Loc,
    pub capacity: usize,
    pub namespace: int,
    pub ledger_id: InstanceId,
    pub credential: Loc,
}

impl QueueAuthority {
    pub(crate) open spec fn from_parts(
        id: Loc,
        capacity: usize,
        namespace: int,
        ledger_id: InstanceId,
        credential: Loc,
    ) -> Self {
        QueueAuthority { id, capacity, namespace, ledger_id, credential }
    }

    pub open spec fn id(&self) -> Loc { self.id }

    pub open spec fn capacity(&self) -> usize { self.capacity }

    pub open spec fn namespace(&self) -> int { self.namespace }

    pub open spec fn ledger_id(&self) -> InstanceId { self.ledger_id }

    pub open spec fn credential(&self) -> Loc { self.credential }
}

/// A certificate issued by an actual transition of the queue ledger.
pub tracked struct QueueEvent {
    event: queue_ledger::events,
}

impl QueueEvent {
    pub closed spec fn attests(self, ledger: InstanceId, event: LedgerEvent) -> bool {
        self.event.instance_id() == ledger && self.event.element() == event
    }

    pub(in crate::queues) proof fn from_token(tracked event: queue_ledger::events) -> (tracked cert: Self)
        ensures cert.attests(event.instance_id(), event.element()),
    {
        Self { event }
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
        &&& self.tail_read <= self.epoch_read
        &&& ((2 * self.epoch_read - 2 * self.tail_read) % 0x1_0000_0000_0000_0000int) == 0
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
        &&& self.steps.len() < limit ==> self.stop.is_some()
        &&& self.stop matches Some(stop) ==> stop.attests(self.ledger, LedgerEvent::ObservedEmpty { empty_observed: self.stopped.identities_only() })
    }

    #[verifier::spinoff_prover]
    proof fn concat_step(
        self, next: Self, combined: Self, queue: Loc, capacity: usize, limit_a: nat, limit_b: nat, i: int,
    )
        requires
            self.ledger == next.ledger,
            self.observes(queue, capacity, limit_a),
            next.observes(queue, capacity, limit_b),
            self.stopped.producers_advance(next.entered),
            combined.ledger == self.ledger,
            combined.entered == self.entered,
            combined.steps == self.steps + next.steps,
            0 <= i < combined.steps.len(),
        ensures
            combined.steps[i].transfers(combined.ledger, queue, capacity),
            i == 0 ==> combined.entered.producers_advance(combined.steps[i].before),
            i > 0 ==> combined.steps[i - 1].after.producers_advance(combined.steps[i].before),
    {
        if i < self.steps.len() {
            let s = self.steps[i];
            assert(combined.steps[i] == s);
            assert(s.transfers(self.ledger, queue, capacity));
            if i > 0 {
                assert(combined.steps[i - 1] == self.steps[i - 1]);
            }
        } else {
            let j = i - self.steps.len();
            let s = next.steps[j];
            assert(combined.steps[i] == s);
            assert(s.transfers(next.ledger, queue, capacity));
            if j > 0 {
                assert(combined.steps[i - 1] == next.steps[j - 1]);
            } else if self.steps.len() == 0 {
                window_producers_advance_trans(self.entered, self.stopped, next.entered);
                window_producers_advance_trans(self.entered, next.entered, s.before);
            } else {
                let prev = self.steps.last();
                assert(combined.steps[i - 1] == prev);
                window_producers_advance_trans(prev.after, self.stopped, next.entered);
                window_producers_advance_trans(prev.after, next.entered, s.before);
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn concat(
        self, next: Self, queue: Loc, capacity: usize, limit_a: nat, limit_b: nat,
    ) -> (combined: Self)
        requires
            self.ledger == next.ledger,
            self.observes(queue, capacity, limit_a),
            next.observes(queue, capacity, limit_b),
            self.stopped.producers_advance(next.entered),
        ensures
            combined.ledger == self.ledger,
            combined.entered == self.entered,
            combined.entry == self.entry,
            combined.steps == self.steps + next.steps,
            combined.stopped == next.stopped,
            combined.stop == next.stop,
            combined.items() =~= self.items() + next.items(),
            next.steps.len() < limit_b ==> combined.observes(queue, capacity, combined.steps.len() + 1),
            combined.observes(queue, capacity, (self.steps.len() + limit_b) as nat),
    {
        let combined = ReadBatch {
            ledger: self.ledger,
            entered: self.entered,
            entry: self.entry,
            steps: self.steps + next.steps,
            stopped: next.stopped,
            stop: next.stop,
        };
        assert forall|i: int| 0 <= i < combined.steps.len() implies {
            let step = #[trigger] combined.steps[i];
            &&& step.transfers(combined.ledger, queue, capacity)
            &&& if i == 0 {
                combined.entered.producers_advance(step.before)
            } else {
                combined.steps[i - 1].after.producers_advance(step.before)
            }
        } by {
            self.concat_step(next, combined, queue, capacity, limit_a, limit_b, i);
        };
        assert(if combined.steps.len() == 0 {
            combined.entered.producers_advance(combined.stopped)
        } else {
            combined.steps.last().after.producers_advance(combined.stopped)
        }) by {
            if combined.steps.len() == 0 {
                window_producers_advance_trans(self.entered, self.stopped, next.entered);
                window_producers_advance_trans(self.entered, next.entered, next.stopped);
            } else if next.steps.len() == 0 {
                let prev = self.steps.last();
                assert(combined.steps.last() == prev);
                window_producers_advance_trans(prev.after, self.stopped, next.entered);
                window_producers_advance_trans(prev.after, next.entered, next.stopped);
            } else {
                assert(combined.steps.last() == next.steps.last());
            }
        };
        assert(combined.items() =~= self.items() + next.items()) by {
            let rhs = self.items() + next.items();
            assert(combined.items().len() == rhs.len());
            assert forall|i: int| 0 <= i < combined.items().len() implies #[trigger] combined.items()[i] == rhs[i] by {
                if i < self.steps.len() {
                    assert(combined.steps[i] == self.steps[i]);
                } else {
                    assert(combined.steps[i] == next.steps[i - self.steps.len()]);
                }
            };
        };
        combined
    }
}

pub(in crate::queues) proof fn window_producers_advance_refl<T>(w: Window<T>)
    ensures w.producers_advance(w),
{}

pub(in crate::queues) proof fn window_producers_advance_trans<T>(a: Window<T>, b: Window<T>, c: Window<T>)
    requires a.producers_advance(b), b.producers_advance(c),
    ensures a.producers_advance(c),
{
    assert forall|i: int| 0 <= i < a.slots.len() && c.head <= a.head + i implies {
        let later = #[trigger] c.slots[(a.head + i - c.head) as int];
        let earlier = a.slots[i];
        later.item == earlier.item && (earlier.published ==> later.published)
    } by {
        assert(b.slots[(a.head + i - b.head) as int] == b.slots[i]);
        assert(c.slots[(b.head + i - c.head) as int] == c.slots[i]);
    };
}

pub(in crate::queues) proof fn window_advances_refl<T>(w: Window<T>)
    ensures w.advances(w),
{}

pub(in crate::queues) proof fn window_advances_trans<T>(a: Window<T>, b: Window<T>, c: Window<T>)
    requires a.advances(b), b.advances(c),
    ensures a.advances(c),
{
    assert forall|i: int| 0 <= i < a.slots.len() && c.head <= a.head + i implies {
        let later = #[trigger] c.slots[(a.head + i - c.head) as int];
        let earlier = a.slots[i];
        later.item == earlier.item && (earlier.published ==> later.published)
    } by {
        let j = (a.head + i - b.head) as int;
        assert(0 <= j < b.slots.len());
        assert(c.head <= b.head + j);
        assert(b.slots[j].item == a.slots[i].item);
        assert(c.slots[(b.head + j - c.head) as int].item == b.slots[j].item);
    };
}

} // verus!

euhedral_weak_memory::objective_tokens!(queue_ledger {
    window,
    right_specs
});

mod queue_credential_tokens {
    use super::queue_credential;

    euhedral_weak_memory::objective_tokens!(queue_credential { activated });
}
