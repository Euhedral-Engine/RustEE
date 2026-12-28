// verus: proven
//! Transfer of object occurrences through a bounded return queue.

use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
use vstd::tokens::UniqueElementToken;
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
    tracked origin: Option<(queue_ledger::commitments, GhostVarAuth<Occurrence<T>>)>,
    tracked exit: Option<queue_ledger::exits>,
}

impl<T> OwnsOccurrence<T> {
    pub closed spec fn occurrence(&self) -> Occurrence<T> {
        Occurrence { id: self.permission.id(), value: self.value }
    }

    pub proof fn new(value: T) -> (tracked owned: Self)
        ensures owned.occurrence().value == value,
    {
        let tracked permission = FracGhost::new(());
        Self { permission, value, origin: None, exit: None }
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
            forall|ledger: InstanceId| #[trigger] final(self).previous(ledger) == old(self).previous(ledger),
            forall|ledger: InstanceId, pos: nat, item: Occurrence<T>|
                #[trigger] old(self).received(ledger, pos, item) ==> final(self).received(ledger, pos, item),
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

    pub closed spec fn position(self) -> nat {
        self.origin.unwrap().0.key()
    }

    /// Reusing this permission on the same queue cannot occupy an earlier
    /// position, even after the value has been reset.
    pub closed spec fn previous(self, ledger: InstanceId) -> Option<nat> {
        match self.exit {
            Some(token) if token.instance_id() == ledger => Some(token.element()),
            _ => None,
        }
    }

    pub open spec fn precedes(self, ledger: InstanceId, next: int) -> bool {
        self.previous(ledger) matches Some(position) ==> position < next
    }

    pub(in crate::queues) proof fn before_reservation(
        tracked &self, tracked ledger: &queue_ledger::Instance, tracked window: &queue_ledger::window,
    )
        requires window.instance_id() == ledger.id(),
        ensures self.precedes(ledger.id(), window.value().tail() as int),
    {
        if self.previous(ledger.id()).is_some() {
            let tracked exit = self.exit.tracked_borrow();
            ledger.exited(exit.element(), window, exit);
        }
    }

    pub open spec fn removed_at(self, ledger: InstanceId, pos: nat) -> bool {
        self.position() == pos && self.previous(ledger) == Some(pos)
            && self.received(ledger, pos, self.occurrence())
    }

    pub open spec fn checked_out(self, ledger: InstanceId) -> bool {
        self.removed_at(ledger, self.position())
    }

    /// Records where this permission last left the queue. A later reset
    /// may change the payload while preserving this earlier observation.
    pub closed spec fn received(self, ledger: InstanceId, pos: nat, item: Occurrence<T>) -> bool {
        &&& self.exit matches Some(exit) && exit.instance_id() == ledger && exit.element() == pos
        &&& self.occurrence().id == item.id
        &&& self.origin matches Some((ticket, auth)) && {
            &&& ticket.instance_id() == ledger && ticket.key() == pos
            &&& ticket.value().0 == auth.id()
            &&& auth@ == item
        }
    }

    pub(in crate::queues) proof fn from_permission(
        tracked permission: FracGhost<()>, value: T,
        tracked origin: (queue_ledger::commitments, GhostVarAuth<Occurrence<T>>),
        tracked exit: queue_ledger::exits,
    )
        -> (tracked owned: Self)
        requires
            permission.frac() == 1 as real,
            origin.0.value().0 == origin.1.id(),
            exit.instance_id() == origin.0.instance_id(), exit.element() == origin.0.key(),
            origin.1@ == (Occurrence { id: permission.id(), value }),
        ensures
            owned.occurrence() == (Occurrence { id: permission.id(), value }),
            owned.removed_at(origin.0.instance_id(), origin.0.key()),
    {
        Self { permission, value, origin: Some(origin), exit: Some(exit) }
    }

    /// Equal values and later reuse cannot duplicate a removal.
    pub proof fn distinct_position(tracked &mut self, tracked other: &Self, ledger: InstanceId)
        requires old(self).checked_out(ledger), other.checked_out(ledger),
        ensures *final(self) == *old(self), final(self).position() != other.position(),
    {
        use_type_invariant(&*self);
        self.exit.tracked_borrow_mut().unique(other.exit.tracked_borrow());
    }
}

/// Evidence for a disposal, with no live occurrence permission.
pub tracked struct Retired<T> {
    tracked exit: queue_ledger::exits,
    tracked origin: (queue_ledger::commitments, GhostVarAuth<Occurrence<T>>),
}

impl<T> Retired<T> {
    pub closed spec fn removed_at(self, ledger: InstanceId, pos: nat, item: Occurrence<T>) -> bool {
        &&& self.exit.instance_id() == ledger && self.exit.element() == pos
        &&& self.origin.0.instance_id() == ledger && self.origin.0.key() == pos
        &&& self.origin.0.value().0 == self.origin.1.id()
        &&& self.origin.1@ == item
    }

    pub(in crate::queues) proof fn from_checkout(tracked owned: OwnsOccurrence<T>, ledger: InstanceId)
        -> (tracked retired: Self)
        requires owned.checked_out(ledger),
        ensures retired.removed_at(ledger, owned.position(), owned.occurrence()),
    {
        Self { origin: owned.origin.tracked_unwrap(), exit: owned.exit.tracked_unwrap() }
    }

    pub proof fn distinct_position(tracked &mut self, tracked other: &Self)
        ensures
            *final(self) == *old(self),
            forall|ledger: InstanceId, p: nat, q: nat, a: Occurrence<T>, b: Occurrence<T>|
                #[trigger] final(self).removed_at(ledger, p, a) && #[trigger] other.removed_at(ledger, q, b) ==> p != q,
    {
        self.exit.unique(&other.exit);
    }

    pub(crate) proof fn buffered(tracked mut owned: Seq<OwnsOccurrence<T>>, ledger: InstanceId)
        -> (tracked retired: Seq<Self>)
        requires forall|i: int| 0 <= i < owned.len() ==> #[trigger] owned[i].checked_out(ledger),
        ensures
            retired.len() == owned.len(),
            forall|i: int| 0 <= i < owned.len() ==>
                #[trigger] retired[i].removed_at(ledger, owned[i].position(), owned[i].occurrence()),
        decreases owned.len(),
    {
        if owned.len() == 0 {
            Seq::tracked_empty()
        } else {
            let ghost before = owned;
            let tracked last = owned.tracked_pop();
            assert forall|i: int| 0 <= i < owned.len() implies
                #[trigger] owned[i].checked_out(ledger) by {
                assert(owned[i] == before[i]);
            }
            let tracked mut retired = Self::buffered(owned, ledger);
            let ghost prior = retired;
            retired.tracked_push(Self::from_checkout(last, ledger));
            assert forall|i: int| 0 <= i < before.len() implies
                #[trigger] retired[i].removed_at(ledger, before[i].position(), before[i].occurrence()) by {
                if i < owned.len() {
                    assert(before[i] == owned[i]);
                    assert(retired[i] == prior[i]);
                    assert(prior[i].removed_at(ledger, owned[i].position(), owned[i].occurrence()));
                } else {
                    assert(before[i] == last);
                }
            }
            retired
        }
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

/// Unbounded reservation positions distinguish repeated returns of one object.
/// Only published entries before the head have passed to a consumer.
pub ghost struct QueueHistory<T> {
    pub slots: Seq<Slot<T>>,
    pub head: nat,
}

impl<T> QueueHistory<T> {
    pub open spec fn valid(self) -> bool {
        &&& self.head <= self.slots.len()
        &&& forall|p: int| 0 <= p < self.head ==> #[trigger] self.slots[p].published
    }

    pub open spec fn matches(self, window: Window<T>) -> bool {
        &&& self.valid()
        &&& self.head == window.head
        &&& self.slots.len() == window.tail()
        &&& forall|offset: int| 0 <= offset < window.slots.len() ==>
            #[trigger] window.slots[offset] == self.slots[self.head + offset]
    }

    pub open spec fn accepted(self, pos: nat, item: Occurrence<T>) -> bool {
        pos < self.slots.len() && self.slots[pos as int] == (Slot { item, published: true })
    }

    pub open spec fn removed(self, pos: nat, item: Occurrence<T>) -> bool {
        pos < self.head && self.accepted(pos, item)
    }

    pub open spec fn reserve(self, item: Occurrence<T>) -> Self {
        Self { slots: self.slots.push(Slot { item, published: false }), ..self }
    }

    pub open spec fn publish(self, pos: nat) -> Self {
        let item = self.slots[pos as int].item;
        Self { slots: self.slots.update(pos as int, Slot { item, published: true }), ..self }
    }

    pub open spec fn remove(self) -> Self {
        Self { head: self.head + 1, ..self }
    }

    pub proof fn locate(self, window: Window<T>, pos: nat, item: Occurrence<T>)
        requires self.matches(window), self.accepted(pos, item),
        ensures
            self.removed(pos, item) == (pos < window.head),
            !self.removed(pos, item) ==> {
                let offset = (pos - window.head) as int;
                &&& 0 <= offset < window.slots.len()
                &&& window.slots[offset] == (Slot { item, published: true })
            },
    {}
}

impl<T> QueueHistory<T> {
    pub(in crate::queues) proof fn append(self, current: Window<T>, next: Window<T>, item: Occurrence<T>)
        requires self.matches(current), next.head == current.head,
            next.slots == current.slots.push(Slot { item, published: false }),
        ensures self.reserve(item).matches(next),
    {
        assert forall|i: int| 0 <= i < next.slots.len() implies
            #[trigger] next.slots[i] == self.reserve(item).slots[self.head + i] by {
            if i < current.slots.len() { assert(current.slots[i] == self.slots[self.head + i]); }
        }
    }

    pub(in crate::queues) proof fn install(self, current: Window<T>, next: Window<T>, i: int)
        requires self.matches(current), next.head == current.head,
            0 <= i < current.slots.len(), !current.slots[i].published,
            next.slots == current.slots.update(i, Slot { item: current.slots[i].item, published: true }),
        ensures
            self.slots[self.head + i] == current.slots[i],
            self.publish((self.head + i) as nat).matches(next),
            self.publish((self.head + i) as nat).accepted((self.head + i) as nat, current.slots[i].item),
    {
        let pos = (self.head + i) as nat;
        assert forall|j: int| 0 <= j < next.slots.len() implies
            #[trigger] next.slots[j] == self.publish(pos).slots[self.head + j] by {
            assert(current.slots[j] == self.slots[self.head + j]);
        }
    }

    pub(in crate::queues) proof fn dequeue(self, current: Window<T>, next: Window<T>)
        requires self.matches(current), !current.blocks_read(),
            next.head == current.head + 1, next.slots == current.slots.drop_first(),
        ensures
            self.accepted(self.head, current.slots[0].item),
            self.remove().removed(self.head, current.slots[0].item),
            self.remove().matches(next),
    {
        assert(current.slots[0] == self.slots[self.head as int]);
        assert forall|j: int| 0 <= j < next.slots.len() implies
            #[trigger] next.slots[j] == self.slots[next.head + j] by {
            assert(current.slots[j + 1] == self.slots[self.head + j + 1]);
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
        #[sharding(persistent_map)]
        pub commitments: Map<nat, (Loc, Loc)>,
        #[sharding(set)]
        pub exits: Set<nat>,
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
            init commitments = Map::empty();
            init exits = Set::empty();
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
        publish(next: QueueWindow, index: int, binding: (Loc, Loc)) {
            require next.valid() && pre.window.same_queue(next);
            require next.head == pre.window.head && 0 <= index < pre.window.slots.len();
            require !pre.window.slots[index].published;
            require next.slots == pre.window.slots.update(index, Slot {
                item: pre.window.slots[index].item, published: true,
            });
            require next.identities() == pre.window.identities();
            add commitments (union)= [(pre.window.head + index) as nat => binding];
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
            add exits += set { pre.window.head };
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

    property! {
        same_publication(pos: nat, first: (Loc, Loc), second: (Loc, Loc)) {
            have commitments >= [pos => first];
            have commitments >= [pos => second];
            assert first == second;
        }
    }

    property! {
        exited(pos: nat) {
            have exits >= set { pos };
            assert pos < pre.window.head;
        }
    }

    property! {
        locate(pos: nat, binding: (Loc, Loc)) {
            have commitments >= [pos => binding];
            assert pos < pre.window.tail();
            assert pre.window.head <= pos ==> pre.window.slots[(pos - pre.window.head) as int].published;
        }
    }

    #[invariant]
    pub fn removed_prefix(&self) -> bool {
        forall|p: nat| #[trigger] self.exits.contains(p) <==> p < self.window.head
    }

    #[invariant]
    pub fn published_slots(&self) -> bool {
        forall|pos: nat| #[trigger] self.commitments.dom().contains(pos) ==> {
            &&& pos < self.window.tail()
            &&& self.window.head <= pos ==> self.window.slots[(pos - self.window.head) as int].published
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
    fn publish_inductive(pre: Self, post: Self, next: QueueWindow, index: int, binding: (Loc, Loc)) { }

    #[inductive(remove)]
    fn remove_inductive(pre: Self, post: Self, next: QueueWindow, id: Loc) { }

    #[inductive(observe)]
    fn observe_inductive(pre: Self, post: Self) { }

    #[inductive(observe_empty)]
    fn observe_empty_inductive(pre: Self, post: Self) { }
} }

/// The last reservation may still be awaiting its release store.
pub ghost struct WriteProgress {
    pub tail: nat,
    pub pending: bool,
    pub seen: ThreadView,
}

impl WriteProgress {
    pub open spec fn empty() -> Self {
        Self { tail: 0, pending: false, seen: ThreadView::empty() }
    }

    pub open spec fn reserved(self) -> Self {
        Self { tail: self.tail + 1, pending: true, seen: self.seen }
    }

    pub open spec fn published(self, seen: ThreadView) -> Self {
        Self { tail: self.tail, pending: false, seen }
    }
}

tokenized_state_machine! { queue_credential {
    fields {
        #[sharding(variable)]
        pub shared: bool,
        #[sharding(persistent_set)]
        pub activated: Set<bool>,
        #[sharding(variable)]
        pub writer: Option<WriteProgress>,
        #[sharding(variable)]
        pub current: Option<WriteProgress>,
    }

    init! {
        initialize() {
            init shared = false;
            init activated = Set::empty();
            init writer = Some(WriteProgress::empty());
            init current = Some(WriteProgress::empty());
        }
    }

    transition! {
        share() {
            require !pre.shared;
            update shared = true;
            add activated (union)= set { true };
            update writer = None;
        }
    }

    transition! {
        keep() {
            require !pre.shared;
            update shared = true;
            add activated (union)= set { false };
        }
    }

    transition! {
        relinquish() {
            have activated >= set { false };
            require pre.writer.is_some();
            update writer = None;
            add activated (union)= set { true };
        }
    }

    transition! {
        release() {
            have activated >= set { true };
            update current = None;
        }
    }

    transition! {
        advance(next: WriteProgress) {
            require pre.writer.is_some();
            update writer = Some(next);
            update current = Some(next);
        }
    }

    property! {
        observe() {
            require pre.writer.is_some();
            assert pre.current == pre.writer;
        }
    }

    property! {
        fresh_excludes_activated(mode: bool) {
            have activated >= set { mode };
            assert pre.shared;
        }
    }

    #[invariant]
    pub fn agrees(&self) -> bool {
        &&& self.activated.contains(true) || self.activated.contains(false) ==> self.shared
        &&& self.activated.contains(true) ==> self.writer.is_none()
        &&& self.writer.is_some() ==> self.current == self.writer
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self) { }

    #[inductive(share)]
    fn share_inductive(pre: Self, post: Self) { }

    #[inductive(keep)]
    fn keep_inductive(pre: Self, post: Self) { }

    #[inductive(relinquish)]
    fn relinquish_inductive(pre: Self, post: Self) { }

    #[inductive(release)]
    fn release_inductive(pre: Self, post: Self) { }

    #[inductive(advance)]
    fn advance_inductive(pre: Self, post: Self, next: WriteProgress) { }
} }

/// The linear right to observe a fresh, still-empty queue.
pub tracked struct QueueFresh {
    instance: queue_credential::Instance,
    state: queue_credential::shared,
    writer: queue_credential::writer,
}

pub tracked struct QueueShared {
    instance: queue_credential::Instance,
    activated: queue_credential::activated,
}

/// A sole writer carries its frontier. Any shared producer may instead
/// obtain a writer for one or more ordinary offers.
pub tracked struct QueueWrite {
    instance: queue_credential::Instance,
    activated: queue_credential::activated,
    writer: Option<queue_credential::writer>,
    view: ViewSeen,
}

pub tracked enum QueueRead<'a> {
    Fresh(&'a QueueFresh),
    Shared(&'a QueueShared),
    Writer(&'a QueueWrite),
}

impl QueueFresh {
    #[verifier::type_invariant]
    spec fn exclusive(&self) -> bool {
        &&& self.state.instance_id() == self.instance.id() && !self.state.value()
        &&& self.writer.instance_id() == self.instance.id()
        &&& self.writer.value() == Some(WriteProgress::empty())
    }

    pub closed spec fn id(&self) -> Loc { self.instance.id() }

    pub(in crate::queues) closed spec fn credential_instance(&self) -> InstanceId { self.instance.id() }

    pub proof fn share(tracked self) -> (tracked shared: QueueShared)
        ensures shared.id() == self.id(),
    {
        use_type_invariant(&self);
        let tracked QueueFresh { instance, mut state, mut writer } = self;
        let tracked activated = instance.share(&mut state, &mut writer);
        QueueShared { instance, activated }
    }

    pub proof fn writer(tracked self) -> (tracked writer: QueueWrite)
        ensures writer.id() == self.id(), writer.progress() == Some(WriteProgress::empty()),
    {
        use_type_invariant(&self);
        let tracked QueueFresh { instance, mut state, writer } = self;
        let tracked activated = instance.keep(&mut state);
        QueueWrite { instance, activated, writer: Some(writer), view: ViewSeen::new() }
    }
}

impl QueueShared {
    #[verifier::type_invariant]
    spec fn shared_activated(&self) -> bool {
        self.activated.instance_id() == self.instance.id() && self.activated.element()
    }

    pub closed spec fn id(&self) -> Loc { self.instance.id() }

    pub proof fn duplicate(tracked &self) -> (tracked shared: Self)
        ensures shared.id() == self.id(),
    {
        use_type_invariant(self);
        Self { instance: self.instance.clone(), activated: self.activated.clone() }
    }

    pub proof fn writer(tracked &self) -> (tracked writer: QueueWrite)
        ensures writer.id() == self.id(), writer.progress().is_none(),
    {
        use_type_invariant(self);
        QueueWrite {
            instance: self.instance.clone(), activated: self.activated.clone(),
            writer: None, view: ViewSeen::new(),
        }
    }
}

impl QueueWrite {
    #[verifier::type_invariant]
    spec fn paired(&self) -> bool {
        &&& self.activated.instance_id() == self.instance.id()
        &&& self.activated.element() == self.writer.is_none()
        &&& self.writer matches Some(tok) ==> {
            &&& tok.instance_id() == self.instance.id()
            &&& tok.value().is_some()
            &&& tok.value().unwrap().seen == self.view@
        }
    }

    pub closed spec fn id(&self) -> Loc { self.instance.id() }

    pub closed spec fn progress(&self) -> Option<WriteProgress> {
        match self.writer {
            Some(token) => token.value(),
            None => None,
        }
    }

    /// Relinquishing the sole writer makes unrestricted production permanent.
    pub proof fn share(tracked self) -> (tracked shared: QueueShared)
        ensures shared.id() == self.id(),
    {
        use_type_invariant(&self);
        let tracked QueueWrite { instance, writer, activated, view: _ } = self;
        match writer {
            Some(mut sole) => {
                let tracked permit = instance.relinquish(&activated, &mut sole);
                QueueShared { instance, activated: permit }
            }
            None => QueueShared { instance, activated },
        }
    }

    pub open spec fn ready(&self) -> bool {
        self.progress() matches Some(state) ==> !state.pending
    }

    pub open spec fn claimed(&self, pos: int) -> bool {
        self.progress() matches Some(state) ==> state.pending && state.tail == pos + 1
    }

    pub open spec fn reserved(&self, next: &Self, pos: int) -> bool {
        &&& next.id() == self.id()
        &&& next.progress().is_some() == self.progress().is_some()
        &&& self.progress() matches Some(state) ==> {
            &&& state.tail == pos
            &&& next.progress() == Some(state.reserved())
        }
    }

    pub open spec fn published(&self, next: &Self, view: ThreadView) -> bool {
        &&& next.id() == self.id()
        &&& next.progress().is_some() == self.progress().is_some()
        &&& self.progress() matches Some(state) ==> next.progress() == Some(state.published(view))
    }

    pub open spec fn offered<T>(&self, next: &Self, capacity: usize, transfer: Option<Reservation<T>>) -> bool {
        &&& next.id() == self.id()
        &&& next.ready()
        &&& next.progress().is_some() == self.progress().is_some()
        &&& self.progress() matches Some(state) ==> {
            match transfer {
                Some(sent) => sent.before.tail() == state.tail
                    && next.progress().unwrap().tail == state.tail + 1,
                None => state.tail >= capacity && *next == *self,
            }
        }
    }

    pub open spec fn visible(&self, view: ThreadView) -> bool {
        self.progress() matches Some(state) ==> view.contains(state.seen)
    }

    pub(in crate::queues) proof fn seen(tracked &self) -> (tracked view: ViewSeen)
        ensures self.progress() matches Some(state) ==> view@ == state.seen,
    {
        use_type_invariant(self);
        self.view
    }

    pub(in crate::queues) proof fn share_permission(tracked &self) -> (tracked token: queue_credential::activated)
        ensures token.instance_id() == self.id(),
    {
        use_type_invariant(self);
        self.activated.clone()
    }

    pub(in crate::queues) proof fn observe(tracked &self, tracked current: &queue_credential::current)
        requires current.instance_id() == self.id(),
        ensures self.progress().is_some() ==> current.value() == self.progress(),
    {
        use_type_invariant(self);
        if let Some(token) = &self.writer {
            self.instance.observe(token, current);
        }
    }

    pub(in crate::queues) proof fn reserve(
        tracked &mut self, tracked current: &mut queue_credential::current, position: int,
    )
        requires
            old(current).instance_id() == old(self).id(),
            old(current).value() matches Some(state) ==> state.tail == position,
        ensures
            final(current).instance_id() == old(current).instance_id(),
            final(current).value() == final(self).progress(),
            old(self).reserved(final(self), position),
    {
        self.observe(current);
        let tracked view = self.seen();
        self.advance(current, WriteProgress { tail: (position + 1) as nat, pending: true, seen: view@ }, view);
    }

    pub(in crate::queues) proof fn publish(
        tracked &mut self, tracked current: &mut queue_credential::current, tracked view: ViewSeen,
    )
        requires old(current).instance_id() == old(self).id(),
        ensures
            final(current).instance_id() == old(current).instance_id(),
            final(current).value() == final(self).progress(),
            old(self).published(final(self), view@),
    {
        let ghost next = self.progress().unwrap().published(view@);
        self.advance(current, next, view);
    }

    pub(in crate::queues) proof fn advance(
        tracked &mut self, tracked current: &mut queue_credential::current,
        next: WriteProgress, tracked view: ViewSeen,
    )
        requires old(current).instance_id() == old(self).id(), next.seen == view@,
        ensures
            final(self).id() == old(self).id(),
            final(current).instance_id() == old(current).instance_id(),
            final(current).value() == final(self).progress(),
            old(self).progress().is_some() ==> final(self).progress() == Some(next),
            old(self).progress().is_none() ==> final(self).progress().is_none(),
    {
        use_type_invariant(&*self);
        let tracked (fresh, _) = new_fresh_credential();
        let tracked mut prior = fresh.writer();
        tracked_swap(self, &mut prior);
        use_type_invariant(&prior);
        let tracked QueueWrite { instance, activated, writer, view: _ } = prior;
        let tracked next_writer;
        match writer {
            Some(mut token) => {
                instance.advance(next, &mut token, current);
                next_writer = Some(token);
            }
            None => {
                instance.release(&activated, current);
                next_writer = None;
            }
        }
        *self = Self { instance, activated, writer: next_writer, view };
    }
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
    requires fresh.credential_instance() == activated.instance_id(),
    ensures false,
{
    use_type_invariant(fresh);
    fresh.instance.fresh_excludes_activated(activated.element(), &fresh.state, activated);
}

pub(in crate::queues) proof fn new_fresh_credential()
    -> (tracked result: (QueueFresh, queue_credential::current))
    ensures result.0.id() == result.1.instance_id(), result.1.value() == Some(WriteProgress::empty()),
{
    let tracked (Tracked(instance), Tracked(state), _, Tracked(writer), Tracked(current)) =
        queue_credential::Instance::initialize();
    (QueueFresh { instance, state, writer }, current)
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
    let tracked (Tracked(ledger), Tracked(window), Tracked(right_specs), _, _, _) =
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
    pub open spec fn frontier(&self) -> Option<WriteProgress> {
        match *self {
            QueueRead::Writer(token) => token.progress(),
            _ => None,
        }
    }

    pub open spec fn visible(&self, view: ThreadView) -> bool {
        self.frontier() matches Some(state) ==> view.contains(state.seen)
    }

    pub open spec fn within_tail(&self, pos: int) -> bool {
        self.frontier() matches Some(state) ==> pos <= state.tail
    }

    pub open spec fn exhausted(&self, pos: int) -> bool {
        self.frontier() matches Some(state) ==> (!state.pending ==> pos == state.tail)
    }

    pub(in crate::queues) proof fn join(tracked &self, tracked prior: ViewSeen) -> (tracked result: ViewSeen)
        ensures result@.contains(prior@), self.visible(result@),
    {
        match self {
            QueueRead::Writer(token) => {
                let tracked seen = token.seen();
                ThreadView::join_contains(prior@, seen@);
                prior.join(seen)
            }
            _ => {
                ThreadView::contains_refl(prior@);
                prior
            }
        }
    }

    pub(in crate::queues) proof fn carry(&self, later: ThreadView, earlier: ThreadView)
        requires later.contains(earlier), self.visible(earlier),
        ensures self.visible(later),
    {
        if let Some(frontier) = self.frontier() {
            ThreadView::contains_trans(later, earlier, frontier.seen);
        }
    }

    pub open spec fn id(self) -> Loc {
        match self {
            QueueRead::Fresh(token) => token.id(),
            QueueRead::Shared(token) => token.id(),
            QueueRead::Writer(token) => token.id(),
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

pub tracked struct Reservation<T> {
    pub ghost before: Window<T>,
    pub ghost reserved: Window<T>,
    pub ghost publishing: Window<T>,
    pub ghost published: Window<T>,
    pub ghost reservation: QueueEvent,
    pub ghost publication: QueueEvent,
    pub ghost history: QueueHistory<T>,
    pub tracked ledger: queue_ledger::Instance,
    pub tracked accepted: (queue_ledger::commitments, GhostVar<Occurrence<T>>),
    pub tracked archived: GhostVar<Occurrence<T>>,
}

impl<T> Reservation<T> {
    pub open spec fn located(self, snapshot: (Window<T>, QueueEvent, QueueHistory<T>), item: Occurrence<T>) -> bool {
        let (window, event, history) = snapshot;
        let pos = self.before.tail();
        &&& event.attests(self.ledger.id(), LedgerEvent::Read { observed: window.identities_only() })
        &&& history.matches(window)
        &&& history.accepted(pos, item)
        &&& history.removed(pos, item) == (pos < window.head)
        &&& window.valid() && window.same_queue(self.before)
        &&& pos < window.tail()
        &&& window.head <= pos ==> {
            let index = pos - window.head;
            &&& 0 <= index < window.slots.len()
            &&& window.slots[index].published
            &&& window.slots[index].item == item
        }
    }

    /// A dequeue at this reservation position transfers exactly the
    /// occurrence accepted by the matching release store.
    pub proof fn matches_checkout(
        tracked &self, tracked checked: &OwnsOccurrence<T>, ledger: InstanceId,
        queue: Loc, capacity: usize, offered: Occurrence<T>, removed: Occurrence<T>,
    )
        requires
            self.transfers(ledger, queue, capacity, offered),
            checked.received(ledger, self.before.tail(), removed),
        ensures offered == removed,
    {
        self.agree_origin(checked.origin.tracked_borrow(), ledger, queue, capacity, offered, removed);
    }

    pub proof fn matches_disposal(
        tracked &self, tracked disposed: &Retired<T>, ledger: InstanceId,
        queue: Loc, capacity: usize, offered: Occurrence<T>, removed: Occurrence<T>,
    )
        requires
            self.transfers(ledger, queue, capacity, offered),
            disposed.removed_at(ledger, self.before.tail(), removed),
        ensures offered == removed,
    {
        self.agree_origin(&disposed.origin, ledger, queue, capacity, offered, removed);
    }

    pub(in crate::queues) proof fn agree_origin(
        tracked &self, tracked origin: &(queue_ledger::commitments, GhostVarAuth<Occurrence<T>>),
        ledger: InstanceId, queue: Loc, capacity: usize, offered: Occurrence<T>, removed: Occurrence<T>,
    )
        requires
            self.transfers(ledger, queue, capacity, offered),
            origin.0.instance_id() == ledger, origin.0.key() == self.before.tail(),
            origin.0.value().0 == origin.1.id(), origin.1@ == removed,
        ensures offered == removed,
    {
        self.ledger.same_publication(self.before.tail(), self.accepted.0.value(), origin.0.value(),
            &self.accepted.0, &origin.0);
        origin.1.agree(&self.accepted.1);
    }

    pub open spec fn transfers(self, ledger: InstanceId, queue: Loc, capacity: usize, item: Occurrence<T>) -> bool {
        let offset = (self.before.tail() - self.publishing.head) as int;
        &&& self.ledger.id() == ledger
        &&& self.history.matches(self.published)
        &&& self.history.accepted(self.before.tail(), item)
        &&& self.accepted.0.instance_id() == ledger
        &&& self.accepted.0.key() == self.before.tail() && self.accepted.0.value() == (self.accepted.1.id(), self.archived.id())
        &&& self.archived@ == item
        &&& self.accepted.1@ == item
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
    pub history: QueueHistory<T>,
    pub removed: (queue_ledger::commitments, GhostVarAuth<Occurrence<T>>),
}

impl<T> Removal<T> {
    pub open spec fn item(self) -> Occurrence<T> {
        self.before.slots.first().item
    }

    pub open spec fn transfers(self, ledger: InstanceId, queue: Loc, capacity: usize) -> bool {
        &&& self.history.matches(self.after)
        &&& self.history.removed(self.before.head, self.item())
        &&& self.removed.0.instance_id() == ledger && self.removed.0.key() == self.before.head
        &&& self.removed.0.value().0 == self.removed.1.id() && self.removed.1@ == self.item()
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
    pub open spec fn disposed(self, retired: Seq<Retired<T>>) -> bool {
        &&& retired.len() == self.steps.len()
        &&& forall|i: int| 0 <= i < retired.len() ==>
            #[trigger] retired[i].removed_at(self.ledger, self.steps[i].before.head, self.steps[i].item())
    }

    pub(in crate::queues) proof fn combine_disposed(
        self, next: Self, combined: Self, tracked mut retired: Seq<Retired<T>>, tracked added: Seq<Retired<T>>,
    ) -> (tracked result: Seq<Retired<T>>)
        requires
            self.disposed(retired), next.disposed(added),
            self.ledger == next.ledger, self.ledger == combined.ledger,
            combined.steps == self.steps + next.steps,
        ensures combined.disposed(result),
    {
        let ghost initial = retired;
        retired.tracked_add(added);
        assert forall|i: int| 0 <= i < retired.len() implies
            #[trigger] retired[i].removed_at(combined.ledger, combined.steps[i].before.head, combined.steps[i].item()) by {
            if i < initial.len() {
                assert(retired[i] == initial[i]);
                assert(combined.steps[i] == self.steps[i]);
            } else {
                assert(retired[i] == added[i - initial.len()]);
                assert(combined.steps[i] == next.steps[i - initial.len()]);
            }
        }
        retired
    }

    pub open spec fn positions(self) -> Seq<nat> {
        self.steps.map_values(|step: Removal<T>| step.before.head)
    }

    pub open spec fn released(self, owned: Seq<OwnsOccurrence<T>>) -> bool {
        &&& owned.len() == self.steps.len()
        &&& forall|i: int| 0 <= i < owned.len() ==> #[trigger] owned[i].removed_at(self.ledger, self.steps[i].before.head)
    }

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
    right_specs,
    commitments
});

mod queue_credential_tokens {
    use super::queue_credential;

    euhedral_weak_memory::objective_tokens!(queue_credential { activated, current });
}
