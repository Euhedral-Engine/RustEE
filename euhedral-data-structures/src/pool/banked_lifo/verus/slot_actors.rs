// verus: proven
//! Affine actor permits for bounded pool operations.

use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::backings::{MemberId, MemberKey};
use super::id_model::OccupationId;
use super::lemma_len_subset;
use super::metadata::MetadataBinding;
use vstd::set_lib::range_set_properties;

euhedral_weak_memory::objective_tokens!(slot_actors {
    Instance,
    actors,
    raw_rights,
    direct_rights,
    suspended,
    raw_lanes,
    enrolled,
    parked,
    heads,
    private_count,
    shared_access,
    group,
    workers,
    orders,
    private_order,
    last_seen,
    joined_order,
    closures,
    custodians
});

verus! {

/// Last authenticated order seen by a participant in a scoped exchange.
/// The revision counts commits to the available orders, across all classes.
/// Each participant counts only its own operations, including across handoffs.
pub ghost struct OrderObservation {
    pub edits: nat,
    pub revision: nat,
    /// Revision at the edit or a later check made while holding the removed link.
    pub checked: nat,
    pub orders: Map<nat, Seq<u32>>,
    pub prior: Map<nat, Seq<u32>>,
    pub author: nat,
}

pub type OrderLog = Map<nat, (nat, Map<nat, Seq<u32>>, Map<nat, Seq<u32>>)>;

impl OrderObservation {
    pub open spec fn current(self, revision: nat, log: OrderLog) -> bool {
        &&& self.revision <= self.checked <= revision
        &&& log.dom().contains(self.revision)
        &&& log[self.revision] == (self.author, self.prior, self.orders)
        &&& self.revision > 0 ==> log[(self.revision - 1) as nat].2 == self.prior
    }

    pub open spec fn compatible(self, other: Self) -> bool {
        &&& self.revision == other.revision ==> self.author == other.author && self.orders == other.orders
        &&& self.revision + 1 == other.revision ==> self.orders == other.prior
        &&& other.revision + 1 == self.revision ==> other.orders == self.prior
    }

    pub open spec fn fork(self) -> Self {
        Self { edits: 0, ..self }
    }

    pub open spec fn join(self, other: Self) -> Self {
        let latest = if self.revision > other.revision { self } else { other };
        Self { edits: self.edits + other.edits, ..latest }
    }

    pub open spec fn after(self, other: Self) -> Self {
        Self { edits: self.edits, ..other }
    }

    /// A pop reserves one available entry. The physical tip can change
    /// before a cohort member removes it. A drain takes the whole suffix.
    pub open spec fn withdrawn(self, next: Self, head: nat, count: nat, author: nat) -> bool {
        &&& self.edits + 1 == next.edits
        &&& self.checked < next.revision <= next.checked
        &&& self.revision < next.revision
        &&& next.author == author
        &&& self.revision + 1 == next.revision ==> next.prior == self.orders
        &&& next.prior.dom().contains(head)
        &&& next.orders == next.prior.insert(head, next.orders[head])
        &&& next.prior[head].len() == next.orders[head].len() + count
        &&& count == 1 ==> next.orders[head] == next.prior[head].drop_first()
    }

    pub open spec fn installed(self, next: Self, head: nat, slot: u32, author: nat) -> bool {
        &&& self.edits + 1 == next.edits
        &&& self.checked < next.revision <= next.checked
        &&& self.revision < next.revision
        &&& next.author == author
        &&& self.revision + 1 == next.revision ==> next.prior == self.orders
        &&& !next.prior[head].contains(slot)
        &&& next.orders == next.prior.insert(head, next.orders[head])
        &&& next.orders[head].len() == next.prior[head].len() + 1
        &&& next.orders[head].drop_first() == next.prior[head]
    }
}

pub open spec fn edit_count(views: Map<nat, OrderObservation>, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else {
        let i = (n - 1) as nat;
        edit_count(views, i) + views[i].edits
    }
}

proof fn edit_prefix(a: Map<nat, OrderObservation>, b: Map<nat, OrderObservation>, n: nat)
    requires forall|i: nat| i < n ==> #[trigger] a[i] == b[i],
    ensures edit_count(a, n) == edit_count(b, n),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        assert(a[i] == b[i]);
        edit_prefix(a, b, i);
    }
}

proof fn edit_changed(a: Map<nat, OrderObservation>, i: nat, v: OrderObservation, n: nat)
    requires i < n,
    ensures edit_count(a.insert(i, v), n) + a[i].edits == edit_count(a, n) + v.edits,
    decreases n,
{
    let last = (n - 1) as nat;
    if last == i {
        edit_prefix(a, a.insert(i, v), last);
    } else {
        edit_changed(a, i, v, last);
    }
}

pub type Balance<K> = spec_fn(K) -> int;

pub open spec fn total<K>(workers: Map<nat, Balance<K>>, n: nat, key: K) -> int
    decreases n,
{
    if n == 0 { 0 } else {
        let i = (n - 1) as nat;
        total(workers, i, key) + workers[i](key)
    }
}

/// Only participant rights in the active prefix contribute.
pub proof fn total_prefix<K>(
    left: Map<nat, Balance<K>>, right: Map<nat, Balance<K>>, n: nat, key: K,
)
    requires forall|i: nat| i < n ==> #[trigger] left[i](key) == right[i](key),
    ensures total(left, n, key) == total(right, n, key),
    decreases n,
{
    if n != 0 {
        let i = (n - 1) as nat;
        assert(left[i](key) == right[i](key));
        total_prefix(left, right, i, key);
    }
}

pub proof fn total_changed<K>(
    before: Map<nat, Balance<K>>, n: nat, worker: nat, after: Balance<K>, key: K,
)
    requires worker < n,
    ensures
        total(before.insert(worker, after), n, key)
            == total(before, n, key) + after(key) - before[worker](key),
    decreases n,
{
    let i = (n - 1) as nat;
    if worker == i {
        total_prefix(before, before.insert(worker, after), i, key);
    } else {
        total_changed(before, i, worker, after, key);
    }
}

pub open spec fn adjust<K>(balance: Balance<K>, target: K, change: int) -> Balance<K> {
    |key: K| if key == target { balance(key) + change } else { balance(key) }
}

pub open spec fn add<K>(base: Balance<K>, delta: Balance<K>) -> Balance<K> {
    |key: K| base(key) + delta(key)
}

/// The last member keeps its position until the selector leaves this root.
pub ghost struct ClosingRole {
    pub clock: (nat, ThreadView),
    pub head: nat,
    pub actor: nat,
    pub publication: (InstanceId, nat),
    pub index: usize,
    pub member: MemberKey,
}

pub ghost enum ActorPhase {
    Outside(u32),
    Reserved(u32),
    Available(nat),
    Enrolled(MemberKey),
    Closing(ClosingRole),
    /// A member whose record was exchanged for an epoch pin: it holds no counted record.
    Direct(MemberKey),
    Detached(nat, InstanceId, nat),
    Returning(u32),
}

/// The record publication and bitmap occupation held by a raw actor right.
pub ghost struct RawLane {
    pub origin: (InstanceId, nat),
    pub occupation: OccupationId,
}

impl RawLane {
    pub open spec fn of(binding: MetadataBinding, birth: nat) -> Self {
        Self { origin: (binding.key.refs.1, birth), occupation: binding.occupation }
    }
}

pub ghost struct HeadRosterValue {
    pub selector: Option<InstanceId>,
    pub members: Set<nat>,
}

impl HeadRosterValue {
    pub open spec fn unbound() -> Self {
        Self { selector: None, members: Set::empty() }
    }

    pub open spec fn bound(selector: InstanceId, members: Set<nat>) -> Self {
        Self { selector: Some(selector), members }
    }
}

impl ActorPhase {
    pub open spec fn for_member(member: MemberKey) -> Self {
        Self::Enrolled(member)
    }

    #[verifier::opaque]
    pub open spec fn holds_member(self, member: MemberKey) -> bool {
        self == Self::Enrolled(member) || self == Self::Direct(member)
    }

    pub proof fn holds_own_member(member: MemberKey)
        ensures Self::Enrolled(member).holds_member(member), Self::Direct(member).holds_member(member),
    {
        reveal(ActorPhase::holds_member);
    }

    pub proof fn holds_member_roles(self, member: MemberKey)
        requires self.holds_member(member),
        ensures self.can_pay_debt(), matches!(member.member, MemberId::Pop(_)) ==> self.can_sponsor_record(),
    {
        reveal(ActorPhase::holds_member);
    }

    pub open spec fn can_pin(self) -> bool {
        matches!(self, Self::Reserved(_) | Self::Direct(_))
    }

    pub open spec fn can_sponsor_record(self) -> bool {
        match self {
            Self::Reserved(_) => true,
            Self::Enrolled(member) => matches!(member.member, MemberId::Pop(_)),
            Self::Direct(member) => matches!(member.member, MemberId::Pop(_)),
            _ => false,
        }
    }

    pub open spec fn can_pay_debt(self) -> bool {
        matches!(self, Self::Reserved(_) | Self::Enrolled(_) | Self::Closing(_) | Self::Direct(_) | Self::Detached(_, _, _))
    }

    pub open spec fn enrolled_as(self, key: MemberKey) -> bool {
        match self {
            Self::Closing(role) => role.member == key,
            _ => self == Self::for_member(key),
        }
    }

    pub open spec fn may_pay(self, publication: (InstanceId, nat)) -> bool {
        match self {
            Self::Closing(role) => role.publication == publication,
            _ => self.can_pay_debt(),
        }
    }

    pub open spec fn can_hold_pin(self) -> bool {
        self.can_pin() || matches!(self, Self::Returning(_))
    }

    pub open spec fn in_range(self, capacity: u32) -> bool {
        match self {
            Self::Outside(slot) | Self::Reserved(slot) | Self::Returning(slot) => slot < capacity,
            Self::Available(_) | Self::Enrolled(_) | Self::Closing(_) | Self::Direct(_) | Self::Detached(_, _, _) => true,
        }
    }
}

} // verus!

tokenized_state_machine! {
    slot_actors {
        fields {
            #[sharding(constant)]
            pub capacity: u32,
            #[sharding(map)]
            pub actors: Map<nat, ActorPhase>,
            #[sharding(map)]
            pub raw_rights: Map<nat, Option<RawLane>>,
            #[sharding(set)]
            pub direct_rights: Set<nat>,
            #[sharding(set)]
            pub suspended: Set<nat>,
            #[sharding(variable)]
            pub parked: Map<nat, nat>,
            #[sharding(variable)]
            pub enrolled: Map<nat, MemberKey>,
            #[sharding(constant)]
            pub head_count: nat,
            #[sharding(map)]
            pub heads: Map<nat, HeadRosterValue>,
            #[sharding(map)]
            pub closures: Map<nat, Option<ClosingRole>>,
            #[sharding(map)]
            pub custodians: Map<nat, ClosingRole>,
            #[sharding(variable)]
            pub raw_lanes: Map<nat, RawLane>,
            #[sharding(option)]
            pub private_count: Option<Map<nat, nat>>,
            #[sharding(persistent_map)]
            pub shared_access: Map<(), ()>,
            #[sharding(option)]
            pub group: Option<(nat, Balance<nat>)>,
            #[sharding(map)]
            pub workers: Map<nat, Balance<nat>>,
            #[sharding(map)]
            pub orders: Map<nat, Seq<u32>>,
            #[sharding(option)]
            pub private_order: Option<Map<nat, Seq<u32>>>,
            #[sharding(map)]
            pub last_seen: Map<nat, OrderObservation>,
            #[sharding(option)]
            pub joined_order: Option<OrderObservation>,
            #[sharding(not_tokenized)]
            pub order_log: OrderLog,
        }

        #[invariant]
        pub fn bounded(&self) -> bool {
            &&& self.actors.dom() == Set::<nat>::range(0, self.capacity as nat)
            &&& forall|actor: nat| #[trigger] self.actors.dom().contains(actor) ==>
                self.actors[actor].in_range(self.capacity)
        }

        #[invariant]
        pub fn active_pin_roles(&self) -> bool {
            &&& self.raw_rights.dom() == self.actors.dom().difference(self.suspended)
            &&& forall|actor: nat| #[trigger] self.raw_rights.dom().contains(actor) ==>
                self.raw_rights[actor].is_some() ==> self.actors[actor].can_hold_pin()
        }

        #[invariant]
        pub fn direct_roles(&self) -> bool {
            &&& self.suspended.subset_of(self.actors.dom())
            &&& self.direct_rights.subset_of(self.actors.dom())
            &&& forall|actor: nat| #[trigger] self.actors.dom().contains(actor) ==> {
                &&& self.suspended.contains(actor) ==> (self.actors[actor] is Reserved)
                &&& self.direct_rights.contains(actor) == match self.actors[actor] {
                    ActorPhase::Closing(role) => matches!(role.member.member, MemberId::Pop(_)),
                    ActorPhase::Enrolled(key) | ActorPhase::Direct(key) => matches!(key.member, MemberId::Pop(_)),
                    _ => self.suspended.contains(actor),
                }
            }
        }

        #[invariant]
        pub fn raw_lanes_match(&self) -> bool {
            &&& self.raw_lanes.dom().subset_of(self.raw_rights.dom())
            &&& forall|actor: nat| #[trigger] self.raw_rights.dom().contains(actor) ==> {
                &&& self.raw_lanes.dom().contains(actor) == self.raw_rights[actor].is_some()
                &&& self.raw_lanes.dom().contains(actor) ==> Some(self.raw_lanes[actor]) == self.raw_rights[actor]
            }
        }

        #[invariant]
        pub fn parked_actors(&self) -> bool {
            &&& self.parked.dom().subset_of(self.actors.dom())
            &&& forall|id: nat| #[trigger] self.actors.dom().contains(id) ==> {
                match self.actors[id] {
                    ActorPhase::Available(head) => self.parked.get(id) == Some(head),
                    _ => self.parked.get(id).is_none(),
                }
            }
        }

        #[invariant]
        pub fn enrolled_actors(&self) -> bool {
            &&& self.enrolled.dom().subset_of(self.actors.dom())
            &&& forall|id: nat| #[trigger] self.actors.dom().contains(id) ==> {
                &&& self.enrolled.dom().contains(id) == match self.actors[id] {
                    ActorPhase::Enrolled(_) | ActorPhase::Closing(_) => true,
                    _ => false,
                }
                &&& self.enrolled.dom().contains(id) ==> self.actors[id].enrolled_as(self.enrolled[id])
            }
        }

        #[invariant]
        pub fn head_rosters(&self) -> bool {
            &&& self.heads.dom() == Set::<nat>::range(0, self.head_count)
            &&& self.parked.values().subset_of(self.heads.dom())
            &&& forall|head: nat| #[trigger] self.heads.dom().contains(head) ==> {
                &&& self.heads[head].members == members_of(self.parked, head)
                &&& self.heads[head].selector.is_none() ==> self.heads[head].members.is_empty()
            }
        }

        pub open spec fn revision(self) -> nat {
            self.joined_order.unwrap().edits + edit_count(self.last_seen, self.group.unwrap().0)
        }

        #[invariant]
        pub fn observations(&self) -> bool {
            &&& self.joined_order.is_some() == self.group.is_some()
            &&& self.last_seen.dom() == self.workers.dom()
            &&& self.group.is_some() ==> {
                &&& self.joined_order.unwrap().revision == self.revision() || exists|i: nat|
                    #[trigger] self.last_seen.dom().contains(i) && self.last_seen[i].revision == self.revision()
                &&& self.order_log.dom().contains(self.revision())
                &&& self.order_log[self.revision()].2 == self.orders
                &&& self.joined_order.unwrap().current(self.revision(), self.order_log)
                &&& forall|i: nat| #[trigger] self.last_seen.dom().contains(i)
                    ==> self.last_seen[i].current(self.revision(), self.order_log)
            }
        }

        #[invariant]
        pub fn private_order_matches(&self) -> bool {
            &&& self.private_order.is_some() == self.private_count.is_some()
            &&& self.private_order.is_some() ==> self.private_order.unwrap() == self.orders
        }

        #[invariant]
        pub fn access_mode(&self) -> bool {
            &&& self.private_count.is_some() == (!self.shared_access.dom().contains(()) && self.group.is_none())
            &&& self.group.is_some() ==> !self.shared_access.dom().contains(())
        }

        #[invariant]
        pub fn scoped_counts(&self) -> bool {
            if self.group.is_some() {
                let (n, base) = self.group.unwrap();
                &&& self.workers.dom() == Set::<nat>::range(0, n)
                &&& forall|head: nat| head < self.head_count ==>
                    base(head) + total(self.workers, n, head) == (#[trigger] self.heads[head]).members.len()
            } else {
                self.workers.dom().is_empty()
            }
        }

        #[invariant]
        pub fn private_counts_match(&self) -> bool {
            self.private_count.is_some() ==> {
                let counts = self.private_count.unwrap();
                &&& counts.dom() == self.heads.dom()
                &&& forall|head: nat| #[trigger] counts.dom().contains(head) ==>
                    counts[head] == self.heads[head].members.len()
            }
        }

        init! {
            new(capacity: u32, head_count: nat) {
                init head_count = head_count;
                init heads = Map::new(Set::<nat>::range(0, head_count), |_head: nat| HeadRosterValue::unbound());
                init capacity = capacity;
                init closures = Map::empty();
                init custodians = Map::empty();
                init parked = Map::empty();
                init enrolled = Map::empty();
                init actors = Map::new(Set::<nat>::range(0, capacity as nat), |actor: nat| ActorPhase::Outside(actor as u32));
                init raw_rights = Map::new(Set::<nat>::range(0, capacity as nat), |actor: nat| None);
                init raw_lanes = Map::empty();
                init direct_rights = Set::empty();
                init suspended = Set::empty();
                init private_count = Some(Map::new(Set::<nat>::range(0, head_count), |_head: nat| 0nat));
                init shared_access = Map::empty();
                init group = None;
                init workers = Map::empty();
                init last_seen = Map::empty();
                init joined_order = None;
                init order_log = Map::empty();
                init orders = Map::new(Set::<nat>::range(0, head_count), |_head: nat| Seq::empty());
                init private_order = Some(Map::new(Set::<nat>::range(0, head_count), |_head: nat| Seq::empty()));
            }
        }

        transition! {
            reserve(actor: nat, slot: u32) {
                remove actors -= [actor => ActorPhase::Outside(slot)];
                add actors += [actor => ActorPhase::Reserved(slot)];
            }
        }

        transition! {
            bind_head(head: nat, selector: InstanceId) {
                remove heads -= [head => HeadRosterValue::unbound()];
                add heads += [head => HeadRosterValue::bound(selector, Set::empty())];
                add closures += [head => None];
            }
        }

        #[invariant]
        pub fn closure_custody(&self) -> bool {
            &&& self.custodians.dom().subset_of(self.closures.dom())
            &&& self.closures.dom().subset_of(self.heads.dom())
            &&& forall|head: nat| #[trigger] self.closures.dom().contains(head) ==> {
                &&& self.heads[head].selector.is_some()
                &&& self.closures[head] == self.custodians.get(head)
                &&& self.closures[head].is_some() ==> {
                    let role = self.closures[head].unwrap();
                    &&& role.head == head
                    &&& self.actors.get(role.actor) == Some(ActorPhase::Closing(role))
                }
            }
        }

        transition! {
            appoint(role: ClosingRole) {
                remove closures -= [role.head => None];
                add closures += [role.head => Some(role)];
                add custodians += [role.head => role];
                remove actors -= [role.actor => ActorPhase::for_member(role.member)];
                add actors += [role.actor => ActorPhase::Closing(role)];
            }
        }

        transition! {
            vacate(role: ClosingRole) {
                remove closures -= [role.head => Some(role)];
                add closures += [role.head => None];
                remove custodians -= [role.head => role];
            }
        }

        transition! {
            resume(role: ClosingRole, current: Option<ClosingRole>) {
                have closures >= [role.head => current];
                require(current != Some(role));
                remove actors -= [role.actor => ActorPhase::Closing(role)];
                add actors += [role.actor => ActorPhase::for_member(role.member)];
            }
        }

        property! {
            registered_closer(head: nat, current: Option<ClosingRole>, role: ClosingRole) {
                have closures >= [head => current];
                have custodians >= [head => role];
                assert(current == Some(role));
            }
        }

        property! {
            custodian_scope(role: ClosingRole) {
                have custodians >= [role.head => role];
                assert(role.actor < pre.capacity);
                assert(!pre.parked.dom().contains(role.actor));
                assert(pre.enrolled.get(role.actor) == Some(role.member));
                assert(!pre.raw_lanes.dom().contains(role.actor));
            }
        }

        property! {
            same_custodian(left: ClosingRole, right: ClosingRole) {
                have custodians >= [left.head => left];
                have custodians >= [right.head => right];
                require(left.actor == right.actor);
                assert(left == right);
            }
        }

        property! {
            custodian_phase(role: ClosingRole, phase: ActorPhase) {
                have custodians >= [role.head => role];
                have actors >= [role.actor => phase];
                assert(phase == ActorPhase::Closing(role));
            }
        }

        #[inductive(appoint)]
        fn appoint_inductive(pre: Self, post: Self, role: ClosingRole) {
            assert(!pre.custodians.dom().contains(role.head));
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.closures.dom() =~= pre.closures.dom());
        }

        #[inductive(vacate)]
        fn vacate_inductive(pre: Self, post: Self, role: ClosingRole) {
            assert(post.closures.dom() =~= pre.closures.dom());
        }

        #[inductive(resume)]
        fn resume_inductive(pre: Self, post: Self, role: ClosingRole, current: Option<ClosingRole>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert forall|head: nat| #[trigger] post.closures.dom().contains(head) && post.closures[head].is_some()
                implies post.closures[head].unwrap().actor != role.actor by {
                let other = pre.closures[head].unwrap();
                if other.actor == role.actor {
                    assert(pre.actors.get(role.actor) == Some(ActorPhase::Closing(other)));
                    assert(other == role);
                }
            }
        }

        transition! {
            share_access(counts: Map<nat, nat>) {
                remove private_count -= Some(counts);
                remove private_order -= Some(let orders);
                add shared_access (union)= [() => ()];
            }
        }

        transition! {
            start_scope(counts: Map<nat, nat>) {
                remove private_count -= Some(counts);
                remove private_order -= Some(let orders);
                update order_log = Map::empty().insert(0nat, (0nat, orders, orders));
                add joined_order += Some(OrderObservation { edits: 0, revision: 0, checked: 0, orders, prior: orders, author: 0 });
                add group += Some((0nat, |key: nat| counts[key] as int));
            }
        }

        transition! {
            fork_scope(n: nat, base: Balance<nat>, joined: OrderObservation) {
                have joined_order >= Some(joined);
                remove group -= Some((n, base));
                add group += Some((n + 1, base));
                add workers += [n => |key: nat| 0int];
                add last_seen += [n => joined.fork()];
            }
        }

        transition! {
            join_scope(n: nat, base: Balance<nat>, delta: Balance<nat>, joined: OrderObservation, seen: OrderObservation) {
                remove last_seen -= [n => seen];
                remove joined_order -= Some(joined);
                assert joined.compatible(seen);
                add joined_order += Some(joined.join(seen));
                remove group -= Some((n + 1, base));
                remove workers -= [n => delta];
                add group += Some((n, add(base, delta)));
            }
        }

        transition! {
            finish_scope(base: Balance<nat>, joined: OrderObservation) {
                remove joined_order -= Some(joined);
                remove group -= Some((0nat, base));
                birds_eye let observed = pre.orders;
                assert joined.revision == joined.edits;
                assert joined.checked == joined.revision;
                assert joined.orders == observed;
                add private_order += Some(observed);
                add private_count += Some(Map::new(Set::<nat>::range(0, pre.head_count), |k: nat| base(k) as nat));
            }
        }

        transition! {
            edit_order_private(head: nat, old_order: Seq<u32>, next: Seq<u32>, known: Map<nat, Seq<u32>>) {
                remove orders -= [head => old_order];
                remove private_order -= Some(known);
                assert(known.dom().contains(head) && known[head] == old_order);
                add orders += [head => next];
                add private_order += Some(known.insert(head, next));
            }
        }

        transition! {
            edit_order_shared(head: nat, old_order: Seq<u32>, next: Seq<u32>) {
                have shared_access >= [() => ()];
                remove orders -= [head => old_order];
                add orders += [head => next];
            }
        }

        transition! {
            follow_order(i: nat, observed: OrderObservation, j: nat, newer: OrderObservation) {
                require i != j && observed.revision <= newer.revision;
                remove last_seen -= [i => observed];
                have last_seen >= [j => newer];
                add last_seen += [i => observed.after(newer)];
            }
        }

        transition! {
            inspect_order(head: nat, order: Seq<u32>, worker: nat, seen: OrderObservation) {
                have orders >= [head => order];
                remove last_seen -= [worker => seen];
                birds_eye let r = pre.joined_order.unwrap().edits + edit_count(pre.last_seen, pre.group.unwrap().0);
                assert seen.revision <= seen.checked <= r;
                assert seen.revision == r ==> seen.orders.dom().contains(head) && seen.orders[head] == order;
                add last_seen += [worker => OrderObservation { checked: r, ..seen }];
            }
        }

        #[inductive(inspect_order)]
        fn inspect_order_inductive(pre: Self, post: Self, head: nat, order: Seq<u32>, worker: nat, seen: OrderObservation) {
            assert(pre.workers.dom().contains(worker));
            assert(pre.group.is_some());
            let v = OrderObservation { checked: pre.revision(), ..seen };
            assert(post.last_seen =~= pre.last_seen.insert(worker, v));
            edit_changed(pre.last_seen, worker, v, pre.group.unwrap().0);
            assert(post.revision() == pre.revision());
        }

        transition! {
            edit_order_scoped(head: nat, old_order: Seq<u32>, next: Seq<u32>, worker: nat, balance: Balance<nat>, seen: OrderObservation) {
                remove last_seen -= [worker => seen];
                have workers >= [worker => balance];
                remove orders -= [head => old_order];
                birds_eye let before = pre.orders;
                birds_eye let r = pre.joined_order.unwrap().edits + edit_count(pre.last_seen, pre.group.unwrap().0);
                assert seen.revision <= seen.checked <= r;
                assert seen.revision == r ==> seen.orders == before;
                update order_log = pre.order_log.insert(r + 1, (worker, before, before.insert(head, next)));
                add last_seen += [worker => OrderObservation {
                    prior: before, author: worker,
                    edits: seen.edits + 1, revision: r + 1, checked: r + 1, orders: before.insert(head, next),
                }];
                assert before.dom().contains(head) && before[head] == old_order;
                add orders += [head => next];
            }
        }

        property! {
            order_agrees(head: nat, known: Map<nat, Seq<u32>>, order: Seq<u32>) {
                have orders >= [head => order];
                have private_order >= Some(known);
                assert(known.dom().contains(head) && known[head] == order);
            }
        }

        #[inductive(edit_order_private)]
        fn edit_order_private_inductive(pre: Self, post: Self, head: nat, old_order: Seq<u32>, next: Seq<u32>, known: Map<nat, Seq<u32>>) {
            assert(post.orders =~= known.insert(head, next));
        }

        #[inductive(edit_order_shared)]
        fn edit_order_shared_inductive(pre: Self, post: Self, head: nat, old_order: Seq<u32>, next: Seq<u32>) {}

        #[inductive(follow_order)]
        fn follow_order_inductive(pre: Self, post: Self, i: nat, observed: OrderObservation, j: nat, newer: OrderObservation) {
            assert(pre.workers.dom().contains(i));
            assert(pre.group.is_some());
            assert(post.last_seen =~= pre.last_seen.insert(i, observed.after(newer)));
            edit_changed(pre.last_seen, i, observed.after(newer), pre.group.unwrap().0);
            assert(post.revision() == pre.revision());
        }

        #[inductive(edit_order_scoped)]
        fn edit_order_scoped_inductive(pre: Self, post: Self, head: nat, old_order: Seq<u32>, next: Seq<u32>, worker: nat, balance: Balance<nat>, seen: OrderObservation) {
            assert(!pre.workers.dom().is_empty());
            assert(pre.group.is_some());
            let v = OrderObservation {
                prior: pre.orders, author: worker,
                edits: seen.edits + 1, revision: pre.revision() + 1, checked: pre.revision() + 1, orders: pre.orders.insert(head, next),
            };
            assert(post.orders =~= v.orders);
            assert(post.last_seen =~= pre.last_seen.insert(worker, v));
            edit_changed(pre.last_seen, worker, v, pre.group.unwrap().0);
            assert(post.revision() == pre.revision() + 1);
            assert(post.last_seen.dom().contains(worker));
        }

        #[inductive(start_scope)]
        fn start_scope_inductive(pre: Self, post: Self, counts: Map<nat, nat>) {
            assert(post.workers.dom() =~= Set::<nat>::range(0, 0));
            assert forall|head: nat| head < pre.head_count implies
                counts[head] + total(post.workers, 0, head) == (#[trigger] post.heads[head]).members.len() by {
                assert(pre.heads.dom().contains(head));
            }
        }

        #[inductive(fork_scope)]
        fn fork_scope_inductive(pre: Self, post: Self, n: nat, base: Balance<nat>, joined: OrderObservation) {
            edit_prefix(pre.last_seen, post.last_seen, n);
            assert(post.revision() == pre.revision());
            assert(post.workers.dom() =~= Set::<nat>::range(0, n + 1));
            if joined.revision != pre.revision() {
                let i = choose|i: nat| #[trigger] pre.last_seen.dom().contains(i) && pre.last_seen[i].revision == pre.revision();
                assert(i < n && post.last_seen.dom().contains(i));
                assert(post.last_seen[i].revision == post.revision());
            }
            assert forall|head: nat| head < pre.head_count implies
                base(head) + total(post.workers, n + 1, head) == (#[trigger] post.heads[head]).members.len() by {
                total_prefix(pre.workers, post.workers, n, head);
            }
        }

        #[inductive(join_scope)]
        fn join_scope_inductive(pre: Self, post: Self, n: nat, base: Balance<nat>, delta: Balance<nat>, joined: OrderObservation, seen: OrderObservation) {
            edit_prefix(pre.last_seen, post.last_seen, n);
            assert(post.revision() == pre.revision());
            assert(post.workers.dom() =~= Set::<nat>::range(0, n));
            assert forall|head: nat| head < pre.head_count implies
                add(base, delta)(head) + total(post.workers, n, head) == (#[trigger] post.heads[head]).members.len() by {
                total_prefix(pre.workers, post.workers, n, head);
            }
        }

        #[inductive(finish_scope)]
        fn finish_scope_inductive(pre: Self, post: Self, base: Balance<nat>, joined: OrderObservation) {
            assert(post.workers =~= Map::empty());
            assert forall|head: nat| head < pre.head_count implies
                base(head) == (#[trigger] post.heads[head]).members.len() by {
                assert(total(pre.workers, 0, head) == 0);
            }
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        transition! {
            publish_private(actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>, counts: Map<nat, nat>) {
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.insert(actor))];
                remove private_count -= Some(counts);
                assert(counts.dom().contains(head) && counts[head] == members.len());
                add private_count += Some(counts.insert(head, counts[head] + 1));
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                add actors += [actor => ActorPhase::Available(head)];
                update parked = pre.parked.insert(actor, head);
            }
        }

        transition! {
            publish_shared(actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>) {
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.insert(actor))];
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                add actors += [actor => ActorPhase::Available(head)];
                update parked = pre.parked.insert(actor, head);
            }
        }

        transition! {
            publish_scoped(actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>, worker: nat, balance: Balance<nat>) {
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, 1int)];
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.insert(actor))];
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                add actors += [actor => ActorPhase::Available(head)];
                update parked = pre.parked.insert(actor, head);
            }
        }

        transition! {
            cancel(actor: nat, slot: u32) {
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                add actors += [actor => ActorPhase::Outside(slot)];
            }
        }

        transition! {
            grant_pop_private(actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey, counts: Map<nat, nat>) {
                require(match member.member { MemberId::Pop(_) => true, MemberId::Drain => false });
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.remove(actor))];
                remove private_count -= Some(counts);
                remove actors -= [actor => ActorPhase::Available(head)];
                assert(counts.dom().contains(head) && counts[head] == members.len() && members.contains(actor) && counts[head] > 0) by {
                    assert(pre.parked[actor] == head);
                    assert(members_of(pre.parked, head).contains(actor));
                    bounded_members(pre, head, members);
                };
                add private_count += Some(counts.insert(head, (counts[head] - 1) as nat));
                update parked = pre.parked.remove(actor);
                add actors += [actor => ActorPhase::for_member(member)];
                update enrolled = pre.enrolled.insert(actor, member);
                add direct_rights += set { actor };
            }
        }

        transition! {
            grant_pop_shared(actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey) {
                require(match member.member { MemberId::Pop(_) => true, MemberId::Drain => false });
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.remove(actor))];
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
                add actors += [actor => ActorPhase::for_member(member)];
                update enrolled = pre.enrolled.insert(actor, member);
                add direct_rights += set { actor };
            }
        }

        transition! {
            grant_pop_scoped(actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey, worker: nat, balance: Balance<nat>) {
                require(match member.member { MemberId::Pop(_) => true, MemberId::Drain => false });
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, -1int)];
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.remove(actor))];
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
                add actors += [actor => ActorPhase::for_member(member)];
                update enrolled = pre.enrolled.insert(actor, member);
                add direct_rights += set { actor };
            }
        }

        transition! {
            grant_batch_private(head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase, counts: Map<nat, nat>) {
                require(match phase {
                    ActorPhase::Detached(detached, history, _) => detached == head && history == selector,
                    _ => false,
                });
                remove heads -= [head => HeadRosterValue::bound(selector, ids)];
                add heads += [head => HeadRosterValue::bound(selector, Set::empty())];
                remove private_count -= Some(counts);
                assert(counts.dom().contains(head) && counts[head] == ids.len());
                add private_count += Some(counts.insert(head, 0nat));
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                add actors += (Map::new(ids, |_id: nat| phase));
            }
        }

        transition! {
            grant_batch_shared(head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase) {
                require(match phase {
                    ActorPhase::Detached(detached, history, _) => detached == head && history == selector,
                    _ => false,
                });
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(selector, ids)];
                add heads += [head => HeadRosterValue::bound(selector, Set::empty())];
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                add actors += (Map::new(ids, |_id: nat| phase));
            }
        }

        transition! {
            grant_batch_scoped(head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase, worker: nat, balance: Balance<nat>) {
                require(match phase {
                    ActorPhase::Detached(detached, history, _) => detached == head && history == selector,
                    _ => false,
                });
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, -(ids.len() as int))];
                remove heads -= [head => HeadRosterValue::bound(selector, ids)];
                add heads += [head => HeadRosterValue::bound(selector, Set::empty())];
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                add actors += (Map::new(ids, |_id: nat| phase));
            }
        }

        transition! {
            grant_drain_batch_private(head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey, counts: Map<nat, nat>) {
                require(member.member == MemberId::Drain);
                remove heads -= [head => HeadRosterValue::bound(selector, ids)];
                add heads += [head => HeadRosterValue::bound(selector, Set::empty())];
                remove private_count -= Some(counts);
                assert(counts.dom().contains(head) && counts[head] == ids.len());
                add private_count += Some(counts.insert(head, 0nat));
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                add actors += (Map::new(ids, |_id: nat| ActorPhase::for_member(member)));
                update enrolled = pre.enrolled.union_prefer_right(Map::new(ids, |_id: nat| member));
            }
        }

        transition! {
            grant_drain_batch_shared(head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey) {
                require(member.member == MemberId::Drain);
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(selector, ids)];
                add heads += [head => HeadRosterValue::bound(selector, Set::empty())];
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                add actors += (Map::new(ids, |_id: nat| ActorPhase::for_member(member)));
                update enrolled = pre.enrolled.union_prefer_right(Map::new(ids, |_id: nat| member));
            }
        }

        transition! {
            grant_drain_batch_scoped(head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey, worker: nat, balance: Balance<nat>) {
                require(member.member == MemberId::Drain);
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, -(ids.len() as int))];
                remove heads -= [head => HeadRosterValue::bound(selector, ids)];
                add heads += [head => HeadRosterValue::bound(selector, Set::empty())];
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                add actors += (Map::new(ids, |_id: nat| ActorPhase::for_member(member)));
                update enrolled = pre.enrolled.union_prefer_right(Map::new(ids, |_id: nat| member));
            }
        }

        transition! {
            remove_ready_private(actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32, counts: Map<nat, nat>) {
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.remove(actor))];
                remove private_count -= Some(counts);
                require(slot < pre.capacity);
                remove actors -= [actor => ActorPhase::Available(head)];
                assert(counts.dom().contains(head) && counts[head] == members.len() && members.contains(actor) && counts[head] > 0) by {
                    assert(pre.parked[actor] == head);
                    assert(members_of(pre.parked, head).contains(actor));
                    bounded_members(pre, head, members);
                };
                add private_count += Some(counts.insert(head, (counts[head] - 1) as nat));
                update parked = pre.parked.remove(actor);
                add actors += [actor => ActorPhase::Returning(slot)];
            }
        }

        transition! {
            remove_ready_shared(actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32) {
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.remove(actor))];
                require(slot < pre.capacity);
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
                add actors += [actor => ActorPhase::Returning(slot)];
            }
        }

        transition! {
            remove_ready_scoped(actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32, worker: nat, balance: Balance<nat>) {
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, -1int)];
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.remove(actor))];
                require(slot < pre.capacity);
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
                add actors += [actor => ActorPhase::Returning(slot)];
            }
        }

        transition! {
            checkout(actor: nat, member: MemberKey, slot: u32) {
                require(slot < pre.capacity);
                require(match member.member { MemberId::Pop(_) => true, MemberId::Drain => false });
                remove direct_rights -= set { actor };
                remove actors -= [actor => ActorPhase::Direct(member)];
                add actors += [actor => ActorPhase::Returning(slot)];
            }
        }

        transition! {
            checkout_enrolled(actor: nat, member: MemberKey, slot: u32) {
                require(slot < pre.capacity);
                require(match member.member { MemberId::Pop(_) => true, MemberId::Drain => false });
                remove direct_rights -= set { actor };
                remove actors -= [actor => ActorPhase::for_member(member)];
                add actors += [actor => ActorPhase::Returning(slot)];
                update enrolled = pre.enrolled.remove(actor);
            }
        }

        transition! {
            checkout_drain(actor: nat, member: MemberKey, slot: u32) {
                require(slot < pre.capacity && member.member == MemberId::Drain);
                remove actors -= [actor => ActorPhase::for_member(member)];
                add actors += [actor => ActorPhase::Returning(slot)];
                update enrolled = pre.enrolled.remove(actor);
            }
        }

        transition! {
            uncount(actor: nat, member: MemberKey) {
                remove actors -= [actor => ActorPhase::for_member(member)];
                add actors += [actor => ActorPhase::Direct(member)];
                update enrolled = pre.enrolled.remove(actor);
            }
        }

        transition! {
            take_detached(actor: nat, head: nat, selector: InstanceId, revision: nat, slot: u32) {
                require(slot < pre.capacity);
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Detached(head, selector, revision)];
                add actors += [actor => ActorPhase::Returning(slot)];
            }
        }

        transition! {
            recycle(actor: nat, slot: u32) {
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Returning(slot)];
                add actors += [actor => ActorPhase::Outside(slot)];
            }
        }

        transition! {
            suspend_pin(actor: nat, slot: u32) {
                have actors >= [actor => ActorPhase::Reserved(slot)];
                remove raw_rights -= [actor => None];
                add suspended += set { actor };
                add direct_rights += set { actor };
            }
        }

        transition! {
            resume_pin(actor: nat) {
                remove suspended -= set { actor };
                remove direct_rights -= set { actor };
                add raw_rights += [actor => None];
            }
        }

        transition! {
            start_raw_pin(actor: nat, phase: ActorPhase, lane: RawLane) {
                have actors >= [actor => phase];
                require(phase.can_pin());
                remove raw_rights -= [actor => None];
                add raw_rights += [actor => Some(lane)];
                update raw_lanes = pre.raw_lanes.insert(actor, lane);
            }
        }

        transition! {
            finish_raw_pin(actor: nat, lane: RawLane) {
                remove raw_rights -= [actor => Some(lane)];
                add raw_rights += [actor => None];
                update raw_lanes = pre.raw_lanes.remove(actor);
            }
        }

        property! {
            observed_raw_lane(actor: nat, lane: Option<RawLane>) {
                have raw_rights >= [actor => lane];
                assert(pre.raw_lanes.get(actor) == lane);
            }
        }

        property! {
            raw_lane_scope() {
                assert(pre.raw_lanes.dom().subset_of(Set::<nat>::range(0, pre.capacity as nat)));
                assert(forall|actor: nat| #[trigger] pre.raw_lanes.dom().contains(actor)
                    ==> !pre.parked.dom().contains(actor));
            }
        }

        property! {
            lanes_uncounted_scope() {
                assert(pre.raw_lanes.dom().disjoint(pre.enrolled.dom()));
            }
        }

        property! {
            enrolled_scope() {
                assert(pre.enrolled.dom().subset_of(Set::<nat>::range(0, pre.capacity as nat)));
                assert(pre.enrolled.dom().disjoint(pre.parked.dom()));
            }
        }

        property! {
            enrolled_at(actor: nat, member: MemberKey) {
                have actors >= [actor => ActorPhase::for_member(member)];
                assert(pre.enrolled.get(actor) == Some(member));
            }
        }

        property! {
            available_unenrolled(actor: nat, head: nat) {
                have actors >= [actor => ActorPhase::Available(head)];
                assert(!pre.enrolled.dom().contains(actor));
            }
        }

        property! {
            batch_unenrolled(head: nat, ids: Set<nat>) {
                have actors >= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                assert(ids.disjoint(pre.enrolled.dom()));
            }
        }

        property! {
            candidate_unparked(actor: nat, phase: ActorPhase) {
                have actors >= [actor => phase];
                require(phase.can_sponsor_record());
                assert(actor < pre.capacity && !pre.parked.dom().contains(actor));
            }
        }

        property! {
            requester_unenrolled(actor: nat, phase: ActorPhase) {
                have actors >= [actor => phase];
                require(phase.can_pin());
                assert(!pre.enrolled.dom().contains(actor));
            }
        }

        property! {
            payer_unparked(actor: nat, phase: ActorPhase) {
                have actors >= [actor => phase];
                require(phase.can_pay_debt());
                assert(actor < pre.capacity && !pre.parked.dom().contains(actor));
            }
        }

        #[inductive(suspend_pin)]
        fn suspend_pin_inductive(pre: Self, post: Self, actor: nat, slot: u32) {
            assert(post.raw_rights.dom() =~= post.actors.dom().difference(post.suspended));
            assert(!pre.raw_lanes.dom().contains(actor));
            assert(post.raw_lanes.dom().subset_of(post.raw_rights.dom()));
        }

        #[inductive(resume_pin)]
        fn resume_pin_inductive(pre: Self, post: Self, actor: nat) {
            assert(post.raw_rights.dom() =~= post.actors.dom().difference(post.suspended));
            assert(!pre.raw_lanes.dom().contains(actor));
            assert(post.raw_lanes.dom().subset_of(post.raw_rights.dom()));
        }

        #[inductive(checkout_drain)]
        fn checkout_drain_inductive(pre: Self, post: Self, actor: nat, member: MemberKey, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(start_raw_pin)]
        fn start_raw_pin_inductive(pre: Self, post: Self, actor: nat, phase: ActorPhase, lane: RawLane) {
            assert(post.raw_rights.dom() =~= pre.raw_rights.dom());
        }

        #[inductive(finish_raw_pin)]
        fn finish_raw_pin_inductive(pre: Self, post: Self, actor: nat, lane: RawLane) {
            assert(post.raw_rights.dom() =~= pre.raw_rights.dom());
        }

        property! {
            roster_at(head: nat, value: HeadRosterValue) {
                have heads >= [head => value];
                assert(value.members == members_of(pre.parked, head));
            }
        }

        property! {
            observe_head_count(head: nat, value: HeadRosterValue, counts: Map<nat, nat>) {
                have heads >= [head => value];
                have private_count >= Some(counts);
                assert(counts.dom().contains(head) && counts[head] == value.members.len());
            }
        }

        property! {
            incompatible_access(counts: Map<nat, nat>) {
                have private_count >= Some(counts);
                have shared_access >= [() => ()];
                assert(false);
            }
        }

        property! {
            in_roster(actor: nat, head: nat, value: HeadRosterValue) {
                have actors >= [actor => ActorPhase::Available(head)];
                have heads >= [head => value];
                assert(value.members.contains(actor));
            }
        }

        property! {
            available_at(actor: nat, head: nat) {
                have actors >= [actor => ActorPhase::Available(head)];
                assert(pre.parked.get(actor) == Some(head));
            }
        }

        property! {
            actor_in_range(actor: nat, phase: ActorPhase) {
                have actors >= [actor => phase];
                assert(actor < pre.capacity && phase.in_range(pre.capacity));
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self, capacity: u32, head_count: nat) {
            assert(post.raw_rights.dom() =~= post.actors.dom().difference(post.suspended));
            assert(post.parked.values().is_empty());
            assert forall|head: nat| #[trigger] post.heads.dom().contains(head) implies {
                &&& post.heads[head] == HeadRosterValue::unbound()
                &&& members_of(post.parked, head).is_empty()
            } by { assert(members_of(post.parked, head) =~= Set::<nat>::empty()); }
        }

        #[inductive(reserve)]
        fn reserve_inductive(pre: Self, post: Self, actor: nat, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(bind_head)]
        fn bind_head_inductive(pre: Self, post: Self, head: nat, selector: InstanceId) {
            assert(!pre.closures.dom().contains(head));
            assert(post.heads.dom() =~= pre.heads.dom());
        }

        #[inductive(share_access)]
        fn share_access_inductive(pre: Self, post: Self, counts: Map<nat, nat>) {}

        #[inductive(publish_private)]
        fn publish_private_inductive(pre: Self, post: Self, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>, counts: Map<nat, nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(!pre.parked.dom().contains(actor));
            assert(!members.contains(actor));
            bounded_members(pre, head, members);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.insert(actor))));
            certify_single_insertion(pre, post, actor, head, selector, members);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(publish_shared)]
        fn publish_shared_inductive(pre: Self, post: Self, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(!pre.parked.dom().contains(actor));
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.insert(actor))));
            certify_single_insertion(pre, post, actor, head, selector, members);
        }

        #[inductive(publish_scoped)]
        fn publish_scoped_inductive(pre: Self, post: Self, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>, worker: nat, balance: Balance<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(!pre.parked.dom().contains(actor));
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.insert(actor))));
            certify_single_insertion(pre, post, actor, head, selector, members);
            bounded_members(pre, head, members);
            assert(post.workers =~= pre.workers.insert(worker, adjust(balance, head, 1int)));
            certify_worker_change(pre, post, worker, head, 1int);
        }

        #[inductive(cancel)]
        fn cancel_inductive(pre: Self, post: Self, actor: nat, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(grant_pop_private)]
        fn grant_pop_private_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey, counts: Map<nat, nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            bounded_members(pre, head, members);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(grant_pop_shared)]
        fn grant_pop_shared_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
        }

        #[inductive(grant_pop_scoped)]
        fn grant_pop_scoped_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey, worker: nat, balance: Balance<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
            bounded_members(pre, head, members);
            assert(post.workers =~= pre.workers.insert(worker, adjust(balance, head, -1int)));
            certify_worker_change(pre, post, worker, head, -1int);
        }

        #[inductive(grant_batch_private)]
        fn grant_batch_private_inductive(pre: Self, post: Self, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase, counts: Map<nat, nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert forall|id: nat| #[trigger] post.actors.dom().contains(id) implies {
                if ids.contains(id) {
                    post.actors[id] == phase
                        && post.parked.get(id).is_none()
                } else {
                    post.actors[id] == pre.actors[id] && post.parked.get(id) == pre.parked.get(id)
                }
            } by {}
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(grant_batch_shared)]
        fn grant_batch_shared_inductive(pre: Self, post: Self, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert forall|id: nat| #[trigger] post.actors.dom().contains(id) implies {
                if ids.contains(id) {
                    post.actors[id] == phase
                        && post.parked.get(id).is_none()
                } else {
                    post.actors[id] == pre.actors[id] && post.parked.get(id) == pre.parked.get(id)
                }
            } by {}
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
        }

        #[inductive(grant_batch_scoped)]
        fn grant_batch_scoped_inductive(pre: Self, post: Self, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase, worker: nat, balance: Balance<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert forall|id: nat| #[trigger] post.actors.dom().contains(id) implies {
                if ids.contains(id) {
                    post.actors[id] == phase
                        && post.parked.get(id).is_none()
                } else {
                    post.actors[id] == pre.actors[id] && post.parked.get(id) == pre.parked.get(id)
                }
            } by {}
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
            assert(post.workers =~= pre.workers.insert(worker, adjust(balance, head, -(ids.len() as int))));
            certify_worker_change(pre, post, worker, head, -(ids.len() as int));
        }

        #[inductive(grant_drain_batch_private)]
        fn grant_drain_batch_private_inductive(pre: Self, post: Self, head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey, counts: Map<nat, nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert forall|id: nat| #[trigger] post.actors.dom().contains(id) implies {
                if ids.contains(id) {
                    post.actors[id] == ActorPhase::for_member(member)
                        && post.parked.get(id).is_none()
                        && post.enrolled.get(id) == Some(member)
                } else {
                    post.actors[id] == pre.actors[id]
                        && post.parked.get(id) == pre.parked.get(id)
                        && post.enrolled.get(id) == pre.enrolled.get(id)
                }
            } by {}
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(grant_drain_batch_shared)]
        fn grant_drain_batch_shared_inductive(pre: Self, post: Self, head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert forall|id: nat| #[trigger] post.actors.dom().contains(id) implies {
                if ids.contains(id) {
                    post.actors[id] == ActorPhase::for_member(member)
                        && post.parked.get(id).is_none()
                        && post.enrolled.get(id) == Some(member)
                } else {
                    post.actors[id] == pre.actors[id]
                        && post.parked.get(id) == pre.parked.get(id)
                        && post.enrolled.get(id) == pre.enrolled.get(id)
                }
            } by {}
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
        }

        #[inductive(grant_drain_batch_scoped)]
        fn grant_drain_batch_scoped_inductive(pre: Self, post: Self, head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey, worker: nat, balance: Balance<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert forall|id: nat| #[trigger] post.actors.dom().contains(id) implies {
                if ids.contains(id) {
                    post.actors[id] == ActorPhase::for_member(member)
                        && post.parked.get(id).is_none()
                        && post.enrolled.get(id) == Some(member)
                } else {
                    post.actors[id] == pre.actors[id]
                        && post.parked.get(id) == pre.parked.get(id)
                        && post.enrolled.get(id) == pre.enrolled.get(id)
                }
            } by {}
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
            assert(post.workers =~= pre.workers.insert(worker, adjust(balance, head, -(ids.len() as int))));
            certify_worker_change(pre, post, worker, head, -(ids.len() as int));
        }

        #[inductive(remove_ready_private)]
        fn remove_ready_private_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32, counts: Map<nat, nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            bounded_members(pre, head, members);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(remove_ready_shared)]
        fn remove_ready_shared_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
        }

        #[inductive(remove_ready_scoped)]
        fn remove_ready_scoped_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32, worker: nat, balance: Balance<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
            bounded_members(pre, head, members);
            assert(post.workers =~= pre.workers.insert(worker, adjust(balance, head, -1int)));
            certify_worker_change(pre, post, worker, head, -1int);
        }

        #[inductive(checkout)]
        fn checkout_inductive(pre: Self, post: Self, actor: nat, member: MemberKey, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(checkout_enrolled)]
        fn checkout_enrolled_inductive(pre: Self, post: Self, actor: nat, member: MemberKey, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(uncount)]
        fn uncount_inductive(pre: Self, post: Self, actor: nat, member: MemberKey) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(take_detached)]
        fn take_detached_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, revision: nat, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(recycle)]
        fn recycle_inductive(pre: Self, post: Self, actor: nat, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }
    }
}

verus! {

pub(in crate::pool) type SlotActor = slot_actors::actors;

/// The original member is unavailable to other operations while its
/// selected publication is still closed. A helper can clear it first.
impl slot_actors::actors {
    pub(in crate::pool::banked_lifo) open spec fn after_clear(self, restored: Self) -> bool {
        match self.value() {
            ActorPhase::Closing(role) => {
                &&& restored.instance_id() == self.instance_id() && restored.key() == self.key()
                &&& restored.value() == ActorPhase::for_member(role.member)
            },
            _ => restored == self,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn clearable(
        self, head: nat, index: usize, publication: Option<(InstanceId, nat)>, entered: ThreadView,
    ) -> bool {
        match self.value() {
            ActorPhase::Closing(role) => {
                &&& role.head == head && role.actor == self.key() && role.index == index
                &&& publication == Some(role.publication) && entered.contains(role.clock.1)
            },
            _ => self.value().can_pay_debt(),
        }
    }

    pub(in crate::pool::banked_lifo) proof fn resume_after_clear(
        tracked self, tracked catalog: &SlotActorCatalog, tracked current: &slot_actors::closures,
    ) -> (tracked restored: Self)
        requires
            self.instance_id() == catalog.id(), current.instance_id() == catalog.id(),
            match self.value() {
                ActorPhase::Closing(role) => role.head == current.key() && role.actor == self.key()
                    && current.value() != Some(role),
                _ => self.value().can_pay_debt(),
            },
        ensures
            self.after_clear(restored), restored.instance_id() == catalog.id(), restored.key() == self.key(),
            restored.value().can_pay_debt(), !(restored.value() is Closing),
    {
        match self.value() {
            ActorPhase::Closing(role) => catalog.resume(role, current.value(), self, current),
            _ => self,
        }
    }
}

pub(in crate::pool::banked_lifo) type DirectRight = slot_actors::direct_rights;
pub(in crate::pool::banked_lifo) type SuspendedPin = slot_actors::suspended;
pub(in crate::pool) type RawActorRight = slot_actors::raw_rights;
pub(in crate::pool::banked_lifo) type EnrolledActors = slot_actors::enrolled;
pub(in crate::pool::banked_lifo) type RawLaneCensus = slot_actors::raw_lanes;
pub(in crate::pool) type SlotActorCatalog = slot_actors::Instance;

pub(in crate::pool::banked_lifo) type HeadActors = Map<nat, (SlotActor, RawActorRight)>;

pub(in crate::pool::banked_lifo) type ParkedActors = slot_actors::parked;
pub(in crate::pool::banked_lifo) type HeadRoster = slot_actors::heads;

pub open spec fn members_of(
    census: Map<nat, nat>, head: nat,
) -> Set<nat> {
    census.dom().filter(|id: nat| census[id] == head)
}

proof fn bounded_members(pre: slot_actors::State, head: nat, members: Set<nat>)
    requires
        pre.bounded(), pre.head_rosters(), pre.parked_actors(),
        pre.heads.dom().contains(head), pre.heads[head].members == members,
    ensures
        members.subset_of(pre.actors.dom()), members.len() <= pre.capacity,
{
    assert(members.subset_of(pre.actors.dom())) by {
        assert forall|id: nat| #[trigger] members.contains(id) implies pre.actors.dom().contains(id) by {
            assert(pre.parked.dom().contains(id));
        }
    };
    range_set_properties(0nat, pre.capacity as nat);
    lemma_len_subset(members, pre.actors.dom());
}

proof fn certify_single_removal(
    pre: slot_actors::State, post: slot_actors::State,
    actor: nat, head: nat, selector: InstanceId, members: Set<nat>,
)
    requires
        pre.head_rosters(), post.head_count == pre.head_count,
        pre.heads.dom().contains(head), pre.heads[head].members == members,
        members.contains(actor),
        post.parked == pre.parked.remove(actor),
        post.heads == pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))),
    ensures post.head_rosters(),
{
    let removed = set![actor];
    assert(post.parked =~= pre.parked.remove_keys(removed));
    assert(pre.heads[head].members.difference(removed) =~= pre.heads[head].members.remove(actor));
    assert(pre.heads[head].members == members);
    assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))));
    certify_roster_change(pre, post, head, selector, removed, None);
}

proof fn certify_single_insertion(
    pre: slot_actors::State, post: slot_actors::State,
    actor: nat, head: nat, selector: InstanceId, members: Set<nat>,
)
    requires
        pre.head_rosters(), post.head_count == pre.head_count,
        pre.heads.dom().contains(head), pre.heads[head].members == members,
        !pre.parked.dom().contains(actor),
        post.parked == pre.parked.insert(actor, head),
        post.heads == pre.heads.insert(head, HeadRosterValue::bound(selector, members.insert(actor))),
    ensures post.head_rosters(),
{
    let removed = Set::<nat>::empty();
    assert(pre.parked.remove_keys(removed) =~= pre.parked);
    assert(pre.heads[head].members.difference(removed) =~= pre.heads[head].members);
    assert(pre.heads[head].members == members);
    assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.insert(actor))));
    certify_roster_change(pre, post, head, selector, removed, Some(actor));
}

proof fn certify_batch(
    pre: slot_actors::State, post: slot_actors::State,
    head: nat, selector: InstanceId, ids: Set<nat>,
)
    requires
        pre.head_rosters(), post.head_count == pre.head_count,
        pre.heads.dom().contains(head), pre.heads[head].members == ids,
        post.parked == pre.parked.remove_keys(ids),
        post.heads == pre.heads.insert(head, HeadRosterValue::bound(selector, Set::empty())),
    ensures post.head_rosters(),
{
    assert(pre.heads[head].members == ids);
    assert(pre.heads[head].members.difference(ids) =~= Set::<nat>::empty());
    assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, Set::empty())));
    certify_roster_change(pre, post, head, selector, ids, None);
}

proof fn certify_worker_change(
    pre: slot_actors::State, post: slot_actors::State, worker: nat, head: nat, change: int,
)
    requires
        pre.scoped_counts(), pre.workers.dom().contains(worker),
        post.head_count == pre.head_count, post.group == pre.group,
        post.workers == pre.workers.insert(worker, adjust(pre.workers[worker], head, change)),
        post.heads[head].members.len() == pre.heads[head].members.len() + change,
        forall|h: nat| h != head ==> #[trigger] post.heads[h] == pre.heads[h],
    ensures post.scoped_counts(),
{
    let (n, base) = pre.group.unwrap();
    let next = adjust(pre.workers[worker], head, change);
    assert(post.workers.dom() =~= pre.workers.dom());
    assert forall|h: nat| h < pre.head_count implies
        base(h) + total(post.workers, n, h) == (#[trigger] post.heads[h]).members.len() by {
        total_changed(pre.workers, n, worker, next, h);
    }
}

proof fn certify_roster_change(
    pre: slot_actors::State, post: slot_actors::State, head: nat, selector: InstanceId,
    removed: Set<nat>, inserted: Option<nat>,
)
    requires
        pre.head_rosters(), post.head_count == pre.head_count, pre.heads.dom().contains(head),
        removed.subset_of(pre.heads[head].members),
        inserted.is_some() ==> !pre.parked.dom().contains(inserted.unwrap()),
        post.parked == if inserted.is_some() { pre.parked.remove_keys(removed).insert(inserted.unwrap(), head) }
            else { pre.parked.remove_keys(removed) },
        post.heads == pre.heads.insert(head, HeadRosterValue::bound(selector,
            if inserted.is_some() { pre.heads[head].members.difference(removed).insert(inserted.unwrap()) }
            else { pre.heads[head].members.difference(removed) })),
    ensures post.head_rosters(),
{
    assert(post.heads.dom() =~= pre.heads.dom());
    assert(post.parked.values().subset_of(post.heads.dom())) by {
        assert forall|h: nat| #[trigger] post.parked.values().contains(h)
            implies post.heads.dom().contains(h) by {
            let id = choose|id: nat| post.parked.dom().contains(id) && #[trigger] post.parked[id] == h;
            if inserted == Some(id) {
                assert(h == head);
            } else {
                assert(pre.parked.dom().contains(id) && pre.parked[id] == h);
                assert(pre.parked.values().contains(h));
            }
        }
    }
    assert forall|h: nat| #[trigger] post.heads.dom().contains(h) implies {
        &&& post.heads[h].members == members_of(post.parked, h)
        &&& post.heads[h].selector.is_none() ==> post.heads[h].members.is_empty()
    } by {
        let before = members_of(pre.parked, h);
        let after = members_of(post.parked, h);
        if h == head {
            let remaining = before.difference(removed);
            if inserted.is_some() {
                assert(after =~= remaining.insert(inserted.unwrap()));
            } else {
                assert(after =~= remaining);
            }
        } else {
            assert(after =~= before) by {
                assert forall|id: nat| #[trigger] removed.contains(id) implies !before.contains(id) by {
                    assert(pre.heads[head].members.contains(id));
                    assert(members_of(pre.parked, head).contains(id));
                }
            }
        }
    }
}

impl slot_actors::Instance {
    pub(in crate::pool) closed spec fn matches(self, actor: SlotActor, phase: ActorPhase) -> bool {
        actor.instance_id() == self.id() && actor.value() == phase
    }

    pub(in crate::pool) proof fn expose(tracked &self, tracked actor: &SlotActor)
        requires actor.instance_id() == self.id(),
        ensures actor.key() < self.capacity(), actor.value().in_range(self.capacity()),
    {
        self.actor_in_range(actor.key(), actor.value(), actor);
    }
}

} // verus!

pub(in crate::pool::banked_lifo) use super::slot_actor_custody::head_actor_storage;
pub(in crate::pool::banked_lifo) use super::slot_actor_roster::{
    HeadActorState, RosterState, actors_accounted, records_order, registered_roster,
};
pub(in crate::pool) use super::slot_actor_roster::{RosterAccess, RosterGroup, RosterInvariant};
pub(in crate::pool::banked_lifo) use super::slot_actor_startup::fresh_permits;
pub(in crate::pool) use super::slot_actor_startup::{InitialHeadActors, RosterStartup};
