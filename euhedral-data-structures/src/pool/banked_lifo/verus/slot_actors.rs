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
    custodians,
    invocations,
    observations,
    seeds,
    positions,
    funding,
    epoch_grants,
    visits,
    rises,
    passages,
    gate_grants
});

verus! {

/// A public call keeps this identity from entry through its last
/// stack step. A drain can stop in user code after the detach.
pub ghost enum Operation {
    Push(usize, nat),
    Pop(usize),
    Drain(usize),
    IndexPush(u32),
    IndexPop,
}

pub ghost struct Invocation {
    pub operation: Operation,
    pub banked: bool,
    pub slot: Option<u32>,
    /// The first component counts returned items or accepted inputs.
    /// The second records the number of public entries at return.
    pub result: Option<(nat, nat)>,
}

impl Invocation {
    pub open spec fn start(operation: Operation) -> Self {
        Self { operation, banked: false, slot: None, result: None }
    }

    pub open spec fn dispatched(self) -> Self {
        Self { banked: true, ..self }
    }

    pub open spec fn authorized(self, slot: u32) -> Self {
        Self { slot: Some(slot), ..self.dispatched() }
    }

    pub open spec fn completed(self, count: nat, clock: nat) -> Self {
        Self { result: Some((count, clock)), ..self }
    }
}

pub type Operations = Map<nat, Invocation>;

/// Counts in one actor-catalog observation. A detached batch contributes
/// one withdrawal per item at detach, before the first callback.
pub ghost struct TransferCounts {
    pub entered: nat,
    pub unfinished: nat,
    pub returned: nat,
    pub startup: nat,
    pub published: nat,
    pub withdrawn: nat,
}

impl TransferCounts {
    pub open spec fn bounded(self) -> bool {
        &&& self.entered == self.unfinished + self.returned
        &&& self.published <= self.startup + self.entered
        &&& self.withdrawn <= self.published
    }

    /// Failed attempts in one cohort loop and at most one more
    /// attempt in progress or returning its result.
    pub open spec fn attempt_bound(capacity: nat, entries: nat) -> nat {
        5 * capacity + 2 + 4 * entries + 2 * entries * (5 * capacity + 3 + 4 * entries)
    }

    /// A prefix beyond the threshold forces completed calls even if
    /// one worker stalls while holding its record.
    pub proof fn retry_returns(self, capacity: nat, width: nat, limit: nat)
        requires self.bounded(), self.unfinished <= width,
        ensures
            Self::attempt_bound(capacity, self.entered) > Self::attempt_bound(capacity, width + limit)
                ==> self.returned > limit,
    {
        if self.returned <= limit {
            let a = self.entered;
            let b = width + limit;
            assert(2 * a * (5 * capacity + 3 + 4 * a) <= 2 * b * (5 * capacity + 3 + 4 * b))
                by(nonlinear_arith) requires a <= b;
        }
    }

    /// Two possible rises per attempt. Each increase can fund at
    /// most one full publication's worth of positive count changes.
    pub open spec fn pin_bound(capacity: u32, entries: nat) -> nat {
        2 * (entries * (1 + Self::attempt_bound(capacity as nat, entries))) * (2 * capacity as nat + 2)
    }

    pub open spec fn funds_pin(sample: Option<Self>, capacity: u32, losses: nat) -> bool {
        &&& sample.is_some() == (losses > 0)
        &&& sample.is_some() ==> sample.unwrap().bounded()
            && losses <= Self::pin_bound(capacity, sample.unwrap().entered)
    }

    pub proof fn pin_returns(self, capacity: u32, width: nat, limit: nat)
        requires self.bounded(), self.unfinished <= width,
        ensures Self::pin_bound(capacity, self.entered) > Self::pin_bound(capacity, width + limit)
            ==> self.returned > limit,
    {
        if self.returned <= limit {
            self.retry_returns(capacity as nat, width, limit);
            let a = self.entered;
            let b = width + limit;
            let x = 1 + Self::attempt_bound(capacity as nat, a);
            let y = 1 + Self::attempt_bound(capacity as nat, b);
            let factor = 2 * capacity as nat + 2;
            assert(2 * (a * x) * factor <= 2 * (b * y) * factor)
                by(nonlinear_arith) requires a <= b, x <= y;
        }
    }

    /// Each pass may try two banks. A successful opening or entry
    /// also pays for its matching closure or exit.
    pub open spec fn gate_bound(capacity: u32, entries: nat) -> nat {
        1 + 4 * entries * passage_limit(capacity, entries)
    }

    pub proof fn gate_returns(self, capacity: u32, width: nat, limit: nat)
        requires self.bounded(), self.unfinished <= width,
        ensures Self::gate_bound(capacity, self.entered) > Self::gate_bound(capacity, width + limit)
            ==> self.returned > limit,
    {
        if self.returned <= limit {
            let a = self.entered;
            let b = width + limit;
            let x = passage_limit(capacity, a);
            let y = passage_limit(capacity, b);
            assert(4 * a * x <= 4 * b * y) by(nonlinear_arith) requires a <= b, x <= y;
        }
    }

    /// One bound for each retry loop. Only the upper bounds are
    /// added, so the reads can occur at different times.
    pub(in crate::pool) open spec fn allowance(capacity: u32, width: nat, answers: nat) -> nat {
        let n = width + answers;
        Self::attempt_bound(capacity as nat, n) + Self::gate_bound(capacity, n) + Self::pin_bound(capacity, n)
    }

    pub(in crate::pool) open spec fn remaining(
        capacity: u32, width: nat, answers: nat, ordinal: nat,
    ) -> nat {
        (Self::allowance(capacity, width, answers) - ordinal) as nat
    }

    pub(in crate::pool) open spec fn advances(
        capacity: u32, width: nat, answers: nat, ordinal: nat,
    ) -> bool {
        &&& ordinal <= Self::allowance(capacity, width, answers)
        &&& ordinal > 0 ==> Self::remaining(capacity, width, answers, ordinal)
            < Self::remaining(capacity, width, answers, (ordinal - 1) as nat)
    }

    /// Apply at a charged edge. The same width and answer caps can
    /// cover every visit, even when the worker pauses between visits.
    pub(in crate::pool) proof fn rank(self, capacity: u32, ordinal: nat)
        requires
            self.bounded(),
            ordinal <= Self::attempt_bound(capacity as nat, self.entered)
                || ordinal <= Self::gate_bound(capacity, self.entered)
                || ordinal <= Self::pin_bound(capacity, self.entered),
        ensures
            forall|width: nat, answers: nat| self.entered <= width + answers
                ==> #[trigger] Self::advances(capacity, width, answers, ordinal),
    {
        assert forall|width: nat, answers: nat| self.entered <= width + answers
            implies #[trigger] Self::advances(capacity, width, answers, ordinal) by {
            let rest = (width + answers - self.unfinished) as nat;
            self.retry_returns(capacity as nat, self.unfinished, rest);
            self.gate_returns(capacity, self.unfinished, rest);
            self.pin_returns(capacity, self.unfinished, rest);
        }
    }

    /// Width counts pending public calls, including reentrant work.
    pub proof fn force_returns(self, width: nat, limit: nat)
        requires self.bounded(), self.unfinished <= width,
        ensures
            self.published + self.withdrawn > 2 * (self.startup + width + limit)
                ==> self.returned > limit,
    {}
}

pub open spec fn numbered(rows: Operations) -> bool {
    forall|id: nat| #[trigger] rows.dom().contains(id) ==> {
        &&& id < rows.len()
        &&& rows[id].result.is_some() ==> id < rows[id].result.unwrap().1 <= rows.len()
        &&& rows[id].result.is_some() && rows[id].result.unwrap().0 > 0 ==> rows[id].banked
    }
}

/// One immediate pop attempt, one final attempt, and the bounded
/// number of earlier retries that consumed a physical root change.
pub open spec fn claim_limit(capacity: u32, entries: nat) -> nat {
    (5 * capacity + 3 + 4 * entries) as nat
}

/// One opening or reader episode per selector change, and one before
/// the first change. The selector can change twice per transfer and
/// once more to enter the fallback representation.
pub open spec fn passage_limit(capacity: u32, entered: nat) -> nat {
    4 * (capacity as nat + entered) + 2
}

/// A pop can enter the proposal path once at admission, then again in
/// the retained loop. A push needs only the loop allowance.
#[verifier::opaque]
pub open spec fn visit_limit(capacity: u32, entered: nat) -> nat {
    1 + TransferCounts::attempt_bound(capacity as nat, entered)
}

proof fn more_visits(capacity: u32, previous: nat, current: nat)
    requires previous <= current,
    ensures visit_limit(capacity, previous) <= visit_limit(capacity, current),
{
    reveal(visit_limit);
    let c = capacity as nat;
    assert(2 * previous * (5 * c + 3 + 4 * previous) <= 2 * current * (5 * c + 3 + 4 * current))
        by(nonlinear_arith) requires previous <= current;
}

pub open spec fn used(positions: Map<nat, nat>, i: nat) -> nat {
    if positions.dom().contains(i) { positions[i] } else { 0 }
}

pub open spec fn issued(positions: Map<nat, nat>, length: nat) -> nat
    decreases length,
{
    if length == 0 { 0 }
    else {
        let prior = (length - 1) as nat;
        issued(positions, prior) + used(positions, prior)
    }
}

proof fn charge_difference(positions: Map<nat, nat>, n: nat, i: nat, next: nat)
    ensures issued(positions.insert(i, next), n) + (if i < n { used(positions, i) } else { 0nat })
        == issued(positions, n) + (if i < n { next } else { 0nat }),
    decreases n,
{
    if n > 0 {
        charge_difference(positions, (n - 1) as nat, i, next);
    }
}

proof fn funding_limit(positions: Map<nat, nat>, n: nat, limit: nat)
    requires forall|id: nat| #[trigger] positions.dom().contains(id) ==> positions[id] <= limit,
    ensures issued(positions, n) <= n * limit,
    decreases n,
{
    if n > 0 {
        let prior = (n - 1) as nat;
        funding_limit(positions, prior, limit);
        assert(used(positions, prior) <= limit);
        assert(n * limit == prior * limit + limit) by(nonlinear_arith)
            requires prior + 1 == n;
    }
}

/// Last authenticated order seen by a participant in a scoped exchange.
/// The revision counts commits to the available orders, across all classes.
/// Each participant counts only its own operations, including across handoffs.
pub ghost struct OrderObservation {
    pub edits: nat,
    pub revision: nat,
    /// Revision at the edit or a later check made while holding the removed link.
    pub checked: nat,
    /// Links already promised to admitted members at this head before the edit.
    pub reserved_prefix: nat,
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

    /// A miss samples the current available order without making an edit.
    pub open spec fn observed_empty(self, next: Self, head: nat) -> bool {
        &&& self.edits == next.edits
        &&& self.revision <= self.checked <= next.revision == next.checked
        &&& self.compatible(next)
        &&& next.orders.dom().contains(head)
        &&& next.orders[head].len() == 0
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
        &&& next.prior.dom().contains(head)
        &&& !next.prior[head].contains(slot)
        &&& next.orders == next.prior.insert(head, next.orders[head])
        &&& next.orders[head].len() == next.prior[head].len() + 1
        &&& next.orders[head].drop_first() == next.prior[head]
        &&& (next.orders[head][0] == slot) == (next.reserved_prefix == 0)
    }
}

pub open spec fn latest_order(
    joined: OrderObservation, rows: Map<nat, OrderObservation>, revision: nat,
) -> OrderObservation {
    if joined.revision == revision {
        joined
    } else {
        let i = choose|i: nat| #[trigger] rows.dom().contains(i) && rows[i].revision == revision;
        rows[i]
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
    /// Published actors plus positive withdrawals on this head.
    pub transfers: nat,
    pub selector: Option<InstanceId>,
    pub members: Set<nat>,
}

impl HeadRosterValue {
    pub open spec fn unbound() -> Self {
        Self { transfers: 0, selector: None, members: Set::empty() }
    }

    pub open spec fn bound(transfers: nat, selector: InstanceId, members: Set<nat>) -> Self {
        Self { transfers, selector: Some(selector), members }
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
            #[sharding(map)]
            pub invocations: Map<nat, Invocation>,
            #[sharding(persistent_set)]
            pub observations: Set<(Operations, nat, nat, nat)>,
            #[sharding(not_tokenized)]
            pub seeded: Set<nat>,
            #[sharding(not_tokenized)]
            pub funded: Set<nat>,
            #[sharding(not_tokenized)]
            pub ready_to_publish: Set<nat>,
            #[sharding(not_tokenized)]
            pub publications: nat,
            #[sharding(not_tokenized)]
            pub removals: nat,
            #[sharding(count)]
            pub seeds: nat,
            #[sharding(map)]
            pub positions: Map<nat, nat>,
            #[sharding(count)]
            pub funding: nat,
            #[sharding(count)]
            pub epoch_grants: nat,
            #[sharding(map)]
            pub visits: Map<nat, nat>,
            #[sharding(count)]
            pub rises: nat,
            #[sharding(map)]
            pub passages: Map<nat, nat>,
            #[sharding(count)]
            pub gate_grants: nat,
        }

        #[invariant]
        pub fn public_entries(&self) -> bool {
            numbered(self.invocations)
        }

        #[invariant]
        pub fn reservation_funding(&self) -> bool {
            &&& self.funding == issued(self.positions, self.invocations.len())
            &&& self.epoch_grants == self.funding
            &&& self.rises == 2 * issued(self.visits, self.invocations.len())
            &&& self.gate_grants == 2 * issued(self.passages, self.invocations.len())
            &&& self.passages.dom() == self.positions.dom()
            &&& forall|id: nat| #[trigger] self.passages.dom().contains(id)
                ==> self.passages[id] <= passage_limit(self.capacity, self.invocations.len())
            &&& self.visits.dom() == self.positions.dom()
            &&& forall|id: nat| #[trigger] self.visits.dom().contains(id)
                ==> self.visits[id] <= visit_limit(self.capacity, self.invocations.len())
            &&& forall|id: nat| #[trigger] self.positions.dom().contains(id) ==> {
                &&& self.invocations.dom().contains(id) && self.invocations[id].banked
                &&& self.positions[id] <= claim_limit(self.capacity, self.invocations.len())
            }
            &&& forall|sample: (Operations, nat, nat, nat)| #[trigger] self.observations.contains(sample)
                ==> sample.0.len() <= self.invocations.len() && sample.3 <= self.seeded.len()
        }

        // A head can fund initialization only while it is unbound.
        // Each later authorization spends a different invocation.
        #[invariant]
        pub fn sources(&self) -> bool {
            &&& self.seeded.len() <= 1
            &&& self.seeded.subset_of(set![0nat])
            &&& self.seeded.subset_of(self.heads.dom())
            &&& forall|h: nat| #[trigger] self.seeded.contains(h)
                ==> self.heads[h].selector.is_some()
            &&& self.funded.subset_of(self.invocations.dom())
            &&& forall|id: nat| #[trigger] self.funded.contains(id)
                ==> self.invocations[id].banked
                    && ((self.invocations[id].operation is Push) || (self.invocations[id].operation is IndexPush))
            &&& forall|id: nat| #[trigger] self.actors.dom().contains(id)
                && (self.actors[id] is Reserved) ==> self.ready_to_publish.contains(id)
        }

        #[invariant]
        pub fn head_transfers(&self) -> bool {
            forall|head: nat| #[trigger] self.heads.dom().contains(head) ==>
                self.heads[head].transfers <= self.publications + self.removals
        }

        #[invariant]
        pub fn transfers(&self) -> bool {
            &&& self.publications + self.ready_to_publish.len() + self.seeds
                <= self.seeded.len() * (self.capacity as nat) + self.funded.len()
            &&& self.removals + self.parked.len() == self.publications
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

        // A scoped worker starts at zero. Only publication can
        // increase its signed balance on any class.
        #[invariant]
        pub fn positive_balance(&self) -> bool {
            forall|worker: nat, head: nat| #[trigger] self.workers.dom().contains(worker)
                ==> #[trigger] self.workers[worker](head) <= self.publications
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
                init invocations = Map::empty();
                init observations = Set::empty();
                init seeds = 0;
                init positions = Map::empty();
                init funding = 0;
                init epoch_grants = 0;
                init visits = Map::empty();
                init rises = 0;
                init passages = Map::empty();
                init gate_grants = 0;
                init seeded = Set::empty();
                init funded = Set::empty();
                init ready_to_publish = Set::empty();
                init publications = 0;
                init removals = 0;
                init orders = Map::new(Set::<nat>::range(0, head_count), |_head: nat| Seq::empty());
                init private_order = Some(Map::new(Set::<nat>::range(0, head_count), |_head: nat| Seq::empty()));
            }
        }

        transition! {
            invoke(operation: Operation) {
                birds_eye let ordinal = pre.invocations.len();
                add invocations += [ordinal => Invocation::start(operation)];
            }
        }

        transition! {
            invoke_after(operation: Operation, delayed: nat, waiting: Invocation) {
                have invocations >= [delayed => waiting];
                birds_eye let ordinal = pre.invocations.len();
                assert delayed < ordinal;
                add invocations += [ordinal => Invocation::start(operation)];
            }
        }

        transition! {
            dispatch(id: nat, call: Invocation) {
                require !call.banked && call.result.is_none();
                remove invocations -= [id => call];
                add invocations += [id => call.dispatched()];
                add positions += [id => 0nat];
                add visits += [id => 0nat];
                add passages += [id => 0nat];
            }
        }

        transition! {
            authorize(actor: nat, slot: u32, id: nat, call: Invocation) {
                require !call.banked && call.result.is_none();
                require (call.operation is Push) || (call.operation is IndexPush);
                update funded = pre.funded.insert(id);
                remove invocations -= [id => call];
                add invocations += [id => call.authorized(slot)];
                add positions += [id => 0nat];
                add visits += [id => 0nat];
                add passages += [id => 0nat];
                remove actors -= [actor => ActorPhase::Outside(slot)];
                add actors += [actor => ActorPhase::Reserved(slot)];
                update ready_to_publish = pre.ready_to_publish.insert(actor);
            }
        }

        #[inductive(authorize)]
        fn authorize_inductive(pre: Self, post: Self, actor: nat, slot: u32, id: nat, call: Invocation) {
            assert(!pre.funded.contains(id));
            assert(!pre.positions.dom().contains(id));
            charge_difference(pre.positions, pre.invocations.len(), id, 0);
            charge_difference(pre.visits, pre.invocations.len(), id, 0);
            charge_difference(pre.passages, pre.invocations.len(), id, 0);
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.invocations.dom() =~= pre.invocations.dom());
        }

        transition! {
            complete(id: nat, call: Invocation, count: nat) {
                require call.result.is_none() && (count > 0 ==> call.banked);
                remove invocations -= [id => call];
                birds_eye let ordinal = pre.invocations.len();
                add invocations += [id => call.completed(count, ordinal)];
            }
        }

        transition! {
            visit(id: nat, ordinal: nat, observed: (Operations, nat, nat, nat)) {
                have observations >= set { observed };
                require ordinal < visit_limit(pre.capacity, observed.0.len());
                remove visits -= [id => ordinal];
                add visits += [id => ordinal + 1];
                add rises += (2);
            }
        }

        #[inductive(visit)]
        fn visit_inductive(pre: Self, post: Self, id: nat, ordinal: nat, observed: (Operations, nat, nat, nat)) {
            assert(pre.invocations.dom().contains(id));
            assert(post.visits =~= pre.visits.insert(id, ordinal + 1));
            more_visits(pre.capacity, observed.0.len(), pre.invocations.len());
            charge_difference(pre.visits, pre.invocations.len(), id, ordinal + 1);
        }

        transition! {
            passage(id: nat, ordinal: nat, observed: (Operations, nat, nat, nat)) {
                have observations >= set { observed };
                require ordinal < passage_limit(pre.capacity, observed.0.len());
                remove passages -= [id => ordinal];
                add passages += [id => ordinal + 1];
                add gate_grants += (2);
            }
        }

        #[inductive(passage)]
        fn passage_inductive(pre: Self, post: Self, id: nat, ordinal: nat, observed: (Operations, nat, nat, nat)) {
            assert(pre.invocations.dom().contains(id));
            assert(post.passages =~= pre.passages.insert(id, ordinal + 1));
            charge_difference(pre.passages, pre.invocations.len(), id, ordinal + 1);
        }

        transition! {
            charge(id: nat, position: nat, observed: (Operations, nat, nat, nat)) {
                have observations >= set { observed };
                require position < claim_limit(pre.capacity, observed.0.len());
                remove positions -= [id => position];
                add positions += [id => position + 1];
                add funding += (1);
                add epoch_grants += (1);
            }
        }

        transition! {
            refund(id: nat, position: nat) {
                remove positions -= [id => position + 1];
                add positions += [id => position];
                remove funding -= (1);
                remove epoch_grants -= (1);
            }
        }

        transition! {
            inspect_funded(amount: nat, prior: (Operations, nat, nat, nat)) {
                have observations >= set { prior };
                have funding >= (amount);
                birds_eye let rows = pre.invocations;
                assert numbered(rows);
                assert prior.0.len() <= rows.len();
                assert amount <= rows.len() * claim_limit(pre.capacity, rows.len()) by {
                    funding_limit(pre.positions, rows.len(), claim_limit(pre.capacity, rows.len()));
                };
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert prior.3 <= starts;
                assert removed <= added && starts <= 1;
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        transition! {
            inspect_epochs(amount: nat, prior: (Operations, nat, nat, nat)) {
                have observations >= set { prior };
                have epoch_grants >= (amount);
                birds_eye let rows = pre.invocations;
                assert numbered(rows);
                assert prior.0.len() <= rows.len();
                assert amount <= rows.len() * claim_limit(pre.capacity, rows.len()) by {
                    funding_limit(pre.positions, rows.len(), claim_limit(pre.capacity, rows.len()));
                };
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert prior.3 <= starts;
                assert removed <= added && starts <= 1;
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        transition! {
            inspect_rises(amount: nat, prior: (Operations, nat, nat, nat)) {
                have observations >= set { prior };
                have rises >= (amount);
                birds_eye let rows = pre.invocations;
                assert numbered(rows);
                assert prior.0.len() <= rows.len();
                assert amount <= 2 * (rows.len() * visit_limit(pre.capacity, rows.len())) by {
                    funding_limit(pre.visits, rows.len(), visit_limit(pre.capacity, rows.len()));
                };
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert prior.3 <= starts;
                assert removed <= added && starts <= 1;
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        transition! {
            inspect_gate_grants(amount: nat, prior: (Operations, nat, nat, nat)) {
                have observations >= set { prior };
                have gate_grants >= (amount);
                birds_eye let rows = pre.invocations;
                assert numbered(rows);
                assert prior.0.len() <= rows.len();
                assert amount <= 2 * (rows.len() * passage_limit(pre.capacity, rows.len())) by {
                    funding_limit(pre.passages, rows.len(), passage_limit(pre.capacity, rows.len()));
                };
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert prior.3 <= starts;
                assert removed <= added && starts <= 1;
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        #[inductive(charge)]
        fn charge_inductive(pre: Self, post: Self, id: nat, position: nat, observed: (Operations, nat, nat, nat)) {
            assert(pre.invocations.dom().contains(id));
            assert(post.positions =~= pre.positions.insert(id, position + 1));
            charge_difference(pre.positions, pre.invocations.len(), id, position + 1);
        }

        #[inductive(refund)]
        fn refund_inductive(pre: Self, post: Self, id: nat, position: nat) {
            assert(pre.invocations.dom().contains(id));
            assert(post.positions =~= pre.positions.insert(id, position));
            charge_difference(pre.positions, pre.invocations.len(), id, position);
        }

        #[inductive(inspect_funded)]
        fn inspect_funded_inductive(pre: Self, post: Self, amount: nat, prior: (Operations, nat, nat, nat)) {}

        #[inductive(inspect_epochs)]
        fn inspect_epochs_inductive(pre: Self, post: Self, amount: nat, prior: (Operations, nat, nat, nat)) {}

        #[inductive(inspect_rises)]
        fn inspect_rises_inductive(pre: Self, post: Self, amount: nat, prior: (Operations, nat, nat, nat)) {}

        #[inductive(inspect_gate_grants)]
        fn inspect_gate_grants_inductive(pre: Self, post: Self, amount: nat, prior: (Operations, nat, nat, nat)) {}

        transition! {
            inspect() {
                birds_eye let rows = pre.invocations;
                assert numbered(rows);
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert removed <= added;
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                assert starts <= pre.head_count by {
                    lemma_len_subset(pre.seeded, pre.heads.dom());
                    range_set_properties(0nat, pre.head_count);
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        transition! {
            inspect_roster(head: nat, current: HeadRosterValue) {
                have heads >= [head => current];
                birds_eye let rows = pre.invocations;
                assert numbered(rows);
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert removed <= added && current.transfers <= added + removed && starts <= 1;
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                assert starts <= pre.head_count by {
                    lemma_len_subset(pre.seeded, pre.heads.dom());
                    range_set_properties(0nat, pre.head_count);
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        transition! {
            inspect_registered(head: nat, current: HeadRosterValue, id: nat, active: Invocation) {
                have heads >= [head => current];
                have invocations >= [id => active];
                birds_eye let rows = pre.invocations;
                assert numbered(rows) && rows.dom().contains(id) && rows[id] == active;
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert removed <= added && current.transfers <= added + removed && starts <= 1;
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                assert starts <= pre.head_count by {
                    lemma_len_subset(pre.seeded, pre.heads.dom());
                    range_set_properties(0nat, pre.head_count);
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        transition! {
            inspect_head(head: nat, counts: Map<nat, nat>) {
                have private_count >= Some(counts);
                require head < pre.head_count;
                birds_eye let rows = pre.invocations;
                assert numbered(rows);
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert removed + counts[head] <= added by {
                    assert(pre.heads.dom().contains(head));
                    assert(counts[head] == members_of(pre.parked, head).len());
                    lemma_len_subset(members_of(pre.parked, head), pre.parked.dom());
                };
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                assert starts <= pre.head_count by {
                    lemma_len_subset(pre.seeded, pre.heads.dom());
                    range_set_properties(0nat, pre.head_count);
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        transition! {
            observe(id: nat, call: Invocation, other: nat, peer: Invocation) {
                have invocations >= [id => call];
                have invocations >= [other => peer];
                birds_eye let rows = pre.invocations;
                assert rows.dom().contains(other) && rows[other] == peer;
                assert numbered(rows) && rows.dom().contains(id) && rows[id] == call;
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert removed <= added;
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                assert starts <= pre.head_count by {
                    lemma_len_subset(pre.seeded, pre.heads.dom());
                    range_set_properties(0nat, pre.head_count);
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        transition! {
            observe_worker(id: nat, call: Invocation, other: nat, peer: Invocation,
                worker: nat, head: nat, balance: Balance<nat>) {
                have workers >= [worker => balance];
                have invocations >= [id => call];
                have invocations >= [other => peer];
                birds_eye let rows = pre.invocations;
                assert rows.dom().contains(other) && rows[other] == peer;
                assert numbered(rows) && rows.dom().contains(id) && rows[id] == call;
                birds_eye let added = pre.publications;
                birds_eye let removed = pre.removals;
                birds_eye let starts = pre.seeded.len();
                assert removed <= added && balance(head) <= added;
                assert added <= starts * (pre.capacity as nat) + rows.len() by {
                    lemma_len_subset(pre.funded, rows.dom());
                };
                assert starts <= pre.head_count by {
                    lemma_len_subset(pre.seeded, pre.heads.dom());
                    range_set_properties(0nat, pre.head_count);
                };
                add observations (union)= set { (rows, added, removed, starts) };
            }
        }

        #[inductive(invoke)]
        fn invoke_inductive(pre: Self, post: Self, operation: Operation) {
            assert(!pre.invocations.dom().contains(pre.invocations.len()));
            assert(post.invocations.len() == pre.invocations.len() + 1);
            assert(!pre.positions.dom().contains(pre.invocations.len()));
            assert(issued(post.positions, post.invocations.len()) == pre.funding);
            more_visits(pre.capacity, pre.invocations.len(), post.invocations.len());
            assert(2 * issued(post.visits, post.invocations.len()) == pre.rises);
            assert(2 * issued(post.passages, post.invocations.len()) == pre.gate_grants);
            assert(numbered(post.invocations));
        }

        #[inductive(invoke_after)]
        fn invoke_after_inductive(pre: Self, post: Self, operation: Operation, delayed: nat, waiting: Invocation) {
            assert(!pre.invocations.dom().contains(pre.invocations.len()));
            assert(post.invocations.len() == pre.invocations.len() + 1);
            assert(!pre.positions.dom().contains(pre.invocations.len()));
            assert(issued(post.positions, post.invocations.len()) == pre.funding);
            more_visits(pre.capacity, pre.invocations.len(), post.invocations.len());
            assert(2 * issued(post.visits, post.invocations.len()) == pre.rises);
            assert(2 * issued(post.passages, post.invocations.len()) == pre.gate_grants);
            assert(numbered(post.invocations));
        }

        #[inductive(dispatch)]
        fn dispatch_inductive(pre: Self, post: Self, id: nat, call: Invocation) {
            assert(!pre.positions.dom().contains(id));
            charge_difference(pre.positions, pre.invocations.len(), id, 0);
            charge_difference(pre.visits, pre.invocations.len(), id, 0);
            charge_difference(pre.passages, pre.invocations.len(), id, 0);
            assert(post.invocations.dom() =~= pre.invocations.dom());
        }

        #[inductive(complete)]
        fn complete_inductive(pre: Self, post: Self, id: nat, call: Invocation, count: nat) {
            assert(post.invocations.dom() =~= pre.invocations.dom());
        }

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self, id: nat, call: Invocation, other: nat, peer: Invocation) {}

        #[inductive(observe_worker)]
        fn observe_worker_inductive(pre: Self, post: Self, id: nat, call: Invocation, other: nat, peer: Invocation, worker: nat, head: nat, balance: Balance<nat>) {}

        #[inductive(inspect)]
        fn inspect_inductive(pre: Self, post: Self) {}

        #[inductive(inspect_roster)]
        fn inspect_roster_inductive(pre: Self, post: Self, head: nat, current: HeadRosterValue) {}

        #[inductive(inspect_registered)]
        fn inspect_registered_inductive(pre: Self, post: Self, head: nat, current: HeadRosterValue, id: nat, active: Invocation) {}

        #[inductive(inspect_head)]
        fn inspect_head_inductive(pre: Self, post: Self, head: nat, counts: Map<nat, nat>) {}

        transition! {
            reserve(actor: nat, slot: u32) {
                remove seeds -= (1);
                remove actors -= [actor => ActorPhase::Outside(slot)];
                add actors += [actor => ActorPhase::Reserved(slot)];
                update ready_to_publish = pre.ready_to_publish.insert(actor);
            }
        }

        transition! {
            bind_head(head: nat, selector: InstanceId, full: bool) {
                require full ==> head == 0;
                remove heads -= [head => HeadRosterValue::unbound()];
                add seeds += (if full {pre.capacity as nat} else {0nat});
                update seeded = if full { pre.seeded.insert(head) } else { pre.seeded };
                add heads += [head => HeadRosterValue::bound(0, selector, Set::empty())];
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
                add joined_order += Some(OrderObservation { edits: 0, revision: 0, checked: 0, reserved_prefix: 0, orders, prior: orders, author: 0 });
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
            sample_empty(head: nat, order: Seq<u32>, worker: nat, seen: OrderObservation) {
                require order.len() == 0;
                have orders >= [head => order];
                remove last_seen -= [worker => seen];
                birds_eye let r = pre.joined_order.unwrap().edits + edit_count(pre.last_seen, pre.group.unwrap().0);
                birds_eye let latest = latest_order(pre.joined_order.unwrap(), pre.last_seen, r);
                assert seen.observed_empty(seen.after(latest), head);
                add last_seen += [worker => seen.after(latest)];
            }
        }

        #[inductive(sample_empty)]
        fn sample_empty_inductive(pre: Self, post: Self, head: nat, order: Seq<u32>, worker: nat, seen: OrderObservation) {
            assert(pre.workers.dom().contains(worker));
            assert(pre.group.is_some());
            let v = seen.after(latest_order(pre.joined_order.unwrap(), pre.last_seen, pre.revision()));
            assert(post.last_seen =~= pre.last_seen.insert(worker, v));
            edit_changed(pre.last_seen, worker, v, pre.group.unwrap().0);
            assert(post.revision() == pre.revision());
            assert(post.last_seen.dom().contains(worker));
            assert(post.last_seen[worker].revision == post.revision());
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
            edit_order_scoped(head: nat, old_order: Seq<u32>, next: Seq<u32>, reserved_prefix: nat, worker: nat, balance: Balance<nat>, seen: OrderObservation) {
                remove last_seen -= [worker => seen];
                have workers >= [worker => balance];
                remove orders -= [head => old_order];
                birds_eye let before = pre.orders;
                birds_eye let r = pre.joined_order.unwrap().edits + edit_count(pre.last_seen, pre.group.unwrap().0);
                assert seen.revision <= seen.checked <= r;
                assert seen.revision == r ==> seen.orders == before;
                update order_log = pre.order_log.insert(r + 1, (worker, before, before.insert(head, next)));
                add last_seen += [worker => OrderObservation {
                    prior: before, author: worker, reserved_prefix,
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
        fn edit_order_scoped_inductive(pre: Self, post: Self, head: nat, old_order: Seq<u32>, next: Seq<u32>, reserved_prefix: nat, worker: nat, balance: Balance<nat>, seen: OrderObservation) {
            assert(!pre.workers.dom().is_empty());
            assert(pre.group.is_some());
            let v = OrderObservation {
                prior: pre.orders, author: worker, reserved_prefix,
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
            publish_private(previous: nat, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>, counts: Map<nat, nat>) {
                remove heads -= [head => HeadRosterValue::bound(previous, selector, members)];
                add heads += [head => HeadRosterValue::bound(previous + 1, selector, members.insert(actor))];
                remove private_count -= Some(counts);
                assert(counts.dom().contains(head) && counts[head] == members.len());
                add private_count += Some(counts.insert(head, counts[head] + 1));
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                update ready_to_publish = pre.ready_to_publish.remove(actor);
                add actors += [actor => ActorPhase::Available(head)];
                update parked = pre.parked.insert(actor, head);
                update publications = pre.publications + 1;
            }
        }

        transition! {
            publish_shared(previous: nat, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>) {
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, members)];
                add heads += [head => HeadRosterValue::bound(previous + 1, selector, members.insert(actor))];
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                update ready_to_publish = pre.ready_to_publish.remove(actor);
                add actors += [actor => ActorPhase::Available(head)];
                update parked = pre.parked.insert(actor, head);
                update publications = pre.publications + 1;
            }
        }

        transition! {
            publish_scoped(previous: nat, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>, worker: nat, balance: Balance<nat>) {
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, 1int)];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, members)];
                add heads += [head => HeadRosterValue::bound(previous + 1, selector, members.insert(actor))];
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                update ready_to_publish = pre.ready_to_publish.remove(actor);
                add actors += [actor => ActorPhase::Available(head)];
                update parked = pre.parked.insert(actor, head);
                update publications = pre.publications + 1;
            }
        }

        transition! {
            cancel(actor: nat, slot: u32) {
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                update ready_to_publish = pre.ready_to_publish.remove(actor);
                add actors += [actor => ActorPhase::Outside(slot)];
            }
        }

        transition! {
            grant_pop_private(previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey, counts: Map<nat, nat>) {
                require(match member.member { MemberId::Pop(_) => true, MemberId::Drain => false });
                remove heads -= [head => HeadRosterValue::bound(previous, selector, members)];
                add heads += [head => HeadRosterValue::bound(previous + 1, selector, members.remove(actor))];
                remove private_count -= Some(counts);
                remove actors -= [actor => ActorPhase::Available(head)];
                assert(counts.dom().contains(head) && counts[head] == members.len() && members.contains(actor) && counts[head] > 0) by {
                    assert(pre.parked[actor] == head);
                    assert(members_of(pre.parked, head).contains(actor));
                    bounded_members(pre, head, members);
                };
                add private_count += Some(counts.insert(head, (counts[head] - 1) as nat));
                update parked = pre.parked.remove(actor);
                update removals = pre.removals + 1;
                add actors += [actor => ActorPhase::for_member(member)];
                update enrolled = pre.enrolled.insert(actor, member);
                add direct_rights += set { actor };
            }
        }

        transition! {
            grant_pop_shared(previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey) {
                require(match member.member { MemberId::Pop(_) => true, MemberId::Drain => false });
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, members)];
                add heads += [head => HeadRosterValue::bound(previous + 1, selector, members.remove(actor))];
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
                update removals = pre.removals + 1;
                add actors += [actor => ActorPhase::for_member(member)];
                update enrolled = pre.enrolled.insert(actor, member);
                add direct_rights += set { actor };
            }
        }

        transition! {
            grant_pop_scoped(previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey, worker: nat, balance: Balance<nat>) {
                require(match member.member { MemberId::Pop(_) => true, MemberId::Drain => false });
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, -1int)];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, members)];
                add heads += [head => HeadRosterValue::bound(previous + 1, selector, members.remove(actor))];
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
                update removals = pre.removals + 1;
                add actors += [actor => ActorPhase::for_member(member)];
                update enrolled = pre.enrolled.insert(actor, member);
                add direct_rights += set { actor };
            }
        }

        transition! {
            grant_batch_private(previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase, counts: Map<nat, nat>) {
                require(match phase {
                    ActorPhase::Detached(detached, history, _) => detached == head && history == selector,
                    _ => false,
                });
                remove heads -= [head => HeadRosterValue::bound(previous, selector, ids)];
                add heads += [head => HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())];
                remove private_count -= Some(counts);
                assert(counts.dom().contains(head) && counts[head] == ids.len());
                add private_count += Some(counts.insert(head, 0nat));
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                update removals = pre.removals + ids.len();
                add actors += (Map::new(ids, |_id: nat| phase));
            }
        }

        transition! {
            grant_batch_shared(previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase) {
                require(match phase {
                    ActorPhase::Detached(detached, history, _) => detached == head && history == selector,
                    _ => false,
                });
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, ids)];
                add heads += [head => HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())];
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                update removals = pre.removals + ids.len();
                add actors += (Map::new(ids, |_id: nat| phase));
            }
        }

        transition! {
            grant_batch_scoped(previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase, worker: nat, balance: Balance<nat>) {
                require(match phase {
                    ActorPhase::Detached(detached, history, _) => detached == head && history == selector,
                    _ => false,
                });
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, -(ids.len() as int))];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, ids)];
                add heads += [head => HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())];
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                update removals = pre.removals + ids.len();
                add actors += (Map::new(ids, |_id: nat| phase));
            }
        }

        transition! {
            grant_drain_batch_private(previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey, counts: Map<nat, nat>) {
                require(member.member == MemberId::Drain);
                remove heads -= [head => HeadRosterValue::bound(previous, selector, ids)];
                add heads += [head => HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())];
                remove private_count -= Some(counts);
                assert(counts.dom().contains(head) && counts[head] == ids.len());
                add private_count += Some(counts.insert(head, 0nat));
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                update removals = pre.removals + ids.len();
                add actors += (Map::new(ids, |_id: nat| ActorPhase::for_member(member)));
                update enrolled = pre.enrolled.union_prefer_right(Map::new(ids, |_id: nat| member));
            }
        }

        transition! {
            grant_drain_batch_shared(previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey) {
                require(member.member == MemberId::Drain);
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, ids)];
                add heads += [head => HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())];
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                update removals = pre.removals + ids.len();
                add actors += (Map::new(ids, |_id: nat| ActorPhase::for_member(member)));
                update enrolled = pre.enrolled.union_prefer_right(Map::new(ids, |_id: nat| member));
            }
        }

        transition! {
            grant_drain_batch_scoped(previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey, worker: nat, balance: Balance<nat>) {
                require(member.member == MemberId::Drain);
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, -(ids.len() as int))];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, ids)];
                add heads += [head => HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())];
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                update removals = pre.removals + ids.len();
                add actors += (Map::new(ids, |_id: nat| ActorPhase::for_member(member)));
                update enrolled = pre.enrolled.union_prefer_right(Map::new(ids, |_id: nat| member));
            }
        }

        transition! {
            remove_ready_private(previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32, counts: Map<nat, nat>) {
                remove heads -= [head => HeadRosterValue::bound(previous, selector, members)];
                add heads += [head => HeadRosterValue::bound(previous + 1, selector, members.remove(actor))];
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
                update removals = pre.removals + 1;
                add actors += [actor => ActorPhase::Returning(slot)];
            }
        }

        transition! {
            remove_ready_shared(previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32) {
                have shared_access >= [() => ()];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, members)];
                add heads += [head => HeadRosterValue::bound(previous + 1, selector, members.remove(actor))];
                require(slot < pre.capacity);
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
                update removals = pre.removals + 1;
                add actors += [actor => ActorPhase::Returning(slot)];
            }
        }

        transition! {
            remove_ready_scoped(previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32, worker: nat, balance: Balance<nat>) {
                remove workers -= [worker => balance];
                add workers += [worker => adjust(balance, head, -1int)];
                remove heads -= [head => HeadRosterValue::bound(previous, selector, members)];
                add heads += [head => HeadRosterValue::bound(previous + 1, selector, members.remove(actor))];
                require(slot < pre.capacity);
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
                update removals = pre.removals + 1;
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
        fn bind_head_inductive(pre: Self, post: Self, head: nat, selector: InstanceId, full: bool) {
            assert(!pre.seeded.contains(head));
            if full { assert(pre.seeded =~= Set::empty()); }
            let n = pre.seeded.len();
            let cap = pre.capacity as nat;
            assert((n+1) * cap == n * cap + cap) by(nonlinear_arith);
            assert(!pre.closures.dom().contains(head));
            assert(post.heads.dom() =~= pre.heads.dom());
        }

        #[inductive(share_access)]
        fn share_access_inductive(pre: Self, post: Self, counts: Map<nat, nat>) {}

        #[inductive(publish_private)]
        fn publish_private_inductive(pre: Self, post: Self, previous: nat, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>, counts: Map<nat, nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(!pre.parked.dom().contains(actor));
            assert(!members.contains(actor));
            bounded_members(pre, head, members);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + 1, selector, members.insert(actor))));
            certify_single_insertion(pre, post, actor, head, selector, members);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(publish_shared)]
        fn publish_shared_inductive(pre: Self, post: Self, previous: nat, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(!pre.parked.dom().contains(actor));
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + 1, selector, members.insert(actor))));
            certify_single_insertion(pre, post, actor, head, selector, members);
        }

        #[inductive(publish_scoped)]
        fn publish_scoped_inductive(pre: Self, post: Self, previous: nat, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>, worker: nat, balance: Balance<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(!pre.parked.dom().contains(actor));
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + 1, selector, members.insert(actor))));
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
        fn grant_pop_private_inductive(pre: Self, post: Self, previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey, counts: Map<nat, nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            bounded_members(pre, head, members);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + 1, selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(grant_pop_shared)]
        fn grant_pop_shared_inductive(pre: Self, post: Self, previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + 1, selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
        }

        #[inductive(grant_pop_scoped)]
        fn grant_pop_scoped_inductive(pre: Self, post: Self, previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, member: MemberKey, worker: nat, balance: Balance<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + 1, selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
            bounded_members(pre, head, members);
            assert(post.workers =~= pre.workers.insert(worker, adjust(balance, head, -1int)));
            certify_worker_change(pre, post, worker, head, -1int);
        }

        #[inductive(grant_batch_private)]
        fn grant_batch_private_inductive(pre: Self, post: Self, previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase, counts: Map<nat, nat>) {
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
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(grant_batch_shared)]
        fn grant_batch_shared_inductive(pre: Self, post: Self, previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase) {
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
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
        }

        #[inductive(grant_batch_scoped)]
        fn grant_batch_scoped_inductive(pre: Self, post: Self, previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase, worker: nat, balance: Balance<nat>) {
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
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
            assert(post.workers =~= pre.workers.insert(worker, adjust(balance, head, -(ids.len() as int))));
            certify_worker_change(pre, post, worker, head, -(ids.len() as int));
        }

        #[inductive(grant_drain_batch_private)]
        fn grant_drain_batch_private_inductive(pre: Self, post: Self, previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey, counts: Map<nat, nat>) {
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
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(grant_drain_batch_shared)]
        fn grant_drain_batch_shared_inductive(pre: Self, post: Self, previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey) {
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
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
        }

        #[inductive(grant_drain_batch_scoped)]
        fn grant_drain_batch_scoped_inductive(pre: Self, post: Self, previous: nat, head: nat, selector: InstanceId, ids: Set<nat>, member: MemberKey, worker: nat, balance: Balance<nat>) {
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
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + ids.len(), selector, Set::empty())));
            certify_batch(pre, post, head, selector, ids);
            assert(post.workers =~= pre.workers.insert(worker, adjust(balance, head, -(ids.len() as int))));
            certify_worker_change(pre, post, worker, head, -(ids.len() as int));
        }

        #[inductive(remove_ready_private)]
        fn remove_ready_private_inductive(pre: Self, post: Self, previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32, counts: Map<nat, nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            bounded_members(pre, head, members);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + 1, selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
            assert(post.private_count.unwrap().dom() =~= post.heads.dom());
        }

        #[inductive(remove_ready_shared)]
        fn remove_ready_shared_inductive(pre: Self, post: Self, previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + 1, selector, members.remove(actor))));
            certify_single_removal(pre, post, actor, head, selector, members);
        }

        #[inductive(remove_ready_scoped)]
        fn remove_ready_scoped_inductive(pre: Self, post: Self, previous: nat, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32, worker: nat, balance: Balance<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(previous + 1, selector, members.remove(actor))));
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
        post.heads == pre.heads.insert(head, HeadRosterValue::bound(post.heads[head].transfers, selector, members.remove(actor))),
    ensures post.head_rosters(),
{
    let removed = set![actor];
    assert(post.parked =~= pre.parked.remove_keys(removed));
    assert(pre.heads[head].members.difference(removed) =~= pre.heads[head].members.remove(actor));
    assert(pre.heads[head].members == members);
    assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(post.heads[head].transfers, selector, members.remove(actor))));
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
        post.heads == pre.heads.insert(head, HeadRosterValue::bound(post.heads[head].transfers, selector, members.insert(actor))),
    ensures post.head_rosters(),
{
    let removed = Set::<nat>::empty();
    assert(pre.parked.remove_keys(removed) =~= pre.parked);
    assert(pre.heads[head].members.difference(removed) =~= pre.heads[head].members);
    assert(pre.heads[head].members == members);
    assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(post.heads[head].transfers, selector, members.insert(actor))));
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
        post.heads == pre.heads.insert(head, HeadRosterValue::bound(post.heads[head].transfers, selector, Set::empty())),
    ensures post.head_rosters(), post.parked.len() + ids.len() == pre.parked.len(),
{
    assert(pre.heads[head].members == ids);
    assert(ids.subset_of(pre.parked.dom()));
    super::quota::count_remaining(pre.parked.dom(), ids);
    assert(post.parked.dom() =~= pre.parked.dom().difference(ids));
    assert(pre.heads[head].members.difference(ids) =~= Set::<nat>::empty());
    assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(post.heads[head].transfers, selector, Set::empty())));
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
        post.heads == pre.heads.insert(head, HeadRosterValue::bound(post.heads[head].transfers, selector,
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


/// The charged calls retain distinct keys through completion. A caller
/// paused at any intermediate point still contributes to the live set.
pub open spec fn finished(rows: Operations) -> Set<nat> {
    rows.dom().filter(|id: nat| rows[id].result.is_some())
}

pub open spec fn live(rows: Operations) -> Set<nat> {
    rows.dom().difference(finished(rows))
}

pub open spec fn banked(rows: Operations) -> Set<nat> {
    rows.dom().filter(|id: nat| rows[id].banked)
}

pub open spec fn puts(rows: Operations) -> Set<nat> {
    rows.dom().filter(|id: nat| (rows[id].operation is Push) || (rows[id].operation is IndexPush))
}

proof fn invocation_counts(rows: Operations)
    requires numbered(rows),
    ensures
        rows.len() == live(rows).len() + finished(rows).len(),
        banked(rows).len() <= live(rows).len() + finished(rows).len(),
        puts(rows).len() <= live(rows).len() + finished(rows).len(),
{
    super::quota::count_remaining(rows.dom(), finished(rows));
    lemma_len_subset(banked(rows), rows.dom());
    lemma_len_subset(puts(rows), rows.dom());
}

proof fn cap_initial(full: nat, heads: nat, capacity: nat)
    requires full <= heads,
    ensures full * capacity <= heads * capacity,
{
    assert(full * capacity <= heads * capacity) by(nonlinear_arith) requires full <= heads;
}

impl slot_actors::observations {
    pub(in crate::pool) open spec fn totals(self, catalog: SlotActorCatalog) -> TransferCounts {
        let (rows, added, removed, starts) = self.element();
        TransferCounts {
            entered: rows.len(),
            unfinished: live(rows).len(),
            returned: finished(rows).len(),
            startup: starts * (catalog.capacity() as nat),
            published: added,
            withdrawn: removed,
        }
    }
}

pub(in crate::pool::banked_lifo) type RecordGrant = slot_actors::funding;
pub(in crate::pool::banked_lifo) type EpochGrant = slot_actors::epoch_grants;
pub(in crate::pool::banked_lifo) type GateGrant = slot_actors::gate_grants;
pub(in crate::pool) type GateCursor = slot_actors::passages;
pub(in crate::pool::banked_lifo) type RiseGrant = slot_actors::rises;
pub(in crate::pool::banked_lifo) type PaidActor = (SlotActor, RecordGrant);
pub(in crate::pool::banked_lifo) type BitmapFunding = (Option<PaidActor>, Option<EpochGrant>, SlotActorCatalog);

/// Dispatch issues a single cursor. A worker can retry after a failed
/// scan without consuming another position, because the grant comes back.
pub(in crate::pool) tracked struct RecordCounter {
    tracked position: Option<slot_actors::positions>,
    tracked visit: Option<slot_actors::visits>,
    tracked gate: Option<slot_actors::passages>,
}

impl RecordCounter {
    pub(in crate::pool) closed spec fn valid(self, id: InstanceId) -> bool {
        self.position.is_some() && self.position.unwrap().instance_id() == id
            && self.visit.is_some() && self.visit.unwrap().instance_id() == id
            && self.visit.unwrap().key() == self.position.unwrap().key()
    }

    pub(in crate::pool) closed spec fn index(self) -> nat {
        self.position.unwrap().key()
    }

    pub(in crate::pool) closed spec fn used(self) -> nat {
        self.position.unwrap().value()
    }

    pub(in crate::pool) closed spec fn fresh_gate(self) -> bool {
        &&& self.gate.is_some()
        &&& self.gate.unwrap().instance_id() == self.position.unwrap().instance_id()
        &&& self.gate.unwrap().key() == self.index()
        &&& self.gate.unwrap().value() == 0
    }

    pub(in crate::pool) proof fn take_gate(tracked &mut self, id: InstanceId)
        -> (tracked cursor: slot_actors::passages)
        requires old(self).valid(id), old(self).fresh_gate(),
        ensures
            final(self).valid(id), final(self).index() == old(self).index(),
            final(self).used() == old(self).used(), final(self).visits() == old(self).visits(),
            cursor.instance_id() == id, cursor.key() == old(self).index(), cursor.value() == 0,
    {
        self.gate.tracked_take()
    }

    pub(in crate::pool) closed spec fn visits(self) -> nat {
        self.visit.unwrap().value()
    }

    pub(in crate::pool::banked_lifo) proof fn visit(
        tracked &mut self, tracked catalog: &SlotActorCatalog,
        tracked observed: &slot_actors::observations,
    ) -> (tracked result: (RiseGrant, RiseGrant))
        requires
            old(self).valid(catalog.id()), observed.instance_id() == catalog.id(),
            old(self).visits() <= TransferCounts::attempt_bound(catalog.capacity() as nat, observed.element().0.len()),
        ensures
            final(self).valid(catalog.id()), final(self).index() == old(self).index(),
            final(self).visits() == old(self).visits() + 1, final(self).used() == old(self).used(),
            result.0.instance_id() == catalog.id(), result.0.count() == 1,
            result.1.instance_id() == catalog.id(), result.1.count() == 1,
    {
        reveal(visit_limit);
        let tracked prior = self.visit.tracked_take();
        let tracked (Tracked(next), Tracked(mut grants)) =
            catalog.visit(prior.key(), prior.value(), observed.element(), &*observed, prior);
        self.visit = Some(next);
        let tracked pin = grants.split(1);
        (pin, grants)
    }

    /// An admission can spend its single immediate position only
    /// after winning the count comparison.
    pub(in crate::pool::banked_lifo) proof fn immediate(
        tracked &mut self, tracked catalog: &SlotActorCatalog,
    ) -> (tracked grant: RecordGrant)
        requires old(self).valid(catalog.id()), old(self).used() == 0,
        ensures
            final(self).valid(catalog.id()), final(self).index() == old(self).index(),
            final(self).visits() == old(self).visits(), final(self).used() == 1,
            grant.instance_id() == catalog.id(), grant.count() == 1,
    {
        let tracked observed = catalog.inspect().1.get();
        self.pay(catalog, &observed).0
    }

    pub(in crate::pool::banked_lifo) proof fn pay(
        tracked &mut self, tracked catalog: &SlotActorCatalog, tracked observed: &slot_actors::observations,
    ) -> (tracked pair: (RecordGrant, EpochGrant))
        requires
            old(self).valid(catalog.id()), observed.instance_id() == catalog.id(),
            old(self).used() < claim_limit(catalog.capacity(), observed.element().0.len()),
        ensures
            final(self).valid(catalog.id()), final(self).index() == old(self).index(),
            final(self).visits() == old(self).visits(),
            final(self).used() == old(self).used() + 1,
            pair.0.instance_id() == catalog.id(), pair.0.count() == 1,
            pair.1.instance_id() == catalog.id(), pair.1.count() == 1,
    {
        let tracked prior = self.position.tracked_take();
        let tracked (Tracked(next), Tracked(grant), Tracked(epoch)) =
            catalog.charge(prior.key(), prior.value(), observed.element(), observed, prior);
        self.position = Some(next);
        (grant, epoch)
    }

    pub(in crate::pool::banked_lifo) proof fn settle(
        tracked &mut self, tracked catalog: &SlotActorCatalog, tracked grant: RecordGrant, tracked epoch: EpochGrant,
    )
        requires
            old(self).valid(catalog.id()), old(self).used() > 0,
            grant.instance_id() == catalog.id(), grant.count() <= 1,
            epoch.instance_id() == catalog.id(), grant.count() <= epoch.count() <= 1,
        ensures
            final(self).valid(catalog.id()), final(self).index() == old(self).index(),
            final(self).visits() == old(self).visits(),
            final(self).used() + grant.count() == old(self).used(),
    {
        if grant.count() == 1 { self.refund(catalog, grant, epoch); }
    }

    pub(in crate::pool::banked_lifo) proof fn refund(
        tracked &mut self, tracked catalog: &SlotActorCatalog, tracked grant: RecordGrant, tracked epoch: EpochGrant,
    )
        requires
            old(self).valid(catalog.id()), old(self).used() > 0,
            grant.instance_id() == catalog.id(), grant.count() == 1,
            epoch.instance_id() == catalog.id(), epoch.count() == 1,
        ensures
            final(self).valid(catalog.id()), final(self).index() == old(self).index(),
            final(self).visits() == old(self).visits(),
            final(self).used() + 1 == old(self).used(),
    {
        let tracked prior = self.position.tracked_take();
        self.position = Some(catalog.refund(prior.key(), (prior.value()-1) as nat, prior, grant, epoch));
    }
}

impl slot_actors::Instance {
    pub(in crate::pool::banked_lifo) proof fn funded(
        tracked &self, tracked grant: &RecordGrant, tracked prior: &slot_actors::observations,
    ) -> (tracked sample: slot_actors::observations)
        requires grant.instance_id() == self.id(), prior.instance_id() == self.id(),
        ensures
            sample.instance_id() == self.id(),
            ({
                let counts = sample.totals(*self);
                &&& counts.bounded() && counts.startup <= self.capacity() as nat
                &&& prior.element().0.len() <= counts.entered
                &&& prior.element().3 * (self.capacity() as nat) <= counts.startup
                &&& grant.count() <= counts.entered * claim_limit(self.capacity(), counts.entered)
            }),
    {
        let tracked observed = self.inspect_funded(grant.count(), prior.element(), prior, grant).1.get();
        cap_initial(prior.element().3, observed.element().3, self.capacity() as nat);
        invocation_counts(observed.element().0);
        cap_initial(observed.element().3, 1, self.capacity() as nat);
        observed
    }
}

impl slot_actors::Instance {
    pub(in crate::pool::banked_lifo) proof fn gate_payment(
        tracked &self, tracked supply: &GateGrant,
    ) -> (counts: TransferCounts)
        requires supply.instance_id() == self.id(),
        ensures counts.bounded(), supply.count() <= 2 * (counts.entered * passage_limit(self.capacity(), counts.entered)),
    {
        let tracked prior = self.inspect().1.get();
        let tracked observed = self.inspect_gate_grants(supply.count(), prior.element(), &prior, supply).1.get();
        invocation_counts(observed.element().0);
        cap_initial(observed.element().3, 1, self.capacity() as nat);
        observed.totals(*self)
    }

    pub(in crate::pool::banked_lifo) proof fn payment(
        tracked &self, tracked supply: &RiseGrant,
    ) -> (counts: TransferCounts)
        requires supply.instance_id() == self.id(),
        ensures counts.bounded(), supply.count() <= 2 * (counts.entered * visit_limit(self.capacity(), counts.entered)),
    {
        let tracked prior = self.inspect().1.get();
        let tracked observed = self.inspect_rises(supply.count(), prior.element(), &prior, supply).1.get();
        invocation_counts(observed.element().0);
        cap_initial(observed.element().3, 1, self.capacity() as nat);
        observed.totals(*self)
    }

    pub(in crate::pool::banked_lifo) proof fn funded_epochs(
        tracked &self, tracked grant: &EpochGrant, tracked prior: &slot_actors::observations,
    ) -> (tracked sample: slot_actors::observations)
        requires grant.instance_id() == self.id(), prior.instance_id() == self.id(),
        ensures
            sample.instance_id() == self.id(),
            ({
                let counts = sample.totals(*self);
                &&& counts.bounded() && counts.startup <= self.capacity() as nat
                &&& prior.element().0.len() <= counts.entered
                &&& prior.element().3 * (self.capacity() as nat) <= counts.startup
                &&& grant.count() <= counts.entered * claim_limit(self.capacity(), counts.entered)
            }),
    {
        let tracked observed = self.inspect_epochs(grant.count(), prior.element(), prior, grant).1.get();
        cap_initial(prior.element().3, observed.element().3, self.capacity() as nat);
        invocation_counts(observed.element().0);
        cap_initial(observed.element().3, 1, self.capacity() as nat);
        observed
    }
}

impl slot_actors::Instance {
    pub(in crate::pool::banked_lifo) proof fn at_retry(
        tracked &self, tracked token: &slot_actors::heads,
    ) -> (tracked observed: slot_actors::observations)
        requires token.instance_id() == self.id(),
        ensures
            observed.instance_id() == self.id(),
            ({
                let counts = observed.totals(*self);
                &&& counts.bounded() && counts.startup <= self.capacity() as nat
                &&& token.value().transfers <= counts.published + counts.withdrawn
            }),
    {
        let tracked observed = self.inspect_roster(token.key(), token.value(), token).1.get();
        invocation_counts(observed.element().0);
        cap_initial(observed.element().3, self.head_count(), self.capacity() as nat);
        cap_initial(observed.element().3, 1, self.capacity() as nat);
        observed
    }

    /// Read the actual head's transfer allowance under the guard
    /// that owns this roster and its physical head histories.
    pub(in crate::pool::banked_lifo) proof fn at_head(
        tracked &self, tracked token: &slot_actors::heads, tracked active: &slot_actors::invocations,
    ) -> (counts: TransferCounts)
        requires token.instance_id() == self.id(), active.instance_id() == self.id(), active.value().result.is_none(),
        ensures
            counts.bounded(), counts.startup <= self.head_count() * (self.capacity() as nat),
            token.value().transfers <= counts.published + counts.withdrawn, counts.startup <= self.capacity() as nat,
            counts.unfinished > 0, active.key() < counts.entered,
    {
        let tracked observed = self.inspect_registered(token.key(), token.value(), active.key(), active.value(), token, active).1.get();
        assert(live(observed.element().0).contains(active.key()));
        invocation_counts(observed.element().0);
        cap_initial(observed.element().3, self.head_count(), self.capacity() as nat);
        cap_initial(observed.element().3, 1, self.capacity() as nat);
        observed.totals(*self)
    }

    pub(in crate::pool::banked_lifo) proof fn occupied(
        tracked &self, head: nat, tracked token: &slot_actors::private_count,
    ) -> (counts: TransferCounts)
        requires token.instance_id() == self.id(), head < self.head_count(),
        ensures counts.bounded(), counts.withdrawn + token.value()[head] <= counts.published,
    {
        let tracked observed = self.inspect_head(head, token.value(), token).1.get();
        invocation_counts(observed.element().0);
        observed.totals(*self)
    }

    pub(in crate::pool) proof fn census(tracked &self) -> (counts: TransferCounts)
        ensures counts.bounded(), counts.startup <= self.head_count() * (self.capacity() as nat),
    {
        let tracked observed = self.inspect().1.get();
        invocation_counts(observed.element().0);
        cap_initial(observed.element().3, self.head_count(), self.capacity() as nat);
        observed.totals(*self)
    }
}

impl slot_actors::invocations {
    pub(in crate::pool) proof fn snapshot(
        tracked &self, tracked catalog: &slot_actors::Instance,
    ) -> (tracked observed: slot_actors::observations)
        requires self.instance_id() == catalog.id(),
        ensures
            observed.instance_id() == catalog.id(),
            numbered(observed.element().0),
            observed.element().3 <= catalog.head_count(),
            observed.element().2 <= observed.element().1,
            observed.element().1 <= observed.element().3 * (catalog.capacity() as nat) + observed.element().0.len(),
            observed.element().0.dom().contains(self.key()),
            observed.element().0[self.key()] == self.value(),
            ({
                let rows = observed.element().0;
                &&& rows.len() == live(rows).len() + finished(rows).len()
                &&& banked(rows).len() <= rows.len() && puts(rows).len() <= rows.len()
                &&& live(rows).contains(self.key()) == self.value().result.is_none()
                &&& finished(rows).contains(self.key()) == self.value().result.is_some()
            }),
    {
        let tracked observed = catalog.observe(self.key(), self.value(), self.key(), self.value(), self, self).1.get();
        invocation_counts(observed.element().0);
        observed
    }

    /// The sampled entries belong to the same catalog. The earlier
    /// response can coexist with a caller paused before its dispatch.
    pub(in crate::pool) proof fn while_active(
        tracked &self, tracked catalog: &SlotActorCatalog, tracked peer: &Self,
    ) -> (counts: TransferCounts)
        requires
            self.instance_id() == catalog.id(), peer.instance_id() == catalog.id(),
            self.value().result.is_none(), peer.value().result.is_some(),
        ensures counts.bounded(), counts.unfinished > 0, counts.returned > 0,
            counts.startup <= catalog.head_count() * (catalog.capacity() as nat),
            self.key() != peer.key(),
    {
        let tracked observed = catalog.observe(
            self.key(), self.value(), peer.key(), peer.value(), self, peer,
        ).1.get();
        let rows = observed.element().0;
        invocation_counts(rows);
        assert(live(rows).contains(self.key()));
        assert(finished(rows).contains(peer.key()));
        cap_initial(observed.element().3, catalog.head_count(), catalog.capacity() as nat);
        observed.totals(*catalog)
    }

    pub(in crate::pool::banked_lifo) proof fn with_pending(
        tracked &self, tracked catalog: &SlotActorCatalog, tracked peer: &Self,
        head: nat, tracked worker: &slot_actors::workers,
    ) -> (tracked observed: slot_actors::observations)
        requires
            self.instance_id() == catalog.id(), peer.instance_id() == catalog.id(),
            worker.instance_id() == catalog.id(),
            self.value().result.is_some(), peer.value().result.is_none(),
        ensures
            observed.instance_id() == catalog.id(),
            observed.element().0.get(self.key()) == Some(self.value()),
            observed.element().0.get(peer.key()) == Some(peer.value()),
            ({
                let counts = observed.totals(*catalog);
                &&& counts.bounded() && counts.unfinished > 0 && counts.returned > 0
                &&& counts.published >= worker.value()(head)
            }),
    {
        let tracked observed = catalog.observe_worker(
            self.key(), self.value(), peer.key(), peer.value(), worker.key(), head, worker.value(),
            worker, self, peer,
        ).1.get();
        let rows = observed.element().0;
        invocation_counts(rows);
        assert(live(rows).contains(peer.key()));
        assert(finished(rows).contains(self.key()));
        observed
    }

    /// Only a push with the actual outside actor can authorize its
    /// publication. Waiting after the bitmap transfer keeps this actor
    /// out of circulation, even before the call spends its right.
    pub(in crate::pool) proof fn authorize_push(
        tracked self, tracked catalog: &slot_actors::Instance, tracked actor: SlotActor, slot: u32,
    ) -> (tracked paid: (Self, SlotActor, RecordCounter))
        requires
            self.instance_id() == catalog.id(), !self.value().banked, self.value().result.is_none(),
            matches!(self.value().operation, Operation::Push(_, _) | Operation::IndexPush(_)),
            actor.instance_id() == catalog.id(), actor.value() == ActorPhase::Outside(slot),
        ensures
            paid.0.instance_id() == catalog.id(), paid.0.key() == self.key(),
            paid.0.value() == self.value().authorized(slot),
            paid.1.instance_id() == catalog.id(), paid.1.key() == actor.key(),
            paid.1.value() == ActorPhase::Reserved(slot),
            paid.2.valid(catalog.id()), paid.2.index() == self.key(), paid.2.used() == 0, paid.2.visits() == 0, paid.2.fresh_gate(),
    {
        let tracked (Tracked(reserved), Tracked(launched), Tracked(position), Tracked(visit), Tracked(gate)) =
            catalog.authorize(actor.key(), slot, self.key(), self.value(), actor, self);
        (launched, reserved, RecordCounter { position: Some(position), visit: Some(visit), gate: Some(gate) })
    }

    pub(in crate::pool) proof fn launch(
        tracked self, tracked catalog: &slot_actors::Instance,
    ) -> (tracked active: (Self, RecordCounter))
        requires self.instance_id() == catalog.id(), !self.value().banked, self.value().result.is_none(),
        ensures
            active.0.instance_id() == catalog.id(), active.0.key() == self.key(),
            active.0.value() == self.value().dispatched(),
            active.1.valid(catalog.id()), active.1.index() == self.key(), active.1.used() == 0, active.1.visits() == 0, active.1.fresh_gate(),
    {
        let tracked (Tracked(call), Tracked(position), Tracked(visit), Tracked(gate)) = catalog.dispatch(self.key(), self.value(), self);
        (call, RecordCounter { position: Some(position), visit: Some(visit), gate: Some(gate) })
    }

    pub(in crate::pool) proof fn close(
        tracked self, tracked catalog: &slot_actors::Instance, count: nat,
    ) -> (tracked done: Self)
        requires self.instance_id() == catalog.id(), self.value().result.is_none(),
            count > 0 ==> self.value().banked,
        ensures
            done.instance_id() == catalog.id(), done.key() == self.key(),
            done.value().result.is_some(), done.value().result.unwrap().0 == count,
            done.key() < done.value().result.unwrap().1,
            done.value().operation == self.value().operation,
            done.value().banked == self.value().banked,
            done.value().slot == self.value().slot,
    {
        let tracked done = catalog.complete(self.key(), self.value(), count, self).1.get();
        let tracked observed = done.snapshot(catalog);
        assert(observed.totals(*catalog).bounded());
        done
    }
}

impl slot_actors::Instance {
    pub(in crate::pool) proof fn after_entry(
        tracked &self, operation: Operation, tracked earlier: &slot_actors::invocations,
    ) -> (tracked opened: slot_actors::invocations)
        requires earlier.instance_id() == self.id(),
        ensures opened.instance_id() == self.id(), opened.value() == Invocation::start(operation),
            earlier.key() < opened.key(),
    {
        self.invoke_after(operation, earlier.key(), earlier.value(), earlier).1.get()
    }

    pub(in crate::pool) proof fn public_call(
        tracked &self, operation: Operation,
    ) -> (tracked opened: slot_actors::invocations)
        ensures opened.instance_id() == self.id(), opened.value() == Invocation::start(operation),
    {
        self.invoke(operation).1.get()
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
