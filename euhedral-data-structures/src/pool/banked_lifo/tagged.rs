// verus: proven
//! Shared tagged-head state and construction.

#[cfg(verus_keep_ghost)]
use super::banks::turns::HeadChanges;
#[cfg(verus_keep_ghost)]
use super::banks::{selectors, turns};
#[cfg(verus_keep_ghost)]
use super::dispatch::{OrderObservation, RosterAccess, slot_attachment};
#[cfg(verus_keep_ghost)]
use super::encoding::Encoding;
use super::trusted::MetadataKey;
#[cfg(verus_keep_ghost)]
use super::trusted::active_chain::{RootChain, pristine};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{OwnedChain, publication_in, top};
#[cfg(verus_keep_ghost)]
use super::trusted::pending::PendingEpoch;
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{
    self, DependentRead, Generations, HeadInit, HeadMark, MarkObservation, ReadGuard, TagHistory,
};
use super::trusted::{
    Activation, ChainStorage, CohortRoots, EpochRegistration, GateModel, HeldActors, LinkDirectory,
    Published, RootChainStorage, StampLog,
};
#[cfg(verus_keep_ghost)]
use super::trusted::{LinkOwner, owns_write};
#[cfg(verus_keep_ghost)]
use super::word::END;
#[cfg(verus_keep_ghost)]
use super::word::{COHORT, FROZEN};
use super::word::{UNINITIALIZED, cursor};
#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{contiguous, last_is_unique, last_of};
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;
#[cfg(verus_keep_ghost)]
use vstd::tokens::UniqueValueToken;

mod cohort;
#[cfg(verus_keep_ghost)]
pub(super) use cohort::EpochDeparture;
#[cfg(verus_keep_ghost)]
pub(super) use cohort::census;
mod selector;

#[cfg(verus_keep_ghost)]
use cohort::verus::{chain_at_pair, cohort_record_history, cohort_valid, observed_message};

#[cfg(verus_keep_ghost)]
use super::trusted::slot_actors::{
    GateCursor, GateGrant, InitialHeadActors, SlotActorCatalog, TransferCounts, head_actor_storage,
    records_order, registered_roster,
};

verus! {

broadcast use group_view_history;

type BankIds = (InstanceId, InstanceId);
type Key = (CellId, nat, u32, BankIds, InstanceId, LinkDirectory, InstanceId, CellId, nat, EpochRegistration, (InstanceId, Map<nat, MetadataKey>), InstanceId, InstanceId, InstanceId, InstanceId, Map<nat, MetadataKey>, (InstanceId, nat, InstanceId, Option<InstanceId>));
type BankModels = (GateModel::Instance, GateModel::Instance);
type BankHistory = (Option<Published>, Option<Published>);
type Recent = (BankHistory, BankHistory);
type Design = (Option<Activation>, Recent);
type TaggedState = (AtomicPointsTo<u64>, ((Design, StampLog::ledger), ChainStorage::state));
type CohortHeld = ((RootChainStorage::state, StampLog::cohort_started), CohortRoots::state);
type CohortState = (AtomicPointsTo<u64>, CohortHeld);
type Contents = ((TaggedState, CohortState), HeldActors);
type Inv = ObjectiveInvariant<Key, Contents, TagPred>;

pub(super) open spec fn cohort_encoding(capacity: u32) -> Encoding {
    Encoding { capacity }
}

pub(super) struct TaggedHead {
    atomic: PAtomicWeakU64,
    cohort: PAtomicWeakU64,
    #[allow(dead_code, reason = "points-to ownership is used only in proofs")]
    invariant: Tracked<Inv>,
    #[allow(dead_code, reason = "bank state machines are used only in proofs")]
    models: Tracked<BankModels>,
    #[allow(dead_code, reason = "physical head stamps are recorded only in proofs")]
    stamp_log: Tracked<StampLog::Instance>,
    #[allow(dead_code, reason = "only proofs move the stored link permissions")]
    chain_storage: Tracked<ChainStorage::Instance>,
    #[allow(dead_code, reason = "only proofs track cohort root publication rights")]
    record_roots: Tracked<CohortRoots::Instance>,
    #[allow(dead_code, reason = "only proofs move the rooted chain")]
    rooted_chain: Tracked<RootChainStorage::Instance>,
}

spec fn published_generation(published: Option<Published>) -> Option<nat> {
    if published.is_some() { Some(published.unwrap().element()) } else { None }
}

spec fn generations(recent: Recent) -> Generations {
    (
        (published_generation(recent.0.0), published_generation(recent.0.1)),
        (published_generation(recent.1.0), published_generation(recent.1.1)),
    )
}

spec fn known_bank(history: BankHistory, id: InstanceId) -> bool {
    &&& history.0.is_some() ==> history.0.unwrap().instance_id() == id
    &&& history.1.is_some() ==> history.0.is_some() && history.1.unwrap().instance_id() == id
        && history.1.unwrap().element() < history.0.unwrap().element()
}

spec fn linked_publications(directory: LinkDirectory, log: TagHistory) -> bool {
    forall|time: nat| #[trigger] log.marks.dom().contains(time) ==>
        publication_in(directory, log.marks[time].word as u32, log.marks[time].successor)
}

proof fn register_top(
    directory: LinkDirectory, previous: TagHistory, at: nat, mark: HeadMark, publish: bool,
)
    requires
        linked_publications(directory, previous),
        publication_in(directory, mark.word as u32, mark.successor),
    ensures linked_publications(directory, tags::append(previous, at, mark, publish)),
{
    let log = tags::append(previous, at, mark, publish);
    assert forall|time: nat| #[trigger] log.marks.dom().contains(time) implies
        publication_in(directory, log.marks[time].word as u32, log.marks[time].successor) by {
        if time != at {
            assert(previous.marks.dom().contains(time));
        }
    }
}

/// Freezing spends the second unit of a positive transfer in advance.
/// Reopening spends it by dropping the frozen flag. A handoff to the
/// permanent cohort needs at most one more selector change.
spec fn charged_mark(mark: HeadMark, transfers: nat) -> bool {
    turns::rank(mark) + (if tag(mark.word) == FROZEN { 1nat } else { 0nat })
        <= 2 * transfers + (if tag(mark.word) == COHORT { 1nat } else { 0nat })
}

proof fn transfer_mark(prior: HeadMark, mark: HeadMark, before: nat, after: nat)
    requires
        charged_mark(prior, before), turns::rank(mark) == turns::rank(prior) + 1,
        tag(prior.word) != COHORT, before <= after,
        tag(prior.word) == FROZEN ==> tag(mark.word) != FROZEN,
        before == after ==> tag(prior.word) == FROZEN || tag(mark.word) == COHORT,
    ensures charged_mark(mark, after),
{}

/// Count value changes. A zero RMW still appends a timestamp but
/// spends none of the allowance for changing the head.
spec fn cohort_changes(first: nat, point: AtomicPointsTo<u64>) -> nat {
    selectors::changes(point.hist(), first, last_of(point, first)).len()
}

/// The activated chain contributes at most capacity slots. Admissions
/// spend an available actor without fixing a physical tip. A later
/// physical removal consumes one chain element and clearing consumes
/// the closed root. Either step can be performed after a pause.
spec fn charged_cohort(key: Key, state: CohortState, transfers: nat) -> bool {
    let (point, ((stored, started), records)) = state;
    let changes = cohort_changes(key.8, point);
    &&& started.value().is_none() ==> changes == 0
    &&& started.value().is_some() ==> changes + stored.value().unwrap().order().len()
        + (if records.value().closure.is_some() { 1nat } else { 0nat })
        <= key.2 as nat + 1 + 2 * transfers
}

struct TagPred;

impl InvariantPredicate<Key, Contents> for TagPred {
    closed spec fn inv(key: Key, contents: Contents) -> bool {
        let (((pt, (((permit, recent), ledger), stored)), cohort), held_actors) = contents;
        let actors = held_actors.1.roster().unwrap();
        let history = pt.hist();
        let last = last_of(pt, key.1);
        &&& pt.loc() == key.0
        &&& contiguous(history, key.1, last)
        &&& selectors::physical(history, key.1, last)
        &&& selectors::issued(ledger.value(), key.0)
        &&& turns::ranked(ledger.value(), history, key.1, last)
        &&& charged_mark(ledger.value().marks[last], actors.2.value().transfers)
        &&& tags::covers_updates(history, history.thread_view(last))
        &&& ledger.instance_id() == key.4
        &&& stored.instance_id() == key.6
        &&& cohort_valid(key, cohort)
        &&& charged_cohort(key, cohort, actors.2.value().transfers)
        &&& held_actors.0.id() == key.16.2 && held_actors.1.instance_id() == key.16.2
        &&& held_actors.1.roster().is_some()
        &&& held_actors.1.closing_at(cohort.0, cohort_encoding(key.2), last_of(cohort.0, key.8))
        &&& held_actors.1.covers(key.13, key.16.1,
            if stored.value().is_some() { None } else { cohort.1.1.value().root }, cohort.1.1.value().publication())
        &&& actors.0.id() == key.16.0 && actors.0.capacity() == key.2
        &&& registered_roster(actors.0, key.16.1, key.4, actors.1, actors.2)
        &&& records_order(actors, key.16.1, if stored.value().is_some() { stored.value().unwrap().order }
            else { cohort.1.0.0.value().unwrap().available_order() })
        &&& actors.1.dom().len() == if stored.value().is_some() { stored.value().unwrap().order.len() }
            else { cohort.1.0.0.value().unwrap().unreserved() }
        &&& stored.value().is_some() == cohort.1.0.1.value().is_none()
        &&& cohort.1.0.1.value().is_some() ==> tag(history.value(last)) == COHORT
        &&& tag(history.value(last)) == COHORT ==> {
            let mark = ledger.value().marks[last];
            &&& mark.cohort_view.is_some()
            &&& history.contains_timestamp(mark.revision)
            &&& ledger.value().marks[mark.revision] == mark
            &&& pt.get_timestamp(mark.cohort_view.unwrap()).is_some()
            &&& pt.get_timestamp(mark.cohort_view.unwrap()).unwrap() >= mark.revision
        }
        &&& cohort.1.1.value().inline_tip.is_some() ==> {
            let mark = ledger.value().marks[last];
            &&& tag(mark.word) == COHORT
            &&& cohort.1.1.value().inline_tip == Some((mark.word as u32, mark.successor))
        }
        &&& tags::valid(ledger.value(), history, last, generations(recent))
        &&& linked_publications(key.5, ledger.value())
        &&& stored.value().is_some() ==> {
            let chain = stored.value().unwrap();
            &&& chain.valid(key.5, history.thread_view(last))
            &&& chain.attached(key.16.3, key.16.1, history.thread_view(last))
            &&& top(chain.order) == history.value(last) as u32
            &&& chain.top_publication() == ledger.value().marks[last].successor
            &&& tag(history.value(last)) == COHORT ==> {
                let frozen_view = ledger.value().marks[last].cohort_view;
                frozen_view.is_some()
                    && chain.valid(key.5, frozen_view.unwrap())
                    && chain.attached(key.16.3, key.16.1, frozen_view.unwrap())
            }
        }
        &&& known_bank(recent.0, key.3.0)
        &&& known_bank(recent.1, key.3.1)
        &&& tag(history.value(last)) < FROZEN ==> {
            let current = history.value(last);
            let published = if tag(current) & 1 == 0 { recent.0.0 } else { recent.1.0 };
            &&& permit.is_some()
            &&& permit.unwrap().instance_id() == bank_of(key.3, current)
            &&& published.is_some()
            &&& permit.unwrap().value() == (published.unwrap().element(), true, ledger.value().marks[last].opening)
            &&& ledger.value().marks[last].generation == Some(permit.unwrap().value().0)
        }
        &&& tag(history.value(last)) == FROZEN ==> permit.is_none()
        &&& forall|at: nat| #[trigger] history.contains_timestamp(at) ==>
            in_range(history.value(at), key.2)
    }
}

pub(super) open spec fn tag(word: u64) -> u32 {
    (word >> 32) as u32
}

pub(super) open spec fn bank_of(ids: BankIds, word: u64) -> InstanceId {
    if tag(word) & 1 == 0 { ids.0 } else { ids.1 }
}

pub(super) open spec fn same_bank(word: u64, updated: u64) -> bool {
    tag(word) & 1 == tag(updated) & 1
}

pub(super) open spec fn valid_step(ids: BankIds, old: u64, new: u64, input: Option<Activation>) -> bool {
    if tag(old) == FROZEN {
        &&& old as u32 == new as u32
        &&& if tag(new) == COHORT {
            input.is_none()
        } else {
            tag(new) < 2 && input.is_some()
                && input.unwrap().instance_id() == bank_of(ids, new)
                && !input.unwrap().value().1
        }
    } else {
        &&& tag(old) < FROZEN
        &&& input.is_none()
        &&& if tag(new) == COHORT {
            old as u32 == new as u32
        } else if tag(new) == FROZEN {
            tag(old) >= FROZEN - 2
        } else {
            tag(old) < FROZEN - 2
                && tag(new) == (tag(old) + 2) as u32
                && same_bank(old, new)
        }
    }
}

pub(super) open spec fn in_range(word: u64, capacity: u32) -> bool {
    (word as u32) < capacity || word as u32 == END
}

proof fn project_suffix(
    order: Seq<u32>, shape: OwnedChain, view: ThreadView, head: nat,
    tracked owners: &Map<nat, LinkOwner>, tracked attachment: &slot_attachment::Instance,
    tracked live: &slot_attachment::attached,
)
    requires
        *owners == shape.owners, shape.order.no_duplicates(),
        forall|at: int| 0 <= at < shape.order.len() ==> (#[trigger] shape.order[at]) < END,
        shape.attached(Some(attachment.id()), head, view),
        forall|slot: nat| #[trigger] owners.dom().contains(slot) <==> slot < END && shape.order.contains(slot as u32),
        live.instance_id() == attachment.id(),
        order.len() <= shape.order.len(),
        order == shape.order.skip(shape.order.len() - order.len()),
    ensures
        order.no_duplicates(),
        forall|i: int| 0 <= i < order.len() ==> {
            let slot = (#[trigger] order[i]) as nat;
            &&& live.value().dom().contains(slot)
            &&& live.value()[slot].1 == head
        },
{
    let offset = shape.order.len() - order.len();
    assert forall|i: int, j: int| 0 <= i < order.len() && 0 <= j < order.len() && i != j implies
        #[trigger] order[i] != #[trigger] order[j] by {
        assert(order[i] == shape.order[i + offset]);
        assert(order[j] == shape.order[j + offset]);
    }
    if !(forall|i: int| 0 <= i < order.len() ==> {
        let slot = (#[trigger] order[i]) as nat;
        &&& live.value().dom().contains(slot)
        &&& live.value()[slot].1 == head
    }) {
        let i = choose|i: int| 0 <= i < order.len() && {
            let slot = (#[trigger] order[i]) as nat;
            !live.value().dom().contains(slot) || live.value()[slot].1 != head
        };
        let slot = order[i] as nat;
        assert(order[i] == shape.order[i + offset]);
        assert(shape.order.contains(order[i]));
        assert(slot < END && owners.dom().contains(slot));
        assert(shape.owners[slot].attached_to(Some(attachment.id()), slot, head, view));
        let tracked ticket = owners.tracked_borrow(slot).payload.tracked_borrow();
        attachment.identify(slot, ticket.value(), live, ticket);
        assert(false);
    }
}

proof fn exclude_removed(
    directory: LinkDirectory, order: Seq<u32>, shape: OwnedChain, view: ThreadView,
    tracked owners: &Map<nat, LinkOwner>, slot: u32, tracked held: Option<LinkOwner>, returned: ThreadView,
) -> (tracked out: Option<LinkOwner>)
    requires
        *owners == shape.owners, shape.valid(directory, view),
        order.len() <= shape.order.len(),
        order == shape.order.skip(shape.order.len() - order.len()),
        held.is_some() ==> owns_write(directory, slot as nat, held.unwrap(), returned),
    ensures
        out == held, held.is_some() ==> !order.contains(slot),
        order.no_duplicates(),
        forall|i: int| 0 <= i < order.len() ==> directory.dom().contains((#[trigger] order[i]) as nat),
{
    let offset = shape.order.len() - order.len();
    assert forall|i: int, j: int| 0 <= i < order.len() && 0 <= j < order.len() && i != j implies
        #[trigger] order[i] != #[trigger] order[j] by {
        assert(order[i] == shape.order[i + offset]);
        assert(order[j] == shape.order[j + offset]);
    }
    assert forall|i: int| 0 <= i < order.len() implies directory.dom().contains((#[trigger] order[i]) as nat) by {
        assert(order[i] == shape.order[i + offset]);
    }
    if held.is_some() && order.contains(slot) {
        let tracked mut owner = held.tracked_unwrap();
        let i = choose|i: int| 0 <= i < order.len() && order[i] == slot;
        assert(shape.order[i + shape.order.len() - order.len()] == slot);
        assert(shape.order.contains(slot));
        assert(owners.dom().contains(slot as nat));
        let tracked other = owners.tracked_borrow(slot as nat);
        assert(owns_write(directory, slot as nat, *other, view));
        assert(owner.write.instance_id() == other.write.instance_id());
        owner.write.unique(&other.write);
        assert(false);
        return Some(owner);
    }
    held
}

impl TaggedHead {
    /// Check the available suffix against the link held after the physical removal.
    /// A concurrent edit can change this suffix after the count reservation.
    pub(super) proof fn inspect_removed(
        tracked &self, tracked access: &mut RosterAccess, slot: u32,
        tracked held: Option<LinkOwner>, returned: ThreadView, tracked credit: OpenInvariantCredit,
    ) -> (tracked out: Option<LinkOwner>)
        requires
            self.wf(), old(access).valid(), old(access).scoped() || old(access).private(),
            old(access).id() == self.actor_registration().0,
            held.is_some() ==> owns_write(self.directory(), slot as nat, held.unwrap(), returned),
        ensures
            out == held,
            old(access).private() ==> {
                let order = old(access).order(self.actor_registration().1);
                &&& *final(access) == *old(access)
                &&& order.no_duplicates()
                &&& forall|i: int| 0 <= i < order.len() ==> self.directory().dom().contains((#[trigger] order[i]) as nat)
                &&& held.is_some() ==> !order.contains(slot)
            },
            old(access).same_mode(*final(access)), old(access).changes() == final(access).changes(),
            old(access).scoped() ==> ({
                let checked = final(access).observation().checked;
                let seen = old(access).observation();
                &&& seen.revision <= checked
                &&& final(access).observation() == (OrderObservation { checked, ..seen })
                &&& held.is_some() && seen.revision == checked ==> !seen.orders[self.actor_registration().1].contains(slot)
            }),
        opens_invariants [self.namespace()]
    {
        let key = self.invariant@.constant();
        let head = key.16.1;
        let tracked restored;
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().inner() => contents => {
            let tracked ((tagged, cohort), (storage, stored)) = contents;
            let tracked actors = storage.read(&stored);
            let order = actors.3.value();
            if access.scoped() {
                access.inspect_order(head, &actors.3);
            } else {
                access.observe_order(head, &actors.3);
            }
            let tracked (point, (ledger, mut links)) = tagged;
            let tracked (root, ((mut rooted, started), records)) = cohort;
            if links.value().is_some() {
                let ghost chain = links.value().unwrap();
                let view = point.hist().thread_view(last_of(point, key.1));
                let tracked owners = self.chain_storage.borrow().take(chain, &mut links);
                assert(chain.order.skip(0) =~= order);
                restored = exclude_removed(key.5, order, chain, view, &owners, slot, held, returned);
                self.chain_storage.borrow().put(chain, &mut links, owners);
            } else if order.len() > 0 {
                let ghost shape = rooted.value().unwrap();
                let view = root.hist().thread_view(last_of(root, key.8));
                let word = root.hist().value(last_of(root, key.8));
                let encoding = cohort_encoding(key.2);
                assert(word != UNINITIALIZED);
                let pair = choose|p: (u32, usize)| encoding.valid(p.0, p.1)
                    && #[trigger] encoding.word(p.0, p.1) == word && chain_at_pair(key, shape, records.value(), p, view);
                assert(shape.active.is_some());
                let tracked current = self.rooted_chain.borrow().take(shape, &mut rooted);
                let tracked chain = &current.active.tracked_borrow().chain;
                restored = exclude_removed(key.5, order, *chain, view, &chain.owners, slot, held, returned);
                self.rooted_chain.borrow().put(shape, &mut rooted, current);
            } else {
                restored = held;
            }
            contents = (((point, (ledger, links)), (root, ((rooted, started), records))), (storage, stored));
        });
        restored
    }
}

impl TaggedHead {
    pub(super) proof fn project_order(
        tracked &self, tracked access: &RosterAccess, tracked attachment: &slot_attachment::Instance,
        tracked live: &slot_attachment::attached, tracked credit: OpenInvariantCredit,
    )
        requires
            self.wf(), access.valid(), access.private(), access.id() == self.actor_registration().0,
            self.attachment() == Some(attachment.id()), live.instance_id() == attachment.id(),
        ensures
            ({
                let head = self.actor_registration().1;
                let order = access.order(head);
                &&& order.no_duplicates()
                &&& order.len() == access.count(head)
                &&& forall|i: int| 0 <= i < order.len() ==> {
                    let slot = (#[trigger] order[i]) as nat;
                    &&& live.value().dom().contains(slot)
                    &&& live.value()[slot].1 == head
                }
            }),
        opens_invariants [self.namespace()]
    {
        let key = self.invariant@.constant();
        let head = key.16.1;
        let order = access.order(head);
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().inner() => contents => {
            let tracked ((tagged, cohort), (storage, stored)) = contents;
            let tracked actors = storage.read(&stored);
            access.observe_order(head, &actors.3);
            access.observe_count(head, &actors.2);
            let tracked (point, (ledger, mut links)) = tagged;
            let tracked (root, ((mut rooted, started), records)) = cohort;
            if links.value().is_some() {
                let ghost chain = links.value().unwrap();
                let view = point.hist().thread_view(last_of(point, key.1));
                let tracked owners = self.chain_storage.borrow().take(chain, &mut links);
                assert(chain.order.skip(0) =~= order);
                project_suffix(order, chain, view, head, &owners, attachment, live);
                self.chain_storage.borrow().put(chain, &mut links, owners);
            } else if order.len() > 0 {
                let ghost shape = rooted.value().unwrap();
                let view = root.hist().thread_view(last_of(root, key.8));
                let word = root.hist().value(last_of(root, key.8));
                let encoding = cohort_encoding(key.2);
                assert(word != UNINITIALIZED);
                let pair = choose|p: (u32, usize)| encoding.valid(p.0, p.1)
                    && #[trigger] encoding.word(p.0, p.1) == word && chain_at_pair(key, shape, records.value(), p, view);
                assert(shape.active.is_some());
                let tracked current = self.rooted_chain.borrow().take(shape, &mut rooted);
                let tracked chain = &current.active.tracked_borrow().chain;
                project_suffix(order, *chain, view, head, &chain.owners, attachment, live);
                self.rooted_chain.borrow().put(shape, &mut rooted, current);
            }
            contents = (((point, (ledger, links)), (root, ((rooted, started), records))), (storage, stored));
        });
    }
}

impl TaggedHead {
    /// The current head pays for the visit even if its caller has
    /// observed only a stale selector or has no later response.
    pub(super) proof fn passage(
        tracked &self, tracked mark: &MarkObservation, tracked prior: GateCursor,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked result: (GateCursor, GateGrant, SlotActorCatalog, Ghost<TransferCounts>))
        requires
            self.wf(), mark.instance_id() == self.history_id(),
            prior.instance_id() == self.actor_registration().0, prior.value() <= turns::rank(mark.element().1),
        ensures
            result.0.instance_id() == prior.instance_id(), result.0.key() == prior.key(),
            result.0.value() == prior.value() + 1,
            result.1.instance_id() == prior.instance_id(), result.1.count() == 2,
            result.2.id() == prior.instance_id(), result.2.capacity() == self.capacity(),
            result.3@.bounded(), result.0.value() <= turns::rank(mark.element().1) + 1,
            turns::rank(mark.element().1) <= 4 * (self.capacity() as nat + result.3@.entered) + 1,
        opens_invariants [self.namespace()]
    {
        let key = self.invariant@.constant();
        let tracked result;
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().inner() => contents => {
            let tracked (((point, (((_, _), ledger), _)), _), (storage, stored)) = &contents;
            let tracked actors = storage.read(stored);
            let (at, seen) = mark.element();
            self.stamp_log.borrow().observed(at, seen, ledger, mark);
            let tracked reading = actors.0.at_retry(&actors.2);
            let last = last_of(*point, key.1);
            reveal(turns::ranked);
            assert(point.hist().contains_timestamp(at));
            assert(ledger.value().marks.dom().contains(last));
            assert(turns::follows(seen, ledger.value().marks[last]));
            assert(turns::rank(seen) <= 2 * actors.2.value().transfers + 1);
            let tracked (Tracked(next), Tracked(grant)) =
                actors.0.passage(prior.key(), prior.value(), reading.element(), &reading, prior);
            result = (next, grant, actors.0.clone(), Ghost(reading.totals(actors.0)));
            result.3@.rank(self.capacity(), result.0.value());
        });
        result
    }

    pub(super) proof fn progress(
        tracked &self, tracked mark: &MarkObservation, retries: (nat, nat, nat),
        tracked active: &super::dispatch::progress::InvocationRight,
        tracked credit: OpenInvariantCredit,
    ) -> (sample: HeadChanges)
        requires
            self.wf(), mark.instance_id() == self.history_id(),
            retries.2 == turns::rank(mark.element().1), retries.0 + retries.1 <= retries.2, retries.2 > 0,
            active.instance_id() == self.actor_registration().0, active.value().result.is_none(),
        ensures
            sample.selector.loc() == self.loc(), sample.root.loc() == self.cohort_loc(),
            (sample.catalog, sample.ordinal) == self.actor_registration(),
            sample.charged(self.capacity() as nat), sample.invocation == active.key(),
            sample.retries == retries,
        opens_invariants [self.namespace()]
    {
        let key = self.invariant@.constant();
        let result;
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().inner() => contents => {
            let tracked (((point, (((_, _), ledger), _)), (root, _)), (storage, stored)) = &contents;
            let tracked actors = storage.read(stored);
            let (at, seen) = mark.element();
            self.stamp_log.borrow().observed(at, seen, ledger, mark);
            let counts = actors.0.at_head(&actors.2, active);
            let last = last_of(*point, key.1);
            reveal(turns::ranked);
            assert(point.hist().contains_timestamp(at));
            assert(ledger.value().marks.dom().contains(last));
            assert(turns::follows(seen, ledger.value().marks[last]));
            result = HeadChanges {
                selector: *point, first: key.1, root: *root, initial: key.8,
                catalog: actors.0.id(), ordinal: actors.2.key(),
                transfers: actors.2.value().transfers, retries, invocation: active.key(), calls: counts,
            };
            assert(result.edits() == turns::rank(ledger.value().marks[last]));
            assert(result.charged(key.2 as nat));
        });
        result
    }

    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.atomic.loc()
        &&& self.invariant@.constant().3 == (self.models@.0.id(), self.models@.1.id())
        &&& self.invariant@.constant().4 == self.stamp_log@.id()
        &&& self.invariant@.constant().6 == self.chain_storage@.id()
        &&& self.invariant@.constant().7 == self.cohort.loc()
        &&& self.invariant@.constant().11 == self.record_roots@.id()
        &&& self.record_roots@.head_tag() == (self.invariant@.constant().16.3, self.invariant@.constant().16.1)
        &&& self.invariant@.constant().12 == self.rooted_chain@.id()
        &&& cohort_encoding(self.capacity()).wf()
    }

    pub(super) closed spec fn attachment(&self) -> Option<InstanceId> {
        self.invariant@.constant().16.3
    }

    pub(super) closed spec fn backing_id(&self) -> InstanceId {
        self.invariant@.constant().13
    }

    pub(super) closed spec fn registered_epochs(&self) -> Map<nat, MetadataKey> {
        self.invariant@.constant().15
    }

    pub(super) closed spec fn debt_id(&self) -> InstanceId {
        self.invariant@.constant().14
    }

    pub(super) closed spec fn capacity(&self) -> u32 {
        self.invariant@.constant().2
    }

    pub(super) closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub(super) closed spec fn banks(&self) -> BankIds {
        self.invariant@.constant().3
    }

    pub(super) closed spec fn history_id(&self) -> InstanceId {
        self.stamp_log@.id()
    }

    pub(super) closed spec fn initial_chain(&self) -> OwnedChain {
        self.chain_storage@.initial()
    }

    pub(super) closed spec fn directory(&self) -> LinkDirectory {
        self.invariant@.constant().5
    }

    pub(super) closed spec fn inline_registration(&self) -> EpochRegistration { self.invariant@.constant().9 }

    pub(super) closed spec fn record_log_id(&self) -> InstanceId { self.record_roots@.id() }

    pub(super) closed spec fn record_registry(&self) -> InstanceId { self.invariant@.constant().10.0 }

    pub(super) closed spec fn registered_records(&self) -> Map<nat, MetadataKey> { self.invariant@.constant().10.1 }

    pub(super) closed spec fn cohort_loc(&self) -> CellId {
        self.cohort.loc()
    }

    pub(super) closed spec fn actor_registration(&self) -> (InstanceId, nat) {
        let key = self.invariant@.constant().16;
        (key.0, key.1)
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub(super) open spec fn observes(&self, word: u64, stamp: MarkObservation, view: ThreadView) -> bool {
        &&& stamp.instance_id() == self.history_id()
        &&& stamp.element().1.word == word
        &&& selectors::authentic(stamp.element().1, self.loc())
        &&& stamp.element().1.carries_links(view)
        &&& stamp.element().1.cohort_view.is_some() == (tag(word) == COHORT)
        &&& publication_in(self.directory(), word as u32, stamp.element().1.successor)
    }

    pub(super) open spec fn valid_dependency(&self, expected: u64, dependency: DependentRead<'_>) -> bool {
        &&& tag(expected) < FROZEN
        &&& dependency.lease.instance_id() == bank_of(self.banks(), expected)
        &&& dependency.observation.instance_id() == self.history_id()
        &&& dependency.observation.element().1.word == expected
        &&& dependency.observation.element().1.generation == Some(dependency.lease.element().0)
    }

    pub(super) open spec fn valid_guard(&self, guard: ReadGuard<'_>, before: ThreadView) -> bool {
        let retirement = *guard.retired;
        &&& guard.bank < 2
        &&& guard.lease.instance_id() == if guard.bank == 0 { self.banks().0 } else { self.banks().1 }
        &&& retirement.is_some() == guard.lease.element().1.is_some()
        &&& retirement.is_some() ==> {
            let seal = retirement.unwrap();
            &&& seal.matches_head((self.loc(), self.history_id(), guard.bank))
            &&& Some(seal.mark().retirement.unwrap().1) == guard.lease.element().1
            &&& seal.seen(before)
        }
    }
}

} // verus!

#[verus_verify]
impl TaggedHead {
    #[verus_spec(atomic =>
        with Ghost(capacity): Ghost<u32>, Ghost(directory): Ghost<LinkDirectory>,
            Tracked(chain): Tracked<OwnedChain>, Tracked(initial): Tracked<ViewSeen> -> init: Tracked<(HeadInit, ViewSeen)>
        requires
            slot < capacity || slot == END,
            cohort_encoding(capacity).wf(),
            chain.valid(directory, initial@),
            top(chain.order) == slot,
        ensures
            init@.0.matches(atomic, capacity), init@.0.directory == directory,
            init@.0.chain == chain, init@.1@.contains(initial@),
            init@.0.point.hist().thread_view(init@.0.time) == init@.1@,
    )]
    pub(super) fn start(slot: u32) -> (PAtomicWeakU64, PAtomicWeakU64) {
        proof_decl! { let tracked init; }
        let atomic = verus_exec_expr! {{
            let word = cursor(slot, 0);
            let (atomic, Tracked(pt), Tracked(view), Ghost(time)) =
                PAtomicWeakU64::new_incl(word, Tracked(initial));
            let (cohort, Tracked(cohort_point), _, Ghost(cohort_first)) = PAtomicWeakU64::new(UNINITIALIZED);
            let ghost successor = chain.top_publication();
            proof {
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    <==> at == time by {}
                assert(pt.hist().dom() =~= set![time]);
                assert(pt.hist().get(time) == Some((word, view@)));
                chain.preserve_view(directory, initial@, view@);
                chain.publish_top(directory, view@);
                tags::initialize(pt.hist(), time, word, view@, successor);
            }
            let tracked (Tracked(log), Tracked(ledger), _, Tracked(cohort_started), _) =
                StampLog::Instance::new(tags::initial(word, time, successor));
            proof { init = (HeadInit { point: pt, log, ledger, chain, directory, time, word, cohort_point, cohort_first, cohort_started }, view); }
            (atomic, cohort)
        }};
        proof_with! { |= Tracked(init) }
        atomic
    }

    #[verus_spec(head =>
        with Ghost(registry): Ghost<(InstanceId, Map<nat, MetadataKey>)>, Ghost(ns): Ghost<int>, Ghost(capacity): Ghost<u32>,
            Ghost(inline): Ghost<EpochRegistration>, Ghost(backing): Ghost<InstanceId>, Ghost(debt): Ghost<InstanceId>, Ghost(epochs): Ghost<Map<nat, MetadataKey>>, Tracked(pending): Tracked<PendingEpoch>, Tracked(init): Tracked<HeadInit>,
            Tracked(models): Tracked<BankModels>, Tracked(activation): Tracked<Activation>,
            Ghost(actor_catalog): Ghost<InstanceId>, Ghost(ordinal): Ghost<nat>, Tracked(actors): Tracked<InitialHeadActors>,
            Ghost(attachment): Ghost<Option<InstanceId>>
        requires
            init.matches(atomic, capacity),
            init.chain.attached(attachment, ordinal, init.point.hist().thread_view(init.time)),
            actors.bound(actor_catalog, ordinal, init.identity(), init.chain.order.len()), actors.capacity() == capacity,
            actors.order() == init.chain.order,
            forall|slot: nat| #[trigger] init.directory.dom().contains(slot) ==> slot < capacity,
            inline.registered(pending), pristine(pending), inline.identity.birth.is_none(), pending.covered(backing),
            inline.domain == (init.directory, capacity),
            cohort_encoding(capacity).wf(),
            activation.instance_id() == models.0.id(),
            activation.value() == (0nat, false, None),
        ensures
            head.wf(), head.record_registry() == registry.0, head.registered_records() == registry.1,
            head.capacity() == capacity, head.backing_id() == backing, head.debt_id() == debt,
            head.registered_epochs() == epochs,
            head.namespace() == ns,
            head.banks() == (models.0.id(), models.1.id()),
            head.history_id() == init.identity(),
            head.loc() == atomic.0.loc(),
            head.directory() == init.directory,
            head.initial_chain() == init.chain, head.inline_registration() == inline,
            head.actor_registration() == (actor_catalog, ordinal),
            head.attachment() == attachment,
    )]
    pub(super) fn finish(atomic: (PAtomicWeakU64, PAtomicWeakU64)) -> Self {
        verus_exec_expr! {{
            let (atomic, cohort) = atomic;
            let tracked HeadInit { point: pt, log: stamp_log, ledger, chain, directory, time, word, cohort_point, cohort_first, cohort_started } = init;
            let ghost banks = (models.0.id(), models.1.id());
            proof {
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    <==> time <= at <= time by {}
                last_is_unique(pt, time, time);
                tags::first_update(pt.hist(), time);
                selectors::initial(pt.hist(), time);
                selectors::start(ledger.value(), pt.loc(), time);
                turns::initial(ledger.value(), pt.hist(), time);
                assert(contiguous(cohort_point.hist(), cohort_first, cohort_first));
                last_is_unique(cohort_point, cohort_first, cohort_first);
                assert(selectors::changes(cohort_point.hist(), cohort_first, cohort_first) =~= Set::empty());
                chain.publish_top(directory, pt.hist().thread_view(time));
                assert forall|at: nat| #[trigger] ledger.value().marks.dom().contains(at) implies
                    publication_in(directory, ledger.value().marks[at].word as u32, ledger.value().marks[at].successor) by {
                    assert(pt.hist().contains_timestamp(at));
                    assert(at == time);
                }
                let initial_tag = tag(word);
                assert(initial_tag & 1 == 0) by (bit_vector) requires initial_tag == 0,;
                assert(bank_of(banks, word) == banks.0);
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    implies in_range(pt.hist().value(at), capacity) by {
                    assert(at == time);
                }
            }
            let tracked (Tracked(active), Tracked(published)) = models.0.publish(0, None, activation);
            let tracked (Tracked(chain_storage), Tracked(stored)) = ChainStorage::Instance::initialize(chain, chain.owners);
            let tracked pending_root = RootChain { dormant: Some(pending), active: None, detached: None };
            let tracked (Tracked(rooted_chain), Tracked(cohort_held)) = RootChainStorage::Instance::initialize(pending_root, Some(pending_root));
            let tracked (Tracked(record_roots), Tracked(mut records), _, _) = CohortRoots::Instance::start(backing, debt, cohort.loc(), (attachment, ordinal), Map::tracked_empty(), None, Map::tracked_empty(), Map::tracked_empty());
            proof {
                let view = cohort_point.hist().thread_view(cohort_first);
                let tracked _first = record_roots.write_message(cohort_first, UNINITIALIZED, view, &mut records);
                records.value().begin(cohort_encoding(capacity), registry.0, view);
                assert(cohort_point.hist().dom() =~= set![cohort_first]) by {
                    assert forall|at: nat| #[trigger] cohort_point.hist().dom().contains(at)
                        <==> set![cohort_first].contains(at) by {
                        assert(cohort_point.hist().contains_timestamp(at) <==> at == cohort_first);
                    }
                }
                assert(records.value().messages.dom() =~= set![cohort_first]);
                assert forall|at: nat| #[trigger] cohort_point.hist().contains_timestamp(at)
                    implies observed_message(records.value(), cohort_point, at) by {
                    assert(at == cohort_first);
                }
                assert(cohort_record_history(cohort_point, records.value(), cohort_first, inline));
            }
            let tracked (roster, closure) = actors.into_state(actor_catalog, ordinal, stamp_log.id(), chain.order.len());
            let tracked (actor_custody, held_actors) = head_actor_storage::Instance::initialize(roster, closure);
            let tracked invariant = Inv::new(
                (atomic.loc(), time, capacity, banks, stamp_log.id(), directory, chain_storage.id(), cohort.loc(), cohort_first, inline, registry, record_roots.id(), rooted_chain.id(), backing, debt, epochs, (actor_catalog, ordinal, actor_custody.id(), attachment)),
                (((pt, (((Some(active), ((Some(published), None), (None, None))), ledger), stored)),
                    (cohort_point, ((cohort_held, cohort_started), records))), (actor_custody, held_actors)),
                ns,
            );
            Self {
                atomic,
                cohort,
                invariant: Tracked(invariant),
                models: Tracked(models),
                stamp_log: Tracked(stamp_log),
                chain_storage: Tracked(chain_storage),
                record_roots: Tracked(record_roots),
                rooted_chain: Tracked(rooted_chain),
            }
        }}
    }
}
