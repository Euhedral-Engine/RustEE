// verus: proven
//! Dense physical histories between exclusive epoch resets.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, UpdateData, group_view_history, store_insert_history,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

use super::super::epoch::Epoch;
use super::super::link::NextLink;
use super::super::word::{END, INIT};
use super::backings::{
    BackingPred, BackingState, MemberHandle, MemberId, ReleasedBacking, released_for,
};
use super::chain::{LinkDirectory, OwnedChain, owns_write, top};
use super::epoch_refs::{EpochIdentity, EpochLease};
use super::link_model::{ChainWalk, LinkOwner, SeenLink, describes_links, matches_publication};
use super::pending::{
    BackedDrain, DrainEntitlement, PendingBinding, PendingBindingData, PendingEpoch, PendingPop,
    PendingSeal, PendingSuffix,
};
use super::record_fields::FieldStamp;

euhedral_weak_memory::objective_tokens!(epoch_presence {
    Instance,
    current,
    published
});

verus! {
pub ghost struct EpochPresence {
    pub generation: nat,
    pub present: bool,
    pub active: Option<EpochSegments>,
}
}

tokenized_state_machine! {
    epoch_presence {
        fields {
            #[sharding(variable)]
            pub current: EpochPresence,
            #[sharding(storage_map)]
            pub segments: Map<nat, EpochSegments>,
            #[sharding(persistent_set)]
            pub published: Set<nat>,
        }

        #[invariant]
        pub fn tracks_generation(&self) -> bool {
            let at = self.current.generation;
            &&& self.published.contains(at) == self.current.present
            &&& self.current.active.is_some() ==> self.current.present
            &&& self.segments.get(at) == self.current.active
            &&& forall|earlier: nat| #[trigger] self.published.contains(earlier) ==> earlier <= at
            &&& forall|earlier: nat| #[trigger] self.segments.dom().contains(earlier) ==> earlier <= at
        }

        init! {
            initialize(generation: nat) {
                init current = EpochPresence { generation, present: false, active: None };
                init segments = Map::empty();
                init published = Set::empty();
            }
        }

        transition! {
            reset(generation: nat) {
                require(pre.current.generation < generation);
                require(!pre.current.present);
                update current = EpochPresence { generation, present: false, active: None };
            }
        }

        transition! {
            retire_empty(generation: nat, state: EpochSegments) {
                require(pre.current.generation < generation);
                require(pre.current.active == Some(state));
                require(state.empty_for_retirement());
                withdraw segments -= [pre.current.generation => state];
                update current = EpochPresence { generation, present: false, active: None };
            }
        }

        transition! {
            publish(state: EpochSegments) {
                require(!pre.current.present);
                let at = pre.current.generation;
                add published (union)= set {at};
                deposit segments += [at => state];
                update current = EpochPresence { generation: at, present: true, active: Some(state) };
            }
        }

        transition! {
            take(state: EpochSegments) {
                require(pre.current.active == Some(state));
                withdraw segments -= [pre.current.generation => state];
                update current = EpochPresence { active: None, ..pre.current };
            }
        }

        transition! {
            put(state: EpochSegments) {
                require(pre.current.present && pre.current.active.is_none());
                deposit segments += [pre.current.generation => state];
                update current = EpochPresence { active: Some(state), ..pre.current };
            }
        }

        property! {
            borrow_state(state: EpochSegments) {
                require(pre.current.active == Some(state));
                guard segments >= [pre.current.generation => state];
            }
        }

        property! {
            observed(generation: nat) {
                have published >= set {generation};
                assert(pre.current.generation == generation ==> pre.current.present);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, generation: nat) {}

        #[inductive(reset)]
        fn reset_inductive(pre: Self, post: Self, generation: nat) {}

        #[inductive(retire_empty)]
        fn retire_empty_inductive(pre: Self, post: Self, generation: nat, state: EpochSegments) {}

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, state: EpochSegments) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, state: EpochSegments) {}

        #[inductive(put)]
        fn put_inductive(pre: Self, post: Self, state: EpochSegments) {}
    }
}

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::pool::banked_lifo) type EpochFieldKey = (CellId, CellId, Loc, super::metadata::MetadataKey, InstanceId, InstanceId, bool);
type Points = (AtomicPointsTo<u64>, AtomicPointsTo<u32>);
type Presence = (epoch_presence::Instance, (epoch_presence::current, Option<epoch_presence::published>));
pub(in crate::pool::banked_lifo) type EpochFields = (Points, (GhostVarAuth<EpochReset>, Presence));

pub(in crate::pool::banked_lifo) tracked enum CursorUser<'a> {
    Pop(tracked &'a PendingPop),
    Drain(tracked &'a DrainEntitlement),
}

impl CursorUser<'_> {
    pub(in crate::pool::banked_lifo) open spec fn domain(self) -> (LinkDirectory, u32) {
        match self {
            Self::Pop(pop) => pop.domain(),
            Self::Drain(drain) => drain.domain(),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn permits(self, epoch: EpochIdentity, instance: Option<InstanceId>,
        domain: Option<(LinkDirectory, u32)>, mask: u64, order: Ordering,
    ) -> bool {
        &&& domain == Some(self.domain())
        &&& match self {
            Self::Pop(pop) => pop.epoch() == epoch && Some(pop.instance()) == instance
                && mask == 0 && order == Ordering::Acquire,
            Self::Drain(drain) => drain.epoch() == epoch && Some(drain.instance()) == instance
                && mask == (drain.cut() as u64) << 32 && drain.cut() > 0 && order == Ordering::AcqRel,
        }
    }
}

pub(in crate::pool::banked_lifo) tracked struct CursorObservation {
    pub(in crate::pool::banked_lifo) tracked present: epoch_presence::published,
    pub(in crate::pool::banked_lifo) tracked binding: PendingBinding,
    pub(in crate::pool::banked_lifo) tracked seal: Option<PendingSeal>,
    pub(in crate::pool::banked_lifo) tracked suffix: Option<PendingSuffix>,
    pub(in crate::pool::banked_lifo) ghost word: u64,
}

impl CursorObservation {
    pub(in crate::pool::banked_lifo) open spec fn ready(self, epoch: &Epoch, access: EpochAccess, view: ThreadView) -> bool {
        let reset = epoch.access_reset(access);
        let data = self.binding.value();
        let cut = (self.word >> 32) as u32;
        &&& self.present.instance_id() == epoch.presence_id()
        &&& self.present.element() == reset.cursor.last
        &&& self.binding.instance_id() == reset.pending.unwrap() && reset.pending.is_some()
        &&& data.identity == epoch.access_identity(access)
        &&& reset.domain == Some((data.directory, data.limit))
        &&& view.contains(data.origin)
        &&& (self.word as u32) < data.limit
        &&& cut > 0 ==> {
            &&& cut == data.cut && self.seal.is_some()
            &&& self.seal.unwrap().instance_id() == self.binding.instance_id()
            &&& self.suffix.is_some() ==> self.suffix.unwrap().instance_id() == self.binding.instance_id()
            &&& self.suffix.is_none() ==> self.word as u32 == self.seal.unwrap().value().1
        }
    }
}

pub ghost struct EpochReset {
    pub presence: InstanceId,
    pub cursor: FieldStamp<u64>,
    pub suffix: FieldStamp<u32>,
    pub cursor_fresh: bool,
    pub suffix_fresh: bool,
    pub pending: Option<InstanceId>,
    pub birth: Option<nat>,
    pub domain: Option<(LinkDirectory, u32)>,
}

impl EpochReset {
    pub open spec fn initialized(self) -> bool {
        &&& self.cursor.point.hist().get(self.cursor.last).is_some()
        &&& self.cursor.point.hist().value(self.cursor.last) == INIT as u64
        &&& self.suffix.point.hist().get(self.suffix.last).is_some()
        &&& self.suffix.point.hist().value(self.suffix.last) == INIT
    }

    pub open spec fn live(self) -> bool { !self.cursor_fresh && !self.suffix_fresh }

    pub open spec fn fresh(self) -> bool { self.cursor_fresh && self.suffix_fresh }

    pub open spec fn published(self, pending: InstanceId, birth: Option<nat>, domain: (LinkDirectory, u32)) -> Self {
        Self { cursor_fresh: false, suffix_fresh: false, pending: Some(pending), birth, domain: Some(domain), ..self }
    }

    pub(in crate::pool::banked_lifo) open spec fn seen(self, view: ThreadView) -> bool {
        self.cursor.seen(view) && self.suffix.seen(view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(self, prior: ThreadView, later: ThreadView)
        requires self.seen(prior), later.contains(prior),
        ensures self.seen(later),
    {
        self.cursor.forward(prior, later);
        self.suffix.forward(prior, later);
    }
}

pub type EpochWriter = GhostVar<EpochReset>;

pub(in crate::pool::banked_lifo) tracked enum EpochAccess<'a> {
    Permanent,
    Counted(tracked &'a EpochLease),
}

pub ghost struct EpochRegion {
    pub first: nat,
    pub last: nat,
}

impl EpochRegion {
    pub open spec fn covers<T>(self, history: AtomicHistory<T>) -> bool {
        &&& self.first <= self.last
        &&& history.is_max_timestamp(self.last)
        &&& forall|at: nat| self.first <= at <= self.last ==> #[trigger] history.contains_timestamp(at)
    }

    pub open spec fn seen<T>(self, point: AtomicPointsTo<T>, view: ThreadView) -> bool {
        &&& point.get_timestamp(view).is_some()
        &&& point.get_timestamp(view).unwrap() >= self.first
    }
}

pub closed spec fn epoch_last<T>(point: AtomicPointsTo<T>) -> nat {
    choose|at: nat| point.hist().is_max_timestamp(at)
}

proof fn last_matches<T>(point: AtomicPointsTo<T>, at: nat)
    requires point.hist().is_max_timestamp(at),
    ensures epoch_last(point) == at,
{
    reveal(epoch_last);
    let latest = epoch_last(point);
    assert(point.hist().is_max_timestamp(latest));
    assert(point.hist().contains_timestamp(latest));
    assert(point.hist().contains_timestamp(at));
}

pub proof fn start_epoch_word<T>(point: AtomicPointsTo<T>, at: nat, value: T, view: ThreadView)
    requires point.hist().is_singleton(at, (value, view)),
    ensures
        (EpochRegion { first: at, last: at }).covers(point.hist()),
        epoch_last(point) == at,
{
    assert forall|time: nat| #[trigger] point.hist().contains_timestamp(time) implies time == at by {}
    last_matches(point, at);
}

pub proof fn reset_epoch_word<T>(
    prior: AtomicPointsTo<T>, after: AtomicPointsTo<T>, previous: EpochRegion,
    value: T, written_at: nat, entered: ThreadView, message: ThreadView,
) -> (new: EpochRegion)
    requires
        previous.covers(prior.hist()), previous.seen(prior, entered),
        prior.get_timestamp(entered).unwrap() < written_at,
        store_insert_history(prior, after, value, written_at, message),
    ensures
        new.covers(after.hist()),
        new.first == written_at && new.last == written_at,
        new.last == epoch_last(after),
        after.hist().get(written_at) == Some((value, message)),
{
    assert(written_at > previous.last) by {
        if written_at <= previous.last {
            assert(prior.hist().contains_timestamp(written_at));
        }
    }
    assert forall|time: nat| #[trigger] after.hist().contains_timestamp(time) implies time <= written_at by {
        if time != written_at {
            assert(prior.hist().contains_timestamp(time));
        }
    }
    last_matches(after, written_at);
    EpochRegion { first: written_at, last: written_at }
}

pub proof fn advance_epoch_word<T>(
    prior: AtomicPointsTo<T>, after: AtomicPointsTo<T>, previous: EpochRegion,
    value: T, event: UpdateData,
) -> (new: EpochRegion)
    requires
        previous.covers(prior.hist()),
        previous.first <= event.load_timestamp,
        prior.hist().contains_timestamp(event.load_timestamp),
        store_insert_history(prior, after, value, event.load_timestamp + 1, event.store_message_view),
    ensures
        event.load_timestamp == previous.last,
        new.covers(after.hist()),
        new.first == previous.first && new.last == previous.last + 1,
        new.last == epoch_last(after),
        after.hist().get(new.last) == Some((value, event.store_message_view)),
{
    let at = event.load_timestamp + 1;
    assert(event.load_timestamp == previous.last) by {
        if event.load_timestamp < previous.last {
            assert(prior.hist().contains_timestamp(at));
        }
    }
    assert forall|time: nat| #[trigger] after.hist().contains_timestamp(time) implies time <= at by {
        if time != at {
            assert(prior.hist().contains_timestamp(time));
        }
    }
    assert forall|time: nat| previous.first <= time <= at implies #[trigger] after.hist().contains_timestamp(time) by {
        if time != at {
            assert(prior.hist().contains_timestamp(time));
        }
    }
    last_matches(after, at);
    EpochRegion { first: previous.first, last: at }
}

/// The pending prefix keeps the original link to the first suffix slot.
pub tracked struct EpochPrefix {
    pub tracked links: OwnedChain,
    pub ghost terminal: u32,
}

impl EpochPrefix {
    pub(in crate::pool::banked_lifo) open spec fn order(self) -> Seq<u32> { self.links.order }

    pub(in crate::pool::banked_lifo) open spec fn terminal(self) -> u32 { self.terminal }

    pub(in crate::pool::banked_lifo) open spec fn front(self) -> u32 {
        if self.order().len() == 0 { self.terminal() } else { self.order()[0] }
    }

    pub(in crate::pool::banked_lifo) open spec fn owner(self, slot: nat) -> LinkOwner { self.links.owners[slot] }

    pub(in crate::pool::banked_lifo) open spec fn valid(self, directory: LinkDirectory, view: ThreadView) -> bool {
        let order = self.order();
        &&& order.no_duplicates()
        &&& !order.contains(self.terminal())
        &&& forall|slot: nat| #[trigger] self.links.owners.dom().contains(slot) <==>
            slot < END && order.contains(slot as u32)
        &&& forall|at: int| 0 <= at < order.len() ==> {
            let slot = (#[trigger] order[at]) as nat;
            &&& slot < END
            &&& owns_write(directory, slot, self.owner(slot), view)
            &&& self.owner(slot).write.value().successor ==
                if at + 1 == order.len() { self.terminal() } else { order[at + 1] }
        }
    }

    pub(in crate::pool::banked_lifo) proof fn split_last(
        tracked chain: OwnedChain, suffix_len: nat, directory: LinkDirectory, view: ThreadView,
    ) -> (tracked result: (Self, OwnedChain))
        requires chain.valid(directory, view), suffix_len <= chain.order.len(),
        ensures
            result.0.valid(directory, view),
            result.1.valid(directory, view),
            result.1.order.len() == suffix_len,
            result.0.order() + result.1.order == chain.order,
            result.0.front() == top(chain.order),
            result.0.terminal() == top(result.1.order),
            forall|slot: u32| #[trigger] result.0.order().contains(slot) ==> !result.1.order.contains(slot),
            forall|slot: nat| #[trigger] result.1.owners.dom().contains(slot)
                ==> result.1.owners[slot] == chain.owners[slot],
            forall|at: int| 0 <= at < result.0.order().len() ==>
                #[trigger] result.0.owner(result.0.order()[at] as nat)
                    == chain.owners[result.0.order()[at] as nat],
    {
        let order = chain.order;
        let split = (order.len() - suffix_len) as int;
        let prefix = order.subrange(0, split);
        let suffix = order.subrange(split, order.len() as int);
        assert(prefix + suffix =~= order);
        assert(prefix.no_duplicates());
        assert(suffix.no_duplicates());
        assert forall|slot: u32| #[trigger] prefix.contains(slot) implies !(#[trigger] suffix.contains(slot)) by {
            if suffix.contains(slot) {
                let i = choose|i: int| 0 <= i < prefix.len() && prefix[i] == slot;
                let j = choose|j: int| 0 <= j < suffix.len() && suffix[j] == slot;
                assert(order[i] == order[split + j]);
            }
        }
        let suffix_slots = chain.owners.dom().filter(|slot: nat| suffix.contains(slot as u32));
        assert(suffix_slots.subset_of(chain.owners.dom()));
        assert forall|slot: nat| #[trigger] suffix_slots.contains(slot)
            <==> slot < END && suffix.contains(slot as u32) by {
            if slot < END && suffix.contains(slot as u32) {
                let at = choose|at: int| 0 <= at < suffix.len() && suffix[at] == slot as u32;
                assert(order[split + at] == slot as u32);
                assert(order.contains(slot as u32));
                assert(chain.owners.dom().contains(slot));
            }
        }
        let terminal = top(suffix);
        if suffix_len == 0 {
            assert(!prefix.contains(END)) by {
                if prefix.contains(END) {
                    let at = choose|at: int| 0 <= at < prefix.len() && prefix[at] == END;
                    assert(order[at] == END);
                }
            }
        } else {
            assert(suffix.contains(terminal));
        }
        let tracked mut links = chain.owners;
        let tracked suffix_links = links.tracked_remove_keys(suffix_slots);
        assert forall|slot: nat| #[trigger] links.dom().contains(slot)
            <==> slot < END && prefix.contains(slot as u32) by {
            if prefix.contains(slot as u32) {
                let at = choose|at: int| 0 <= at < prefix.len() && prefix[at] == slot as u32;
                assert(order[at] == slot as u32);
                assert(order.contains(slot as u32));
            }
            if links.dom().contains(slot) {
                assert(order.contains(slot as u32));
                let at = choose|at: int| 0 <= at < order.len() && order[at] == slot as u32;
                if at < split {
                    assert(prefix[at] == slot as u32);
                } else {
                    assert(suffix[at - split] == slot as u32);
                }
            }
        }
        assert forall|at: int| 0 <= at < suffix.len() implies {
            let slot = (#[trigger] suffix[at]) as nat;
            &&& slot < END
            &&& owns_write(directory, slot, suffix_links[slot], view)
            &&& suffix_links[slot].write.value().successor ==
                if at + 1 == suffix.len() { END } else { suffix[at + 1] }
        } by {
            assert(order[split + at] == suffix[at]);
            assert(suffix.contains(suffix[at]));
        }
        assert forall|at: int| 0 <= at < prefix.len() implies {
            let slot = (#[trigger] prefix[at]) as nat;
            &&& slot < END
            &&& owns_write(directory, slot, links[slot], view)
            &&& links[slot].write.value().successor ==
                if at + 1 == prefix.len() { terminal } else { prefix[at + 1] }
        } by {
            assert(order[at] == prefix[at]);
            assert(prefix.contains(prefix[at]));
        }
        let tracked kept = Self { links: OwnedChain { owners: links, order: prefix }, terminal };
        let tracked detached = OwnedChain { owners: suffix_links, order: suffix };
        (kept, detached)
    }

    pub(in crate::pool::banked_lifo) proof fn pop(
        tracked self, directory: LinkDirectory, view: ThreadView,
    ) -> (tracked result: (Self, LinkOwner))
        requires self.valid(directory, view), self.order().len() > 0,
        ensures
            result.0.valid(directory, view),
            result.0.order() == self.order().drop_first(),
            result.0.terminal() == self.terminal(),
            forall|slot: u32| #[trigger] result.0.order().contains(slot) ==> self.order().contains(slot),
            owns_write(directory, self.front() as nat, result.1, view),
            result.1 == self.owner(self.front() as nat),
            result.1.write.value().successor == result.0.front(),
    {
        let order = self.order();
        let tail = order.drop_first();
        let slot = order[0];
        let tracked mut links = self.links.owners;
        assert(order.contains(slot));
        let tracked owner = links.tracked_remove(slot as nat);
        assert(tail.no_duplicates());
        assert forall|value: u32| #[trigger] tail.contains(value) implies order.contains(value) by {
            let at = choose|at: int| 0 <= at < tail.len() && tail[at] == value;
            assert(order[at + 1] == value);
        }
        assert(!tail.contains(self.terminal()));
        assert forall|node: nat| #[trigger] links.dom().contains(node)
            <==> node < END && tail.contains(node as u32) by {
            if tail.contains(node as u32) {
                let at = choose|at: int| 0 <= at < tail.len() && tail[at] == node as u32;
                assert(order[at + 1] == node as u32);
                assert(order.contains(node as u32));
                assert(node as u32 != slot);
            }
            if links.dom().contains(node) {
                assert(order.contains(node as u32));
                let at = choose|at: int| 0 <= at < order.len() && order[at] == node as u32;
                assert(at > 0);
                assert(tail[at - 1] == node as u32);
            }
        }
        assert forall|at: int| 0 <= at < tail.len() implies {
            let slot = (#[trigger] tail[at]) as nat;
            &&& slot < END
            &&& owns_write(directory, slot, links[slot], view)
            &&& links[slot].write.value().successor ==
                if at + 1 == tail.len() { self.terminal() } else { tail[at + 1] }
        } by {
            assert(tail[at] == order[at + 1]);
            assert(order[at + 1] != order[0]);
        }
        (Self { links: OwnedChain { owners: links, order: tail }, terminal: self.terminal() }, owner)
    }
}

pub tracked struct EpochAdoption {
    pub tracked present: epoch_presence::published,
    pub tracked binding: PendingBinding,
}

pub ghost struct EpochBinding {
    pub identity: EpochIdentity,
    pub pending: InstanceId,
    pub directory: LinkDirectory,
    pub origin: ThreadView,
    pub cut: u32,
    pub limit: u32,
}

impl EpochBinding {
    pub(in crate::pool::banked_lifo) open spec fn data(self) -> PendingBindingData {
        PendingBindingData {
            identity: self.identity, directory: self.directory, origin: self.origin,
            cut: self.cut, limit: self.limit,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn bounded(self) -> bool {
        &&& self.limit <= INIT
        &&& forall|slot: nat| #[trigger] self.directory.dom().contains(slot) ==> slot < self.limit
    }
}

pub ghost struct SuffixWitness {
    pub identity: EpochIdentity,
    pub slot: u32,
    pub timestamp: nat,
}

pub tracked struct SuffixWalk {
    pub tracked length: ChainWalk,
    pub tracked prefix: Option<ChainWalk>,
    pub ghost count: Option<u32>,
}

impl SuffixWalk {
    pub(in crate::pool::banked_lifo) open spec fn slot(self) -> u32 {
        if self.prefix.is_some() { self.prefix.unwrap().slots.last() } else { END }
    }

    pub(in crate::pool::banked_lifo) open spec fn valid(
        self, links: Seq<NextLink>, head: u32, cut: u32, read: ThreadView,
    ) -> bool {
        &&& self.length.from_links(links, head, read)
        &&& self.length.length_result(links.len(), self.count)
        &&& self.prefix.is_some() == (self.count.is_some() && self.count.unwrap() >= cut)
        &&& self.prefix.is_some() ==> {
            let walk = self.prefix.unwrap();
            let bound = self.count.unwrap() - cut + 1;
            &&& walk.from_links(links, head, read)
            &&& walk.slots.len() <= bound
            &&& walk.slots.len() < bound ==> walk.slots.last() >= links.len()
        }
    }
}

pub tracked struct EpochLinks {
    pub tracked whole: Option<OwnedChain>,
    pub tracked prefix: Option<EpochPrefix>,
    pub tracked suffix: Option<OwnedChain>,
    pub ghost witness: Option<SuffixWitness>,
}

impl EpochLinks {
    pub(in crate::pool::banked_lifo) open spec fn unsplit(chain: OwnedChain) -> Self {
        Self { whole: Some(chain), prefix: None, suffix: None, witness: None }
    }

    pub(in crate::pool::banked_lifo) open spec fn front(self) -> u32 {
        if self.whole.is_some() { top(self.whole.unwrap().order) } else { self.prefix.unwrap().front() }
    }

    pub(in crate::pool::banked_lifo) open spec fn pending(self, cut: u32) -> int {
        if self.whole.is_some() { self.whole.unwrap().order.len() - cut } else { self.prefix.unwrap().order().len() as int }
    }

    pub(in crate::pool::banked_lifo) open spec fn owner(self) -> LinkOwner {
        if self.whole.is_some() {
            self.whole.unwrap().owners[self.front() as nat]
        } else { self.prefix.unwrap().owner(self.front() as nat) }
    }

    pub(in crate::pool::banked_lifo) open spec fn installed(self) -> Option<SuffixWitness> {
        self.witness
    }

    pub(in crate::pool::banked_lifo) open spec fn suffix_custody(self) -> Option<OwnedChain> {
        self.suffix
    }

    pub(in crate::pool::banked_lifo) open spec fn owns_no_links(self) -> bool {
        &&& self.whole.is_some() ==> self.whole.unwrap().owners.dom().is_empty()
        &&& self.prefix.is_some() ==> self.prefix.unwrap().links.owners.dom().is_empty()
        &&& self.suffix.is_none()
    }

    pub(in crate::pool::banked_lifo) open spec fn valid(self, binding: EpochBinding) -> bool {
        if self.whole.is_some() {
            &&& self.prefix.is_none() && self.suffix.is_none() && self.witness.is_none()
            &&& self.whole.unwrap().valid(binding.directory, binding.origin)
            &&& binding.cut <= self.whole.unwrap().order.len()
        } else {
            let prefix = self.prefix.unwrap();
            let witness = self.witness.unwrap();
            &&& self.prefix.is_some() && self.witness.is_some()
            &&& binding.cut > 0 && witness.identity == binding.identity
            &&& prefix.valid(binding.directory, binding.origin)
            &&& prefix.terminal() == witness.slot
            &&& self.suffix.is_some() ==> {
                let suffix = self.suffix.unwrap();
                &&& suffix.valid(binding.directory, binding.origin)
                &&& suffix.order.len() == binding.cut
                &&& top(suffix.order) == witness.slot
                &&& forall|slot: u32| #[trigger] prefix.order().contains(slot) ==> !suffix.order.contains(slot)
            }
        }
    }

    pub(in crate::pool::banked_lifo) proof fn front_bound(self, binding: EpochBinding)
        requires self.valid(binding), binding.bounded(),
        ensures
            self.front() < binding.limit || self.front() == END ||
                self.installed().is_some() && self.front() == self.installed().unwrap().slot,
            self.pending(binding.cut) > 0 ==> {
                &&& self.front() < binding.limit
                &&& owns_write(binding.directory, self.front() as nat, self.owner(), binding.origin)
            },
            self.front() == END ==> self.pending(binding.cut) == 0,
    {
        if self.whole.is_some() {
            let chain = self.whole.unwrap();
            if chain.order.len() > 0 {
                assert(owns_write(binding.directory, self.front() as nat, self.owner(), binding.origin));
            }
        } else {
            let prefix = self.prefix.unwrap();
            if prefix.order().len() > 0 {
                assert(owns_write(binding.directory, self.front() as nat, self.owner(), binding.origin));
            }
        }
    }

    pub(in crate::pool::banked_lifo) proof fn install(
        tracked self, binding: EpochBinding, at: nat,
    ) -> (tracked installed: Self)
        requires self.valid(binding), self.installed().is_none(), binding.cut > 0,
        ensures
            installed.valid(binding),
            installed.front() == self.front(), installed.pending(binding.cut) == self.pending(binding.cut),
            installed.installed().is_some(), installed.suffix_custody().is_some(),
            installed.installed().unwrap().timestamp == at,
            self.whole.is_some(),
            installed.installed().unwrap().slot ==
                self.whole.unwrap().order[(self.whole.unwrap().order.len() - binding.cut) as int],
    {
        let tracked chain = self.whole.tracked_unwrap();
        let tracked (prefix, suffix) = EpochPrefix::split_last(
            chain, binding.cut as nat, binding.directory, binding.origin,
        );
        assert(suffix.order[0] == chain.order[(chain.order.len() - binding.cut) as int]);
        let witness = SuffixWitness { identity: binding.identity, slot: prefix.terminal(), timestamp: at };
        Self { whole: None, prefix: Some(prefix), suffix: Some(suffix), witness: Some(witness) }
    }

    pub(in crate::pool::banked_lifo) proof fn authenticate_suffix(
        tracked &self, binding: EpochBinding, links: Seq<NextLink>, initial: ThreadView,
        tracked walk: &SuffixWalk,
    )
        requires
            self.valid(binding), self.installed().is_none(), binding.cut > 0,
            initial.contains(binding.origin),
            binding.bounded(), describes_links(binding.directory, links), binding.limit == links.len(),
            walk.valid(links, self.front(), binding.cut, initial),
        ensures
            walk.slot() < links.len(),
            self.whole.is_some(), walk.slot() ==
                self.whole.unwrap().order[(self.whole.unwrap().order.len() - binding.cut) as int],
    {
        let tracked chain = self.whole.tracked_borrow();
        chain.preserve_view(binding.directory, binding.origin, initial);
        chain.bound_to_directory(binding.directory, initial, binding.limit);
        walk.length.authenticates(chain, links, binding.directory, initial, walk.count);
        let expected = (chain.order.len() - binding.cut) as nat;
        let tracked prefix = walk.prefix.tracked_borrow();
        let depth = (prefix.slots.len() - 1) as nat;
        prefix.follows_chain(chain, links, binding.directory, initial, depth);
        assert(depth <= expected < chain.order.len());
        assert(prefix.slots.last() == chain.order[depth as int]);
        assert(chain.order[depth as int] < links.len());
        assert(depth == expected);
    }

    pub(in crate::pool::banked_lifo) proof fn pop(
        tracked mut self, binding: EpochBinding, tracked read: &SeenLink, initial: ThreadView, view: ThreadView,
    ) -> (tracked result: (Self, LinkOwner))
        requires
            self.valid(binding),
            self.pending(binding.cut) > 0,
            initial.contains(binding.origin), view.contains(initial),
            read.witnessed(),
            read.point.loc() == self.owner().point.loc(),
            read.receipt.instance_id() == self.owner().write.instance_id(),
            read.point.get_timestamp(initial).is_some(),
            read.point.get_timestamp(initial).unwrap() <= read.load.timestamp,
        ensures
            result.0.valid(binding),
            result.0.pending(binding.cut) == self.pending(binding.cut) - 1,
            result.0.installed() == self.installed(),
            result.0.suffix_custody() == self.suffix_custody(),
            result.0.front() == read.receipt.element().1,
            result.1 == self.owner(),
            result.1.write.value().at == read.load.timestamp,
            result.1.write.value().successor == read.receipt.element().1,
            owns_write(binding.directory, self.front() as nat, result.1, view),
    {
        let directory = binding.directory;
        let origin = binding.origin;
        let tracked owner;
        if self.whole.is_some() {
            let tracked chain = self.whole.tracked_take();
            let tracked (next, taken) = chain.pop(directory, origin);
            self.whole = Some(next);
            owner = taken;
        } else {
            let tracked prefix = self.prefix.tracked_take();
            let tracked (next, taken) = prefix.pop(directory, origin);
            self.prefix = Some(next);
            owner = taken;
        }
        owner.point.get_timestamp_monotonic(initial, origin);
        read.point.get_timestamp_loc(owner.point, initial);
        matches_publication(&owner, read, initial);
        owner.point.get_timestamp_monotonic(view, origin);
        (self, owner)
    }

    pub(in crate::pool::banked_lifo) proof fn take_suffix(
        tracked mut self, binding: EpochBinding,
    ) -> (tracked result: (Self, OwnedChain))
        requires
            self.valid(binding),
            self.suffix.is_some(),
        ensures
            result.0.valid(binding),
            result.0.pending(binding.cut) == self.pending(binding.cut),
            result.0.front() == self.front(), result.0.installed() == self.installed(),
            self.suffix_custody() == Some(result.1), result.0.suffix_custody().is_none(),
            result.1.valid(binding.directory, binding.origin),
            result.1.order.len() == binding.cut, top(result.1.order) == self.installed().unwrap().slot,
    {
        let tracked suffix = self.suffix.tracked_take();
        (self, suffix)
    }
}

pub tracked struct EpochNotices {
    pub tracked binding: PendingBinding,
    pub tracked seal: Option<PendingSeal>,
    pub tracked suffix: Option<PendingSuffix>,
}

impl EpochNotices {
    pub(in crate::pool::banked_lifo) open spec fn valid(
        self, binding: EpochBinding, pending: PendingEpoch, seal: Option<(nat, u32)>,
        suffix: Option<SuffixWitness>,
    ) -> bool {
        &&& pending.binding() == Some(binding.data())
        &&& self.binding.instance_id() == binding.pending && self.binding.value() == binding.data()
        &&& self.seal.is_some() == seal.is_some()
        &&& pending.sealed() == seal
        &&& seal.is_some() ==> self.seal.unwrap().instance_id() == binding.pending
            && self.seal.unwrap().value() == seal.unwrap()
        &&& self.suffix.is_some() == suffix.is_some()
        &&& pending.installed() == if suffix.is_some() {
            Some((suffix.unwrap().timestamp, suffix.unwrap().slot))
        } else { None }
        &&& suffix.is_some() ==> self.suffix.unwrap().instance_id() == binding.pending
            && self.suffix.unwrap().value() == (suffix.unwrap().timestamp, suffix.unwrap().slot)
    }
}

pub tracked struct EpochSegments {
    pub ghost binding: EpochBinding,
    pub tracked links: EpochLinks,
    pub tracked pending: PendingEpoch,
    pub tracked notices: EpochNotices,
    pub ghost published: nat,
    pub ghost seal: Option<(nat, u32)>,
}

impl EpochSegments {
    pub(in crate::pool::banked_lifo) open spec fn accounts_for(
        binding: EpochBinding, links: EpochLinks, pending: PendingEpoch,
    ) -> bool {
        &&& pending.wf()
        &&& pending.epoch() == binding.identity && pending.instance() == binding.pending
        &&& pending.cut() == Some(binding.cut)
        &&& pending.domain() == (binding.directory, binding.limit)
        &&& pending.pending() == links.pending(binding.cut)
        &&& pending.suffix() ==
            if links.suffix_custody().is_some() || links.installed().is_none() && binding.cut > 0 {
                Some(binding.cut)
            } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn cursor_word(self, word: u64) -> bool {
        &&& word as u32 == self.links.front()
        &&& (word >> 32) as u32 == if self.seal.is_some() { self.binding.cut } else { 0 }
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) closed spec fn valid(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    ) -> bool {
        let cursor_last = epoch_last(cursor);
        let suffix_last = epoch_last(suffix);
        &&& self.binding.bounded()
        &&& self.links.valid(self.binding)
        &&& Self::accounts_for(self.binding, self.links, self.pending)
        &&& self.notices.valid(self.binding, self.pending, self.seal, self.links.installed())
        &&& reset.pending == Some(self.binding.pending)
        &&& reset.domain == Some((self.binding.directory, self.binding.limit))
        &&& self.published == reset.cursor.last + 1 && self.published <= cursor_last
        &&& reset.suffix.last <= suffix_last
        &&& self.cursor_word(cursor.hist().value(cursor_last))
        &&& self.seal.is_some() ==> {
            let (at, slot) = self.seal.unwrap();
            &&& self.published < at <= cursor_last
            &&& self.binding.cut > 0
            &&& self.links.installed().is_none() ==> self.links.front() == slot
        }
        &&& match self.links.installed() {
            None => forall|at: nat| reset.suffix.last <= at <= suffix_last ==>
                #[trigger] suffix.hist().value(at) == INIT,
            Some(witness) => {
                &&& self.seal.is_some()
                &&& reset.suffix.last < witness.timestamp <= suffix_last
                &&& witness.slot < self.binding.limit
                &&& forall|at: nat| reset.suffix.last <= at <= suffix_last ==>
                    #[trigger] suffix.hist().value(at) ==
                        if at < witness.timestamp { INIT } else { witness.slot }
            },
        }
        &&& forall|at: nat| self.published <= at <= cursor_last ==> {
            let word = #[trigger] cursor.hist().value(at);
            let cut = (word >> 32) as u32;
            &&& ((word as u32) < self.binding.limit || word as u32 == END)
            &&& word as u32 == END ==> self.links.pending(self.binding.cut) == 0
            &&& cut == if self.seal.is_some() && self.seal.unwrap().0 <= at { self.binding.cut } else { 0 }
            &&& cursor.hist().thread_view(at).contains(self.binding.origin)
            &&& self.seal.is_some() && self.seal.unwrap().0 <= at
                && self.links.installed().is_none() ==> word as u32 == self.seal.unwrap().1
        }
    }

    pub(in crate::pool::banked_lifo) proof fn facts(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    )
        requires self.valid(cursor, suffix, reset),
        ensures
            self.binding.bounded(), self.links.valid(self.binding),
            Self::accounts_for(self.binding, self.links, self.pending),
            self.notices.valid(self.binding, self.pending, self.seal, self.links.installed()),
            reset.pending == Some(self.binding.pending),
            reset.domain == Some((self.binding.directory, self.binding.limit)),
            self.published == reset.cursor.last + 1 && self.published <= epoch_last(cursor),
            self.cursor_word(cursor.hist().value(epoch_last(cursor))),
            self.links.installed().is_some() ==> self.links.installed().unwrap().slot < self.binding.limit,
            self.seal.is_some() ==> self.binding.cut > 0,
            self.seal.is_some() && self.links.installed().is_none() ==> self.links.front() == self.seal.unwrap().1,
    {
        reveal(EpochSegments::valid);
    }

    pub(in crate::pool::banked_lifo) proof fn read_cursor(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset, at: nat,
    )
        requires self.valid(cursor, suffix, reset), self.published <= at <= epoch_last(cursor),
            cursor.hist().contains_timestamp(at),
        ensures
            cursor.hist().thread_view(at).contains(self.binding.origin),
            (cursor.hist().value(at) as u32) < self.binding.limit || cursor.hist().value(at) as u32 == END,
            cursor.hist().value(at) as u32 == END ==> self.links.pending(self.binding.cut) == 0,
            (cursor.hist().value(at) >> 32) as u32 ==
                if self.seal.is_some() && self.seal.unwrap().0 <= at { self.binding.cut } else { 0 },
            self.seal.is_some() && self.seal.unwrap().0 <= at && self.links.installed().is_none() ==>
                cursor.hist().value(at) as u32 == self.seal.unwrap().1,
    {
        reveal(EpochSegments::valid);
        let word = cursor.hist().value(at);
        assert((word as u32) < self.binding.limit || word as u32 == END);
    }

    pub(in crate::pool::banked_lifo) proof fn read_suffix(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset, at: nat,
    )
        requires self.valid(cursor, suffix, reset), reset.suffix.last <= at <= epoch_last(suffix),
            suffix.hist().contains_timestamp(at),
        ensures
            suffix.hist().value(at) == if self.links.installed().is_some()
                && self.links.installed().unwrap().timestamp <= at { self.links.installed().unwrap().slot } else { INIT },
            at == epoch_last(suffix) && self.links.installed().is_some() ==>
                self.links.installed().unwrap().timestamp <= at,
    {
        reveal(EpochSegments::valid);
    }

    pub(in crate::pool::banked_lifo) proof fn publish(
        tracked chain: OwnedChain, tracked mut pending: PendingEpoch, binding: EpochBinding, reset: EpochReset,
        prior: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>,
        event: UpdateData, next: u64,
    ) -> (tracked result: Self)
        requires
            binding.bounded(), chain.valid(binding.directory, binding.origin), binding.cut <= chain.order.len(),
            Self::accounts_for(binding, EpochLinks::unsplit(chain), pending), reset.pending == Some(binding.pending),
            pending.binding().is_none(), pending.sealed().is_none(), pending.installed().is_none(),
            reset.domain == Some((binding.directory, binding.limit)),
            forall|at: nat| reset.cursor.last <= at <= epoch_last(prior) ==>
                #[trigger] prior.hist().value(at) == INIT as u64,
            forall|at: nat| reset.suffix.last <= at <= epoch_last(suffix) ==>
                #[trigger] suffix.hist().value(at) == INIT,
            reset.cursor.last == epoch_last(prior), reset.suffix.last <= epoch_last(suffix),
            (EpochRegion { first: reset.cursor.last, last: epoch_last(prior) }).covers(prior.hist()),
            (EpochRegion { first: reset.suffix.last, last: epoch_last(suffix) }).covers(suffix.hist()),
            epoch_last(prior) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            next as u32 == top(chain.order), (next >> 32) as u32 == 0,
            event.store_message_view.contains(binding.origin),
            store_insert_history(prior, after, next, event.load_timestamp + 1, event.store_message_view),
        ensures
            result.valid(after, suffix, reset),
            result.binding == binding, result.links == EpochLinks::unsplit(chain),
            result.pending.same_membership(pending),
            result.published == event.load_timestamp + 1, result.seal.is_none(),
    {
        reveal(EpochSegments::valid);
        let at = event.load_timestamp + 1;
        let slot = top(chain.order);
        assert(slot < binding.limit || slot == END) by {
            if chain.order.len() > 0 {
                assert(owns_write(binding.directory, slot as nat, chain.owners[slot as nat], binding.origin));
            }
        }
        assert(after.hist().value(at) == next);
        assert(after.hist().thread_view(at) == event.store_message_view);
        let tracked bound = pending.bind(binding.data());
        let tracked notices = EpochNotices { binding: bound, seal: None, suffix: None };
        let tracked links = EpochLinks { whole: Some(chain), prefix: None, suffix: None, witness: None };
        Self { binding, links, pending, notices, published: at, seal: None }
    }

    #[verifier::rlimit(12)]
    pub(in crate::pool::banked_lifo) proof fn apply_cursor_mask(
        tracked self, tracked user: &CursorUser, registry: InstanceId,
        reset: EpochReset, before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>,
        suffix: AtomicPointsTo<u32>, word: u64, mask: u64, order: Ordering, event: UpdateData,
    ) -> (tracked result: Self)
        requires
            self.valid(before, suffix, reset), self.pending.covered(registry),
            user.permits(self.binding.identity, Some(self.binding.pending),
                Some((self.binding.directory, self.binding.limit)), mask, order),
            epoch_last(before) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            before.hist().contains_timestamp(event.load_timestamp),
            word == before.hist().value(event.load_timestamp),
            store_insert_history(before, after, word | mask, event.load_timestamp + 1, event.store_message_view),
            event.load_message_view == before.hist().thread_view(event.load_timestamp),
            event.store_message_view.contains(event.load_message_view),
        ensures
            result.valid(after, suffix, reset), result.pending.covered(registry),
            result.binding == self.binding, result.published == self.published,
            result.published <= event.load_timestamp + 1,
            event.store_message_view.contains(result.binding.origin),
            ((word | mask) as u32) < result.binding.limit,
    {
        self.facts(before, suffix, reset);
        self.read_cursor(before, suffix, reset, event.load_timestamp);
        let old = self;
        let tracked EpochSegments { links, mut pending, mut notices, .. } = self;
        let previously_sealed = old.seal.is_some();
        let seal = mask != 0 && !previously_sealed;
        links.front_bound(old.binding);
        match *user {
            CursorUser::Pop(pop) => pending.observe_pop(pop),
            CursorUser::Drain(drain) => {
                pending.observe_drain(drain);
                assert(old.binding.cut == drain.cut());
                if seal {
                    notices.seal = Some(pending.seal(event.load_timestamp + 1, links.front()));
                }
            },
        }
        assert(pending.same_membership(old.pending));
        let cut = old.binding.cut;
        assert(pending.pending() > 0 || cut > 0);
        if links.whole.is_some() {
            let chain = links.whole.unwrap();
            assert(chain.order.len() > 0);
            assert(chain.order.contains(links.front()));
            assert(old.binding.directory.dom().contains(links.front() as nat));
        } else if links.pending(cut) == 0 {
            assert(links.front() == links.installed().unwrap().slot);
        }
        assert(links.front() < old.binding.limit);
        assert((word | mask) as u32 == word as u32) by (bit_vector)
            requires mask == 0 || mask == (cut as u64) << 32,;
        assert(((word | mask) >> 32) as u32 == if seal || previously_sealed { cut } else { 0 }) by (bit_vector)
            requires
                (word >> 32) as u32 == if previously_sealed { cut } else { 0 },
                mask == 0 || mask == (cut as u64) << 32,
                seal == (mask != 0 && !previously_sealed),
            ;
        Self::advance_cursor(old, reset, before, after, suffix, word | mask, event, seal, links, pending, notices)
    }

    pub(in crate::pool::banked_lifo) proof fn complete_pop(
        tracked self, tracked observed: &CursorObservation, tracked pop: PendingPop,
        tracked backing: &mut BackingState, registry: InstanceId, tracked handle: MemberHandle,
        tracked successor: SeenLink, tracked installed: Option<&PendingSuffix>,
        read_view: ThreadView, view: ThreadView, reset: EpochReset,
        before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>,
        event: UpdateData, next: u64,
    ) -> (tracked result: (Self, LinkOwner, ReleasedBacking))
        requires
            self.pending.covered(registry), BackingPred::well_formed(*old(backing), registry),
            handle.instance_id() == registry, handle.key() == self.pending.support_key(MemberId::Pop(pop.id())),
            self.valid(before, suffix, reset), self.pending.owns_pop(pop),
            observed.binding.instance_id() == self.binding.pending,
            observed.word == before.hist().value(event.load_timestamp),
            view.contains(read_view), read_view.contains(observed.binding.value().origin),
            installed.is_some() == ((observed.word >> 32) as u32 > 0),
            installed.is_some() ==> installed.unwrap().instance_id() == self.binding.pending,
            observed.binding.value().directory.dom().contains(observed.word as u32 as nat),
            successor.point.loc() == observed.binding.value().directory[observed.word as u32 as nat].0,
            successor.receipt.instance_id() == observed.binding.value().directory[observed.word as u32 as nat].1,
            successor.witnessed(),
            successor.point.get_timestamp(read_view).is_some() ==>
                successor.point.get_timestamp(read_view).unwrap() <= successor.load.timestamp,
            next as u32 == successor.receipt.element().1,
            (next >> 32) as u32 == (observed.word >> 32) as u32,
            epoch_last(before) == event.load_timestamp, epoch_last(after) == event.load_timestamp + 1,
            event.load_message_view == before.hist().thread_view(event.load_timestamp),
            event.store_message_view.contains(event.load_message_view),
            store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
        ensures
            BackingPred::well_formed(*final(backing), registry), final(backing).0 == old(backing).0,
            result.0.pending.covered(registry), released_for(result.2, handle),
            result.0.valid(after, suffix, reset), result.0.binding == self.binding,
            result.1.write.value().at == successor.load.timestamp,
            result.1.write.value().successor == successor.receipt.element().1,
            result.1.write.value().successor == next as u32,
            owns_write(observed.binding.value().directory, observed.word as u32 as nat, result.1, view),
    {
        self.facts(before, suffix, reset);
        let prior = self;
        let tracked (rest, pending, notices, owner, released) =
            self.take_cursor_link(observed, pop, backing, registry, handle, successor, installed, read_view, view);
        let tracked result = Self::advance_cursor(
            prior, reset, before, after, suffix, next, event, false, rest, pending, notices,
        );
        (result, owner, released)
    }

    #[verifier::rlimit(10)]
    proof fn take_cursor_link(
        tracked self, tracked observed: &CursorObservation, tracked pop: PendingPop,
        tracked backing: &mut BackingState, registry: InstanceId, tracked handle: MemberHandle,
        tracked successor: SeenLink, tracked installed: Option<&PendingSuffix>,
        read_view: ThreadView, view: ThreadView,
    ) -> (tracked result: (EpochLinks, PendingEpoch, EpochNotices, LinkOwner, ReleasedBacking))
        requires
            self.pending.covered(registry), BackingPred::well_formed(*old(backing), registry),
            handle.instance_id() == registry, handle.key() == self.pending.support_key(MemberId::Pop(pop.id())),
            self.links.valid(self.binding), self.binding.bounded(),
            Self::accounts_for(self.binding, self.links, self.pending),
            self.notices.valid(self.binding, self.pending, self.seal, self.links.installed()),
            self.cursor_word(observed.word), self.seal.is_some() ==> self.binding.cut > 0,
            self.links.installed().is_some() ==> self.links.installed().unwrap().slot < self.binding.limit,
            self.pending.owns_pop(pop),
            observed.binding.instance_id() == self.binding.pending,
            view.contains(read_view), read_view.contains(observed.binding.value().origin),
            installed.is_some() == ((observed.word >> 32) as u32 > 0),
            installed.is_some() ==> installed.unwrap().instance_id() == self.binding.pending,
            observed.binding.value().directory.dom().contains(observed.word as u32 as nat),
            successor.point.loc() == observed.binding.value().directory[observed.word as u32 as nat].0,
            successor.receipt.instance_id() == observed.binding.value().directory[observed.word as u32 as nat].1,
            successor.witnessed(),
            successor.point.get_timestamp(read_view).is_some() ==>
                successor.point.get_timestamp(read_view).unwrap() <= successor.load.timestamp,
        ensures
            BackingPred::well_formed(*final(backing), registry), final(backing).0 == old(backing).0,
            result.1.covered(registry), released_for(result.4, handle),
            result.0.valid(self.binding), result.0.installed() == self.links.installed(),
            self.links.pending(self.binding.cut) > 0,
            result.0.front() == successor.receipt.element().1,
            result.0.front() < self.binding.limit || result.0.front() == END,
            self.seal.is_some() ==> self.links.installed().is_some(),
            Self::accounts_for(self.binding, result.0, result.1),
            result.2.valid(self.binding, result.1, self.seal, result.0.installed()),
            result.3.write.value().at == successor.load.timestamp,
            result.3.write.value().successor == successor.receipt.element().1,
            owns_write(observed.binding.value().directory, observed.word as u32 as nat, result.3, view),
    {
        let prior = self;
        let tracked EpochSegments { links, mut pending, notices, .. } = self;
        pending.agree_binding(&observed.binding);
        if installed.is_some() {
            pending.agree_suffix(installed.tracked_unwrap());
        }
        pending.observe_pop(&pop);
        assert(links.pending(prior.binding.cut) > 0);
        links.front_bound(prior.binding);
        assert(links.front() == observed.word as u32);
        assert(prior.seal.is_some() ==> links.installed().is_some());
        let owner = links.owner();
        owner.point.get_timestamp_monotonic(read_view, prior.binding.origin);
        successor.point.get_timestamp_loc(owner.point, read_view);
        let tracked (rest, owned) = links.pop(prior.binding, &successor, read_view, view);
        let tracked member = pending.withdraw_support(registry, MemberId::Pop(pop.id()));
        let tracked (issue, released) = BackingPred::complete(backing, member, handle);
        pending.remove_pop(pop, issue);
        rest.front_bound(prior.binding);
        (rest, pending, notices, owned, released)
    }

    pub(in crate::pool::banked_lifo) proof fn advance_cursor(
        old: Self, reset: EpochReset, before: AtomicPointsTo<u64>,
        after: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, next: u64,
        event: UpdateData, seal: bool, tracked links: EpochLinks, tracked pending: PendingEpoch,
        tracked notices: EpochNotices,
    ) -> (tracked result: Self)
        requires
            old.valid(before, suffix, reset),
            epoch_last(before) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
            event.load_message_view == before.hist().thread_view(event.load_timestamp),
            event.store_message_view.contains(event.load_message_view),
            links.valid(old.binding), links.installed() == old.links.installed(),
            Self::accounts_for(old.binding, links, pending),
            next as u32 == links.front(),
            old.links.pending(old.binding.cut) == 0 ==> links.pending(old.binding.cut) == 0,
            notices.valid(old.binding, pending,
                if seal { Some((event.load_timestamp + 1, links.front())) } else { old.seal },
                links.installed()),
            (next as u32) < old.binding.limit || next as u32 == END,
            if seal {
                &&& old.seal.is_none() && old.binding.cut > 0
                &&& links == old.links
                &&& (next >> 32) as u32 == old.binding.cut
            } else {
                &&& (next >> 32) as u32 == if old.seal.is_some() { old.binding.cut } else { 0 }
                &&& old.seal.is_some() && links.installed().is_none() ==> links == old.links
            },
        ensures
            result.valid(after, suffix, reset),
            result.binding == old.binding, result.published == old.published,
            result.links == links, result.pending == pending,
            result.seal == if seal { Some((event.load_timestamp + 1, links.front())) } else { old.seal },
    {
        reveal(EpochSegments::valid);
        let at = event.load_timestamp + 1;
        links.front_bound(old.binding);
        let tracked result = Self {
            binding: old.binding, links, pending, notices, published: old.published,
            seal: if seal { Some((at, links.front())) } else { old.seal },
        };
        assert forall|time: nat| old.published <= time <= at implies {
            let word = #[trigger] after.hist().value(time);
            let cut = (word >> 32) as u32;
            &&& ((word as u32) < old.binding.limit || word as u32 == END)
            &&& word as u32 == END ==> links.pending(old.binding.cut) == 0
            &&& cut == if result.seal.is_some() && result.seal.unwrap().0 <= time { result.binding.cut } else { 0 }
            &&& after.hist().thread_view(time).contains(result.binding.origin)
            &&& result.seal.is_some() && result.seal.unwrap().0 <= time
                && result.links.installed().is_none() ==> word as u32 == result.seal.unwrap().1
        } by {
            if time == at {
                assert(after.hist().value(at) == next);
                assert(after.hist().thread_view(at) == event.store_message_view);
                assert(before.hist().thread_view(event.load_timestamp).contains(old.binding.origin));
            } else {
                assert(after.hist().value(time) == before.hist().value(time));
                assert(after.hist().thread_view(time) == before.hist().thread_view(time));
            }
        }
        result
    }

    #[verifier::rlimit(9)]
    pub(in crate::pool::banked_lifo) proof fn install_cut(
        tracked self, reset: EpochReset, cursor: AtomicPointsTo<u64>, before: AtomicPointsTo<u32>,
        after: AtomicPointsTo<u32>, next: u32, event: UpdateData,
    ) -> (tracked result: Self)
        requires
            self.valid(cursor, before, reset),
            self.seal.is_some(), self.links.installed().is_none(),
            next < self.binding.limit,
            self.links.whole.is_some(),
            next == self.links.whole.unwrap().order[(self.links.whole.unwrap().order.len() - self.binding.cut) as int],
            (EpochRegion { first: reset.suffix.last, last: epoch_last(before) }).covers(before.hist()),
            epoch_last(before) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
        ensures
            result.valid(cursor, after, reset), result.binding == self.binding,
            result.pending.same_membership(self.pending),
            result.links.installed().is_some(), result.links.installed().unwrap().slot == next,
            result.links.installed().unwrap().timestamp == event.load_timestamp + 1,
    {
        self.facts(cursor, before, reset);
        let old = self;
        let tracked EpochSegments { links, mut pending, mut notices, .. } = self;
        let at = event.load_timestamp + 1;
        let tracked split = links.install(old.binding, at);
        notices.suffix = Some(pending.publish_suffix(at, next));
        Self::advance_suffix(old, split, pending, notices, reset, cursor, before, after, next, event)
    }

    pub(in crate::pool::banked_lifo) proof fn advance_suffix(
        old: Self, tracked links: EpochLinks, tracked pending: PendingEpoch, tracked notices: EpochNotices,
        reset: EpochReset, cursor: AtomicPointsTo<u64>,
        before: AtomicPointsTo<u32>, after: AtomicPointsTo<u32>, next: u32, event: UpdateData,
    ) -> (tracked result: Self)
        requires
            old.valid(cursor, before, reset), links.valid(old.binding),
            notices.valid(old.binding, pending, old.seal, links.installed()),
            Self::accounts_for(old.binding, links, pending),
            (EpochRegion { first: reset.suffix.last, last: epoch_last(before) }).covers(before.hist()),
            links.front() == old.links.front(),
            links.pending(old.binding.cut) == old.links.pending(old.binding.cut),
            epoch_last(before) == event.load_timestamp,
            epoch_last(after) == event.load_timestamp + 1,
            store_insert_history(before, after, next, event.load_timestamp + 1, event.store_message_view),
            if links.installed() == old.links.installed() {
                next == before.hist().value(event.load_timestamp)
            } else {
                &&& old.links.installed().is_none() && links.installed().is_some()
                &&& old.seal.is_some()
                &&& links.installed().unwrap().timestamp == event.load_timestamp + 1
                &&& links.installed().unwrap().slot == next && next < old.binding.limit
            },
        ensures
            result.valid(cursor, after, reset),
            result.binding == old.binding, result.published == old.published, result.seal == old.seal,
            result.links == links, result.pending == pending,
    {
        reveal(EpochSegments::valid);
        let at = event.load_timestamp + 1;
        let timestamp = if links.installed().is_some() { links.installed().unwrap().timestamp } else { at + 1 };
        let value = if links.installed().is_some() { links.installed().unwrap().slot } else { INIT };
        assert forall|time: nat| reset.suffix.last <= time <= at implies
            #[trigger] after.hist().value(time) == if time < timestamp { INIT } else { value } by {
            if time == at {
                assert(after.hist().value(at) == next);
                if links.installed() == old.links.installed() {
                    assert(before.hist().value(event.load_timestamp) == next);
                    if old.links.installed().is_none() {
                        assert(before.hist().value(event.load_timestamp) == INIT);
                    } else {
                        let witness = old.links.installed().unwrap();
                        assert(before.hist().value(event.load_timestamp) == witness.slot);
                    }
                }
            } else {
                assert(before.hist().contains_timestamp(time));
                assert(after.hist().value(time) == before.hist().value(time));
            }
        }
        assert forall|time: nat| reset.suffix.last <= time <= at && links.installed().is_none() implies
            #[trigger] after.hist().value(time) == INIT by {}
        Self { binding: old.binding, links, pending, notices, published: old.published, seal: old.seal }
    }

    proof fn preserve_custody_change(
        self, old: Self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    )
        requires
            old.valid(cursor, suffix, reset), self.binding == old.binding,
            self.published == old.published, self.seal == old.seal,
            self.links.front() == old.links.front(),
            self.links.pending(self.binding.cut) == old.links.pending(old.binding.cut),
            self.links.installed() == old.links.installed(),
            self.links.valid(self.binding), Self::accounts_for(self.binding, self.links, self.pending),
            self.notices.valid(self.binding, self.pending, self.seal, self.links.installed()),
        ensures self.valid(cursor, suffix, reset),
    {
        reveal(EpochSegments::valid);
    }

    #[verifier::rlimit(12)]
    pub(in crate::pool::banked_lifo) proof fn checkout_suffix(
        tracked self, tracked drain: Option<BackedDrain>, view: ThreadView,
        tracked backing: &mut BackingState, registry: InstanceId,
        cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    ) -> (tracked out: (Self, Option<PendingSuffix>, Option<OwnedChain>, Option<BackedDrain>, Option<ReleasedBacking>))
        requires
            self.pending.covered(registry), BackingPred::well_formed(*old(backing), registry),
            self.valid(cursor, suffix, reset), view.contains(self.binding.origin),
            drain.is_some() ==> {
                let (ticket, handle) = drain.unwrap();
                &&& self.pending.owns_drain(ticket)
                &&& handle.instance_id() == registry
                &&& handle.key() == self.pending.support_key(MemberId::Drain)
            },
        ensures
            BackingPred::well_formed(*final(backing), registry), final(backing).0 == old(backing).0,
            out.0.pending.covered(registry), out.4.is_some() == out.2.is_some(),
            out.4.is_some() ==> released_for(out.4.unwrap(), drain.unwrap().1),
            out.0.valid(cursor, suffix, reset), out.0.binding == self.binding,
            out.0.links.installed() == self.links.installed(),
            out.1.is_some() == self.links.installed().is_some(),
            out.1.is_some() ==> {
                let witness = self.links.installed().unwrap();
                &&& out.1.unwrap().value() == (witness.timestamp, witness.slot)
                &&& out.1.unwrap().instance_id() == self.binding.pending
            },
            out.2.is_some() == (out.1.is_some() && drain.is_some()),
            out.2.is_some() ==> {
                let chain = out.2.unwrap();
                &&& chain.valid(self.binding.directory, view)
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& top(chain.order) == out.1.unwrap().value().1
            },
            out.3 == if out.1.is_none() { drain } else { None },
    {
        self.facts(cursor, suffix, reset);
        if self.notices.suffix.is_none() {
            return (self, None, None, drain, None);
        }
        let tracked witness = self.notices.suffix.tracked_borrow().clone();
        if !drain.is_some() {
            return (self, Some(witness), None, None, None);
        }
        let tracked (ticket, handle) = drain.tracked_unwrap();
        let old = self;
        let tracked EpochSegments { binding, links, pending, notices, published, seal } = self;
        let tracked (remaining, pending, chain, released) =
            Self::take_suffix_chain(binding, links, pending, ticket, view, backing, registry, handle);
        let tracked rest = Self { binding, links: remaining, pending, notices, published, seal };
        rest.preserve_custody_change(old, cursor, suffix, reset);
        (rest, Some(witness), Some(chain), None, Some(released))
    }

    #[verifier::rlimit(10)]
    proof fn take_suffix_chain(
        binding: EpochBinding, tracked links: EpochLinks, tracked mut pending: PendingEpoch,
        tracked ticket: DrainEntitlement, view: ThreadView,
        tracked backing: &mut BackingState, registry: InstanceId, tracked handle: MemberHandle,
    ) -> (tracked result: (EpochLinks, PendingEpoch, OwnedChain, ReleasedBacking))
        requires
            pending.covered(registry), BackingPred::well_formed(*old(backing), registry),
            handle.instance_id() == registry, handle.key() == pending.support_key(MemberId::Drain),
            links.valid(binding), Self::accounts_for(binding, links, pending), pending.owns_drain(ticket),
            links.installed().is_some(), pending.installed().is_some(), view.contains(binding.origin),
        ensures
            BackingPred::well_formed(*final(backing), registry), final(backing).0 == old(backing).0,
            result.1.covered(registry), released_for(result.3, handle),
            result.0.valid(binding), Self::accounts_for(binding, result.0, result.1),
            result.0.front() == links.front(), result.0.pending(binding.cut) == links.pending(binding.cut),
            result.0.installed() == links.installed(),
            result.1.binding() == pending.binding(), result.1.sealed() == pending.sealed(),
            result.1.installed() == pending.installed(),
            result.2.valid(binding.directory, view), result.2.order.len() == ticket.cut(),
            top(result.2.order) == links.installed().unwrap().slot,
    {
        pending.observe_drain(&ticket);
        assert(links.suffix_custody().is_some());
        assert(ticket.cut() == binding.cut);
        let tracked member = pending.withdraw_support(registry, MemberId::Drain);
        let tracked (issue, released) = BackingPred::complete(backing, member, handle);
        pending.take_suffix(ticket, issue);
        let tracked (remaining, chain) = links.take_suffix(binding);
        chain.preserve_view(binding.directory, binding.origin, view);
        (remaining, pending, chain, released)
    }

    pub closed spec fn empty_for_retirement(self) -> bool {
        self.drained() && self.links.owns_no_links()
    }

    pub(in crate::pool::banked_lifo) proof fn prove_drained(
        self, cursor: AtomicPointsTo<u64>, suffix: AtomicPointsTo<u32>, reset: EpochReset,
    )
        requires
            self.valid(cursor, suffix, reset),
            self.pending.pending() == 0, self.pending.suffix().is_none(),
        ensures self.empty_for_retirement(), self.drained(), self.links.owns_no_links(),
    {
        self.facts(cursor, suffix, reset);
        let links = self.links;
        assert(self.drained());
        let chain = if links.whole.is_some() { links.whole.unwrap() } else { links.prefix.unwrap().links };
        assert(chain.order.len() == 0);
        assert forall|slot: nat| #[trigger] chain.owners.dom().contains(slot) implies false by {
            assert(chain.order.contains(slot as u32));
        }
        assert(chain.owners.dom().is_empty());
    }

    pub(in crate::pool::banked_lifo) open spec fn drained(self) -> bool {
        &&& self.links.pending(self.binding.cut) == 0
        &&& self.links.suffix_custody().is_none()
        &&& self.links.installed().is_none() ==> self.binding.cut == 0
    }
}

} // verus!
