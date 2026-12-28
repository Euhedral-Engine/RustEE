// verus: proven
//! Ownership and validation of the pending prefix and detached suffix.

use super::super::link::NextLink;
use super::super::word::{END, INIT};
use super::chain::{LinkDirectory, OwnedChain, owns_write, top};
use super::epoch_refs::EpochIdentity;
use super::link_model::{ChainWalk, LinkOwner, SeenLink, describes_links, matches_publication};
use super::pending::PendingBindingData;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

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

    pub(in crate::pool::banked_lifo) open spec fn attached(
        self, attachment: Option<InstanceId>, ordinal: nat, view: ThreadView,
    ) -> bool {
        self.links.attached(attachment, ordinal, view)
    }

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

    #[verifier::rlimit(15)]
    pub(in crate::pool::banked_lifo) proof fn pop(
        tracked self, directory: LinkDirectory, view: ThreadView,
    ) -> (tracked result: (Self, LinkOwner))
        requires self.valid(directory, view), self.order().len() > 0,
        ensures
            result.0.valid(directory, view),
            result.0.order() == self.order().drop_first(),
            result.0.links.entries() == self.links.entries().drop_first(),
            result.0.links.owners == self.links.owners.remove(self.front() as nat),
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
        let tracked remaining = OwnedChain { owners: links, order: tail };
        self.links.retains_tail(remaining);
        (Self { links: remaining, terminal: self.terminal() }, owner)
    }
}

pub ghost struct EpochBinding {
    pub identity: EpochIdentity,
    pub pending: InstanceId,
    pub directory: LinkDirectory,
    pub origin: ThreadView,
    pub cut: u32,
    pub limit: u32,
    pub attachment: Option<InstanceId>,
    pub ordinal: nat,
}

impl EpochBinding {
    pub(in crate::pool::banked_lifo) open spec fn data(self) -> PendingBindingData {
        PendingBindingData {
            identity: self.identity, directory: self.directory, origin: self.origin,
            cut: self.cut, limit: self.limit, attachment: self.attachment, ordinal: self.ordinal,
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

    pub(in crate::pool::banked_lifo) open spec fn pending_entries(self, cut: u32) -> Seq<(u32, Option<nat>)> {
        if self.whole.is_some() {
            self.whole.unwrap().entries().take(self.pending(cut))
        } else { self.prefix.unwrap().links.entries() }
    }

    pub(in crate::pool::banked_lifo) open spec fn drain_entries(self, cut: u32) -> Seq<(u32, Option<nat>)> {
        if self.whole.is_some() {
            self.whole.unwrap().entries().skip(self.pending(cut))
        } else if self.suffix.is_some() {
            self.suffix.unwrap().entries()
        } else { Seq::empty() }
    }

    pub(in crate::pool::banked_lifo) open spec fn drain_order(self, cut: u32) -> Seq<u32> {
        if self.whole.is_some() {
            let order = self.whole.unwrap().order;
            order.skip(order.len() - cut)
        } else if self.suffix.is_some() {
            self.suffix.unwrap().order
        } else { Seq::empty() }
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
            &&& self.whole.unwrap().attached(binding.attachment, binding.ordinal, binding.origin)
            &&& binding.cut <= self.whole.unwrap().order.len()
        } else {
            let prefix = self.prefix.unwrap();
            let witness = self.witness.unwrap();
            &&& self.prefix.is_some() && self.witness.is_some()
            &&& binding.cut > 0 && witness.identity == binding.identity
            &&& prefix.valid(binding.directory, binding.origin)
            &&& prefix.attached(binding.attachment, binding.ordinal, binding.origin)
            &&& prefix.terminal() == witness.slot
            &&& self.suffix.is_some() ==> {
                let suffix = self.suffix.unwrap();
                &&& suffix.valid(binding.directory, binding.origin)
                &&& suffix.attached(binding.attachment, binding.ordinal, binding.origin)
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
            installed.drain_order(binding.cut) == self.drain_order(binding.cut),
            installed.pending_entries(binding.cut) == self.pending_entries(binding.cut),
            installed.drain_entries(binding.cut) == self.drain_entries(binding.cut),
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
        assert(suffix.order =~= self.drain_order(binding.cut));
        assert(suffix.order[0] == chain.order[(chain.order.len() - binding.cut) as int]);
        assert forall|at: int| 0 <= at < prefix.order().len() implies {
            let slot = (#[trigger] prefix.order()[at]) as nat;
            prefix.owner(slot).attached_to(binding.attachment, slot, binding.ordinal, binding.origin)
        } by {
            assert(prefix.order()[at] == chain.order[at]);
        }
        assert forall|at: int| 0 <= at < suffix.order.len() implies {
            let slot = (#[trigger] suffix.order[at]) as nat;
            suffix.owners[slot].attached_to(binding.attachment, slot, binding.ordinal, binding.origin)
        } by {
            let split = (chain.order.len() - binding.cut) as int;
            assert(suffix.order[at] == chain.order[split + at]);
            assert(suffix.order.contains(suffix.order[at]));
            assert(suffix.owners.dom().contains(suffix.order[at] as nat));
        }
        assert(prefix.links.entries() =~= self.pending_entries(binding.cut)) by {
            assert forall|i: int| 0 <= i < prefix.order().len() implies
                #[trigger] prefix.links.entries()[i] == chain.entries()[i] by {
                assert(prefix.order()[i] == chain.order[i]);
                assert(prefix.owner(prefix.order()[i] as nat) == chain.owners[chain.order[i] as nat]);
            }
        }
        assert(suffix.entries() =~= self.drain_entries(binding.cut)) by {
            assert forall|i: int| 0 <= i < suffix.order.len() implies
                #[trigger] suffix.entries()[i] == chain.entries()[i + prefix.order().len()] by {
                assert(suffix.order[i] == chain.order[i + prefix.order().len()]);
                assert(suffix.order.contains(suffix.order[i]));
                assert(suffix.owners.dom().contains(suffix.order[i] as nat));
            }
        }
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

    #[verifier::rlimit(15)]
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
            result.0.drain_order(binding.cut) == self.drain_order(binding.cut),
            result.0.drain_entries(binding.cut) == self.drain_entries(binding.cut),
            result.0.pending_entries(binding.cut) == self.pending_entries(binding.cut).drop_first(),
            self.pending_entries(binding.cut)[0] == (self.front(), result.1.stamp()),
            result.0.installed() == self.installed(),
            result.0.suffix_custody() == self.suffix_custody(),
            result.0.front() == read.receipt.element().1,
            result.1 == self.owner(),
            result.1.write.value().at == read.load.timestamp,
            result.1.write.value().successor == read.receipt.element().1,
            owns_write(binding.directory, self.front() as nat, result.1, view),
            result.1.attached_to(binding.attachment, self.front() as nat, binding.ordinal, view),
    {
        let directory = binding.directory;
        let origin = binding.origin;
        let ghost popped = self.front();
        let tracked owner;
        if self.whole.is_some() {
            let tracked chain = self.whole.tracked_take();
            let ghost prior = chain;
            let tracked (next, taken) = chain.pop(directory, origin);
            OwnedChain::attached_after_pop(prior, next, taken, binding.attachment, binding.ordinal, origin);
            assert(next.order.skip(next.order.len() - binding.cut) =~= prior.order.skip(prior.order.len() - binding.cut));
            let split = prior.order.len() - binding.cut;
            assert(next.entries().take(split - 1) =~= prior.entries().take(split).drop_first());
            assert(next.entries().skip(split - 1) =~= prior.entries().skip(split));
            self.whole = Some(next);
            owner = taken;
        } else {
            let tracked prefix = self.prefix.tracked_take();
            let ghost prior = prefix.links;
            let tracked (next, taken) = prefix.pop(directory, origin);
            OwnedChain::attached_after_pop(prior, next.links, taken, binding.attachment, binding.ordinal, origin);
            self.prefix = Some(next);
            owner = taken;
        }
        ThreadView::contains_trans(view, initial, origin);
        owner.point.get_timestamp_monotonic(initial, origin);
        read.point.get_timestamp_loc(owner.point, initial);
        matches_publication(&owner, read, initial);
        owner.point.get_timestamp_monotonic(view, origin);
        owner.preserve_attachment(binding.attachment, popped as nat, binding.ordinal, origin, view);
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
            result.1.order == self.drain_order(binding.cut),
            result.1.entries() == self.drain_entries(binding.cut),
            result.0.pending_entries(binding.cut) == self.pending_entries(binding.cut),
            result.1.valid(binding.directory, binding.origin),
            result.1.attached(binding.attachment, binding.ordinal, binding.origin),
            result.1.order.len() == binding.cut, top(result.1.order) == self.installed().unwrap().slot,
    {
        let tracked suffix = self.suffix.tracked_take();
        (self, suffix)
    }
}

} // verus!
