// verus: proven
//! Ownership of a chain of published successor links.

use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;
use vstd::tokens::UniqueValueToken;

use super::super::link::{NextLink, initial_links};
use super::super::word::END;
use super::lemma_len_subset;
use super::link_model::{LinkOwner, LinkPublication, SeenLink, matches_publication};

euhedral_weak_memory::objective_tokens!(chain_storage { Instance, state });

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::pool) type LinkDirectory = Map<nat, (CellId, InstanceId)>;

pub tracked struct OwnedChain {
    pub tracked owners: Map<nat, LinkOwner>,
    pub ghost order: Seq<u32>,
}

pub(in crate::pool::banked_lifo) tracked enum ChainEdit {
    Preserve,
    Push(tracked LinkOwner),
    Pop(tracked SeenLink, ghost ThreadView),
    Detach,
}

pub(in crate::pool::banked_lifo) tracked struct ChainEditResult {
    pub tracked owner: Option<LinkOwner>,
    pub tracked chain: Option<OwnedChain>,
}

impl ChainEdit {
    pub(in crate::pool::banked_lifo) open spec fn valid(
        self, directory: LinkDirectory, before: ThreadView, current: u32, next: u32,
        publication: Option<LinkPublication>,
    ) -> bool {
        match self {
            Self::Preserve => current == next,
            Self::Push(owner) => next < END && owns_write(directory, next as nat, owner, before)
                && owner.write.value().successor == current,
            Self::Pop(seen, read_view) => {
                let link = publication.unwrap();
                &&& current < END
                &&& publication.is_some()
                &&& link.seen(read_view)
                &&& link.point.loc() == seen.point.loc()
                &&& link.id == seen.receipt.instance_id()
                &&& seen.witnessed()
                &&& seen.point.get_timestamp(read_view).is_some()
                &&& seen.point.get_timestamp(read_view).unwrap() <= seen.load.timestamp
                &&& next == seen.receipt.element().1
            },
            Self::Detach => next == END,
        }
    }
}

impl ChainEditResult {
    pub(in crate::pool::banked_lifo) proof fn lost(tracked edit: ChainEdit) -> (tracked result: Self)
        ensures result.describes(edit, false, 0, Map::empty(), arbitrary()),
    {
        let tracked owner = match edit {
            ChainEdit::Push(owner) => Some(owner),
            _ => None,
        };
        Self { owner, chain: None }
    }

    pub(in crate::pool::banked_lifo) open spec fn describes(
        self, requested: ChainEdit, applied: bool, previous: u32, directory: LinkDirectory, view: ThreadView,
    ) -> bool {
        if applied {
            match requested {
                ChainEdit::Preserve | ChainEdit::Push(_) => self.owner.is_none() && self.chain.is_none(),
                ChainEdit::Pop(seen, _) => {
                    let owner = self.owner.unwrap();
                    &&& self.owner.is_some()
                    &&& self.chain.is_none()
                    &&& owns_write(directory, previous as nat, owner, view)
                    &&& owner.write.value().at == seen.load.timestamp
                    &&& owner.write.value().successor == seen.receipt.element().1
                },
                ChainEdit::Detach => {
                    let detached = self.chain.unwrap();
                    &&& self.owner.is_none()
                    &&& self.chain.is_some()
                    &&& detached.valid(directory, view)
                    &&& top(detached.order) == previous
                },
            }
        } else {
            &&& self.chain.is_none()
            &&& self.owner == match requested { ChainEdit::Push(owner) => Some(owner), _ => None }
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn publication_in(
    directory: LinkDirectory, slot: u32, publication: Option<LinkPublication>,
) -> bool {
    &&& publication.is_some() == (slot != END)
    &&& publication.is_some() ==> {
        let link = publication.unwrap();
        &&& directory.dom().contains(slot as nat)
        &&& directory[slot as nat] == (link.point.loc(), link.id)
    }
}

pub(in crate::pool) open spec fn top(order: Seq<u32>) -> u32 {
    if order.len() == 0 { END } else { order[0] }
}

pub(in crate::pool) open spec fn successor(order: Seq<u32>, at: int) -> u32 {
    if at + 1 == order.len() { END } else { order[at + 1] }
}

pub(in crate::pool) open spec fn owns_write(
    directory: LinkDirectory, index: nat, owner: LinkOwner, view: ThreadView,
) -> bool {
    &&& directory.dom().contains(index)
    &&& owner.valid()
    &&& owner.point.loc() == directory[index].0
    &&& owner.write.instance_id() == directory[index].1
    &&& owner.point.get_timestamp(view).is_some()
    &&& owner.write.value().at <= owner.point.get_timestamp(view).unwrap()
}

pub(in crate::pool::banked_lifo) open spec fn initial_directory(
    links: Seq<NextLink>, domain: Set<nat>,
) -> LinkDirectory {
    Map::new(domain, |idx: nat| (links[idx as int].loc(), links[idx as int].history_id()))
}

pub(in crate::pool::banked_lifo) open spec fn initial_order(capacity: u32, full: bool) -> Seq<u32> {
    if full {
        Seq::new(capacity as nat, |idx: int| if 0 <= idx < capacity { idx as u32 } else { END })
    } else {
        Seq::empty()
    }
}

proof fn relate_head_and_tail(head: u32, tail: Seq<u32>, whole: Seq<u32>)
    requires whole == seq![head] + tail,
    ensures
        forall|slot: u32| #[trigger] whole.contains(slot) <==> slot == head || tail.contains(slot),
        whole.no_duplicates() <==> tail.no_duplicates() && !tail.contains(head),
{
    assert(whole[0] == head);
    assert forall|slot: u32| #[trigger] whole.contains(slot) <==> slot == head || tail.contains(slot) by {
        if whole.contains(slot) {
            let index = choose|index: int| 0 <= index < whole.len() && whole[index] == slot;
            if index > 0 {
                assert(tail[index - 1] == slot);
            }
        }
        if tail.contains(slot) {
            let index = choose|index: int| 0 <= index < tail.len() && tail[index] == slot;
            assert(whole[index + 1] == slot);
        }
    }
    if whole.no_duplicates() {
        assert forall|a: int, b: int| 0 <= a < tail.len() && 0 <= b < tail.len() && a != b implies
            #[trigger] tail[a] != #[trigger] tail[b] by {
            assert(tail[a] == whole[a + 1]);
            assert(tail[b] == whole[b + 1]);
        }
        if tail.contains(head) {
            let index = choose|index: int| 0 <= index < tail.len() && tail[index] == head;
            assert(whole[index + 1] != whole[0]);
        }
    }
    if tail.no_duplicates() && !tail.contains(head) {
        assert forall|a: int, b: int| 0 <= a < whole.len() && 0 <= b < whole.len() && a != b implies
            #[trigger] whole[a] != #[trigger] whole[b] by {
            if a == 0 {
                assert(tail[b - 1] != head);
            } else if b == 0 {
                assert(tail[a - 1] != head);
            } else {
                assert(tail[a - 1] != tail[b - 1]);
            }
        }
    }
}

impl OwnedChain {
    pub(in crate::pool) open spec fn entries(self) -> Seq<(u32, Option<nat>)> {
        Seq::new(self.order.len(), |i: int| {
            let slot = self.order[i];
            (slot, self.owners[slot as nat].stamp())
        })
    }

    /// Retaining the same owners for a suffix preserves its entire sequence of
    /// occurrences, even if an old publication had the same numeric slot.
    pub(in crate::pool::banked_lifo) proof fn retains_tail(self, tail: Self)
        requires
            self.order.no_duplicates(), self.order.len() > 0,
            tail.order == self.order.drop_first(),
            tail.owners == self.owners.remove(self.order[0] as nat),
        ensures tail.entries() == self.entries().drop_first(),
    {
        assert(tail.entries() =~= self.entries().drop_first()) by {
            assert forall|i: int| 0 <= i < tail.order.len() implies
                #[trigger] tail.entries()[i] == self.entries()[i + 1] by {
                assert(tail.order[i] == self.order[i + 1]);
                assert(self.order[0] != self.order[i + 1]);
            }
        }
    }

    pub(in crate::pool) open spec fn attached(
        self, attachment: Option<InstanceId>, ordinal: nat, view: ThreadView,
    ) -> bool {
        forall|at: int| 0 <= at < self.order.len() ==> {
            let slot = (#[trigger] self.order[at]) as nat;
            self.owners[slot].attached_to(attachment, slot, ordinal, view)
        }
    }

    pub(in crate::pool) proof fn preserve_attached(
        self, attachment: Option<InstanceId>, ordinal: nat, before: ThreadView, after: ThreadView,
    )
        requires self.attached(attachment, ordinal, before), after.contains(before),
        ensures self.attached(attachment, ordinal, after),
    {
        assert forall|at: int| 0 <= at < self.order.len() implies {
            let slot = (#[trigger] self.order[at]) as nat;
            self.owners[slot].attached_to(attachment, slot, ordinal, after)
        } by {
            let slot = self.order[at] as nat;
            assert(self.owners[slot].attached_to(attachment, slot, ordinal, before));
            self.owners[slot].preserve_attachment(attachment, slot, ordinal, before, after);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn attached_after_push(
        prior: Self, updated: Self, owner: LinkOwner, slot: u32,
        attachment: Option<InstanceId>, ordinal: nat, before: ThreadView, after: ThreadView,
    )
        requires
            prior.attached(attachment, ordinal, after),
            owner.attached_to(attachment, slot as nat, ordinal, before),
            after.contains(before),
            updated.order == seq![slot] + prior.order,
            updated.owners == prior.owners.insert(slot as nat, owner),
            updated.order.no_duplicates(),
        ensures updated.attached(attachment, ordinal, after),
    {
        owner.preserve_attachment(attachment, slot as nat, ordinal, before, after);
        assert forall|at: int| 0 <= at < updated.order.len() implies {
            let node = (#[trigger] updated.order[at]) as nat;
            updated.owners[node].attached_to(attachment, node, ordinal, after)
        } by {
            if at == 0 {
                assert(updated.order[0] == slot);
            } else {
                assert(updated.order[at] == prior.order[at - 1]);
                assert(updated.order[at] != updated.order[0]);
            }
        }
    }

    pub(in crate::pool::banked_lifo) proof fn attached_after_pop(
        prior: Self, updated: Self, taken: LinkOwner,
        attachment: Option<InstanceId>, ordinal: nat, view: ThreadView,
    )
        requires
            prior.attached(attachment, ordinal, view),
            prior.order.len() > 0,
            prior.order.no_duplicates(),
            updated.order == prior.order.drop_first(),
            updated.owners == prior.owners.remove(prior.order[0] as nat),
            taken == prior.owners[prior.order[0] as nat],
        ensures
            updated.attached(attachment, ordinal, view),
            taken.attached_to(attachment, prior.order[0] as nat, ordinal, view),
    {
        assert(prior.owners[prior.order[0] as nat].attached_to(attachment, prior.order[0] as nat, ordinal, view));
        assert forall|at: int| 0 <= at < updated.order.len() implies {
            let node = (#[trigger] updated.order[at]) as nat;
            updated.owners[node].attached_to(attachment, node, ordinal, view)
        } by {
            assert(updated.order[at] == prior.order[at + 1]);
            assert(prior.order[at + 1] != prior.order[0]);
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn top_publication(self) -> Option<LinkPublication> {
        if self.order.len() == 0 { None } else { Some(self.owners[self.order[0] as nat].publication()) }
    }

    pub(in crate::pool::banked_lifo) proof fn publish_top(
        self, directory: LinkDirectory, view: ThreadView,
    )
        requires self.valid(directory, view),
        ensures
            publication_in(directory, top(self.order), self.top_publication()),
            self.top_publication().is_some() ==> {
                &&& self.top_publication().unwrap().seen(view)
                &&& self.top_publication().unwrap().witnessed()
            },
    {
        if self.order.len() > 0 {
            let head = self.order[0] as nat;
            assert(owns_write(directory, head, self.owners[head], view));
        }
    }

    pub(in crate::pool::banked_lifo) proof fn from_initial_links(
        links: Seq<NextLink>,
        tracked owners: Map<nat, LinkOwner>,
        view: ThreadView,
        capacity: u32,
        full: bool,
        ns: int,
    ) -> (tracked result: (Self, Map<nat, LinkOwner>))
        requires
            initial_links(links, owners, view, capacity, full, ns),
            links.len() == capacity,
        ensures
            result.0.valid(initial_directory(links, owners.dom()), view),
            result.0.order == initial_order(capacity, full),
            if full {
                result.0.owners == owners && result.1.dom().is_empty()
            } else {
                result.0.owners.dom().is_empty() && result.1 == owners
            },
    {
        let directory = initial_directory(links, owners.dom());
        let order = initial_order(capacity, full);
        if !full {
            return (Self::empty(directory, view), owners);
        }
        assert(order.no_duplicates());
        assert forall|slot: nat| #[trigger] owners.dom().contains(slot) <==>
            slot < END && order.contains(slot as u32) by {
            if slot < capacity {
                assert(order[slot as int] == slot as u32);
            }
            if slot < END && order.contains(slot as u32) {
                let idx = choose|i: int| 0 <= i < order.len() && order[i] == slot as u32;
                assert(order[idx] == idx as u32);
            }
        }
        assert forall|at: int| 0 <= at < order.len() implies {
            let slot = (#[trigger] order[at]) as nat;
            &&& slot < END
            &&& owns_write(directory, slot, owners[slot], view)
            &&& owners[slot].write.value().successor == successor(order, at)
        } by {
            let idx = at as nat;
            let link = links[at];
            assert(link.current_write_seen(owners[idx], view));
            assert(directory[idx] == (link.loc(), link.history_id()));
        }
        (Self { owners, order }, Map::tracked_empty())
    }

    pub(in crate::pool) open spec fn valid(self, directory: LinkDirectory, view: ThreadView) -> bool {
        let order = self.order;
        &&& order.no_duplicates()
        &&& forall|slot: nat| #[trigger] self.owners.dom().contains(slot) <==> slot < END
            && order.contains(slot as u32)
        &&& forall|at: int| 0 <= at < order.len() ==> {
            let slot = (#[trigger] order[at]) as nat;
            &&& slot < END
            &&& owns_write(directory, slot, self.owners[slot], view)
            &&& self.owners[slot].write.value().successor == successor(order, at)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn empty(
        directory: LinkDirectory, view: ThreadView,
    ) -> (tracked chain: Self)
        ensures chain.order.len() == 0, chain.valid(directory, view),
    {
        Self { owners: Map::tracked_empty(), order: Seq::empty() }
    }

    pub(in crate::pool) proof fn preserve_view(
        self,
        directory: LinkDirectory,
        before: ThreadView,
        after: ThreadView,
    )
        requires self.valid(directory, before), after.contains(before),
        ensures self.valid(directory, after),
    {
        assert forall|at: int| 0 <= at < self.order.len() implies {
            let slot = (#[trigger] self.order[at]) as nat;
            owns_write(directory, slot, self.owners[slot], after)
        } by {
            let owner = self.owners[self.order[at] as nat];
            owner.point.get_timestamp_monotonic(after, before);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn apply(
        tracked self,
        tracked edit: ChainEdit,
        directory: LinkDirectory,
        before: ThreadView,
        after: ThreadView,
        next: u32,
    ) -> (tracked result: (Self, ChainEditResult))
        requires
            self.valid(directory, after),
            after.contains(before),
            edit.valid(directory, before, top(self.order), next, self.top_publication()),
        ensures
            result.0.valid(directory, after),
            top(result.0.order) == next,
            result.1.describes(edit, true, top(self.order), directory, after),
            match edit {
                ChainEdit::Push(owner) => result.0.top_publication() == Some(owner.publication())
                    && result.0.order == seq![next] + self.order
                    && result.0.entries() == seq![(next, owner.stamp())] + self.entries()
                    && result.0.owners == self.owners.insert(next as nat, owner),
                ChainEdit::Pop(_, _) => result.0.order == self.order.drop_first()
                    && result.0.entries() == self.entries().drop_first()
                    && self.entries()[0] == (self.order[0], result.1.owner.unwrap().stamp())
                    && result.0.owners == self.owners.remove(self.order[0] as nat)
                    && result.1.owner == Some(self.owners[self.order[0] as nat])
                    && self.top_publication() == Some(result.1.owner.unwrap().publication()),
                ChainEdit::Preserve => result.0 == self,
                ChainEdit::Detach => result.1.chain == Some(self) && result.0.order.len() == 0,
            },
    {
        match edit {
            ChainEdit::Preserve => (self, ChainEditResult { owner: None, chain: None }),
            ChainEdit::Push(owner) => {
                owner.publication().preserve(before, after);
                (self.push(owner, next, directory, after), ChainEditResult { owner: None, chain: None })
            }
            ChainEdit::Pop(seen, read_view) => {
                let publication = self.top_publication().unwrap();
                let tracked (remaining, owner) = self.pop(directory, after);
                assert(owner.publication() == publication);
                publication.point.get_timestamp_loc(seen.point, read_view);
                matches_publication(&owner, &seen, read_view);
                (remaining, ChainEditResult { owner: Some(owner), chain: None })
            }
            ChainEdit::Detach => (Self::empty(directory, after), ChainEditResult { owner: None, chain: Some(self) }),
        }
    }

    pub(in crate::pool::banked_lifo) proof fn push(
        tracked self,
        tracked owner: LinkOwner,
        slot: u32,
        directory: LinkDirectory,
        view: ThreadView,
    ) -> (tracked updated: Self)
        requires
            self.valid(directory, view),
            slot < END,
            owns_write(directory, slot as nat, owner, view),
            owner.write.value().successor == top(self.order),
        ensures updated.valid(directory, view), updated.order == seq![slot] + self.order,
            updated.owners == self.owners.insert(slot as nat, owner),
            updated.top_publication() == Some(owner.publication()),
            updated.entries() == seq![(slot, owner.stamp())] + self.entries(),
    {
        let tracked mut owners = self.owners;
        let tracked mut owner = owner;
        if owners.dom().contains(slot as nat) {
            let tracked duplicate = owners.tracked_remove(slot as nat);
            assert(owns_write(directory, slot as nat, duplicate, view));
            assert(owner.write.instance_id() == duplicate.write.instance_id());
            owner.write.unique(&duplicate.write);
            assert(false);
        }
        let order = seq![slot] + self.order;
        owners.tracked_insert(slot as nat, owner);
        assert(!self.order.contains(slot));
        relate_head_and_tail(slot, self.order, order);
        assert forall|node: nat| #[trigger] owners.dom().contains(node) <==>
            node < END && order.contains(node as u32) by {
            assert(self.owners.dom().contains(node) <==> node < END && self.order.contains(node as u32));
            if node < END && node as u32 == slot {
                assert(node == slot as nat);
            }
        }
        assert forall|at: int| 0 <= at < order.len() implies {
            let node = (#[trigger] order[at]) as nat;
            &&& node < END
            &&& owns_write(directory, node, owners[node], view)
            &&& owners[node].write.value().successor == successor(order, at)
        } by {
            if at > 0 {
                assert(order[at] == self.order[at - 1]);
            }
        }
        let tracked next = Self { owners, order };
        let expected = seq![(slot, owner.stamp())] + self.entries();
        assert(next.entries() =~= expected) by {
            assert forall|i: int| 0 <= i < order.len() implies
                #[trigger] next.entries()[i] == expected[i] by {
                if i > 0 {
                    assert(order[i] == self.order[i - 1]);
                    assert(order[i] != slot);
                    assert(expected[i] == self.entries()[i - 1]);
                }
            }
        }
        next
    }

    pub(in crate::pool::banked_lifo) proof fn pop(
        tracked self,
        directory: LinkDirectory,
        view: ThreadView,
    ) -> (tracked result: (Self, LinkOwner))
        requires self.valid(directory, view), self.order.len() > 0,
        ensures
            result.0.valid(directory, view),
            result.0.order == self.order.drop_first(),
            result.0.entries() == self.entries().drop_first(),
            self.entries()[0] == (self.order[0], result.1.stamp()),
            result.0.owners == self.owners.remove(self.order[0] as nat),
            owns_write(directory, self.order[0] as nat, result.1, view),
            result.1 == self.owners[self.order[0] as nat],
            result.1.write.value().successor == top(result.0.order),
    {
        let tracked mut owners = self.owners;
        let slot = self.order[0] as nat;
        let order = self.order.drop_first();
        let tracked owner = owners.tracked_remove(slot);
        assert(self.order =~= seq![self.order[0]] + order);
        relate_head_and_tail(self.order[0], order, self.order);
        assert forall|node: nat| #[trigger] owners.dom().contains(node) <==>
            node < END && order.contains(node as u32) by {
            assert(self.owners.dom().contains(node) <==> node < END && self.order.contains(node as u32));
            if node < END && node as u32 == self.order[0] {
                assert(node == slot);
            }
        }
        assert forall|at: int| 0 <= at < order.len() implies {
            let node = (#[trigger] order[at]) as nat;
            &&& node < END
            &&& owns_write(directory, node, owners[node], view)
            &&& owners[node].write.value().successor == successor(order, at)
        } by {
            assert(order[at] == self.order[at + 1]);
        }
        let tracked tail = Self { owners, order };
        self.retains_tail(tail);
        (tail, owner)
    }
}


impl OwnedChain {
    pub(in crate::pool::banked_lifo) proof fn bound_to_directory(
        self, directory: LinkDirectory, view: ThreadView, capacity: u32,
    )
        requires
            self.valid(directory, view),
            forall|slot: nat| #[trigger] directory.dom().contains(slot) ==> slot < capacity,
        ensures
            self.order.len() <= capacity,
            forall|index: int| 0 <= index < self.order.len() ==> #[trigger] self.order[index] < capacity,
    {
        let order = self.order;
        assert forall|index: int| 0 <= index < order.len() implies #[trigger] order[index] < capacity by {
            assert(owns_write(directory, order[index] as nat, self.owners[order[index] as nat], view));
        }
        let dense = initial_order(capacity, true);
        assert(dense.no_duplicates());
        dense.unique_seq_to_set();
        order.unique_seq_to_set();
        assert(order.to_set().subset_of(dense.to_set())) by {
            assert forall|slot: u32| #[trigger] order.to_set().contains(slot) implies dense.to_set().contains(slot) by {
                assert(order.contains(slot));
                let index = choose|i: int| 0 <= i < order.len() && #[trigger] order[i] == slot;
                assert(order[index] < capacity);
                assert(dense[slot as int] == slot);
                assert(dense.contains(slot));
            }
        }
        lemma_len_subset(order.to_set(), dense.to_set());
    }
}

} // verus!

tokenized_state_machine! {
    chain_storage {
        fields {
            #[sharding(constant)]
            pub initial: OwnedChain,
            #[sharding(variable)]
            pub state: Option<OwnedChain>,
            #[sharding(storage_map)]
            pub stored: Map<nat, LinkOwner>,
        }

        #[invariant]
        pub fn contents_match(&self) -> bool {
            match self.state {
                Some(chain) => chain.owners == self.stored,
                None => self.stored.dom().is_empty(),
            }
        }

        init! {
            initialize(chain: OwnedChain) {
                init initial = chain;
                init state = Some(chain);
                init stored = chain.owners;
            }
        }

        transition! {
            take(chain: OwnedChain) {
                require(pre.state == Some(chain));
                withdraw stored -= (chain.owners);
                update state = None;
            }
        }

        transition! {
            put(chain: OwnedChain) {
                require(pre.state.is_none());
                deposit stored += (chain.owners);
                update state = Some(chain);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, chain: OwnedChain) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, chain: OwnedChain) {}

        #[inductive(put)]
        fn put_inductive(pre: Self, post: Self, chain: OwnedChain) {
            assert(pre.stored =~= Map::empty());
            assert(post.stored =~= chain.owners);
        }
    }
}
