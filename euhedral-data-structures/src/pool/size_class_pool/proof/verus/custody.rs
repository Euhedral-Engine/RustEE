// verus: proven
//! Custody of a published value together with the link permission for its index.

use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::tokens::UniqueValueToken;

use super::super::super::EMPTY_INDEX;
use super::super::super::value_slots::{
    LinkOwner, PublishedValue, SlotActors, SlotReturn, ValueSlots,
};
use crate::pool::banked_lifo::trusted::ActorPhase;
use vstd::tokens::InstanceId;

verus! {

/// The exact published value lease and the link permission of the same index and pool.
///
/// The pair travels as one unit: it is inserted by a push, handed out by a pop and moved to a
/// detached chain by a detach, and it is never split between two holders.
pub(in crate::pool::size_class_pool) tracked struct SlotPair {
    pub(in crate::pool::size_class_pool) tracked value: PublishedValue,
    pub(in crate::pool::size_class_pool) tracked link: LinkOwner,
}

impl SlotPair {
    /// Both permissions belong to `idx` of `slots`, and `view` covers the value write and the
    /// link write.
    pub(in crate::pool::size_class_pool) open spec fn held(self, slots: &ValueSlots, idx: u32, view: ThreadView) -> bool {
        &&& slots.published(idx, self.value)
        &&& view.contains(self.value.view)
        &&& slots.owns_link(idx, self.link, view)
    }

    /// Forms the pair from the results of the value write at `idx`.
    pub(in crate::pool::size_class_pool) proof fn written(
        tracked value: PublishedValue, tracked link: LinkOwner, slots: &ValueSlots, idx: u32, view: ThreadView,
    ) -> (tracked pair: Self)
        requires slots.published(idx, value), view == value.view, slots.owns_link(idx, link, view),
        ensures pair.value == value, pair.link == link, pair.held(slots, idx, view),
    {
        ThreadView::contains_refl(view);
        Self { value, link }
    }

    pub(in crate::pool::size_class_pool) proof fn held_after(self, slots: &ValueSlots, idx: u32, before: ThreadView, after: ThreadView)
        requires self.held(slots, idx, before), after.contains(before),
        ensures self.held(slots, idx, after),
    {
        ThreadView::contains_trans(after, before, self.value.view);
        self.link.point.get_timestamp_monotonic(after, before);
    }
}

pub(in crate::pool::size_class_pool) open spec fn top(order: Seq<u32>) -> u32 {
    if order.len() == 0 { EMPTY_INDEX } else { order[0] }
}

pub(in crate::pool::size_class_pool) open spec fn successor(order: Seq<u32>, at: int) -> u32 {
    if at + 1 == order.len() { EMPTY_INDEX } else { order[at + 1] }
}

/// The pairs of one class stack or detached chain, from the top down.
///
/// `view` is the view published with the chain: a thread that acquires the chain sees it and so
/// sees every write the pairs hold.
pub(in crate::pool::size_class_pool) tracked struct PairChain {
    pub(in crate::pool::size_class_pool) tracked pairs: Map<nat, SlotPair>,
    pub(in crate::pool::size_class_pool) ghost order: Seq<u32>,
    pub(in crate::pool::size_class_pool) ghost view: ThreadView,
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

/// Every index still in `order` has a returning actor waiting.
pub(in crate::pool::size_class_pool) open spec fn actors_ready(
    order: Seq<u32>, actors: Map<nat, SlotActors>, catalog: InstanceId,
) -> bool {
    forall|slot: u32| #[trigger] order.contains(slot) ==> {
        &&& actors.dom().contains(slot as nat)
        &&& actors[slot as nat].matches(catalog, ActorPhase::Returning(slot))
    }
}

/// The first `done` indices of `order0` were returned, one receipt each, from call `first` on.
pub(in crate::pool::size_class_pool) open spec fn receipts_ready(
    order0: Seq<u32>, first: nat, done: int, receipts: Map<nat, SlotReturn>, credit: InstanceId,
) -> bool {
    forall|k: int| 0 <= k < done ==> {
        &&& #[trigger] receipts.dom().contains((first + k) as nat)
        &&& receipts[(first + k) as nat].receipt.instance_id() == credit
        &&& receipts[(first + k) as nat].receipt.element().0 == first + k
        &&& receipts[(first + k) as nat].receipt.element().2.returned_slot == Some(order0[k] as nat)
    }
}

/// Taking the actor of the top index leaves the actors of the rest.
pub(in crate::pool::size_class_pool) proof fn actors_after_pop(
    order: Seq<u32>, actors: Map<nat, SlotActors>, taken: Map<nat, SlotActors>, catalog: InstanceId,
)
    requires
        order.len() > 0, order.no_duplicates(), actors_ready(order, actors, catalog),
        taken == actors.remove(order[0] as nat),
    ensures actors_ready(order.drop_first(), taken, catalog),
{
    let rest = order.drop_first();
    assert forall|slot: u32| #[trigger] rest.contains(slot) implies {
        &&& taken.dom().contains(slot as nat)
        &&& taken[slot as nat].matches(catalog, ActorPhase::Returning(slot))
    } by {
        let at = choose|at: int| 0 <= at < rest.len() && rest[at] == slot;
        assert(order[at + 1] == slot);
        assert(order.contains(slot));
        assert(slot != order[0]);
    }
}

/// Dropping the top of a suffix of `order0` gives the next suffix.
pub(in crate::pool::size_class_pool) proof fn skip_step(
    order0: Seq<u32>, done: int, suffix: Seq<u32>, rest: Seq<u32>,
)
    requires 0 <= done < order0.len(), suffix == order0.skip(done), rest == suffix.drop_first(),
    ensures rest == order0.skip(done + 1),
{
    assert(rest =~= order0.skip(done + 1));
}

/// One more return, for the next index of `order0`, extends the receipts.
pub(in crate::pool::size_class_pool) proof fn receipts_after_return(
    order0: Seq<u32>, first: nat, done: int, before: Map<nat, SlotReturn>, returned: SlotReturn,
    after: Map<nat, SlotReturn>, credit: InstanceId,
)
    requires
        0 <= done < order0.len(), receipts_ready(order0, first, done, before, credit),
        returned.receipt.instance_id() == credit,
        returned.receipt.element().0 == first + done,
        returned.receipt.element().2.returned_slot == Some(order0[done] as nat),
        after == before.insert((first + done) as nat, returned),
    ensures receipts_ready(order0, first, done + 1, after, credit),
{
    assert forall|k: int| 0 <= k < done + 1 implies {
        &&& #[trigger] after.dom().contains((first + k) as nat)
        &&& after[(first + k) as nat].receipt.instance_id() == credit
        &&& after[(first + k) as nat].receipt.element().0 == first + k
        &&& after[(first + k) as nat].receipt.element().2.returned_slot == Some(order0[k] as nat)
    } by {
        if k < done {
            assert(before.dom().contains((first + k) as nat));
        }
    }
}

impl PairChain {
    /// Each index of `order` has one pair held at `view`, and each pair's link names the next
    /// index of the chain as its successor. No other pair is present.
    pub(in crate::pool::size_class_pool) open spec fn valid(self, slots: &ValueSlots) -> bool {
        let order = self.order;
        &&& order.no_duplicates()
        &&& forall|slot: nat| #[trigger] self.pairs.dom().contains(slot) <==>
            slot < EMPTY_INDEX && order.contains(slot as u32)
        &&& forall|at: int| 0 <= at < order.len() ==> {
            let slot = #[trigger] order[at];
            &&& slot < EMPTY_INDEX
            &&& self.pairs[slot as nat].held(slots, slot, self.view)
            &&& self.pairs[slot as nat].link.write.value().successor == successor(order, at)
        }
    }

    pub(in crate::pool::size_class_pool) proof fn empty(slots: &ValueSlots, view: ThreadView) -> (tracked chain: Self)
        ensures chain.valid(slots), chain.order.len() == 0, chain.view == view,
    {
        Self { pairs: Map::tracked_empty(), order: Seq::empty(), view }
    }

    /// Insertion of a published value with the link written for it. The new top points at the
    /// previous top, and `view` covers the previous chain and the new pair.
    pub(in crate::pool::size_class_pool) proof fn push(
        tracked self,
        slots: &ValueSlots,
        tracked pair: SlotPair,
        slot: u32,
        view: ThreadView,
    ) -> (tracked updated: Self)
        requires
            self.valid(slots),
            slot < EMPTY_INDEX,
            view.contains(self.view),
            pair.held(slots, slot, view),
            pair.link.write.value().successor == top(self.order),
        ensures
            updated.valid(slots),
            updated.view == view,
            updated.order == seq![slot] + self.order,
            updated.pairs[slot as nat] == pair,
            forall|other: nat| other != slot && #[trigger] self.pairs.dom().contains(other)
                ==> updated.pairs[other] == self.pairs[other],
    {
        let tracked mut pairs = self.pairs;
        let tracked mut pair = pair;
        if pairs.dom().contains(slot as nat) {
            let tracked duplicate = pairs.tracked_remove(slot as nat);
            assert(self.order.contains(slot));
            assert(duplicate.held(slots, slot, self.view));
            duplicate.held_after(slots, slot, self.view, view);
            assert(slots.owns_link(slot, duplicate.link, view));
            assert(slots.owns_link(slot, pair.link, view));
            pair.link.write.unique(&duplicate.link.write);
            assert(false);
        }
        let order = seq![slot] + self.order;
        relate_head_and_tail(slot, self.order, order);
        pairs.tracked_insert(slot as nat, pair);
        assert forall|other: nat| #[trigger] pairs.dom().contains(other) <==>
            other < EMPTY_INDEX && order.contains(other as u32) by {
            if other < EMPTY_INDEX && other as u32 == slot {
                assert(other == slot as nat);
            }
        }
        assert forall|at: int| 0 <= at < order.len() implies {
            let node = #[trigger] order[at];
            &&& node < EMPTY_INDEX
            &&& pairs[node as nat].held(slots, node, view)
            &&& pairs[node as nat].link.write.value().successor == successor(order, at)
        } by {
            if at > 0 {
                let node = order[at];
                assert(order[at] == self.order[at - 1]);
                assert(node != slot);
                assert(pairs[node as nat] == self.pairs[node as nat]);
                self.pairs[node as nat].held_after(slots, node, self.view, view);
            }
        }
        Self { pairs, order, view }
    }

    /// Removal of the top pair, exactly the one inserted for that index. The remaining chain no
    /// longer holds it, and `view`, which acquires the chain, covers the pair's writes.
    pub(in crate::pool::size_class_pool) proof fn pop(tracked self, slots: &ValueSlots, view: ThreadView) -> (tracked result: (Self, SlotPair))
        requires self.valid(slots), self.order.len() > 0, view.contains(self.view),
        ensures
            result.0.valid(slots),
            result.0.view == self.view,
            result.0.order == self.order.drop_first(),
            result.1 == self.pairs[self.order[0] as nat],
            result.1.held(slots, self.order[0], view),
            result.1.link.write.value().successor == top(result.0.order),
            !result.0.order.contains(self.order[0]),
            !result.0.pairs.dom().contains(self.order[0] as nat),
    {
        let tracked mut pairs = self.pairs;
        let slot = self.order[0];
        let order = self.order.drop_first();
        let tracked pair = pairs.tracked_remove(slot as nat);
        assert(self.order =~= seq![slot] + order);
        relate_head_and_tail(slot, order, self.order);
        assert forall|other: nat| #[trigger] pairs.dom().contains(other) <==>
            other < EMPTY_INDEX && order.contains(other as u32) by {
            assert(self.pairs.dom().contains(other) <==> other < EMPTY_INDEX && self.order.contains(other as u32));
            if other < EMPTY_INDEX && other as u32 == slot {
                assert(other == slot as nat);
            }
        }
        assert forall|at: int| 0 <= at < order.len() implies {
            let node = #[trigger] order[at];
            &&& node < EMPTY_INDEX
            &&& pairs[node as nat].held(slots, node, self.view)
            &&& pairs[node as nat].link.write.value().successor == successor(order, at)
        } by {
            assert(order[at] == self.order[at + 1]);
        }
        pair.held_after(slots, slot, self.view, view);
        (Self { pairs, order, view: self.view }, pair)
    }

    /// A detach moves every pair of the stack, in order, to the detached chain and leaves the
    /// stack empty.
    pub(in crate::pool::size_class_pool) proof fn detach(tracked self, slots: &ValueSlots) -> (tracked result: (Self, Self))
        requires self.valid(slots),
        ensures
            result.0 == self,
            result.1.valid(slots),
            result.1.order.len() == 0,
            result.1.view == self.view,
    {
        let tracked emptied = Self::empty(slots, self.view);
        (self, emptied)
    }
}

} // verus!
