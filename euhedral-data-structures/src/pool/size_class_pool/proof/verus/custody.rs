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
/// The pool forms a pair after a pop or detach, by joining the payload the class stack carried
/// for the index with the link owner the stack handed out. The stack itself never holds a pair:
/// it keeps its own link owner, and a pair holds one too.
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

    /// Joins the payload stored for `idx` with the link owner returned for it.
    pub(in crate::pool::size_class_pool) proof fn join(
        tracked value: PublishedValue, tracked link: LinkOwner, slots: &ValueSlots, idx: u32, view: ThreadView,
    ) -> (tracked pair: Self)
        requires slots.published(idx, value), view.contains(value.view), slots.owns_link(idx, link, view),
        ensures pair.value == value, pair.link == link, pair.held(slots, idx, view),
    {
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

/// The pairs of one detached chain, from the top down, as the pool holds them after a detach.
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

/// What the class stack carries for each linked slot: the published value alone, beside the
/// stack's own link owner. The stack never holds a link owner twice, so the payload has none.
///
/// `view` is the view published with the chain: a thread that acquires the chain sees it and so
/// sees every value write the payloads hold.
pub(in crate::pool::size_class_pool) tracked struct ValueChain {
    pub(in crate::pool::size_class_pool) tracked values: Map<nat, PublishedValue>,
    pub(in crate::pool::size_class_pool) ghost order: Seq<u32>,
    pub(in crate::pool::size_class_pool) ghost view: ThreadView,
}

impl ValueChain {
    /// Each index of `order` has one payload published at `view`. No other payload is present.
    pub(in crate::pool::size_class_pool) open spec fn valid(self, slots: &ValueSlots) -> bool {
        let order = self.order;
        &&& order.no_duplicates()
        &&& forall|slot: nat| #[trigger] self.values.dom().contains(slot) <==>
            slot < EMPTY_INDEX && order.contains(slot as u32)
        &&& forall|at: int| 0 <= at < order.len() ==> {
            let slot = #[trigger] order[at];
            &&& slot < EMPTY_INDEX
            &&& slots.published(slot, self.values[slot as nat])
            &&& self.view.contains(self.values[slot as nat].view)
        }
    }

    pub(in crate::pool::size_class_pool) proof fn empty(slots: &ValueSlots, view: ThreadView) -> (tracked chain: Self)
        ensures chain.valid(slots), chain.order.len() == 0, chain.view == view,
    {
        Self { values: Map::tracked_empty(), order: Seq::empty(), view }
    }

    /// Insertion of the value just written to `slot`. The pool states that the payload records
    /// the pushed value; the stack's own link owner for `slot` is what keeps the slot out of the
    /// chain. `view` covers the previous chain and the new payload.
    pub(in crate::pool::size_class_pool) proof fn push(
        tracked self,
        slots: &ValueSlots,
        tracked value: PublishedValue,
        pushed: u64,
        slot: u32,
        view: ThreadView,
    ) -> (tracked updated: Self)
        requires
            self.valid(slots),
            slot < EMPTY_INDEX,
            !self.order.contains(slot),
            view.contains(self.view),
            slots.published(slot, value),
            view.contains(value.view),
            value.lease.value_owner().value == pushed,
        ensures
            updated.valid(slots),
            updated.view == view,
            updated.order == seq![slot] + self.order,
            updated.values[slot as nat] == value,
            updated.values[slot as nat].lease.value_owner().value == pushed,
            forall|other: nat| other != slot && #[trigger] self.values.dom().contains(other)
                ==> updated.values[other] == self.values[other],
    {
        let tracked mut values = self.values;
        let order = seq![slot] + self.order;
        relate_head_and_tail(slot, self.order, order);
        values.tracked_insert(slot as nat, value);
        assert forall|other: nat| #[trigger] values.dom().contains(other) <==>
            other < EMPTY_INDEX && order.contains(other as u32) by {
            if other < EMPTY_INDEX && other as u32 == slot {
                assert(other == slot as nat);
            }
        }
        assert forall|at: int| 0 <= at < order.len() implies {
            let node = #[trigger] order[at];
            &&& node < EMPTY_INDEX
            &&& slots.published(node, values[node as nat])
            &&& view.contains(values[node as nat].view)
        } by {
            if at > 0 {
                let node = order[at];
                assert(order[at] == self.order[at - 1]);
                assert(node != slot);
                assert(values[node as nat] == self.values[node as nat]);
                ThreadView::contains_trans(view, self.view, self.values[node as nat].view);
            }
        }
        Self { values, order, view }
    }

    /// Removal of the top payload, exactly the one inserted for that index.
    pub(in crate::pool::size_class_pool) proof fn pop(tracked self, slots: &ValueSlots, view: ThreadView) -> (tracked result: (Self, PublishedValue))
        requires self.valid(slots), self.order.len() > 0, view.contains(self.view),
        ensures
            result.0.valid(slots),
            result.0.view == self.view,
            result.0.order == self.order.drop_first(),
            result.1 == self.values[self.order[0] as nat],
            slots.published(self.order[0], result.1),
            view.contains(result.1.view),
    {
        let tracked mut values = self.values;
        let slot = self.order[0];
        let order = self.order.drop_first();
        let tracked value = values.tracked_remove(slot as nat);
        assert(self.order =~= seq![slot] + order);
        relate_head_and_tail(slot, order, self.order);
        assert forall|other: nat| #[trigger] values.dom().contains(other) <==>
            other < EMPTY_INDEX && order.contains(other as u32) by {
            assert(self.values.dom().contains(other) <==> other < EMPTY_INDEX && self.order.contains(other as u32));
            if other < EMPTY_INDEX && other as u32 == slot {
                assert(other == slot as nat);
            }
        }
        assert forall|at: int| 0 <= at < order.len() implies {
            let node = #[trigger] order[at];
            &&& node < EMPTY_INDEX
            &&& slots.published(node, values[node as nat])
            &&& self.view.contains(values[node as nat].view)
        } by {
            assert(order[at] == self.order[at + 1]);
        }
        ThreadView::contains_trans(view, self.view, value.view);
        (Self { values, order, view: self.view }, value)
    }

    /// A detach moves every payload of the stack, in order, to the detached chain and leaves the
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

/// The values recorded in the pairs of a chain, from the top down.
pub(in crate::pool::size_class_pool) open spec fn chain_values(chain: PairChain) -> Seq<u64> {
    Seq::new(
        chain.order.len(),
        |k: int| chain.pairs[chain.order[k] as nat].value.lease.value_owner().value,
    )
}

/// Dropping the top of a suffix of the values of `order0` gives the next suffix.
pub(in crate::pool::size_class_pool) proof fn values_step(
    values0: Seq<u64>, done: int, before: Seq<u64>, after: Seq<u64>,
)
    requires 0 <= done < values0.len(), before == values0.skip(done), after == before.drop_first(),
    ensures after == values0.skip(done + 1), before[0] == values0[done],
{
    assert(after =~= values0.skip(done + 1));
}

/// One more callback call, with the next value of the chain, extends the record of calls.
pub(in crate::pool::size_class_pool) proof fn record_call<F: FnMut(u64)>(
    calls: Seq<F>, callback: F, values0: Seq<u64>, value: u64,
) -> (recorded: Seq<F>)
    requires
        calls.len() < values0.len(),
        values0[calls.len() as int] == value,
        forall|k: int| 0 <= k < calls.len() ==> #[trigger] call_ensures(calls[k], (values0[k],), ()),
        call_ensures(callback, (value,), ()),
    ensures
        recorded.len() == calls.len() + 1,
        forall|k: int| 0 <= k < recorded.len() ==> #[trigger] call_ensures(recorded[k], (values0[k],), ()),
{
    let recorded = calls.push(callback);
    assert forall|k: int| 0 <= k < recorded.len() implies
        #[trigger] call_ensures(recorded[k], (values0[k],), ()) by {
        if k < calls.len() {
            assert(recorded[k] == calls[k]);
        }
    }
    recorded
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
            chain_values(result.0) == chain_values(self).drop_first(),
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
        let tracked rest = Self { pairs, order, view: self.view };
        assert(chain_values(rest) =~= chain_values(self).drop_first()) by {
            assert forall|k: int| 0 <= k < order.len() implies
                #[trigger] chain_values(rest)[k] == chain_values(self).drop_first()[k] by {
                assert(order[k] == self.order[k + 1]);
                assert(self.order[k + 1] != slot);
            }
        }
        (rest, pair)
    }
}

} // verus!
