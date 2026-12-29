// verus: proven
//! The consumer retires a prefix of published positions, including positions in old chunks.

use super::live::{LiveKey, LiveState, live_inv};
use super::observations::{self, PubEntry, PubReceipt};
use crate::queues::chunk::SlotStorage;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::resource::Loc;

verus! {

type Publications<T> = Map<int, (nat, Loc, T, ThreadView)>;

/// Later positions may already be published while the front is still pending.
#[verifier::opaque]
pub(in crate::queues) open spec fn complete<T>(table: Publications<T>, end: int) -> bool {
    &&& 0 <= end
    &&& forall|p: int| 0 <= p < end ==> #[trigger] table.contains_key(p)
}

pub(in crate::queues) open spec fn entry<T>(table: Publications<T>, pos: int) -> PubEntry<T>
    recommends table.contains_key(pos),
{
    let (generation, mark, value, view) = table[pos];
    (pos, generation, mark, value, view)
}

/// The order is by logical position. The generation and mark distinguish reuses of physical slots.
#[verifier::opaque]
pub(in crate::queues) open spec fn removals<T>(table: Publications<T>, end: int) -> Seq<PubEntry<T>>
    recommends complete(table, end),
{
    Seq::new(end as nat, |i: int| entry(table, i))
}

pub(super) proof fn start<T>()
    ensures
        complete(Map::<int, (nat, Loc, T, ThreadView)>::empty(), 0),
        removals(Map::<int, (nat, Loc, T, ThreadView)>::empty(), 0) == Seq::<PubEntry<T>>::empty(),
{
    reveal(complete);
    reveal(removals);
    assert(removals(Map::<int, (nat, Loc, T, ThreadView)>::empty(), 0) =~= Seq::<PubEntry<T>>::empty());
}

pub(super) proof fn pending<T>(table: Publications<T>, end: int, pos: int)
    requires complete(table, end), 0 <= pos, !table.contains_key(pos),
    ensures end <= pos,
{
    reveal(complete);
}

/// Even after a resize, the delayed winner cannot replace a consumed occurrence.
pub(super) proof fn publish<T>(
    table: Publications<T>, end: int, pos: int, publication: (nat, Loc, T, ThreadView),
)
    requires complete(table, end), 0 <= pos, !table.contains_key(pos),
    ensures
        end <= pos,
        complete(table.insert(pos, publication), end),
        removals(table.insert(pos, publication), end) == removals(table, end),
{
    pending(table, end, pos);
    reveal(complete);
    reveal(removals);
    let next = table.insert(pos, publication);
    assert forall|p: int| 0 <= p < end implies #[trigger] next.contains_key(p) by {
        assert(table.contains_key(p));
    }
    assert(removals(next, end) =~= removals(table, end)) by {
        assert forall|i: int| 0 <= i < end implies
            #[trigger] removals(next, end)[i] == removals(table, end)[i] by {
            assert(next[i] == table[i]);
        }
    };
}

/// A removal extends the exact prefix by the front publication. No knowledge
/// of the next position is necessary.
pub(super) proof fn remove<T>(table: Publications<T>, pos: int)
    requires complete(table, pos), table.contains_key(pos),
    ensures
        complete(table, pos + 1),
        removals(table, pos + 1) == removals(table, pos).push(entry(table, pos)),
{
    reveal(complete);
    reveal(removals);
    assert forall|i: int| 0 <= i < pos + 1 implies #[trigger] table.contains_key(i) by {
        if i < pos { assert(table.contains_key(i)); }
    }
    let next = removals(table, pos).push(entry(table, pos));
    assert(removals(table, pos + 1) =~= next) by {
        assert forall|i: int| 0 <= i <= pos implies
            #[trigger] removals(table, pos + 1)[i] == next[i] by {
            if i == pos { assert(next[i] == entry(table, pos)); }
        }
    };
}

/// Relate the actual slot result to the unique publication removed in this step.
pub(in crate::queues) proof fn delivered<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, prior: LiveState<T, S>, tracked state: &LiveState<T, S>,
    tracked receipt: &PubReceipt<T>, item: T,
)
    requires
        live_inv(key, prior), live_inv(key, *state),
        state.pub_table == prior.pub_table,
        state.consumer_auth@.gen_consumed == prior.consumer_auth@.gen_consumed + 1,
        removals(state.pub_table@, state.consumer_auth@.gen_consumed)
            == removals(prior.pub_table@, prior.consumer_auth@.gen_consumed).push(
                entry(prior.pub_table@, prior.consumer_auth@.gen_consumed),
            ),
        observations::pub_issued(*receipt, key.pub_log),
        receipt.1@.0 == prior.consumer_auth@.gen_consumed,
        receipt.1@.3 == item,
    ensures
        removals(state.pub_table@, state.consumer_auth@.gen_consumed)
            == removals(prior.pub_table@, prior.consumer_auth@.gen_consumed).push(receipt.1@),
        removals(state.pub_table@, state.consumer_auth@.gen_consumed).last().3 == item,
{
    reveal(live_inv);
    observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, receipt, state.pub_table@);
    assert(entry(prior.pub_table@, receipt.1@.0) == receipt.1@);
}

} // verus!
