// verus: proven
//! The current value of an atomic that is changed only by read-modify-write.

use euhedral_weak_memory::atomic_weak::*;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(super) open spec fn contiguous<T>(h: AtomicHistory<T>, first: nat, last: nat) -> bool {
    &&& first <= last
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) <==> first <= t <= last
}

pub(super) closed spec fn last_of<T>(pt: AtomicPointsTo<T>, first: nat) -> nat {
    choose|last: nat| contiguous(pt.hist(), first, last)
}

pub(super) proof fn last_is_unique<T>(pt: AtomicPointsTo<T>, first: nat, last: nat)
    requires contiguous(pt.hist(), first, last),
    ensures last_of(pt, first) == last,
{
    reveal(last_of);
    let other = last_of(pt, first);
    assert(contiguous(pt.hist(), first, other));
    assert(pt.hist().contains_timestamp(other));
    assert(pt.hist().contains_timestamp(last));
}

pub(super) proof fn advance<T>(
    old: AtomicPointsTo<T>,
    new: AtomicPointsTo<T>,
    first: nat,
    last: nat,
    before: T,
    after: T,
    up: UpdateData,
)
    requires
        contiguous(old.hist(), first, last),
        old.hist().contains_timestamp(up.load_timestamp),
        old.hist().value(up.load_timestamp) == before,
        store_insert_history(old, new, after, up.load_timestamp + 1, up.store_message_view),
    ensures
        up.load_timestamp == last,
        old.hist().value(last) == before,
        new.loc() == old.loc(),
        contiguous(new.hist(), first, last + 1),
        new.hist().value(last + 1) == after,
{
    assert(first <= up.load_timestamp <= last);
    if up.load_timestamp < last {
        assert(old.hist().contains_timestamp(up.load_timestamp + 1));
    }
    assert(up.load_timestamp == last);
    assert forall|t: nat| #[trigger] new.hist().contains_timestamp(t)
        <==> first <= t <= last + 1 by {
        if t != last + 1 {
            assert(new.hist().contains_timestamp(t) == old.hist().contains_timestamp(t));
        }
    }
}

} // verus!
