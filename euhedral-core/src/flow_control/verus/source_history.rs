// verus: proven

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::*;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

use super::hot_source_word::{State, state_from};

verus! {

broadcast use group_view_history;

pub(super) open spec fn follows<T>(earlier: State<T>, later: State<T>) -> bool {
    match earlier {
        State::Empty => true,
        State::Attached(_) | State::Complete => later is Complete,
    }
}

/// The initial vacancy is followed by at most one publication and then only completion writes.
pub(super) open spec fn lifecycle<T>(word: AtomicPointsTo<*mut T>, first: nat, tip: nat) -> bool {
    let history = word.hist();
    &&& history.is_max_timestamp(tip)
    &&& history.contains_timestamp(first)
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) ==> first <= t
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) && t < tip
        ==> history.contains_timestamp(t + 1)
    &&& forall|t: nat| #[trigger] history.get(t).is_some() ==> {
        let state = state_from(history.value(t));
        &&& (state is Empty) == (t == first)
        &&& (state is Attached) ==> t == first + 1
    }
}

pub(super) proof fn advance<T>(
    old: AtomicPointsTo<*mut T>,
    new: AtomicPointsTo<*mut T>,
    first: nat,
    tip: nat,
    before: ThreadView,
    after: ThreadView,
    previous: *mut T,
    written: *mut T,
    update: UpdateData,
)
    requires
        lifecycle(old, first, tip),
        update_success(old, new, before, after, previous, written, Ordering::SeqCst, update),
        follows(state_from(previous), state_from(written)),
        !(state_from(written) is Empty),
    ensures
        update.load_timestamp == tip,
        lifecycle(new, first, tip + 1),
        new.hist().get_value(tip + 1) == Some(written),
        state_from(written) is Attached ==> tip == first,
{
    let t = update.load_timestamp;
    let old_history = old.hist();
    let new_history = new.hist();
    assert(old_history.get(t).is_some());
    assert(!old_history.contains_timestamp(t + 1));
    if t < tip {
        assert(old_history.contains_timestamp(t + 1));
    }

    if state_from(written) is Attached {
        assert(state_from(previous) is Empty);
        assert(t == first);
    }

    assert forall|s: nat| #[trigger] new_history.contains_timestamp(s) implies
        first <= s <= tip + 1 by {
        if s != tip + 1 {
            assert(old_history.contains_timestamp(s));
        }
    }
    assert forall|s: nat| #[trigger] new_history.contains_timestamp(s) && s < tip + 1
        implies new_history.contains_timestamp(s + 1) by {
        assert(old_history.contains_timestamp(s));
        if s < tip {
            assert(old_history.contains_timestamp(s + 1));
        }
    }
    assert forall|s: nat| #[trigger] new_history.get(s).is_some() implies {
        let state = state_from(new_history.value(s));
        &&& (state is Empty) == (s == first)
        &&& (state is Attached) ==> s == first + 1
    } by {
        if s != tip + 1 {
            assert(old_history.get(s) == new_history.get(s));
        }
    }
}

} // verus!
