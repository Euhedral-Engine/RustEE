// verus: proven
//! A claim token and the modification order that determines when it may be issued.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo, group_view_history};
use euhedral_weak_memory::objective_tokens;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

tokenized_state_machine!(ClaimOwnership {
    fields {
        #[sharding(constant)]
        pub atomic: AtomicPointsTo<bool>,

        #[sharding(variable)]
        pub current: (nat, bool),

        #[sharding(option)]
        pub guard: Option<nat>,
    }

    init! {
        start(initial: nat, atomic: AtomicPointsTo<bool>) {
            init atomic = atomic;
            init current = (initial, false);
            init guard = None;
        }
    }

    transition! {
        claim(source: nat) {
            require pre.current == (source, false);
            update current = (source + 1, true);
            add guard += Some(source + 1);
        }
    }

    transition! {
        release(claim: nat, released: nat) {
            require pre.current == (claim, true);
            require claim < released;
            remove guard -= Some(claim);
            update current = (released, false);
        }
    }

    property! {
        guard_is_current(claim: nat) {
            have guard >= Some(claim);
            assert pre.current == (claim, true);
        }
    }

    #[invariant]
    pub fn guard_matches_current(&self) -> bool {
        self.guard == if self.current.1 { Some(self.current.0) } else { None }
    }

    #[inductive(start)]
    fn start_inductive(post: Self, initial: nat, atomic: AtomicPointsTo<bool>) {}

    #[inductive(claim)]
    fn claim_inductive(pre: Self, post: Self, source: nat) {}

    #[inductive(release)]
    fn release_inductive(pre: Self, post: Self, claim: nat, released: nat) {}
});

objective_tokens!(ClaimOwnership { current, guard });

pub struct FlagPredicate;

impl InvariantPredicate<(CellId, InstanceId), (AtomicPointsTo<bool>, ClaimOwnership::current)> for FlagPredicate {
    open spec fn inv(key: (CellId, InstanceId), state: (AtomicPointsTo<bool>, ClaimOwnership::current)) -> bool {
        &&& key.0 == state.0.loc()
        &&& key.1 == state.1.instance_id()
        &&& claim_history(state.0.hist(), state.1.value())
    }
}

pub open spec fn claim_history(history: AtomicHistory<bool>, current: (nat, bool)) -> bool {
    &&& history.get_value(current.0) == Some(current.1)
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) ==> t <= current.0
    &&& forall|t: nat| #[trigger] history.get_value(t) == Some(false) && t < current.0
        ==> history.get_value(t + 1) == Some(true)
}

pub proof fn initialized(history: AtomicHistory<bool>, initial: nat, message: ThreadView)
    requires
        history.is_singleton(initial, (false, message)),
    ensures
        claim_history(history, (initial, false)),
{
    broadcast use group_view_history;
    assert(history.get(initial) == Some((false, message)));
    assert forall|t: nat| #[trigger] history.get_value(t) == Some(false)
        implies t == initial by {
        assert(history.get(t).is_some());
    }
}

pub proof fn successful_claim(
    before: AtomicHistory<bool>,
    current: (nat, bool),
    source: nat,
    message: ThreadView,
)
    requires
        claim_history(before, current),
        before.get_value(source) == Some(false),
        !before.contains_timestamp(source + 1),
    ensures
        current == (source, false),
        claim_history(before.insert(source + 1, true, message), (source + 1, true)),
{
    broadcast use group_view_history;
    let next = source + 1;
    let after = before.insert(next, true, message);
    assert(before.contains_timestamp(source)) by {
        assert(before.get(source).is_some());
    }
    if source < current.0 {
        assert(before.get_value(next) == Some(true));
        assert(before.get(next).is_some());
        assert(before.contains_timestamp(next));
    }
    assert forall|t: nat| #[trigger] after.contains_timestamp(t)
        implies t <= next by {
        if t != next {
            assert(before.contains_timestamp(t));
        }
    }
    assert forall|t: nat| #[trigger] after.get_value(t) == Some(false) && t < next
        implies after.get_value(t + 1) == Some(true) by {
        if t + 1 != next {
            assert(before.get_value(t) == Some(false));
            assert(before.get_value(t + 1) == Some(true));
        }
    }
}

pub proof fn released_claim(
    before: AtomicHistory<bool>,
    held: nat,
    released: nat,
    message: ThreadView,
)
    requires
        claim_history(before, (held, true)),
        held < released,
    ensures
        claim_history(before.insert(released, false, message), (released, false)),
{
    broadcast use group_view_history;
    let after = before.insert(released, false, message);
    assert forall|t: nat| #[trigger] after.contains_timestamp(t)
        implies t <= released by {
        if t != released {
            assert(before.contains_timestamp(t));
        }
    }
    assert forall|t: nat| #[trigger] after.get_value(t) == Some(false) && t < released
        implies after.get_value(t + 1) == Some(true) by {
        assert(before.get_value(t) == Some(false));
        assert(before.get(t).is_some());
        assert(before.contains_timestamp(t));
        assert(t < held);
        assert(before.get_value(t + 1) == Some(true));
    }
}

/// At a free cut, every actual failed claim read before the last free modification.
pub proof fn failure_precedes_free_tip(history: AtomicHistory<bool>, free: nat, source: nat)
    requires
        claim_history(history, (free, false)),
        history.get_value(source) == Some(true),
    ensures
        source < free,
{
    broadcast use group_view_history;
    assert(history.get(source).is_some());
    assert(history.contains_timestamp(source));
}

} // verus!
