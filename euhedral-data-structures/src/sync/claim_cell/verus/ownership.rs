// verus: proven
//! A claim token and the modification order that determines when it may be issued.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use super::PayloadPointsTo;
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo, group_view_history};
use euhedral_weak_memory::objective_tokens;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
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
        pub current: (nat, bool, ThreadView, AtomicHistory<bool>),

        #[sharding(persistent_set)]
        pub failed_reads: Set<nat>,

        #[sharding(persistent_set)]
        pub released_messages: Set<(nat, ThreadView)>,

        #[sharding(option)]
        pub guard: Option<(nat, ThreadView)>,
    }

    init! {
        start(initial: nat, message: ThreadView, atomic: AtomicPointsTo<bool>) {
            init atomic = atomic;
            init current = (initial, false, message, atomic.hist());
            init failed_reads = Set::empty();
            init released_messages = Set::empty();
            init guard = None;
        }
    }

    transition! {
        claim(source: nat, message: ThreadView) {
            require pre.current.0 == source && !pre.current.1;
            require !pre.current.3.contains_timestamp(source + 1);
            update current = (source + 1, true, message, pre.current.3.insert(source + 1, true, message));
            add guard += Some((source + 1, message));
        }
    }

    transition! {
        release(claim: (nat, ThreadView), released: nat, message: ThreadView) {
            require pre.current.0 == claim.0 && pre.current.1 && pre.current.2 == claim.1;
            require claim.0 < released;
            remove guard -= Some(claim);
            require !pre.current.3.contains_timestamp(released);
            update current = (released, false, message, pre.current.3.insert(released, false, message));
            add released_messages (union)= set { (released, message) };
        }
    }

    property! {
        guard_is_current(claim: (nat, ThreadView)) {
            have guard >= Some(claim);
            assert pre.current.0 == claim.0 && pre.current.1 && pre.current.2 == claim.1;
        }
    }

    transition! {
        observe_failure(source: nat) {
            require pre.current.3.get_value(source) == Some(true);
            add failed_reads (union)= set { source };
        }
    }

    property! {
        failure_is_in_history(source: nat) {
            have failed_reads >= set { source };
            assert pre.current.3.get_value(source) == Some(true);
        }
    }

    property! {
        release_is_in_history(released: (nat, ThreadView)) {
            have released_messages >= set { released };
            assert pre.current.3.get(released.0) == Some((false, released.1));
        }
    }

    #[invariant]
    pub fn release_messages_stay_in_history(&self) -> bool {
        forall|released: (nat, ThreadView)| #[trigger] self.released_messages.contains(released)
            ==> self.current.3.get(released.0) == Some((false, released.1))
    }

    #[invariant]
    pub fn failed_reads_stay_true(&self) -> bool {
        forall|source: nat| #[trigger] self.failed_reads.contains(source)
            ==> self.current.3.get_value(source) == Some(true)
    }

    #[invariant]
    pub fn guard_matches_current(&self) -> bool {
        self.guard == if self.current.1 { Some((self.current.0, self.current.2)) } else { None }
    }

    #[inductive(start)]
    fn start_inductive(post: Self, initial: nat, message: ThreadView, atomic: AtomicPointsTo<bool>) {}

    #[inductive(claim)]
    fn claim_inductive(pre: Self, post: Self, source: nat, message: ThreadView) {
        broadcast use group_view_history;
        assert forall|old: (nat, ThreadView)| #[trigger] post.released_messages.contains(old)
            implies post.current.3.get(old.0) == Some((false, old.1)) by {
            assert(pre.current.3.get(old.0) == Some((false, old.1)));
            assert(pre.current.3.contains_timestamp(old.0));
            assert(old.0 != source + 1);
        }
    }

    #[inductive(release)]
    fn release_inductive(pre: Self, post: Self, claim: (nat, ThreadView), released: nat, message: ThreadView) {
        broadcast use group_view_history;
        assert forall|source: nat| #[trigger] post.failed_reads.contains(source)
            implies post.current.3.get_value(source) == Some(true) by {
            assert(pre.current.3.get(source).is_some());
            assert(pre.current.3.contains_timestamp(source));
        }
        assert forall|old: (nat, ThreadView)| #[trigger] post.released_messages.contains(old)
            implies post.current.3.get(old.0) == Some((false, old.1)) by {
            if old != (released, message) {
                assert(pre.current.3.get(old.0) == Some((false, old.1)));
                assert(pre.current.3.contains_timestamp(old.0));
                assert(old.0 != released);
            }
        }
    }

    #[inductive(observe_failure)]
    fn observe_failure_inductive(pre: Self, post: Self, source: nat) {}
});

objective_tokens!(ClaimOwnership { current, guard, failed_reads, released_messages });

pub struct FlagPredicate;

impl<T> InvariantPredicate<
    (CellId, InstanceId, CellId),
    (AtomicPointsTo<bool>, (ClaimOwnership::current, Option<ViewAt<PayloadPointsTo<T>>>)),
> for FlagPredicate {
    open spec fn inv(
        key: (CellId, InstanceId, CellId),
        state: (AtomicPointsTo<bool>, (ClaimOwnership::current, Option<ViewAt<PayloadPointsTo<T>>>)),
    ) -> bool {
        &&& key.0 == state.0.loc()
        &&& key.1 == state.1.0.instance_id()
        &&& state.1.0.value().3 == state.0.hist()
        &&& claim_history(state.0.hist(), (state.1.0.value().0, state.1.0.value().1))
        &&& state.0.hist().get_thread_view(state.1.0.value().0) == Some(state.1.0.value().2)
        &&& ordered_messages(state.0.hist())
        &&& state.1.1.is_some() == !state.1.0.value().1
        &&& state.1.1.is_some() ==> {
            &&& state.1.1.unwrap().value().id() == key.2
            &&& state.1.0.value().2.contains(state.1.1.unwrap().thread_view())
        }
    }
}

pub open spec fn claim_history(history: AtomicHistory<bool>, current: (nat, bool)) -> bool {
    &&& history.get_value(current.0) == Some(current.1)
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) ==> t <= current.0
    &&& forall|t: nat| #[trigger] history.get_value(t) == Some(false) && t < current.0
        ==> history.get_value(t + 1) == Some(true)
}

pub open spec fn ordered_messages(history: AtomicHistory<bool>) -> bool {
    forall|older: nat, later: nat| #![trigger history.get(older), history.get(later)]
        older <= later && history.get(older).is_some() && history.get(later).is_some()
        ==> history.thread_view(later).contains(history.thread_view(older))
}

pub proof fn append_message(
    before: AtomicHistory<bool>,
    current: (nat, bool),
    timestamp: nat,
    value: bool,
    message: ThreadView,
)
    requires
        claim_history(before, current),
        ordered_messages(before),
        current.0 < timestamp,
        message.contains(before.thread_view(current.0)),
    ensures
        ordered_messages(before.insert(timestamp, value, message)),
{
    broadcast use group_view_history;
    let after = before.insert(timestamp, value, message);
    assert forall|older: nat, later: nat| #![trigger after.get(older), after.get(later)]
        older <= later && after.get(older).is_some() && after.get(later).is_some()
        implies after.thread_view(later).contains(after.thread_view(older)) by {
        if older != timestamp {
            assert(before.get(older).is_some());
            assert(before.contains_timestamp(older));
        }
        if later != timestamp {
            assert(before.get(later).is_some());
            assert(before.contains_timestamp(later));
        }
        if later == timestamp {
            if older != timestamp {
                assert(before.get(current.0).is_some());
                assert(before.thread_view(current.0).contains(before.thread_view(older)));
            }
        }
    }
}

pub proof fn initialized(history: AtomicHistory<bool>, initial: nat, message: ThreadView)
    requires
        history.is_singleton(initial, (false, message)),
    ensures
        claim_history(history, (initial, false)),
        ordered_messages(history),
{
    broadcast use group_view_history;
    assert(history.get(initial) == Some((false, message)));
    assert forall|t: nat| #[trigger] history.get_value(t) == Some(false)
        implies t == initial by {
        assert(history.get(t).is_some());
    }
    assert forall|older: nat, later: nat| #![trigger history.get(older), history.get(later)]
        older <= later && history.get(older).is_some() && history.get(later).is_some()
        implies history.thread_view(later).contains(history.thread_view(older)) by {
        assert(history.contains_timestamp(older));
        assert(history.contains_timestamp(later));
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
