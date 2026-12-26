// verus: proven
//! Renewable sliding-floor counter-cycle budget for multi-producer observations.
//!
//! Each active producer holds an observer floor token certifying a logical lower bound on its
//! observed tail, epoch, and head counters, plus tail-advance budget for its pending reservation.
//! Once older observations retire and the consumer advances, `slide_floor` moves the shared floor
//! forward and replenishes the budget pool, imposing no lifetime operation limit.

use crate::queues::verus::sp_credit::TICKET_PERIOD;
use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::tokens::CountToken;
use vstd::tokens::InstanceId;

verus! {

tokenized_state_machine! { cycle_budget {
    fields {
        #[sharding(constant)]
        pub period: int,

        #[sharding(constant)]
        pub window: int,

        /// Logical position of the latest tail write.
        #[sharding(variable)]
        pub tail_pos: int,

        /// Sliding logical floor at or below every active observer floor and the tail tip.
        #[sharding(variable)]
        pub floor: int,

        /// Active observer floor positions (sharded per-observer tokens).
        #[sharding(multiset)]
        pub observers: Multiset<int>,

        /// Shared mirror of active observer floors so `slide_floor` can verify every active floor.
        #[sharding(variable)]
        pub active: Multiset<int>,

        /// Renewable tail-advance units remaining in the current cycle above `floor`.
        #[sharding(count)]
        pub budget: nat,
    }

    #[invariant]
    pub fn within_cycle(&self) -> bool {
        &&& 0 < self.window < self.period
        &&& self.floor <= self.tail_pos
        &&& (self.tail_pos + self.window) - self.floor + (self.budget as int) < self.period
        &&& self.active == self.observers
        &&& forall |f: int| #[trigger] self.observers.count(f) > 0 ==> self.floor <= f
    }

    init! {
        initialize(period: int, window: int, initial_pos: int) {
            require(0 < window < period);
            init period = period;
            init window = window;
            init tail_pos = initial_pos;
            init floor = initial_pos;
            init observers = Multiset::empty();
            init active = Multiset::empty();
            init budget = (period - 1 - window) as nat;
        }
    }

    transition! {
        enter_observer(obs_floor: int) {
            require(pre.floor <= obs_floor);
            update active = pre.active.insert(obs_floor);
            add observers += { obs_floor };
        }
    }

    transition! {
        leave_observer(obs_floor: int) {
            remove observers -= { obs_floor };
            update active = pre.active.remove(obs_floor);
        }
    }

    transition! {
        advance_observer(old_floor: int, new_floor: int) {
            require(pre.floor <= new_floor);
            remove observers -= { old_floor };
            add observers += { new_floor };
            update active = pre.active.remove(old_floor).insert(new_floor);
        }
    }

    transition! {
        spend_tail(delta: nat) {
            remove budget -= (delta);
            update tail_pos = pre.tail_pos + (delta as int);
        }
    }

    transition! {
        slide_floor(new_floor: int) {
            require(pre.floor <= new_floor <= pre.tail_pos);
            require(forall |f: int| #[trigger] pre.active.count(f) > 0 ==> new_floor <= f);
            update floor = new_floor;
            add budget += ((new_floor - pre.floor) as nat);
        }
    }

    property! {
        floor_bounds() {
            assert(pre.floor <= pre.tail_pos);
            assert(forall |f: int| #[trigger] pre.active.count(f) > 0 ==> pre.floor <= f);
        }
    }

    property! {
        observer_above_floor(obs_floor: int) {
            have observers >= { obs_floor };
            assert(pre.floor <= obs_floor);
            assert((pre.tail_pos + pre.window) - pre.floor < pre.period);
            assert((pre.tail_pos + pre.window) - obs_floor < pre.period);
        }
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, period: int, window: int, initial_pos: int) {}

    #[inductive(enter_observer)]
    fn enter_observer_inductive(pre: Self, post: Self, obs_floor: int) {
        assert(post.active =~= post.observers);
    }

    #[inductive(leave_observer)]
    fn leave_observer_inductive(pre: Self, post: Self, obs_floor: int) {
        assert(post.active =~= post.observers);
        assert forall |f: int| #[trigger] post.observers.count(f) > 0 implies post.floor <= f by {
            assert(pre.observers.count(f) > 0);
        };
    }

    #[inductive(advance_observer)]
    fn advance_observer_inductive(pre: Self, post: Self, old_floor: int, new_floor: int) {
        assert(post.active =~= post.observers);
        assert forall |f: int| #[trigger] post.observers.count(f) > 0 implies post.floor <= f by {
            if f != new_floor {
                assert(pre.observers.count(f) > 0);
            }
        };
    }

    #[inductive(spend_tail)]
    fn spend_tail_inductive(pre: Self, post: Self, delta: nat) {}

    #[inductive(slide_floor)]
    fn slide_floor_inductive(pre: Self, post: Self, new_floor: int) {}
}}

objective_tokens!(cycle_budget { Instance, tail_pos, floor, active, observers, budget });

pub(in crate::queues) type CycleInstance = cycle_budget::Instance;
pub(in crate::queues) type CycleTail = cycle_budget::tail_pos;
pub(in crate::queues) type CycleFloor = cycle_budget::floor;
pub(in crate::queues) type CycleActive = cycle_budget::active;
pub(in crate::queues) type CycleObserverTok = cycle_budget::observers;
pub(in crate::queues) type CycleBudgetTok = cycle_budget::budget;

pub(in crate::queues) open spec fn budget_id(token: CycleBudgetTok) -> InstanceId {
    token.instance_id()
}

pub(in crate::queues) open spec fn budget_count(token: CycleBudgetTok) -> nat {
    token.count()
}

pub(in crate::queues) proof fn budget_split(
    tracked token: &mut CycleBudgetTok,
    amount: nat,
) -> (tracked out: CycleBudgetTok)
    requires old(token).count() >= amount,
    ensures
        out.instance_id() == old(token).instance_id(),
        out.count() == amount,
        final(token).instance_id() == old(token).instance_id(),
        final(token).count() == old(token).count() - amount,
{
    token.split(amount)
}

pub(in crate::queues) proof fn start_cycle_budget(window: int, initial_pos: int)
    -> (tracked out: (CycleInstance, CycleTail, CycleFloor, CycleActive, CycleBudgetTok))
    requires 0 < window < TICKET_PERIOD,
    ensures
        out.0.period() == TICKET_PERIOD,
        out.0.window() == window,
        out.1.instance_id() == out.0.id(), out.1.value() == initial_pos,
        out.2.instance_id() == out.0.id(), out.2.value() == initial_pos,
        out.3.instance_id() == out.0.id(), out.3.value() == Multiset::<int>::empty(),
        out.4.instance_id() == out.0.id(), out.4.count() == (TICKET_PERIOD - 1 - window) as nat,
{
    let tracked (Tracked(inst), Tracked(tail_pos), Tracked(floor), _, Tracked(active), Tracked(budget)) =
        cycle_budget::Instance::initialize(TICKET_PERIOD, window, initial_pos);
    (inst, tail_pos, floor, active, budget)
}

} // verus!
