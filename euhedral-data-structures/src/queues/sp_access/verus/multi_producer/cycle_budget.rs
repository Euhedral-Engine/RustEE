// verus: proven
//! Renewable sliding-floor counter-cycle budget for multi-producer observations.
//!
//! Each active producer holds an observer floor token certifying a logical lower bound on its
//! observed tail, epoch, and head counters, plus tail-advance budget for its pending reservation.
//! Observer quorum weights partition `1` across active observers and retired shares inside the
//! protocol state machine so sole-observer and two-observer quorums can slide the shared floor
//! forward and replenish the budget pool without any lifetime operation limit.
//!
//! Relinquishing the shared floor permanently retires its tail ceiling. Each reservation can
//! then draw units independently. These units account for the claimed prefix only. They carry
//! no evidence about the distance between a saved observation and the current counter.

use crate::queues::verus::sp_credit::TICKET_PERIOD;
use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::CountToken;
use vstd::tokens::InstanceId;
use vstd::tokens::UniqueElementToken;

verus! {

/// Logical positions start at zero. This marker belongs to the proof state alone.
pub spec const PER_RESERVATION: int = -1;

/// Below the ordinary per-reservation marker the exclusive floor token
/// records a cumulative tail ceiling, decreasing by two for each admission.
pub spec const METER_START: int = -2;

pub open spec fn sum_real(s: Seq<real>) -> real
    decreases s.len(),
{
    if s.len() == 0 {
        0 as real
    } else {
        s.last() + sum_real(s.drop_last())
    }
}

pub open spec fn active_weights(s: Seq<(nat, int, real)>) -> Seq<real> {
    Seq::new(s.len(), |i: int| s[i].2)
}

pub open spec fn retired_weights(s: Seq<(nat, real)>) -> Seq<real> {
    Seq::new(s.len(), |i: int| s[i].1)
}

proof fn lemma_sum_nonneg(s: Seq<real>)
    requires
        forall |i: int| 0 <= i < s.len() ==> (0 as real) < s[i],
    ensures
        (0 as real) <= sum_real(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sum_nonneg(s.drop_last());
    }
}

proof fn lemma_sum_push(s: Seq<real>, v: real)
    ensures
        sum_real(s.push(v)) == sum_real(s) + v,
{
    assert(s.push(v).drop_last() =~= s);
}

proof fn lemma_sum_update(s: Seq<real>, idx: int, v: real)
    requires
        0 <= idx < s.len(),
    ensures
        sum_real(s.update(idx, v)) == sum_real(s) - s[idx] + v,
    decreases s.len(),
{
    let u = s.update(idx, v);
    if idx == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
        assert(u.last() == v);
    } else {
        assert(u.drop_last() =~= s.drop_last().update(idx, v));
        assert(u.last() == s.last());
        lemma_sum_update(s.drop_last(), idx, v);
    }
}

proof fn lemma_sum_remove(s: Seq<real>, idx: int)
    requires
        0 <= idx < s.len(),
    ensures
        sum_real(s.remove(idx)) == sum_real(s) - s[idx],
    decreases s.len(),
{
    let r = s.remove(idx);
    if idx == s.len() - 1 {
        assert(r =~= s.drop_last());
    } else {
        assert(r.drop_last() =~= s.drop_last().remove(idx));
        assert(r.last() == s.last());
        lemma_sum_remove(s.drop_last(), idx);
    }
}

proof fn lemma_sum_pos_ge_one(s: Seq<real>, i: int)
    requires
        forall |k: int| 0 <= k < s.len() ==> (0 as real) < s[k],
        0 <= i < s.len(),
    ensures
        s[i] <= sum_real(s),
{
    lemma_sum_remove(s, i);
    lemma_sum_nonneg(s.remove(i));
}

proof fn lemma_sum_pos_ge_two(s: Seq<real>, i: int, j: int)
    requires
        forall |k: int| 0 <= k < s.len() ==> (0 as real) < s[k],
        0 <= i < s.len(),
        0 <= j < s.len(),
        i != j,
    ensures
        s[i] + s[j] <= sum_real(s),
{
    lemma_sum_remove(s, i);
    let r = s.remove(i);
    let j1 = if j < i { j } else { j - 1 };
    assert(r[j1] == s[j]);
    lemma_sum_pos_ge_one(r, j1);
}

proof fn lemma_sum_pos_ge_three(s: Seq<real>, i: int, j: int, k: int)
    requires
        forall |m: int| 0 <= m < s.len() ==> (0 as real) < s[m],
        0 <= i < s.len(),
        0 <= j < s.len(),
        0 <= k < s.len(),
        i != j,
        i != k,
        j != k,
    ensures
        s[i] + s[j] + s[k] <= sum_real(s),
{
    lemma_sum_remove(s, i);
    let r = s.remove(i);
    let j1 = if j < i { j } else { j - 1 };
    let k1 = if k < i { k } else { k - 1 };
    assert(r[j1] == s[j]);
    assert(r[k1] == s[k]);
    lemma_sum_pos_ge_two(r, j1, k1);
}

proof fn prefix_length(log: Set<int>, next: nat)
    requires forall |p: int| 0 <= p < next ==> #[trigger] log.contains(p),
    ensures next <= log.len(),
    decreases next,
{
    if next > 0 {
        assert(log.contains(next - 1));
        prefix_length(log.remove(next - 1), (next - 1) as nat);
    }
}

tokenized_state_machine! { cycle_budget {
    fields {
        #[sharding(constant)]
        pub period: int,

        #[sharding(constant)]
        pub window: int,

        /// Logical position of the latest tail write.
        #[sharding(variable)]
        pub tail_pos: int,

        /// Shared lower bound or PER_RESERVATION once the aggregate ceiling is retired.
        #[sharding(variable)]
        pub floor: int,

        /// Next unique observer identifier.
        #[sharding(variable)]
        pub next_id: nat,

        /// Ordered active observer entries `(id, obs_floor, weight)` with pairwise distinct IDs.
        #[sharding(variable)]
        pub active_seq: Seq<(nat, int, real)>,

        /// Ordered retired quorum share entries `(id, weight)` with pairwise distinct IDs.
        #[sharding(variable)]
        pub retired_seq: Seq<(nat, real)>,

        /// Active observer floor and quorum-share tokens (`(id, obs_floor, weight)`).
        #[sharding(set)]
        pub observers: Set<(nat, int, real)>,

        /// Retired quorum-share tokens (`(id, weight)`) reclaimable into any active observer.
        #[sharding(set)]
        pub retired: Set<(nat, real)>,

        /// Outstanding tail-advance units. Only a live shared floor gives them a ceiling.
        #[sharding(count)]
        pub budget: nat,

        /// Reserving space never authorizes a release by itself.
        #[sharding(count)]
        pub permits: nat,

        #[sharding(variable)]
        pub published: Set<int>,

        /// Number of deposited entries and next FIFO position to redeem.
        #[sharding(option)]
        pub meter: Option<(nat, nat)>,
    }

    #[invariant]
    pub fn within_cycle(&self) -> bool {
        &&& 0 < self.window < self.period
        &&& self.floor <= self.tail_pos
        &&& self.meter.is_some() == (self.floor <= METER_START)
        &&& self.floor <= METER_START ==> self.tail_pos + self.budget <= METER_START - self.floor
        &&& self.meter matches Some((issued, next)) ==> {
            &&& 2 * self.published.len() + self.permits <= 2 * issued
            &&& forall |p: int| 0 <= p < next ==> #[trigger] self.published.contains(p)
        }
        &&& self.floor == 0 ==> 2 * self.published.len() + self.permits <= self.period - 1 - self.window
        &&& 0 <= self.floor ==>
            (self.tail_pos + self.window) - self.floor + (self.budget as int) < self.period
        &&& forall |i: int| 0 <= i < self.active_seq.len() ==> {
            let e = #[trigger] self.active_seq[i];
            &&& e.0 < self.next_id
            &&& 0 <= e.1
            &&& self.floor <= e.1
            &&& (0 as real) < e.2 <= (1 as real)
        }
        &&& forall |i: int, j: int|
            0 <= i < self.active_seq.len() && 0 <= j < self.active_seq.len() && i != j ==>
            (#[trigger] self.active_seq[i]).0 != (#[trigger] self.active_seq[j]).0
        &&& forall |i: int| 0 <= i < self.retired_seq.len() ==> {
            let e = #[trigger] self.retired_seq[i];
            &&& e.0 < self.next_id
            &&& (0 as real) < e.1 <= (1 as real)
        }
        &&& forall |i: int, j: int|
            0 <= i < self.retired_seq.len() && 0 <= j < self.retired_seq.len() && i != j ==>
            (#[trigger] self.retired_seq[i]).0 != (#[trigger] self.retired_seq[j]).0
        &&& forall |i: int, j: int|
            0 <= i < self.active_seq.len() && 0 <= j < self.retired_seq.len() ==>
            (#[trigger] self.active_seq[i]).0 != (#[trigger] self.retired_seq[j]).0
        &&& forall |id: nat, f: int, w: real| #[trigger] self.observers.contains((id, f, w))
            <==> exists |i: int| 0 <= i < self.active_seq.len() && #[trigger] self.active_seq[i] == (id, f, w)
        &&& forall |id: nat, w: real| #[trigger] self.retired.contains((id, w))
            <==> exists |i: int| 0 <= i < self.retired_seq.len() && #[trigger] self.retired_seq[i] == (id, w)
        &&& (self.next_id == 0 ==> self.active_seq.len() == 0 && self.retired_seq.len() == 0)
        &&& (self.next_id > 0 ==>
            sum_real(active_weights(self.active_seq)) + sum_real(retired_weights(self.retired_seq)) == (1 as real))
    }

    init! {
        initialize(period: int, window: int, initial_pos: int) {
            require(0 < window < period);
            require(0 <= initial_pos);
            init period = period;
            init window = window;
            init tail_pos = initial_pos;
            init floor = initial_pos;
            init next_id = 0;
            init active_seq = Seq::empty();
            init retired_seq = Seq::empty();
            init observers = Set::empty();
            init retired = Set::empty();
            init budget = (period - 1 - window) as nat;
            init permits = (period - 1 - window) as nat;
            init published = Set::empty();
            init meter = None;
        }
    }

    transition! {
        enter_initial(obs_floor: int) {
            require(0 <= obs_floor);
            require(pre.floor <= obs_floor);
            require(pre.next_id == 0);
            update next_id = 1;
            update active_seq = Seq::empty().push((0nat, obs_floor, 1 as real));
            add observers += set { (0nat, obs_floor, 1 as real) };
        }
    }

    transition! {
        split_observer(idx: int, parent_id: nat, parent_floor: int, w: real, child_floor: int) {
            require(0 <= child_floor);
            require(pre.floor <= child_floor);
            require(0 <= idx < pre.active_seq.len());
            require(pre.active_seq[idx] == (parent_id, parent_floor, w));
            remove observers -= set { (parent_id, parent_floor, w) };
            let child_id = pre.next_id;
            assert(parent_id < child_id);
            update next_id = pre.next_id + 1;
            update active_seq = pre.active_seq
                .update(idx, (parent_id, parent_floor, w / (2 as real)))
                .push((child_id, child_floor, w / (2 as real)));
            add observers += set { (parent_id, parent_floor, w / (2 as real)) };
            add observers += set { (child_id, child_floor, w / (2 as real)) };
        }
    }

    transition! {
        leave_observer(idx: int, id: nat, obs_floor: int, w: real) {
            require(0 <= idx < pre.active_seq.len());
            require(pre.active_seq[idx] == (id, obs_floor, w));
            remove observers -= set { (id, obs_floor, w) };
            update active_seq = pre.active_seq.remove(idx);
            update retired_seq = pre.retired_seq.push((id, w));
            add retired += set { (id, w) };
        }
    }

    transition! {
        advance_observer(idx: int, id: nat, old_floor: int, new_floor: int, w: real) {
            require(0 <= new_floor);
            require(pre.floor <= new_floor);
            require(0 <= idx < pre.active_seq.len());
            require(pre.active_seq[idx] == (id, old_floor, w));
            remove observers -= set { (id, old_floor, w) };
            update active_seq = pre.active_seq.update(idx, (id, new_floor, w));
            add observers += set { (id, new_floor, w) };
        }
    }

    transition! {
        reclaim_share(a_idx: int, id: nat, obs_floor: int, w: real, r_idx: int, r_id: nat, extra_w: real) {
            require(0 <= a_idx < pre.active_seq.len());
            require(pre.active_seq[a_idx] == (id, obs_floor, w));
            require(0 <= r_idx < pre.retired_seq.len());
            require(pre.retired_seq[r_idx] == (r_id, extra_w));
            remove observers -= set { (id, obs_floor, w) };
            remove retired -= set { (r_id, extra_w) };
            update active_seq = pre.active_seq.update(a_idx, (id, obs_floor, w + extra_w));
            update retired_seq = pre.retired_seq.remove(r_idx);
            add observers += set { (id, obs_floor, w + extra_w) };
        }
    }

    transition! {
        check_distinct(id1: nat, f1: int, w1: real, id2: nat, f2: int, w2: real) {
            remove observers -= set { (id1, f1, w1) };
            have observers >= set { (id2, f2, w2) };
            add observers += set { (id1, f1, w1) };
            assert(id1 != id2);
        }
    }

    transition! {
        start_meter() {
            require(pre.floor == 0);
            remove budget -= ((pre.period - 1 - pre.window) as nat);
            remove permits -= ((pre.period - 1 - pre.window) as nat);
            update floor = METER_START;
            add meter += Some((0nat, 0nat));
        }
    }

    transition! {
        issue_pair() {
            require(pre.floor <= METER_START);
            update floor = pre.floor - 2;
            add budget += (2);
        }
    }

    transition! {
        pay_pair(issued: nat, next: nat) {
            remove meter -= Some((issued, next));
            add meter += Some((issued + 1, next));
            add permits += (2);
        }
    }

    transition! {
        release_position(pos: int) {
            require(!pre.published.contains(pos));
            remove permits -= (2);
            update published = pre.published.insert(pos);
        }
    }

    property! {
        metered_tail() {
            require(pre.floor <= METER_START);
            assert(pre.tail_pos <= METER_START - pre.floor);
        }
    }

    transition! {
        redeem(issued: nat, next: nat) {
            require(pre.published.contains(next as int));
            remove meter -= Some((issued, next));
            assert(next < issued) by {
                assert forall |p: int| 0 <= p < next + 1 implies #[trigger] pre.published.contains(p) by {};
                prefix_length(pre.published, next + 1);
            };
            add meter += Some((issued, next + 1));
        }
    }

    transition! {
        retire_ceiling() {
            require(0 <= pre.floor);
            update floor = PER_RESERVATION;
        }
    }

    transition! {
        prepare_reservation(wanted: nat) {
            require(pre.floor == PER_RESERVATION);
            require(0 < wanted < pre.period);
            add budget += (wanted);
            add permits += (wanted);
        }
    }

    transition! {
        spend_tail(delta: nat) {
            remove budget -= (delta);
            update tail_pos = pre.tail_pos + (delta as int);
        }
    }

    transition! {
        slide_floor_sole(idx: int, id: nat, obs_floor: int, new_floor: int) {
            require(0 <= pre.floor <= new_floor <= pre.tail_pos);
            require(new_floor <= obs_floor);
            require(0 <= idx < pre.active_seq.len());
            require(pre.active_seq[idx] == (id, obs_floor, 1 as real));
            have observers >= set { (id, obs_floor, 1 as real) };
            update floor = new_floor;
            add budget += ((new_floor - pre.floor) as nat);
            add permits += ((new_floor - pre.floor) as nat);
        }
    }

    transition! {
        slide_floor_pair(
            i1: int, id1: nat, f1: int, w1: real,
            i2: int, id2: nat, f2: int, w2: real,
            new_floor: int,
        ) {
            require(0 <= pre.floor <= new_floor <= pre.tail_pos);
            require(new_floor <= f1 && new_floor <= f2);
            require(id1 != id2);
            require(w1 + w2 == (1 as real));
            require(0 <= i1 < pre.active_seq.len() && pre.active_seq[i1] == (id1, f1, w1));
            require(0 <= i2 < pre.active_seq.len() && pre.active_seq[i2] == (id2, f2, w2));
            have observers >= set { (id1, f1, w1) };
            have observers >= set { (id2, f2, w2) };
            update floor = new_floor;
            add budget += ((new_floor - pre.floor) as nat);
            add permits += ((new_floor - pre.floor) as nat);
        }
    }

    property! {
        observer_above_floor(id: nat, obs_floor: int, w: real) {
            have observers >= set { (id, obs_floor, w) };
            assert(exists |i: int| 0 <= i < pre.active_seq.len() && #[trigger] pre.active_seq[i] == (id, obs_floor, w));
            assert(0 <= obs_floor);
            assert(pre.floor <= obs_floor);
            assert((0 as real) < w <= (1 as real));
            assert(0 <= pre.floor ==> (pre.tail_pos + pre.window) - pre.floor < pre.period);
            assert(0 <= pre.floor ==> (pre.tail_pos + pre.window) - obs_floor < pre.period);
        }
    }

    property! {
        retired_in_seq(r_id: nat, w: real) {
            have retired >= set { (r_id, w) };
            assert(exists |i: int| 0 <= i < pre.retired_seq.len() && #[trigger] pre.retired_seq[i] == (r_id, w));
            assert((0 as real) < w <= (1 as real));
        }
    }

    property! {
        budget_tail_upper_bound(held: nat) {
            have budget >= (held);
            assert(0 <= pre.floor ==> pre.tail_pos <= pre.floor + (pre.period - 1 - pre.window - held as int));
        }
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, period: int, window: int, initial_pos: int) {}

    #[inductive(enter_initial)]
    fn enter_initial_inductive(pre: Self, post: Self, obs_floor: int) {
        let aw = active_weights(post.active_seq);
        assert(aw =~= seq![1 as real]);
        assert(aw.drop_last() =~= Seq::<real>::empty());
        assert(sum_real(Seq::<real>::empty()) == (0 as real));
        assert(sum_real(aw) == aw.last() + sum_real(aw.drop_last()));
        assert(sum_real(aw) == (1 as real));
        let rw = retired_weights(post.retired_seq);
        assert(rw.len() == 0);
        assert(sum_real(rw) == (0 as real));
        assert forall |id: nat, f: int, w: real| #[trigger] post.observers.contains((id, f, w))
            <==> exists |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (id, f, w) by {
            if post.observers.contains((id, f, w)) {
                assert(post.active_seq[0] == (0nat, obs_floor, 1 as real));
            }
        };
    }

    #[inductive(split_observer)]
    fn split_observer_inductive(
        pre: Self, post: Self, idx: int, parent_id: nat, parent_floor: int, w: real, child_floor: int,
    ) {
        let child_id = pre.next_id;
        assert(pre.next_id > 0);
        assert(parent_id < child_id);
        let aw_pre = active_weights(pre.active_seq);
        let aw_upd = aw_pre.update(idx, w / (2 as real));
        let aw_post = active_weights(post.active_seq);
        assert(aw_post =~= aw_upd.push(w / (2 as real)));
        lemma_sum_update(aw_pre, idx, w / (2 as real));
        lemma_sum_push(aw_upd, w / (2 as real));
        assert(sum_real(aw_post) == sum_real(aw_pre));
        assert(retired_weights(post.retired_seq) =~= retired_weights(pre.retired_seq));
        assert forall |id: nat, f: int, wt: real| #[trigger] post.observers.contains((id, f, wt))
            <==> exists |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (id, f, wt) by {
            if post.observers.contains((id, f, wt)) {
                if (id, f, wt) == (parent_id, parent_floor, w / (2 as real)) {
                    assert(post.active_seq[idx] == (id, f, wt));
                } else if (id, f, wt) == (child_id, child_floor, w / (2 as real)) {
                    assert(post.active_seq[pre.active_seq.len() as int] == (id, f, wt));
                } else {
                    assert(pre.observers.contains((id, f, wt)));
                    let i = choose |i: int| 0 <= i < pre.active_seq.len() && #[trigger] pre.active_seq[i] == (id, f, wt);
                    assert(i != idx);
                    assert(post.active_seq[i] == (id, f, wt));
                }
            }
            if exists |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (id, f, wt) {
                let i = choose |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (id, f, wt);
                if i == idx {
                    assert((id, f, wt) == (parent_id, parent_floor, w / (2 as real)));
                } else if i == pre.active_seq.len() as int {
                    assert((id, f, wt) == (child_id, child_floor, w / (2 as real)));
                } else {
                    assert(pre.active_seq[i] == (id, f, wt));
                    assert(pre.active_seq[i].0 != pre.active_seq[idx].0);
                    assert(pre.observers.contains((id, f, wt)));
                }
            }
        };
    }

    #[inductive(leave_observer)]
    fn leave_observer_inductive(pre: Self, post: Self, idx: int, id: nat, obs_floor: int, w: real) {
        assert(pre.next_id > 0);
        let aw_pre = active_weights(pre.active_seq);
        let aw_post = active_weights(post.active_seq);
        assert(aw_post =~= aw_pre.remove(idx));
        lemma_sum_remove(aw_pre, idx);
        let rw_pre = retired_weights(pre.retired_seq);
        let rw_post = retired_weights(post.retired_seq);
        assert(rw_post =~= rw_pre.push(w));
        lemma_sum_push(rw_pre, w);
        assert(sum_real(aw_post) + sum_real(rw_post) == sum_real(aw_pre) + sum_real(rw_pre));
        assert forall |i: int, j: int|
            0 <= i < post.active_seq.len() && 0 <= j < post.active_seq.len() && i != j implies
            (#[trigger] post.active_seq[i]).0 != (#[trigger] post.active_seq[j]).0 by {
            let i0 = if i < idx { i } else { i + 1 };
            let j0 = if j < idx { j } else { j + 1 };
            assert(post.active_seq[i] == pre.active_seq[i0]);
            assert(post.active_seq[j] == pre.active_seq[j0]);
        };
        assert forall |i: int, j: int|
            0 <= i < post.active_seq.len() && 0 <= j < post.retired_seq.len() implies
            (#[trigger] post.active_seq[i]).0 != (#[trigger] post.retired_seq[j]).0 by {
            let i0 = if i < idx { i } else { i + 1 };
            assert(post.active_seq[i] == pre.active_seq[i0]);
            if j == pre.retired_seq.len() as int {
                assert(i0 != idx);
                assert(pre.active_seq[i0].0 != pre.active_seq[idx].0);
            } else {
                assert(post.retired_seq[j] == pre.retired_seq[j]);
            }
        };
        assert forall |k: nat, f: int, wt: real| #[trigger] post.observers.contains((k, f, wt))
            <==> exists |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (k, f, wt) by {
            if post.observers.contains((k, f, wt)) {
                assert(pre.observers.contains((k, f, wt)));
                let i0 = choose |i: int| 0 <= i < pre.active_seq.len() && #[trigger] pre.active_seq[i] == (k, f, wt);
                assert(i0 != idx);
                let i1 = if i0 < idx { i0 } else { i0 - 1 };
                assert(post.active_seq[i1] == (k, f, wt));
            }
            if exists |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (k, f, wt) {
                let i1 = choose |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (k, f, wt);
                let i0 = if i1 < idx { i1 } else { i1 + 1 };
                assert(pre.active_seq[i0] == (k, f, wt));
                assert(i0 != idx);
                assert(pre.active_seq[i0].0 != pre.active_seq[idx].0);
                assert(pre.observers.contains((k, f, wt)));
            }
        };
        assert forall |k: nat, wt: real| #[trigger] post.retired.contains((k, wt))
            <==> exists |i: int| 0 <= i < post.retired_seq.len() && #[trigger] post.retired_seq[i] == (k, wt) by {
            if post.retired.contains((k, wt)) {
                if (k, wt) == (id, w) {
                    assert(post.retired_seq[pre.retired_seq.len() as int] == (k, wt));
                } else {
                    assert(pre.retired.contains((k, wt)));
                    let i = choose |i: int| 0 <= i < pre.retired_seq.len() && #[trigger] pre.retired_seq[i] == (k, wt);
                    assert(post.retired_seq[i] == (k, wt));
                }
            }
            if exists |i: int| 0 <= i < post.retired_seq.len() && #[trigger] post.retired_seq[i] == (k, wt) {
                let i = choose |i: int| 0 <= i < post.retired_seq.len() && #[trigger] post.retired_seq[i] == (k, wt);
                if i < pre.retired_seq.len() as int {
                    assert(pre.retired_seq[i] == (k, wt));
                    assert(pre.retired.contains((k, wt)));
                }
            }
        };
    }

    #[inductive(advance_observer)]
    fn advance_observer_inductive(
        pre: Self, post: Self, idx: int, id: nat, old_floor: int, new_floor: int, w: real,
    ) {
        assert(active_weights(post.active_seq) =~= active_weights(pre.active_seq));
        assert(retired_weights(post.retired_seq) =~= retired_weights(pre.retired_seq));
        assert forall |k: nat, f: int, wt: real| #[trigger] post.observers.contains((k, f, wt))
            <==> exists |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (k, f, wt) by {
            if post.observers.contains((k, f, wt)) {
                if (k, f, wt) == (id, new_floor, w) {
                    assert(post.active_seq[idx] == (k, f, wt));
                } else {
                    assert(pre.observers.contains((k, f, wt)));
                    let i = choose |i: int| 0 <= i < pre.active_seq.len() && #[trigger] pre.active_seq[i] == (k, f, wt);
                    assert(i != idx);
                    assert(post.active_seq[i] == (k, f, wt));
                }
            }
            if exists |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (k, f, wt) {
                let i = choose |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (k, f, wt);
                if i != idx {
                    assert(pre.active_seq[i] == (k, f, wt));
                    assert(pre.active_seq[i].0 != pre.active_seq[idx].0);
                    assert(pre.observers.contains((k, f, wt)));
                }
            }
        };
    }

    #[inductive(reclaim_share)]
    fn reclaim_share_inductive(
        pre: Self, post: Self, a_idx: int, id: nat, obs_floor: int, w: real, r_idx: int, r_id: nat, extra_w: real,
    ) {
        assert(pre.next_id > 0);
        let aw_pre = active_weights(pre.active_seq);
        let aw_post = active_weights(post.active_seq);
        let rw_pre = retired_weights(pre.retired_seq);
        let rw_post = retired_weights(post.retired_seq);
        lemma_sum_pos_ge_one(aw_pre, a_idx);
        lemma_sum_pos_ge_one(rw_pre, r_idx);
        assert(w + extra_w <= (1 as real));
        assert(aw_post =~= aw_pre.update(a_idx, w + extra_w));
        assert(rw_post =~= rw_pre.remove(r_idx));
        lemma_sum_update(aw_pre, a_idx, w + extra_w);
        lemma_sum_remove(rw_pre, r_idx);
        assert(sum_real(aw_post) + sum_real(rw_post) == sum_real(aw_pre) + sum_real(rw_pre));
        assert forall |i: int, j: int|
            0 <= i < post.retired_seq.len() && 0 <= j < post.retired_seq.len() && i != j implies
            (#[trigger] post.retired_seq[i]).0 != (#[trigger] post.retired_seq[j]).0 by {
            let i0 = if i < r_idx { i } else { i + 1 };
            let j0 = if j < r_idx { j } else { j + 1 };
            assert(post.retired_seq[i] == pre.retired_seq[i0]);
            assert(post.retired_seq[j] == pre.retired_seq[j0]);
        };
        assert forall |i: int, j: int|
            0 <= i < post.active_seq.len() && 0 <= j < post.retired_seq.len() implies
            (#[trigger] post.active_seq[i]).0 != (#[trigger] post.retired_seq[j]).0 by {
            let j0 = if j < r_idx { j } else { j + 1 };
            assert(post.retired_seq[j] == pre.retired_seq[j0]);
            assert(post.active_seq[i].0 == pre.active_seq[i].0);
        };
        assert forall |k: nat, f: int, wt: real| #[trigger] post.observers.contains((k, f, wt))
            <==> exists |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (k, f, wt) by {
            if post.observers.contains((k, f, wt)) {
                if (k, f, wt) == (id, obs_floor, w + extra_w) {
                    assert(post.active_seq[a_idx] == (k, f, wt));
                } else {
                    assert(pre.observers.contains((k, f, wt)));
                    let i = choose |i: int| 0 <= i < pre.active_seq.len() && #[trigger] pre.active_seq[i] == (k, f, wt);
                    assert(i != a_idx);
                    assert(post.active_seq[i] == (k, f, wt));
                }
            }
            if exists |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (k, f, wt) {
                let i = choose |i: int| 0 <= i < post.active_seq.len() && #[trigger] post.active_seq[i] == (k, f, wt);
                if i != a_idx {
                    assert(pre.active_seq[i] == (k, f, wt));
                    assert(pre.active_seq[i].0 != pre.active_seq[a_idx].0);
                    assert(pre.observers.contains((k, f, wt)));
                }
            }
        };
        assert forall |k: nat, wt: real| #[trigger] post.retired.contains((k, wt))
            <==> exists |i: int| 0 <= i < post.retired_seq.len() && #[trigger] post.retired_seq[i] == (k, wt) by {
            if post.retired.contains((k, wt)) {
                assert(pre.retired.contains((k, wt)));
                let i0 = choose |i: int| 0 <= i < pre.retired_seq.len() && #[trigger] pre.retired_seq[i] == (k, wt);
                assert(i0 != r_idx);
                let i1 = if i0 < r_idx { i0 } else { i0 - 1 };
                assert(post.retired_seq[i1] == (k, wt));
            }
            if exists |i: int| 0 <= i < post.retired_seq.len() && #[trigger] post.retired_seq[i] == (k, wt) {
                let i1 = choose |i: int| 0 <= i < post.retired_seq.len() && #[trigger] post.retired_seq[i] == (k, wt);
                let i0 = if i1 < r_idx { i1 } else { i1 + 1 };
                assert(pre.retired_seq[i0] == (k, wt));
                assert(i0 != r_idx);
                assert(pre.retired_seq[i0].0 != pre.retired_seq[r_idx].0);
                assert(pre.retired.contains((k, wt)));
            }
        };
    }

    #[inductive(check_distinct)]
    fn check_distinct_inductive(pre: Self, post: Self, id1: nat, f1: int, w1: real, id2: nat, f2: int, w2: real) {
        assert(pre.observers.contains((id1, f1, w1)));
        assert(pre.observers.remove((id1, f1, w1)).contains((id2, f2, w2)));
        assert(pre.observers.contains((id2, f2, w2)));
        let i1 = choose |i: int| 0 <= i < pre.active_seq.len() && #[trigger] pre.active_seq[i] == (id1, f1, w1);
        let i2 = choose |i: int| 0 <= i < pre.active_seq.len() && #[trigger] pre.active_seq[i] == (id2, f2, w2);
        if id1 == id2 {
            assert(i1 == i2);
            assert((id1, f1, w1) == (id2, f2, w2));
        }
        assert(post.observers =~= pre.observers);
    }

    #[inductive(start_meter)]
    fn start_meter_inductive(pre: Self, post: Self) {}

    #[inductive(issue_pair)]
    fn issue_pair_inductive(pre: Self, post: Self) {}

    #[inductive(retire_ceiling)]
    fn retire_ceiling_inductive(pre: Self, post: Self) {}

    #[inductive(prepare_reservation)]
    fn prepare_reservation_inductive(pre: Self, post: Self, wanted: nat) {}

    #[inductive(pay_pair)]
    fn pay_pair_inductive(pre: Self, post: Self, issued: nat, next: nat) {}

    #[inductive(redeem)]
    fn redeem_inductive(pre: Self, post: Self, issued: nat, next: nat) {}

    #[inductive(release_position)]
    fn release_position_inductive(pre: Self, post: Self, pos: int) {
        assert(post.published.len() == pre.published.len() + 1);
    }

    #[inductive(spend_tail)]
    fn spend_tail_inductive(pre: Self, post: Self, delta: nat) {}

    #[inductive(slide_floor_sole)]
    fn slide_floor_sole_inductive(pre: Self, post: Self, idx: int, id: nat, obs_floor: int, new_floor: int) {
        assert(pre.next_id > 0);
        let aw = active_weights(pre.active_seq);
        let rw = retired_weights(pre.retired_seq);
        lemma_sum_nonneg(rw);
        assert forall |i: int| 0 <= i < post.active_seq.len() implies post.floor <= (#[trigger] post.active_seq[i]).1 by {
            if i != idx {
                lemma_sum_pos_ge_two(aw, idx, i);
                assert(aw[idx] == (1 as real));
                assert((0 as real) < aw[i]);
                assert(false);
            }
        };
    }

    #[inductive(slide_floor_pair)]
    fn slide_floor_pair_inductive(
        pre: Self, post: Self,
        i1: int, id1: nat, f1: int, w1: real,
        i2: int, id2: nat, f2: int, w2: real,
        new_floor: int,
    ) {
        assert(pre.next_id > 0);
        assert(i1 != i2);
        let aw = active_weights(pre.active_seq);
        let rw = retired_weights(pre.retired_seq);
        lemma_sum_nonneg(rw);
        assert forall |k: int| 0 <= k < post.active_seq.len() implies post.floor <= (#[trigger] post.active_seq[k]).1 by {
            if k != i1 && k != i2 {
                lemma_sum_pos_ge_three(aw, i1, i2, k);
                assert(aw[i1] == w1 && aw[i2] == w2);
                assert((0 as real) < aw[k]);
                assert(false);
            }
        };
    }
}}

objective_tokens!(cycle_budget {
    Instance, tail_pos, floor, next_id, active_seq, retired_seq, observers, retired, budget, published, meter
});

pub(in crate::queues) type CycleInstance = cycle_budget::Instance;
pub(in crate::queues) type CycleTail = cycle_budget::tail_pos;
pub(in crate::queues) type CycleFloor = cycle_budget::floor;
pub(in crate::queues) type CycleNextId = cycle_budget::next_id;
pub(in crate::queues) type CycleActiveSeq = cycle_budget::active_seq;
pub(in crate::queues) type CycleRetiredSeq = cycle_budget::retired_seq;
pub(in crate::queues) type CycleObserverTok = cycle_budget::observers;
pub(in crate::queues) type CycleRetiredTok = cycle_budget::retired;
pub(in crate::queues) type CycleBudgetTok = cycle_budget::budget;
pub(in crate::queues) type CyclePermits = cycle_budget::permits;
pub(in crate::queues) type CyclePublished = cycle_budget::published;
pub(in crate::queues) type CycleMeter = cycle_budget::meter;
pub(in crate::queues) type CycleGrant = (CycleBudgetTok, CyclePermits);

pub(in crate::queues) open spec fn granted(grant: CycleGrant, id: InstanceId, amount: int) -> bool {
    &&& grant.0.instance_id() == id && grant.1.instance_id() == id
    &&& grant.0.count() == amount && grant.1.count() == amount
}

pub(in crate::queues) open spec fn budget_id(token: CycleBudgetTok) -> InstanceId {
    token.instance_id()
}

pub(in crate::queues) open spec fn budget_count(token: CycleBudgetTok) -> nat {
    token.count()
}

pub(in crate::queues) open spec fn obs_id(token: CycleObserverTok) -> nat {
    token.element().0
}

pub(in crate::queues) open spec fn obs_floor(token: CycleObserverTok) -> int {
    token.element().1
}

pub(in crate::queues) open spec fn obs_weight(token: CycleObserverTok) -> real {
    token.element().2
}

pub(in crate::queues) open spec fn retired_id(token: CycleRetiredTok) -> nat {
    token.element().0
}

pub(in crate::queues) open spec fn retired_weight(token: CycleRetiredTok) -> real {
    token.element().1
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

pub(in crate::queues) proof fn budget_join(
    tracked dst: &mut CycleBudgetTok,
    tracked src: CycleBudgetTok,
)
    requires
        old(dst).instance_id() == src.instance_id(),
    ensures
        final(dst).instance_id() == old(dst).instance_id(),
        final(dst).count() == old(dst).count() + src.count(),
{
    dst.join(src);
}

pub(in crate::queues) proof fn start_cycle_budget(window: int, initial_pos: int)
    -> (tracked out: (
        CycleInstance, CycleTail, CycleFloor, CycleNextId,
        CycleActiveSeq, CycleRetiredSeq, CycleGrant, CyclePublished,
    ))
    requires 0 < window < TICKET_PERIOD, 0 <= initial_pos,
    ensures
        out.0.period() == TICKET_PERIOD,
        out.0.window() == window,
        out.1.instance_id() == out.0.id(), out.1.value() == initial_pos,
        out.2.instance_id() == out.0.id(), out.2.value() == initial_pos,
        out.3.instance_id() == out.0.id(), out.3.value() == 0nat,
        out.4.instance_id() == out.0.id(), out.4.value() == Seq::<(nat, int, real)>::empty(),
        out.5.instance_id() == out.0.id(), out.5.value() == Seq::<(nat, real)>::empty(),
        granted(out.6, out.0.id(), TICKET_PERIOD - 1 - window),
        out.7.instance_id() == out.0.id(), out.7.value() == Set::<int>::empty(),
{
    let tracked (
        Tracked(inst), Tracked(tail_pos), Tracked(floor), Tracked(next_id),
        Tracked(active_seq), Tracked(retired_seq), _, _, Tracked(budget), Tracked(permits), Tracked(published), _,
    ) = cycle_budget::Instance::initialize(TICKET_PERIOD, window, initial_pos);
    (inst, tail_pos, floor, next_id, active_seq, retired_seq, (budget, permits), published)
}

} // verus!
