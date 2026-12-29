// verus: proven
//! Per-word modification log for free-index bitmap updates.

use super::set_bit;
use euhedral_weak_memory::atomic_weak::{AtomicHistory, group_view_history};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
use vstd::tokens::UniqueElementToken;

euhedral_weak_memory::objective_tokens!(bitmap_log {
    Instance,
    latest,
    tickets,
    prefixes
});

verus! {

/// Physical bitmap word operations recorded in modification order.
pub ghost enum WordOp {
    Checkout,
    Return,
}

/// One modification-order step of a bitmap word.
pub ghost struct WordStep {
    pub op: WordOp,
    pub bit: u32,
    pub before: u64,
    pub after: u64,
}

impl WordStep {
    pub open spec fn valid(self) -> bool {
        match self.op {
            WordOp::Checkout => {
                &&& self.bit < 64
                &&& (self.before >> self.bit) & 1 == 0
                &&& self.after == self.before | (1u64 << self.bit)
            },
            WordOp::Return => {
                &&& self.bit < 64
                &&& self.after == self.before & !(1u64 << self.bit)
            },
        }
    }
}

pub closed spec fn step_chained(
    steps: Map<nat, WordStep>, first: nat, initial: u64, k: nat,
) -> bool {
    let step = steps[k];
    &&& step.valid()
    &&& if k == first + 1 {
        step.before == initial
    } else {
        step.before == steps[(k - 1) as nat].after
    }
}

pub open spec fn valid_prefix(
    steps: Map<nat, WordStep>, first: nat, initial: u64, end: nat,
) -> bool {
    &&& first <= end
    &&& forall|k: nat| #[trigger] steps.dom().contains(k) <==> first < k <= end
    &&& forall|k: nat| #[trigger] steps.dom().contains(k) ==> step_chained(steps, first, initial, k)
}

proof fn valid_prefix_extend(
    steps: Map<nat, WordStep>, first: nat, initial: u64, last: nat, step: WordStep,
)
    requires
        valid_prefix(steps, first, initial, last),
        step.valid(),
        if last == first {
            step.before == initial
        } else {
            step.before == steps[last].after
        },
    ensures
        valid_prefix(steps.insert(last + 1, step), first, initial, last + 1),
{
    let next_ts = last + 1;
    let next_steps = steps.insert(next_ts, step);
    assert forall|k: nat| #[trigger] next_steps.dom().contains(k) <==> first < k <= next_ts by {
        if k < next_ts {
            assert(next_steps.dom().contains(k) == steps.dom().contains(k));
        }
    };
    assert forall|k: nat| #[trigger] next_steps.dom().contains(k) implies
        step_chained(next_steps, first, initial, k)
    by {
        if k < next_ts {
            assert(steps.dom().contains(k));
            assert(step_chained(steps, first, initial, k));
            assert(next_steps[k] == steps[k]);
            if k > first + 1 {
                assert(next_steps[(k - 1) as nat] == steps[(k - 1) as nat]);
            }
        } else {
            assert(k == next_ts);
            assert(next_steps[next_ts] == step);
            if next_ts > first + 1 {
                assert(next_steps[last] == steps[last]);
            }
        }
    };
}

proof fn valid_prefix_at(
    steps: Map<nat, WordStep>, first: nat, initial: u64, end: nat, k: nat,
)
    requires
        valid_prefix(steps, first, initial, end),
        first < k <= end,
    ensures
        steps.dom().contains(k),
        steps[k].valid(),
        k == first + 1 ==> steps[k].before == initial,
        k > first + 1 ==> steps[k].before == steps[(k - 1) as nat].after,
{
    assert(steps.dom().contains(k));
    assert(step_chained(steps, first, initial, k));
}

} // verus!

tokenized_state_machine! {
    bitmap_log {
        fields {
            #[sharding(constant)]
            pub loc: CellId,
            #[sharding(constant)]
            pub first: nat,
            #[sharding(constant)]
            pub initial: u64,
            #[sharding(variable)]
            pub latest: (nat, u64, Map<nat, WordStep>),
            #[sharding(set)]
            pub tickets: Set<nat>,
            #[sharding(persistent_map)]
            pub prefixes: Map<nat, Map<nat, WordStep>>,
        }

        #[invariant]
        pub fn latest_valid(&self) -> bool {
            let (last, value, steps) = self.latest;
            &&& valid_prefix(steps, self.first, self.initial, last)
            &&& if last == self.first {
                value == self.initial
            } else {
                value == steps[last].after
            }
        }

        #[invariant]
        pub fn tickets_match(&self) -> bool {
            self.tickets == self.latest.2.dom()
        }

        #[invariant]
        pub fn prefixes_match(&self) -> bool {
            let (last, _, steps) = self.latest;
            forall|t: nat| #[trigger] self.prefixes.dom().contains(t) ==> {
                &&& self.first < t <= last
                &&& valid_prefix(self.prefixes[t], self.first, self.initial, t)
                &&& forall|k: nat| self.first < k <= t ==> #[trigger] self.prefixes[t][k] == steps[k]
            }
        }

        init! {
            initialize(loc: CellId, first: nat, initial: u64) {
                init loc = loc;
                init first = first;
                init initial = initial;
                init latest = (first, initial, Map::empty());
                init tickets = Set::empty();
                init prefixes = Map::empty();
            }
        }

        transition! {
            append(step: WordStep) {
                require(step.valid());
                require(step.before == pre.latest.1);
                let next_ts = pre.latest.0 + 1;
                let next_steps = pre.latest.2.insert(next_ts, step);
                update latest = (next_ts, step.after, next_steps);
                add tickets += set { next_ts };
                add prefixes (union)= [next_ts => next_steps];
            }
        }

        property! {
            agree_prefix(t1: nat, p1: Map<nat, WordStep>, t2: nat, p2: Map<nat, WordStep>) {
                have prefixes >= [t1 => p1];
                have prefixes >= [t2 => p2];
                assert(pre.first < t1);
                assert(pre.first < t2);
                assert(valid_prefix(p1, pre.first, pre.initial, t1));
                assert(valid_prefix(p2, pre.first, pre.initial, t2));
                assert(t1 <= t2 ==> p2.dom().contains(t1) && p2[t1] == p1[t1]);
                assert(forall|k: nat| pre.first < k <= t1 && t1 <= t2 ==>
                    p2.dom().contains(k) && #[trigger] p2[k] == p1[k]);
            }
        }

        property! {
            prefix_valid(t: nat, p: Map<nat, WordStep>) {
                have prefixes >= [t => p];
                assert(pre.first < t);
                assert(valid_prefix(p, pre.first, pre.initial, t));
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, loc: CellId, first: nat, initial: u64) {}

        #[inductive(append)]
        fn append_inductive(pre: Self, post: Self, step: WordStep) {
            let (last, _, steps) = pre.latest;
            let next_ts = last + 1;
            let next_steps = steps.insert(next_ts, step);
            valid_prefix_extend(steps, pre.first, pre.initial, last, step);
            assert forall|t: nat| #[trigger] post.prefixes.dom().contains(t) implies {
                &&& post.first < t <= next_ts
                &&& valid_prefix(post.prefixes[t], post.first, post.initial, t)
                &&& forall|k: nat| post.first < k <= t ==> #[trigger] post.prefixes[t][k] == next_steps[k]
            } by {
                if t == next_ts {
                    assert(post.prefixes[t] == next_steps);
                } else {
                    assert(pre.prefixes.dom().contains(t));
                    assert(post.prefixes[t] == pre.prefixes[t]);
                    assert forall|k: nat| post.first < k <= t implies #[trigger] post.prefixes[t][k] == next_steps[k] by {
                        assert(k < next_ts);
                        assert(pre.prefixes[t][k] == steps[k]);
                    };
                }
            };
        }
    }
}

verus! {

/// Unique per-operation bitmap log receipt paired with the immutable prefix up to its timestamp.
pub(in crate::pool) tracked struct BitmapStep {
    pub tracked instance: bitmap_log::Instance,
    pub tracked ticket: bitmap_log::tickets,
    pub tracked prefix: bitmap_log::prefixes,
}

impl BitmapStep {
    pub(in crate::pool) open spec fn log_id(self) -> InstanceId {
        self.instance.id()
    }

    pub(in crate::pool) open spec fn loc(self) -> CellId {
        self.instance.loc()
    }

    pub(in crate::pool) open spec fn first(self) -> nat {
        self.instance.first()
    }

    pub(in crate::pool) open spec fn initial(self) -> u64 {
        self.instance.initial()
    }

    pub(in crate::pool) open spec fn timestamp(self) -> nat {
        self.ticket.element()
    }

    pub(in crate::pool) open spec fn step(self) -> WordStep {
        self.prefix.value()[self.ticket.element()]
    }

    pub(in crate::pool) open spec fn steps(self) -> Map<nat, WordStep> {
        self.prefix.value()
    }

    pub(in crate::pool) open spec fn valid(
        self, log_id: InstanceId, loc: CellId, op: WordOp, bit: u32, before: u64, after: u64, ts: nat,
    ) -> bool {
        &&& self.instance.id() == log_id
        &&& self.instance.loc() == loc
        &&& self.ticket.instance_id() == log_id
        &&& self.prefix.instance_id() == log_id
        &&& self.ticket.element() == ts
        &&& self.prefix.key() == ts
        &&& self.instance.first() < ts
        &&& valid_prefix(self.prefix.value(), self.instance.first(), self.instance.initial(), ts)
        &&& self.prefix.value()[ts] == (WordStep { op, bit, before, after })
        &&& self.prefix.value()[ts].valid()
    }

    pub(in crate::pool) open spec fn matches_history(self, hist: AtomicHistory<u64>) -> bool {
        forall|k: nat| self.first() < k <= self.timestamp() ==> {
            let s = #[trigger] self.steps()[k];
            &&& hist.contains_timestamp(k)
            &&& hist.contains_timestamp((k - 1) as nat)
            &&& hist.value(k) == s.after
            &&& hist.value((k - 1) as nat) == s.before
        }
    }

    pub(in crate::pool) proof fn distinct_from(tracked &mut self, tracked other: &Self)
        requires
            old(self).ticket.instance_id() == old(self).instance.id(),
            other.ticket.instance_id() == other.instance.id(),
            old(self).instance.id() == other.instance.id(),
        ensures
            *final(self) == *old(self),
            final(self).timestamp() != other.timestamp(),
    {
        self.ticket.unique(&other.ticket);
    }
}

pub(in crate::pool) proof fn agree_prefix_steps(
    tracked first: &BitmapStep, tracked second: &BitmapStep,
)
    requires
        first.instance.id() == second.instance.id(),
        first.ticket.instance_id() == first.instance.id(),
        first.prefix.instance_id() == first.instance.id(),
        first.prefix.key() == first.timestamp(),
        second.ticket.instance_id() == second.instance.id(),
        second.prefix.instance_id() == second.instance.id(),
        second.prefix.key() == second.timestamp(),
    ensures
        first.first() == second.first(),
        first.first() < first.timestamp(),
        first.first() < second.timestamp(),
        first.timestamp() <= second.timestamp() ==> {
            &&& second.steps().dom().contains(first.timestamp())
            &&& second.steps()[first.timestamp()] == first.step()
            &&& forall|k: nat| first.first() < k <= first.timestamp() ==>
                second.steps().dom().contains(k) && #[trigger] second.steps()[k] == first.steps()[k]
        },
        second.timestamp() <= first.timestamp() ==> {
            &&& first.steps().dom().contains(second.timestamp())
            &&& first.steps()[second.timestamp()] == second.step()
            &&& forall|k: nat| second.first() < k <= second.timestamp() ==>
                first.steps().dom().contains(k) && #[trigger] first.steps()[k] == second.steps()[k]
        },
{
    first.instance.agree_prefix(
        first.timestamp(), first.steps(), second.timestamp(), second.steps(),
        &first.prefix, &second.prefix,
    );
    first.instance.agree_prefix(
        second.timestamp(), second.steps(), first.timestamp(), first.steps(),
        &second.prefix, &first.prefix,
    );
    second.instance.prefix_valid(second.timestamp(), second.steps(), &second.prefix);
    if first.first() < second.first() {
        assert(second.steps().dom().contains(second.first()));
        assert(false);
    }
    if second.first() < first.first() {
        assert(second.steps().dom().contains(first.first()));
        assert(false);
    }
}

/// Witness of an intervening checkout strictly between two successful returns of one index
/// in bitmap modification order.
pub ghost struct InterveningCheckout {
    pub(in crate::pool) index: u32,
    pub(in crate::pool) location: CellId,
    pub(in crate::pool) log_id: InstanceId,
    pub(in crate::pool) earlier: nat,
    pub(in crate::pool) checkout: nat,
    pub(in crate::pool) later: nat,
    pub(in crate::pool) before: u64,
    pub(in crate::pool) after: u64,
    pub(in crate::pool) step: WordStep,
}

impl InterveningCheckout {
    pub closed spec fn index(self) -> u32 { self.index }

    pub open spec fn bit(self) -> u32 { self.index() & 63 }

    pub closed spec fn location(self) -> CellId { self.location }

    pub closed spec fn log_id(self) -> InstanceId { self.log_id }

    pub closed spec fn earlier_timestamp(self) -> nat { self.earlier }

    pub closed spec fn checkout_timestamp(self) -> nat { self.checkout }

    pub closed spec fn later_timestamp(self) -> nat { self.later }

    pub closed spec fn before_bits(self) -> u64 { self.before }

    pub closed spec fn after_bits(self) -> u64 { self.after }

    pub open spec fn strictly_between(self, t1: nat, t2: nat) -> bool {
        &&& t1 != t2
        &&& self.earlier_timestamp() == if t1 < t2 { t1 } else { t2 }
        &&& self.later_timestamp() == if t1 < t2 { t2 } else { t1 }
        &&& self.earlier_timestamp() < self.checkout_timestamp() < self.later_timestamp()
    }

    pub open spec fn sets_exact_bit(self) -> bool {
        &&& (self.before_bits() >> self.bit()) & 1 == 0
        &&& (self.after_bits() >> self.bit()) & 1 == 1
        &&& self.after_bits() == self.before_bits() | (1u64 << self.bit())
    }

    pub closed spec fn checkout_step(self) -> WordStep { self.step }

    pub open spec fn is_checkout_operation(self) -> bool {
        self.checkout_step() == (WordStep {
            op: WordOp::Checkout,
            bit: self.bit(),
            before: self.before_bits(),
            after: self.after_bits(),
        })
    }
}

proof fn rising_bit_is_exact_checkout(step: WordStep, bit: u32)
    requires
        step.valid(),
        bit < 64,
        !set_bit(step.before, bit),
        set_bit(step.after, bit),
    ensures
        step.op == WordOp::Checkout,
        step.bit == bit,
        step.after == step.before | (1u64 << bit),
{
    let before = step.before;
    let other = step.bit;
    match step.op {
        WordOp::Return => {
            assert(!set_bit(before & !(1u64 << other), bit)) by (bit_vector)
                requires
                    bit < 64,
                    other < 64,
                    !set_bit(before, bit);
            assert(false);
        },
        WordOp::Checkout => {
            if other != bit {
                assert(set_bit(before | (1u64 << other), bit) == set_bit(before, bit)) by (bit_vector)
                    requires
                        bit < 64,
                        other < 64,
                        other != bit;
                assert(false);
            }
        },
    }
}

proof fn find_checkout(
    steps: Map<nat, WordStep>, first: nat, initial: u64, end: nat, bit: u32, t_lo: nat, t_hi: nat,
) -> (k: nat)
    requires
        bit < 64,
        valid_prefix(steps, first, initial, end),
        first < t_lo < t_hi <= end,
        !set_bit(steps[t_lo].after, bit),
        set_bit(steps[t_hi].before, bit),
    ensures
        t_lo < k < t_hi,
        steps.dom().contains(k),
        steps[k].op == WordOp::Checkout,
        steps[k].bit == bit,
        !set_bit(steps[k].before, bit),
        set_bit(steps[k].after, bit),
        steps[k].after == steps[k].before | (1u64 << bit),
    decreases t_hi - t_lo,
{
    let prev = (t_hi - 1) as nat;
    valid_prefix_at(steps, first, initial, end, t_hi);
    assert(steps[t_hi].before == steps[prev].after);
    if prev == t_lo {
        assert(false);
        0
    } else {
        assert(t_lo < prev < t_hi);
        valid_prefix_at(steps, first, initial, end, prev);
        let s = steps[prev];
        if !set_bit(s.before, bit) {
            rising_bit_is_exact_checkout(s, bit);
            prev
        } else {
            find_checkout(steps, first, initial, end, bit, t_lo, prev)
        }
    }
}

proof fn derive_intervening_checkout_ordered(
    idx: u32, log_id: InstanceId, loc: CellId,
    tracked lo: &BitmapStep, tracked hi: &BitmapStep,
) -> (witness: InterveningCheckout)
    requires
        lo.valid(log_id, loc, WordOp::Return, idx & 63, lo.step().before, lo.step().after, lo.timestamp()),
        hi.valid(log_id, loc, WordOp::Return, idx & 63, hi.step().before, hi.step().after, hi.timestamp()),
        set_bit(lo.step().before, idx & 63),
        set_bit(hi.step().before, idx & 63),
        lo.timestamp() < hi.timestamp(),
    ensures
        witness.index() == idx,
        witness.location() == loc,
        witness.log_id() == log_id,
        witness.is_checkout_operation(),
        witness.sets_exact_bit(),
        witness.checkout_step() == witness.step,
        witness.step.before == witness.before_bits(),
        witness.step.after == witness.after_bits(),
        witness.strictly_between(lo.timestamp(), hi.timestamp()),
        hi.first() < witness.checkout_timestamp() <= hi.timestamp(),
        hi.steps().dom().contains(witness.checkout_timestamp()),
        hi.steps()[witness.checkout_timestamp()] == witness.step,
{
    let bit = idx & 63;
    assert(bit < 64) by (bit_vector) requires bit == idx & 63;
    hi.instance.agree_prefix(lo.timestamp(), lo.steps(), hi.timestamp(), hi.steps(), &lo.prefix, &hi.prefix);
    hi.instance.agree_prefix(hi.timestamp(), hi.steps(), hi.timestamp(), hi.steps(), &hi.prefix, &hi.prefix);
    let lo_before = lo.step().before;
    let lo_after = lo.step().after;
    assert(!set_bit(lo_after, bit)) by (bit_vector)
        requires
            bit < 64,
            lo_after == lo_before & !(1u64 << bit);
    let k = find_checkout(hi.steps(), hi.first(), hi.initial(), hi.timestamp(), bit, lo.timestamp(), hi.timestamp());
    let mid = hi.steps()[k];
    let mid_before = mid.before;
    let mid_after = mid.after;
    assert((mid_before >> bit) & 1 == 0 && (mid_after >> bit) & 1 == 1) by (bit_vector)
        requires
            bit < 64,
            !set_bit(mid_before, bit),
            set_bit(mid_after, bit);
    InterveningCheckout {
        index: idx,
        location: loc,
        log_id,
        earlier: lo.timestamp(),
        checkout: k,
        later: hi.timestamp(),
        before: mid.before,
        after: mid.after,
        step: mid,
    }
}

pub(in crate::pool) proof fn derive_intervening_checkout(
    idx: u32, log_id: InstanceId, loc: CellId,
    tracked first: &mut BitmapStep, tracked second: &BitmapStep,
) -> (witness: InterveningCheckout)
    requires
        old(first).valid(log_id, loc, WordOp::Return, idx & 63, old(first).step().before, old(first).step().after, old(first).timestamp()),
        second.valid(log_id, loc, WordOp::Return, idx & 63, second.step().before, second.step().after, second.timestamp()),
        set_bit(old(first).step().before, idx & 63),
        set_bit(second.step().before, idx & 63),
    ensures
        *final(first) == *old(first),
        old(first).timestamp() != second.timestamp(),
        witness.index() == idx,
        witness.location() == loc,
        witness.log_id() == log_id,
        witness.is_checkout_operation(),
        witness.sets_exact_bit(),
        witness.checkout_step() == witness.step,
        witness.step.before == witness.before_bits(),
        witness.step.after == witness.after_bits(),
        witness.strictly_between(old(first).timestamp(), second.timestamp()),
        ({
            let later = if old(first).timestamp() < second.timestamp() { *second } else { *old(first) };
            &&& later.first() < witness.checkout_timestamp() <= later.timestamp()
            &&& later.steps().dom().contains(witness.checkout_timestamp())
            &&& later.steps()[witness.checkout_timestamp()] == witness.step
        }),
{
    first.distinct_from(second);
    if first.timestamp() < second.timestamp() {
        derive_intervening_checkout_ordered(idx, log_id, loc, first, second)
    } else {
        derive_intervening_checkout_ordered(idx, log_id, loc, second, first)
    }
}

pub(in crate::pool) proof fn no_checkout_means_duplicate(
    idx: u32, log_id: InstanceId, loc: CellId,
    tracked first: &BitmapStep, tracked second: &BitmapStep,
)
    requires
        first.valid(log_id, loc, WordOp::Return, idx & 63, first.step().before, first.step().after, first.timestamp()),
        second.valid(log_id, loc, WordOp::Return, idx & 63, second.step().before, second.step().after, second.timestamp()),
        set_bit(first.step().before, idx & 63),
        first.timestamp() < second.timestamp(),
        forall|k: nat| first.timestamp() < k < second.timestamp() ==> {
            let s = #[trigger] second.steps()[k];
            !(s.op == WordOp::Checkout && s.bit == (idx & 63))
        },
    ensures
        !set_bit(second.step().before, idx & 63),
{
    if set_bit(second.step().before, idx & 63) {
        let witness = derive_intervening_checkout_ordered(idx, log_id, loc, first, second);
        let k = witness.checkout_timestamp();
        assert(first.timestamp() < k < second.timestamp());
        assert(second.steps()[k] == witness.step);
        assert(second.steps()[k].op == WordOp::Checkout && second.steps()[k].bit == (idx & 63));
        assert(false);
    }
}

pub(in crate::pool) proof fn extend_history_steps(
    before_hist: AtomicHistory<u64>, after_hist: AtomicHistory<u64>,
    first: nat, last: nat, prev_steps: Map<nat, WordStep>, next_steps: Map<nat, WordStep>,
    step: WordStep,
)
    requires
        first <= last,
        forall|t: nat| #[trigger] before_hist.contains_timestamp(t) <==> first <= t <= last,
        forall|t: nat| #[trigger] after_hist.contains_timestamp(t) <==> first <= t <= last + 1,
        forall|t: nat| first <= t <= last ==> #[trigger] after_hist.get(t) == before_hist.get(t),
        before_hist.value(last) == step.before,
        after_hist.value(last + 1) == step.after,
        next_steps == prev_steps.insert(last + 1, step),
        forall|k: nat| first < k <= last ==> {
            let s = #[trigger] prev_steps[k];
            &&& before_hist.value(k) == s.after
            &&& before_hist.value((k - 1) as nat) == s.before
        },
    ensures
        forall|k: nat| first < k <= last + 1 ==> {
            let s = #[trigger] next_steps[k];
            &&& after_hist.contains_timestamp(k)
            &&& after_hist.contains_timestamp((k - 1) as nat)
            &&& after_hist.value(k) == s.after
            &&& after_hist.value((k - 1) as nat) == s.before
        },
{
    broadcast use group_view_history;
    assert forall|k: nat| first < k <= last + 1 implies {
        let s = #[trigger] next_steps[k];
        &&& after_hist.contains_timestamp(k)
        &&& after_hist.contains_timestamp((k - 1) as nat)
        &&& after_hist.value(k) == s.after
        &&& after_hist.value((k - 1) as nat) == s.before
    } by {
        assert(after_hist.contains_timestamp(k));
        assert(after_hist.contains_timestamp((k - 1) as nat));
        if k <= last {
            assert(before_hist.contains_timestamp(k));
            assert(before_hist.contains_timestamp((k - 1) as nat));
            assert(next_steps[k] == prev_steps[k]);
            assert(after_hist.get(k) == before_hist.get(k));
            assert(after_hist.get((k - 1) as nat) == before_hist.get((k - 1) as nat));
        } else {
            assert(before_hist.contains_timestamp(last));
            assert(after_hist.get(last) == before_hist.get(last));
        }
    };
}

pub(in crate::pool) proof fn clear_bit_is_zero(bits: u64, bit: u32)
    requires bit < 64, !set_bit(bits, bit),
    ensures (bits >> bit) & 1 == 0,
{
    assert((bits >> bit) & 1 == 0) by (bit_vector)
        requires bit < 64, !set_bit(bits, bit);
}

} // verus!
