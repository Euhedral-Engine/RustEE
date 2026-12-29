// verus: proven
//! Value custody vault, publication history, and private-to-shared access for `SizeClassPool`.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::modes::tracked_swap;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
use vstd::tokens::UniqueElementToken;

use super::super::super::CreditReceipt;
use super::super::super::EMPTY_INDEX;
use super::super::super::available_slots::CreditReading;
use super::super::super::value_slots::{PublishedValue, ValueSlots};
use super::custody::{PairChain, SlotPair, chain_values, successor};
use super::vault_storage::vault_storage;
use crate::pool::banked_lifo::dispatch::progress::{
    HeadChanges, Invocation, InvocationRight, Operation, TransferCounts, TransferSample,
};
use crate::pool::banked_lifo::dispatch::{
    Balance, OrderObservation, OwnedChain, RosterAccess, RosterGroup, SlotAttachment, add, adjust,
    slot_attachment, successor as chain_successor, total, total_changed, total_prefix,
};
use crate::pool::banked_lifo::trusted::SlotActorCatalog;
use crate::pool::banked_lifo::{BankedLifo, LifoHead};

euhedral_weak_memory::objective_tokens!(value_history {
    Instance,
    next_stamp,
    records,
    live,
    withdrawn,
    private_live,
    shared_mode,
    group,
    workers
});

tokenized_state_machine! {
    value_history {
        fields {
            #[sharding(constant)]
            pub capacity: nat,
            #[sharding(constant)]
            pub classes: nat,
            #[sharding(variable)]
            pub next_stamp: nat,
            #[sharding(persistent_set)]
            pub records: Set<(nat, nat, nat, u64)>,
            #[sharding(variable)]
            pub live: Map<nat, (nat, nat, u64)>,
            #[sharding(set)]
            pub withdrawn: Set<nat>,
            #[sharding(option)]
            pub private_live: Option<Map<nat, (nat, nat, u64)>>,
            #[sharding(persistent_map)]
            pub shared_mode: Map<(), ()>,
            #[sharding(option)]
            pub group: Option<(nat, Ledger, nat)>,
            #[sharding(map)]
            pub workers: Map<nat, Ledger>,
        }

        #[invariant]
        pub fn mode_exclusive(&self) -> bool {
            &&& self.private_live.is_some() == (!self.shared_mode.dom().contains(()) && self.group.is_none())
            &&& self.group.is_some() ==> !self.shared_mode.dom().contains(())
        }

        #[invariant]
        pub fn scoped_tallies(&self) -> bool {
            if self.group.is_some() {
                let (n, base, _) = self.group.unwrap();
                &&& self.workers.dom() == Set::<nat>::range(0, n)
                &&& forall|key: LedgerKey|
                    base(key) + total(self.workers, n, key) == #[trigger] tally(self.live, key)
            } else {
                self.workers.dom().is_empty()
            }
        }

        // A worker can write only into a vacant slot. A publication that
        // predates the group cannot still occupy a slot the worker reused.
        #[invariant]
        pub fn reuse_replaces_earlier_entries(&self) -> bool {
            self.group.is_some() ==> {
                let first = self.group.unwrap().2;
                &&& first <= self.next_stamp
                &&& forall|i: nat, key: LedgerKey|
                    self.workers.dom().contains(i) && key.1.is_some()
                    && #[trigger] (self.workers[i])(key) > 0 ==> {
                        let slot = key.1.unwrap().0;
                        self.live.dom().contains(slot) ==> first <= self.live[slot].0
                    }
            }
        }

        #[invariant]
        pub fn private_matches_live(&self) -> bool {
            self.private_live.is_some() ==> self.private_live.unwrap() == self.live
        }

        #[invariant]
        pub fn records_bounded(&self) -> bool {
            forall|r: (nat, nat, nat, u64)| #[trigger] self.records.contains(r) ==> {
                &&& r.0 < self.next_stamp
                &&& r.1 < self.capacity
                &&& r.2 < self.classes
            }
        }

        #[invariant]
        pub fn withdrawn_bounded(&self) -> bool {
            forall|s: nat| #[trigger] self.withdrawn.contains(s) ==> s < self.next_stamp
        }

        #[invariant]
        pub fn live_valid(&self) -> bool {
            forall|slot: nat| #[trigger] self.live.dom().contains(slot) ==> {
                let entry = self.live[slot];
                &&& slot < self.capacity
                &&& entry.0 < self.next_stamp
                &&& entry.1 < self.classes
                &&& self.records.contains((entry.0, slot, entry.1, entry.2))
                &&& !self.withdrawn.contains(entry.0)
            }
        }

        #[invariant]
        pub fn live_stamps_unique(&self) -> bool {
            forall|s1: nat, s2: nat|
                #[trigger] self.live.dom().contains(s1) && #[trigger] self.live.dom().contains(s2)
                    && self.live[s1].0 == self.live[s2].0
                ==> s1 == s2
        }

        #[invariant]
        pub fn record_stamp_functional(&self) -> bool {
            forall|r1: (nat, nat, nat, u64), r2: (nat, nat, nat, u64)|
                #[trigger] self.records.contains(r1) && #[trigger] self.records.contains(r2)
                    && r1.0 == r2.0
                ==> r1 == r2
        }

        init! {
            initialize(capacity: nat, classes: nat) {
                init capacity = capacity;
                init classes = classes;
                init next_stamp = 0;
                init records = Set::empty();
                init live = Map::empty();
                init withdrawn = Set::empty();
                init private_live = Some(Map::empty());
                init shared_mode = Map::empty();
                init group = None;
                init workers = Map::empty();
            }
        }

        transition! {
            start_scope(known: LiveEntries) {
                remove private_live -= Some(known);
                birds_eye let first = pre.next_stamp;
                assert(forall|slot: nat| #[trigger] known.dom().contains(slot) ==> known[slot].0 < first);
                add group += Some((0nat, |key: LedgerKey| tally(known, key), first));
            }
        }

        transition! {
            fork_scope(n: nat, base: Ledger, first: nat) {
                remove group -= Some((n, base, first));
                add group += Some((n + 1, base, first));
                add workers += [n => |_key: LedgerKey| 0int];
            }
        }

        transition! {
            join_scope(n: nat, base: Ledger, delta: Ledger, first: nat) {
                remove group -= Some((n + 1, base, first));
                remove workers -= [n => delta];
                assert(n == 0 ==> replacements(first, delta, add(base, delta))) by {
                    if n == 0 {
                        last_worker_replacements(pre, base, delta, first);
                    }
                };
                add group += Some((n, add(base, delta), first));
            }
        }

        transition! {
            finish_scope(base: Ledger, first: nat) {
                remove group -= Some((0nat, base, first));
                let known = recovered(base);
                assert(matches_ledger(known, base) && forall|slot: nat| #[trigger] known.dom().contains(slot) ==>
                    slot < pre.capacity && known[slot].1 < pre.classes) by {
                    recover_live(pre, base);
                };
                add private_live += Some(known);
            }
        }

        property! {
            incompatible_worker(known: LiveEntries, id: nat, delta: Ledger) {
                have private_live >= Some(known);
                have workers >= [id => delta];
                assert(false);
            }
        }

        #[inductive(start_scope)]
        fn start_scope_inductive(pre: Self, post: Self, known: LiveEntries) {
            assert(post.workers.dom() =~= Set::<nat>::range(0, 0));
            assert forall|key: LedgerKey|
                tally(known, key) + total(post.workers, 0, key) == #[trigger] tally(post.live, key) by {}
        }

        #[inductive(fork_scope)]
        fn fork_scope_inductive(pre: Self, post: Self, n: nat, base: Ledger, first: nat) {
            assert(post.workers.dom() =~= Set::<nat>::range(0, n + 1));
            assert forall|key: LedgerKey|
                base(key) + total(post.workers, n + 1, key) == #[trigger] tally(post.live, key) by {
                total_prefix(pre.workers, post.workers, n, key);
            }
        }

        #[inductive(join_scope)]
        fn join_scope_inductive(pre: Self, post: Self, n: nat, base: Ledger, delta: Ledger, first: nat) {
            assert(post.workers.dom() =~= Set::<nat>::range(0, n));
            assert forall|key: LedgerKey|
                add(base, delta)(key) + total(post.workers, n, key) == #[trigger] tally(post.live, key) by {
                total_prefix(pre.workers, post.workers, n, key);
            }
        }

        #[inductive(finish_scope)]
        fn finish_scope_inductive(pre: Self, post: Self, base: Ledger, first: nat) {
            recover_live(pre, base);
            assert(post.workers =~= Map::empty());
        }

        transition! {
            deposit_private(slot: nat, class: nat, value: u64, known: Map<nat, (nat, nat, u64)>) {
                require(slot < pre.capacity && class < pre.classes && !pre.live.dom().contains(slot));
                remove private_live -= Some(known);
                assert(known == pre.live);
                let stamp = pre.next_stamp;
                update next_stamp = stamp + 1;
                add records (union)= set { (stamp, slot, class, value) };
                update live = pre.live.insert(slot, (stamp, class, value));
                add private_live += Some(known.insert(slot, (stamp, class, value)));
            }
        }

        transition! {
            deposit_shared(slot: nat, class: nat, value: u64) {
                require(slot < pre.capacity && class < pre.classes && !pre.live.dom().contains(slot));
                have shared_mode >= [() => ()];
                let stamp = pre.next_stamp;
                update next_stamp = stamp + 1;
                add records (union)= set { (stamp, slot, class, value) };
                update live = pre.live.insert(slot, (stamp, class, value));
            }
        }

        transition! {
            deposit_scoped(slot: nat, class: nat, value: u64, worker: nat, balance: Ledger) {
                require(slot < pre.capacity && class < pre.classes && !pre.live.dom().contains(slot));
                remove workers -= [worker => balance];
                add workers += [worker => record_change(balance, slot, pre.next_stamp, class, value, 1int)];
                let stamp = pre.next_stamp;
                update next_stamp = stamp + 1;
                add records (union)= set { (stamp, slot, class, value) };
                update live = pre.live.insert(slot, (stamp, class, value));
            }
        }

        transition! {
            withdraw_private(slot: nat, stamp: nat, class: nat, value: u64, known: Map<nat, (nat, nat, u64)>) {
                require(pre.live.dom().contains(slot) && pre.live[slot] == (stamp, class, value));
                remove private_live -= Some(known);
                assert(known == pre.live);
                assert(known.dom().contains(slot) && known[slot] == (stamp, class, value));
                update live = pre.live.remove(slot);
                add withdrawn += set { stamp };
                add records (union)= set { (stamp, slot, class, value) };
                add private_live += Some(known.remove(slot));
            }
        }

        transition! {
            withdraw_shared(slot: nat, stamp: nat, class: nat, value: u64) {
                require(pre.live.dom().contains(slot) && pre.live[slot] == (stamp, class, value));
                have shared_mode >= [() => ()];
                update live = pre.live.remove(slot);
                add withdrawn += set { stamp };
                add records (union)= set { (stamp, slot, class, value) };
            }
        }

        transition! {
            withdraw_scoped(slot: nat, stamp: nat, class: nat, value: u64, worker: nat, balance: Ledger) {
                require(pre.live.dom().contains(slot) && pre.live[slot] == (stamp, class, value));
                remove workers -= [worker => balance];
                add workers += [worker => record_change(balance, slot, stamp, class, value, -1int)];
                update live = pre.live.remove(slot);
                add withdrawn += set { stamp };
                add records (union)= set { (stamp, slot, class, value) };
            }
        }

        transition! {
            publish(known: Map<nat, (nat, nat, u64)>) {
                remove private_live -= Some(known);
                add shared_mode (union)= [() => ()];
            }
        }

        property! {
            agree_record(r1: (nat, nat, nat, u64), r2: (nat, nat, nat, u64)) {
                have records >= set { r1 };
                have records >= set { r2 };
                assert(r1.0 == r2.0 ==> r1 == r2);
            }
        }

        property! {
            record_valid(r: (nat, nat, nat, u64)) {
                have records >= set { r };
                assert(r.1 < pre.capacity && r.2 < pre.classes);
            }
        }

        property! {
            current_live(known: LiveEntries) {
                have private_live >= Some(known);
                assert(pre.live == known);
            }
        }

        property! {
            incompatible(known: Map<nat, (nat, nat, u64)>) {
                have private_live >= Some(known);
                have shared_mode >= [() => ()];
                assert(false);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, capacity: nat, classes: nat) {}

        #[inductive(deposit_private)]
        fn deposit_private_inductive(
            pre: Self, post: Self, slot: nat, class: nat, value: u64, known: Map<nat, (nat, nat, u64)>,
        ) {
            certify_deposit(pre, post, slot, class, value);
        }

        #[inductive(deposit_shared)]
        fn deposit_shared_inductive(
            pre: Self, post: Self, slot: nat, class: nat, value: u64,
        ) {
            certify_deposit(pre, post, slot, class, value);
        }

        #[inductive(deposit_scoped)]
        fn deposit_scoped_inductive(
            pre: Self, post: Self, slot: nat, class: nat, value: u64,
            worker: nat, balance: Ledger,
        ) {
            certify_deposit(pre, post, slot, class, value);
            let next = record_change(balance, slot, pre.next_stamp, class, value, 1int);
            assert(post.workers =~= pre.workers.insert(worker, next));
            certify_tally_change(pre, post, worker, slot, pre.next_stamp, class, value, 1int);
        }

        #[inductive(withdraw_private)]
        fn withdraw_private_inductive(
            pre: Self, post: Self, slot: nat, stamp: nat, class: nat, value: u64,
            known: Map<nat, (nat, nat, u64)>,
        ) {
            certify_withdraw(pre, post, slot, stamp, class, value);
        }

        #[inductive(withdraw_shared)]
        fn withdraw_shared_inductive(
            pre: Self, post: Self, slot: nat, stamp: nat, class: nat, value: u64,
        ) {
            certify_withdraw(pre, post, slot, stamp, class, value);
        }

        #[inductive(withdraw_scoped)]
        fn withdraw_scoped_inductive(
            pre: Self, post: Self, slot: nat, stamp: nat, class: nat, value: u64,
            worker: nat, balance: Ledger,
        ) {
            certify_withdraw(pre, post, slot, stamp, class, value);
            let next = record_change(balance, slot, stamp, class, value, -1int);
            assert(post.workers =~= pre.workers.insert(worker, next));
            certify_tally_change(pre, post, worker, slot, stamp, class, value, -1int);
        }

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, known: Map<nat, (nat, nat, u64)>) {}
    }
}

verus! {


pub type LiveEntries = Map<nat, (nat, nat, u64)>;

/// None counts a class. Some counts one (slot, stamp, value) within that class.
pub type LedgerKey = (nat, Option<(nat, nat, u64)>);
pub type Ledger = Balance<LedgerKey>;

pub open spec fn tally(live: LiveEntries, key: LedgerKey) -> int {
    match key.1 {
        None => class_slots_of(live, key.0).len() as int,
        Some((slot, stamp, value)) =>
            if live.dom().contains(slot) && live[slot] == (stamp, key.0, value) { 1 } else { 0 },
    }
}

pub open spec fn matches_ledger(live: LiveEntries, ledger: Ledger) -> bool {
    forall|key: LedgerKey| #[trigger] tally(live, key) == ledger(key)
}

pub open spec fn recovered(ledger: Ledger) -> LiveEntries {
    choose|live: LiveEntries| matches_ledger(live, ledger)
}

pub open spec fn record_change(
    before: Ledger, slot: nat, stamp: nat, class: nat, value: u64, amount: int,
) -> Ledger {
    adjust(adjust(before, (class, None), amount), (class, Some((slot, stamp, value))), amount)
}

/// On the final join, no older occurrence can remain in a slot where
/// this worker has a positive publication balance.
pub open spec fn replacements(first: nat, delta: Ledger, result: Ledger) -> bool {
    forall|new: LedgerKey, old: LedgerKey| #![trigger delta(new), result(old)]
        new.1.is_some() && old.1.is_some() && delta(new) > 0
            && new.1.unwrap().0 == old.1.unwrap().0 && old.1.unwrap().1 < first
            ==> result(old) == 0
}

proof fn last_worker_replacements(pre: value_history::State, base: Ledger, delta: Ledger, first: nat)
    requires
        pre.scoped_tallies(), pre.reuse_replaces_earlier_entries(),
        pre.group == Some((1nat, base, first)),
        pre.workers.dom().contains(0), pre.workers[0] == delta,
    ensures replacements(first, delta, add(base, delta)),
{
    reveal_with_fuel(total, 2);
    let result = add(base, delta);
    assert forall|new: LedgerKey, old: LedgerKey| #![trigger delta(new), result(old)]
        new.1.is_some() && old.1.is_some() && delta(new) > 0
            && new.1.unwrap().0 == old.1.unwrap().0 && old.1.unwrap().1 < first
            implies result(old) == 0 by {
        let slot = new.1.unwrap().0;
        assert((pre.workers[0])(new) > 0);
        assert(pre.live.dom().contains(slot) ==> first <= pre.live[slot].0);
        assert(total(pre.workers, 1, old) == delta(old));
        assert(tally(pre.live, old) == result(old));
    }
}

proof fn recover_live(pre: value_history::State, base: Ledger)
    requires pre.scoped_tallies(), pre.group.is_some(), pre.group.unwrap().0 == 0, pre.group.unwrap().1 == base,
    ensures recovered(base) == pre.live, matches_ledger(pre.live, base),
{
    assert forall|key: LedgerKey| #[trigger] tally(pre.live, key) == base(key) by {
        assert(total(pre.workers, 0, key) == 0);
    }
    assert(matches_ledger(pre.live, base));
    assert(exists|live: LiveEntries| matches_ledger(live, base));
    let result = recovered(base);
    assert(matches_ledger(result, base));
    assert(result =~= pre.live) by {
        assert forall|slot: nat| #[trigger] result.dom().contains(slot) || #[trigger] pre.live.dom().contains(slot)
            implies result.dom().contains(slot) && pre.live.dom().contains(slot) && result[slot] == pre.live[slot] by {
            let (stamp, class, value) = if pre.live.dom().contains(slot) { pre.live[slot] } else { result[slot] };
            let key = (class, Some((slot, stamp, value)));
            assert(tally(pre.live, key) == tally(result, key));
        }
    };
}

proof fn certify_tally_change(
    pre: value_history::State, post: value_history::State,
    worker: nat, slot: nat, stamp: nat, class: nat, value: u64, amount: int,
)
    requires
        pre.scoped_tallies(), pre.workers.dom().contains(worker), post.group == pre.group,
        post.workers == pre.workers.insert(worker,
            record_change(pre.workers[worker], slot, stamp, class, value, amount)),
        if amount == 1 {
            &&& !pre.live.dom().contains(slot)
            &&& post.live == pre.live.insert(slot, (stamp, class, value))
        } else {
            &&& amount == -1
            &&& pre.live.dom().contains(slot) && pre.live[slot] == (stamp, class, value)
            &&& post.live == pre.live.remove(slot)
        },
    ensures post.scoped_tallies(),
{
    let (n, base, _) = pre.group.unwrap();
    let next = record_change(pre.workers[worker], slot, stamp, class, value, amount);
    assert(post.workers.dom() =~= pre.workers.dom());
    assert forall|key: LedgerKey|
        base(key) + total(post.workers, n, key) == #[trigger] tally(post.live, key) by {
        total_changed(pre.workers, n, worker, next, key);
        assert(tally(pre.live, key) == base(key) + total(pre.workers, n, key));
        if key.1.is_none() {
            let before = class_slots_of(pre.live, key.0);
            let after = class_slots_of(post.live, key.0);
            if key.0 != class {
                assert(before =~= after);
            } else if amount == 1 {
                assert(!before.contains(slot));
                assert(after =~= before.insert(slot));
            } else {
                assert(before.contains(slot));
                assert(after =~= before.remove(slot));
            }
        }
    }
}

proof fn certify_deposit(
    pre: value_history::State, post: value_history::State,
    slot: nat, class: nat, value: u64,
)
    requires
        pre.live_valid(), pre.live_stamps_unique(), pre.record_stamp_functional(),
        pre.withdrawn_bounded(), pre.records_bounded(), slot < pre.capacity, class < pre.classes,
        pre.capacity == post.capacity, pre.classes == post.classes,
        !pre.live.dom().contains(slot),
        post.next_stamp == pre.next_stamp + 1,
        post.records == pre.records.insert((pre.next_stamp, slot, class, value)),
        post.withdrawn == pre.withdrawn,
        post.live == pre.live.insert(slot, (pre.next_stamp, class, value)),
    ensures post.live_valid(), post.live_stamps_unique(), post.record_stamp_functional(),
{
    let stamp = pre.next_stamp;
    assert forall|s: nat| #[trigger] post.live.dom().contains(s) implies {
        let entry = post.live[s];
        &&& s < post.capacity
        &&& entry.0 < post.next_stamp
        &&& entry.1 < post.classes
        &&& post.records.contains((entry.0, s, entry.1, entry.2))
        &&& !post.withdrawn.contains(entry.0)
    } by {
        if s != slot {
            assert(pre.live.dom().contains(s));
            assert(post.live[s] == pre.live[s]);
        }
    };
    assert forall|s1: nat, s2: nat|
        #[trigger] post.live.dom().contains(s1) && #[trigger] post.live.dom().contains(s2)
            && post.live[s1].0 == post.live[s2].0
        implies s1 == s2 by {
        if s1 != slot && s2 != slot {
            assert(pre.live.dom().contains(s1) && pre.live.dom().contains(s2));
        } else if s1 == slot && s2 != slot {
            assert(pre.live.dom().contains(s2));
            assert(pre.live[s2].0 < stamp);
        } else if s2 == slot && s1 != slot {
            assert(pre.live.dom().contains(s1));
            assert(pre.live[s1].0 < stamp);
        }
    };
    assert forall|r1: (nat, nat, nat, u64), r2: (nat, nat, nat, u64)|
        #[trigger] post.records.contains(r1) && #[trigger] post.records.contains(r2)
            && r1.0 == r2.0
        implies r1 == r2 by {
        if !pre.records.contains(r1) {
            assert(r1 == (stamp, slot, class, value));
            if pre.records.contains(r2) {
                assert(r2.0 < stamp);
            }
        } else if !pre.records.contains(r2) {
            assert(r2 == (stamp, slot, class, value));
            assert(r1.0 < stamp);
        }
    };
}

proof fn certify_withdraw(
    pre: value_history::State, post: value_history::State,
    slot: nat, stamp: nat, class: nat, value: u64,
)
    requires
        pre.live_valid(), pre.live_stamps_unique(),
        pre.capacity == post.capacity, pre.classes == post.classes,
        pre.live.dom().contains(slot), pre.live[slot] == (stamp, class, value),
        post.next_stamp == pre.next_stamp,
        post.records == pre.records.insert((stamp, slot, class, value)),
        post.withdrawn == pre.withdrawn.insert(stamp),
        post.live == pre.live.remove(slot),
    ensures post.live_valid(), post.records == pre.records,
{
    assert(post.records =~= pre.records);
    assert forall|s: nat| #[trigger] post.live.dom().contains(s) implies {
        let entry = post.live[s];
        &&& s < post.capacity
        &&& entry.0 < post.next_stamp
        &&& entry.1 < post.classes
        &&& post.records.contains((entry.0, s, entry.1, entry.2))
        &&& !post.withdrawn.contains(entry.0)
    } by {
        assert(pre.live.dom().contains(s));
        assert(s != slot);
        assert(pre.live[s].0 != stamp);
    };
}

/// Live slots currently stored in `class`.
pub open spec fn class_slots_of(live: Map<nat, (nat, nat, u64)>, class: nat) -> Set<nat> {
    live.dom().filter(|slot: nat| live[slot].1 == class)
}

proof fn subset_same_len_eq(a: Set<nat>, b: Set<nat>)
    requires
        a.subset_of(b),
        a.len() == b.len(),
    ensures a =~= b,
    decreases b.len(),
{
    if b.is_empty() {
        assert(a =~= Set::empty());
    } else {
        let x = b.choose();
        if a.contains(x) {
            assert(a.remove(x).subset_of(b.remove(x)));
            subset_same_len_eq(a.remove(x), b.remove(x));
            assert(a =~= b);
        } else {
            assert(a.subset_of(b.remove(x)));
            subset_len_le(a, b.remove(x));
            assert(a.len() <= b.remove(x).len());
            assert(false);
        }
    }
}

proof fn subset_len_le(a: Set<nat>, b: Set<nat>)
    requires a.subset_of(b),
    ensures a.len() <= b.len(),
    decreases b.len(),
{
    if b.is_empty() {
        assert(a =~= Set::empty());
    } else {
        let x = b.choose();
        if a.contains(x) {
            subset_len_le(a.remove(x), b.remove(x));
            assert(a =~= a.remove(x).insert(x));
        } else {
            subset_len_le(a, b.remove(x));
        }
    }
}

proof fn seq_u32_to_nat_set_len(order: Seq<u32>, dom: Set<nat>)
    requires
        order.no_duplicates(),
        forall|slot: nat| #[trigger] dom.contains(slot) <==> slot < EMPTY_INDEX && order.contains(slot as u32),
        forall|at: int| 0 <= at < order.len() ==> (#[trigger] order[at]) < EMPTY_INDEX,
    ensures
        dom.len() == order.len(),
    decreases order.len(),
{
    if order.len() == 0 {
        assert(dom =~= Set::empty());
    } else {
        let head = order[0];
        let tail = order.drop_first();
        let rest = dom.remove(head as nat);
        assert(tail.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < tail.len() && 0 <= j < tail.len() && i != j implies
                #[trigger] tail[i] != #[trigger] tail[j] by {
                assert(tail[i] == order[i + 1] && tail[j] == order[j + 1]);
            }
        };
        assert(!tail.contains(head)) by {
            if tail.contains(head) {
                let k = choose|k: int| 0 <= k < tail.len() && tail[k] == head;
                assert(order[k + 1] == order[0]);
            }
        };
        assert forall|slot: nat| #[trigger] rest.contains(slot) <==> slot < EMPTY_INDEX && tail.contains(slot as u32) by {
            if rest.contains(slot) {
                assert(dom.contains(slot) && slot != head as nat);
                assert(order.contains(slot as u32));
                let k = choose|k: int| 0 <= k < order.len() && order[k] == slot as u32;
                assert(k > 0);
                assert(tail[k - 1] == slot as u32);
            }
            if slot < EMPTY_INDEX && tail.contains(slot as u32) {
                let k = choose|k: int| 0 <= k < tail.len() && tail[k] == slot as u32;
                assert(order[k + 1] == slot as u32);
                assert(order.contains(slot as u32));
                assert(slot as u32 != head);
            }
        };
        assert forall|at: int| 0 <= at < tail.len() implies (#[trigger] tail[at]) < EMPTY_INDEX by {
            assert(tail[at] == order[at + 1]);
        };
        seq_u32_to_nat_set_len(tail, rest);
        assert(dom.contains(head as nat)) by {
            assert(order[0] == head);
            assert(order.contains(head));
        };
        assert(dom =~= rest.insert(head as nat));
    }
}

/// Persistent publication witness minted for each successful `SizeClassPool::push`.
pub tracked struct ValuePublication {
    ghost progress: Option<HeadChanges>,
    tracked response: Option<(SlotActorCatalog, Ghost<nat>, TransferSample, CreditReading)>,
    tracked instance: value_history::Instance,
    tracked record: value_history::records,
}

impl ValuePublication {
    pub closed spec fn head(self) -> Option<HeadChanges> { self.progress }

    pub(in crate::pool::size_class_pool) proof fn sampled(
        tracked self, sample: HeadChanges,
    ) -> (tracked observed: Self)
        requires self.valid(),
        ensures
            observed.valid(), observed.slot() == self.slot(), observed.stamp() == self.stamp(),
            observed.class() == self.class(), observed.value() == self.value(),
            observed.pool_id() == self.pool_id(), observed.head() == Some(sample),
    {
        Self { progress: Some(sample), ..self }
    }


    /// Total decisions, still pending and already answered when this
    /// push recorded its answer. The transfer read may come later.
    pub closed spec fn decisions(self) -> (nat, nat, nat) {
        self.response.unwrap().3.element().totals()
    }

    pub closed spec fn includes_decision(self, event: CreditReceipt) -> bool {
        let recorded = self.response.unwrap().3;
        &&& self.response.is_some() && recorded.instance_id() == event.instance_id()
        &&& recorded.element().responses > 0
        &&& recorded.element().admissions.contains(event.element())
    }

    pub(in crate::pool::size_class_pool) proof fn reading(
        tracked &self, event: CreditReceipt,
    ) -> (tracked observed: &CreditReading)
        requires self.includes_decision(event),
        ensures observed.instance_id() == event.instance_id(), observed.element().responses > 0,
    {
        &self.response.tracked_borrow().3
    }

    /// The ordinal and response clock describe this publication's
    /// caller. The transfer counts are from a subsequent read.
    pub closed spec fn counts(self) -> (nat, nat, TransferCounts) {
        let (catalog, ordinal, sample, _) = self.response.unwrap();
        let id = ordinal@;
        (id, sample.element().0[id].result.unwrap().1, sample.totals(catalog))
    }

    pub closed spec fn witnessed(
        self, catalog: InstanceId, request: nat, prior: Option<nat>, held: Option<u32>, balance: int,
    ) -> bool {
        let (actor, ordinal, sample, _) = self.response.unwrap();
        let id = ordinal@;
        let rows = sample.element().0;
        let counts = sample.totals(actor);
        &&& self.response.is_some() && actor.id() == catalog && sample.instance_id() == catalog
        &&& rows.dom().contains(id)
        &&& rows[id].operation == Operation::Push(self.class(), request)
        &&& rows[id].slot == Some(self.slot())
        &&& rows[id].result.is_some() && rows[id].result.unwrap().0 == 1
        &&& id < rows[id].result.unwrap().1
        &&& counts.bounded() && counts.returned > 0
        &&& prior.is_some() ==> {
            &&& prior.unwrap() < id && rows.dom().contains(prior.unwrap())
            &&& rows[prior.unwrap()].result.is_none() && rows[prior.unwrap()].banked
            &&& rows[prior.unwrap()].slot == held
            &&& counts.published >= balance && counts.unfinished > 0
        }
    }

    pub closed spec fn pending_slot(self, prior: nat) -> Option<u32> {
        self.response.unwrap().2.element().0[prior].slot
    }

    pub proof fn overlap(self, catalog: InstanceId, request: nat, prior: nat, held: Option<u32>, balance: int)
        requires self.witnessed(catalog, request, Some(prior), held, balance),
        ensures ({
            let (id, clock, counts) = self.counts();
            &&& prior < id < clock
            &&& self.pending_slot(prior) == held
            &&& counts.bounded() && counts.returned > 0 && counts.unfinished > 0
            &&& counts.published >= balance
        }),
    {}

    pub closed spec fn pool_id(self) -> InstanceId { self.instance.id() }

    pub closed spec fn stamp(self) -> nat { self.record.element().0 }

    pub closed spec fn slot(self) -> u32 { self.record.element().1 as u32 }

    pub closed spec fn class(self) -> usize { self.record.element().2 as usize }

    pub closed spec fn value(self) -> u64 { self.record.element().3 }

    pub closed spec fn valid(self) -> bool {
        &&& self.record.instance_id() == self.instance.id()
        &&& self.record.element().1 < self.instance.capacity()
        &&& self.record.element().2 < self.instance.classes()
    }

    /// Duplicates a persistent publication witness.
    pub proof fn duplicate(tracked &self) -> (tracked copy: Self)
        ensures copy == *self,
    {
        let tracked response = if self.response.is_some() {
            let tracked observed = self.response.tracked_borrow();
            Some((observed.0.clone(), observed.1, observed.2.clone(), observed.3.clone()))
        } else { None };
        Self { progress: self.progress, response, instance: self.instance.clone(), record: self.record.clone() }
    }

    /// Two publication witnesses on the same pool with equal stamps agree on slot, class, and value.
    pub proof fn same_stamp_implies_same(tracked &self, tracked other: &Self)
        requires
            self.valid(), other.valid(),
            self.pool_id() == other.pool_id(),
            self.stamp() == other.stamp(),
        ensures
            self.slot() == other.slot(),
            self.class() == other.class(),
            self.value() == other.value(),
    {
        self.instance.agree_record(self.record.element(), other.record.element(), &self.record, &other.record);
    }
}

/// Linear withdrawal witness handed out once per popped or drained entry.
pub tracked struct WithdrawnEntry {
    tracked instance: value_history::Instance,
    tracked ticket: value_history::withdrawn,
    tracked record: value_history::records,
}

impl WithdrawnEntry {
    pub closed spec fn pool_id(self) -> InstanceId { self.instance.id() }

    pub closed spec fn stamp(self) -> nat { self.ticket.element() }

    pub closed spec fn slot(self) -> u32 { self.record.element().1 as u32 }

    pub closed spec fn class(self) -> usize { self.record.element().2 as usize }

    pub closed spec fn value(self) -> u64 { self.record.element().3 }

    pub closed spec fn valid(self) -> bool {
        &&& self.ticket.instance_id() == self.instance.id()
        &&& self.record.instance_id() == self.instance.id()
        &&& self.record.element().0 == self.ticket.element()
        &&& self.record.element().1 < self.instance.capacity()
        &&& self.record.element().2 < self.instance.classes()
    }

    /// Any two live withdrawal witnesses from the same pool carry distinct stamps.
    pub proof fn distinct_from(tracked &mut self, tracked other: &Self)
        requires
            old(self).valid(), other.valid(),
            old(self).pool_id() == other.pool_id(),
        ensures
            *final(self) == *old(self),
            final(self).stamp() != other.stamp(),
    {
        self.ticket.unique(&other.ticket);
    }

    /// A withdrawal witness with the same stamp as a publication agrees on slot, class, and value.
    pub proof fn agrees_with_publication(tracked &self, tracked pub_rec: &ValuePublication)
        requires
            self.valid(), pub_rec.valid(),
            self.pool_id() == pub_rec.pool_id(),
            self.stamp() == pub_rec.stamp(),
        ensures
            self.slot() == pub_rec.slot(),
            self.class() == pub_rec.class(),
            self.value() == pub_rec.value(),
    {
        self.instance.agree_record(self.record.element(), pub_rec.record.element(), &self.record, &pub_rec.record);
    }

    /// Extracts the underlying persistent publication witness for this withdrawn entry.
    pub proof fn publication(tracked &self) -> (tracked pub_rec: ValuePublication)
        requires self.valid(),
        ensures
            pub_rec.valid(),
            pub_rec.pool_id() == self.pool_id(),
            pub_rec.stamp() == self.stamp(),
            pub_rec.slot() == self.slot(),
            pub_rec.class() == self.class(),
            pub_rec.value() == self.value(),
    {
        ValuePublication { progress: None, response: None, instance: self.instance.clone(), record: self.record.clone() }
    }
}

pub open spec fn drain_changes(
    before: Ledger, class: nat, length: nat, entries: Map<nat, WithdrawnEntry>,
) -> Ledger {
    |key: LedgerKey| before(key) - if key.0 != class { 0int } else {
        match key.1 {
            None => length as int,
            Some((slot, stamp, value)) => if entries.dom().contains(slot)
                && entries[slot].stamp() == stamp && entries[slot].value() == value { 1int } else { 0int },
        }
    }
}

proof fn empty_drain(before: Ledger, class: nat)
    ensures drain_changes(before, class, 0, Map::empty()) == before,
{
    assert(drain_changes(before, class, 0, Map::empty()) =~= before);
}

proof fn extend_drain(
    before: Ledger, slot: nat, entry: WithdrawnEntry,
    class: nat, length: nat, entries: Map<nat, WithdrawnEntry>,
)
    requires !entries.dom().contains(slot),
    ensures
        drain_changes(record_change(before, slot, entry.stamp(), class, entry.value(), -1),
            class, length, entries)
        == drain_changes(before, class, length + 1, entries.insert(slot, entry)),
{
    let head = record_change(before, slot, entry.stamp(), class, entry.value(), -1);
    assert(drain_changes(head, class, length, entries)
        =~= drain_changes(before, class, length + 1, entries.insert(slot, entry)));
}

/// Authority retained by the owner while workers hold linear access.
pub tracked struct SizeClassPoolGroup {
    tracked history: value_history::Instance,
    tracked token: value_history::group,
    tracked roster: RosterGroup,
}

impl SizeClassPoolGroup {
    pub closed spec fn vault_id(self) -> InstanceId { self.history.id() }

    pub closed spec fn roster_id(self) -> InstanceId { self.roster.id() }

    pub closed spec fn classes(self) -> nat { self.history.classes() }

    pub closed spec fn capacity(self) -> nat { self.history.capacity() }

    pub closed spec fn active(self) -> nat { self.token.value().0 }

    pub closed spec fn observation(self) -> OrderObservation { self.roster.observation() }

    pub closed spec fn balance(self) -> Ledger { self.token.value().1 }

    pub closed spec fn first_stamp(self) -> nat { self.token.value().2 }

    pub closed spec fn valid(self) -> bool {
        &&& self.token.instance_id() == self.vault_id()
        &&& self.roster.valid()
        &&& self.roster.head_count() == self.classes()
        &&& self.roster.active() == self.active()
        &&& forall|c: nat| c < self.classes() ==>
            self.roster.balance()(c) == #[trigger] self.balance()((c, None))
    }

    pub open spec fn same_pool(self, next: Self) -> bool {
        &&& next.valid()
        &&& next.vault_id() == self.vault_id()
        &&& next.roster_id() == self.roster_id()
        &&& next.classes() == self.classes()
        &&& next.capacity() == self.capacity()
    }

    /// Issue a distinct permission, initially with no publication or withdrawal.
    pub proof fn fork(tracked self) -> (tracked pair: (Self, SizeClassPoolAccess))
        requires self.valid(),
        ensures
            self.same_pool(pair.0), pair.0.active() == self.active() + 1,
            pair.0.balance() == self.balance(), pair.0.first_stamp() == self.first_stamp(),
            pair.1.valid(), pair.1.scoped(), !pair.1.private(),
            pair.1.vault_id() == self.vault_id(), pair.1.roster_id() == self.roster_id(),
            pair.1.classes() == self.classes(), pair.1.capacity() == self.capacity(),
            pair.1.participant() == self.active(),
            pair.0.observation() == self.observation(),
            pair.1.observation() == self.observation().fork(), pair.1.predecessor().is_none(),
            forall|key: LedgerKey| #[trigger] pair.1.changes()(key) == 0,
    {
        let tracked Self { history, token, roster } = self;
        let tracked (roster, participant) = roster.fork();
        let tracked (Tracked(token), Tracked(worker)) =
            history.fork_scope(token.value().0, token.value().1, token.value().2, token);
        let tracked access = SizeClassPoolAccess {
            waiting: None,
            history: history.clone(), private: None, shared: None, worker: Some(worker), roster: participant,
        };
        let tracked next = Self { history, token, roster };
        assert forall|c: nat| c < next.classes() implies
            next.roster.balance()(c) == #[trigger] next.balance()((c, None)) by {
            assert(self.roster.balance()(c) == self.balance()((c, None)));
        }
        (next, access)
    }

    /// Join in reverse issuance order, including signed changes across different workers.
    pub proof fn join(tracked self, tracked participant: SizeClassPoolAccess) -> (tracked next: Self)
        requires
            self.valid(), participant.valid(), participant.scoped(),
            participant.vault_id() == self.vault_id(), participant.roster_id() == self.roster_id(),
            participant.participant() + 1 == self.active(), participant.classes() == self.classes(),
        ensures
            self.same_pool(next), next.active() + 1 == self.active(),
            next.balance() == add(self.balance(), participant.changes()),
            next.first_stamp() == self.first_stamp(),
            self.active() == 1 ==> replacements(self.first_stamp(), participant.changes(), next.balance()),
            next.observation() == self.observation().join(participant.observation()),
            self.observation().compatible(participant.observation()),
            forall|key: LedgerKey| #[trigger] next.balance()(key) == self.balance()(key) + participant.changes()(key),
    {
        let tracked Self { history, token, roster } = self;
        let tracked roster = roster.join(participant.roster);
        let tracked worker = participant.worker.tracked_unwrap();
        let tracked token = history.join_scope(worker.key(), token.value().1, worker.value(), token.value().2, token, worker);
        let tracked next = Self { history, token, roster };
        assert forall|c: nat| c < next.classes() implies
            next.roster.balance()(c) == #[trigger] next.balance()((c, None)) by {
            assert(self.roster.balance()(c) == self.balance()((c, None)));
            assert(participant.roster.changes()(c) == participant.changes()((c, None)));
        }
        next
    }

    /// Recover the exact live map after every outstanding permission has returned.
    pub proof fn finish(tracked self) -> (tracked access: SizeClassPoolAccess)
        requires self.valid(), self.active() == 0,
        ensures
            access.valid(), access.private(), !access.scoped(),
            access.vault_id() == self.vault_id(), access.roster_id() == self.roster_id(),
            access.classes() == self.classes(), access.capacity() == self.capacity(),
            matches_ledger(access.live_entries(), self.balance()),
            self.observation().revision == self.observation().edits,
            self.observation().checked == self.observation().revision,
            forall|class: nat| #[trigger] access.order(class) == self.observation().orders[class],
            forall|c: nat| c < self.classes() ==>
                #[trigger] access.class_count(c) == self.balance()((c, None)),
    {
        let tracked Self { history, token, roster } = self;
        let tracked counts = roster.finish();
        let tracked live = history.finish_scope(token.value().1, token.value().2, token);
        assert forall|c: nat| c < self.classes() implies
            counts.count(c) == #[trigger] class_slots_of(live.value(), c).len()
            && self.balance()((c, None)) == class_slots_of(live.value(), c).len() by {
            assert(tally(live.value(), (c, None)) == self.balance()((c, None)));
        }
        SizeClassPoolAccess { waiting: None, history, private: Some(live), shared: None, worker: None, roster: counts }
    }

    pub open spec fn accepts(self, i: nat, worker: SizeClassPoolAccess) -> bool {
        &&& worker.valid() && worker.scoped() && !worker.private()
        &&& worker.vault_id() == self.vault_id() && worker.roster_id() == self.roster_id()
        &&& worker.capacity() == self.capacity() && worker.classes() == self.classes()
        &&& worker.participant() == i
    }

    pub open spec fn all_workers(self, workers: Map<nat, SizeClassPoolAccess>) -> bool {
        &&& workers.dom() == Set::<nat>::range(0, self.active())
        &&& forall|i: nat| i < self.active() ==> self.accepts(i, #[trigger] workers[i])
    }

    /// Issue precisely n independent permissions for a new group.
    pub proof fn fork_many(tracked self, n: nat) -> (tracked issued: (Self, Map<nat, SizeClassPoolAccess>))
        requires self.valid(), self.active() == 0,
        ensures
            self.same_pool(issued.0), issued.0.active() == n, issued.0.balance() == self.balance(),
            issued.0.all_workers(issued.1), issued.0.observation() == self.observation(),
            forall|i: nat| i < n ==> #[trigger] issued.1[i].observation() == self.observation().fork(),
            forall|i: nat, key: LedgerKey| i < n ==> #[trigger] issued.1[i].changes()(key) == 0,
        decreases n,
    {
        if n == 0 {
            assert(Set::<nat>::range(0, 0) =~= Set::empty());
            return (self, Map::tracked_empty());
        }
        let last = (n - 1) as nat;
        let tracked (group, mut workers) = self.fork_many(last);
        let tracked (next, worker) = group.fork();
        let ghost before = workers;
        workers.tracked_insert(last, worker);
        assert(workers.dom() =~= Set::<nat>::range(0, n));
        assert forall|i: nat| i < n implies next.accepts(i, #[trigger] workers[i]) by {
            if i != last {
                assert(group.accepts(i, before[i]));
            }
        }
        (next, workers)
    }

    /// Contributions are measured from the values held when this group started.
    pub open spec fn outstanding(self, workers: Map<nat, SizeClassPoolAccess>, key: LedgerKey) -> int {
        let deltas = Map::new(workers.dom(), |i: nat| workers[i].changes());
        self.balance()(key) + total(deltas, self.active(), key)
    }

    /// The latest observed revision authenticates all classes once every
    /// participant has returned its own contribution to the edit count.
    pub open spec fn collect(
        known: OrderObservation, workers: Map<nat, SizeClassPoolAccess>, n: nat,
    ) -> OrderObservation
        decreases n,
    {
        if n == 0 { known } else {
            let last = (n - 1) as nat;
            Self::collect(known.join(workers[last].observation()), workers.remove(last), last)
        }
    }

    pub proof fn collect_unchanged(
        known: OrderObservation, workers: Map<nat, SizeClassPoolAccess>, n: nat,
    )
        requires
            forall|i: nat| i < n ==> known.join(#[trigger] workers[i].observation()) == known,
        ensures Self::collect(known, workers, n) == known,
        decreases n,
    {
        if n > 0 {
            let last = (n - 1) as nat;
            assert(known.join(workers[last].observation()) == known);
            Self::collect_unchanged(known, workers.remove(last), last);
        }
    }

    pub proof fn join_all(tracked self, tracked mut workers: Map<nat, SizeClassPoolAccess>)
        -> (tracked access: SizeClassPoolAccess)
        requires self.valid(), self.all_workers(workers),
        ensures
            access.valid(), access.private(), !access.scoped(),
            access.vault_id() == self.vault_id(), access.roster_id() == self.roster_id(),
            access.classes() == self.classes(), access.capacity() == self.capacity(),
            ({
                let known = Self::collect(self.observation(), workers, self.active());
                &&& known.revision == known.edits
                &&& known.checked == known.revision
                &&& forall|class: nat| #[trigger] access.order(class) == known.orders[class]
            }),
            forall|key: LedgerKey| #[trigger] tally(access.live_entries(), key) == self.outstanding(workers, key),
            forall|key: LedgerKey| (forall|i: nat| i < self.active() ==>
                #[trigger] workers[i].changes()(key) == 0)
                ==> #[trigger] tally(access.live_entries(), key) == self.balance()(key),
        decreases self.active(),
    {
        if self.active() == 0 {
            return self.finish();
        }
        let last = (self.active() - 1) as nat;
        let ghost before = workers;
        let tracked worker = workers.tracked_remove(last);
        let tracked next = self.join(worker);
        assert(workers.dom() =~= Set::<nat>::range(0, last));
        assert forall|i: nat| i < last implies next.accepts(i, #[trigger] workers[i]) by {
            assert(self.accepts(i, before[i]));
        }
        assert forall|key: LedgerKey| #[trigger] self.outstanding(before, key) == next.outstanding(workers, key) by {
            let all = Map::new(before.dom(), |i: nat| before[i].changes());
            let rest = Map::new(workers.dom(), |i: nat| workers[i].changes());
            total_prefix(all, rest, last, key);
            assert(all[last](key) == worker.changes()(key));
        }
        let tracked access = next.join_all(workers);
        assert forall|key: LedgerKey| (forall|i: nat| i < self.active() ==>
            #[trigger] before[i].changes()(key) == 0)
            implies #[trigger] tally(access.live_entries(), key) == self.balance()(key) by {
            assert(before[last].changes()(key) == 0);
            assert forall|i: nat| i < last implies #[trigger] workers[i].changes()(key) == 0 by {
                assert(before[i].changes()(key) == 0);
            }
        }
        access
    }
}

/// Private-to-shared access permission for `SizeClassPool`.
pub tracked struct SizeClassPoolAccess {
    tracked waiting: Option<InvocationRight>,
    tracked history: value_history::Instance,
    tracked private: Option<value_history::private_live>,
    tracked shared: Option<value_history::shared_mode>,
    tracked worker: Option<value_history::workers>,
    tracked roster: RosterAccess,
}

impl SizeClassPoolAccess {
    pub closed spec fn pending(self) -> Option<InvocationRight> { self.waiting }

    pub(in crate::pool::size_class_pool) proof fn same_predecessor(self, other: Self)
        requires self.pending() == other.pending(),
        ensures self.predecessor() == other.predecessor(), self.held_slot() == other.held_slot(),
    {}

    pub closed spec fn held_slot(self) -> Option<u32> {
        if self.waiting.is_some() { self.waiting.unwrap().value().slot } else { None }
    }

    pub closed spec fn predecessor(self) -> Option<nat> {
        if self.waiting.is_some() { Some(self.waiting.unwrap().key()) } else { None }
    }

    proof fn same_worker_after_pause(self, other: Self)
        requires
            self.valid(), self.scoped(), self.roster == other.roster,
            self.private == other.private, self.worker == other.worker,
            self.history == other.history, self.shared == other.shared,
            other.vault_valid(),
        ensures self.same_pool(other),
    {
        assert forall|c: nat| c < other.classes() implies
            other.roster.changes()(c) == #[trigger] other.changes()((c, None)) by {
            assert(self.roster.changes()(c) == self.changes()((c, None)));
        }
        assert(other.valid());
    }

    /// Hold an already authorized push while a different scoped worker
    /// proceeds. The pending caller retains its actual claimed slot.
    pub(in crate::pool::size_class_pool) proof fn pause(
        tracked &mut self, tracked active: InvocationRight,
    )
        requires
            old(self).valid(), old(self).scoped(), old(self).predecessor().is_none(),
            active.instance_id() == old(self).roster_id(), active.value().result.is_none(),
            active.value().banked,
        ensures
            old(self).same_pool(*final(self)), final(self).changes() == old(self).changes(),
            final(self).observation() == old(self).observation(),
            final(self).pending() == Some(active), final(self).predecessor() == Some(active.key()),
            final(self).held_slot() == active.value().slot,
    {
        self.waiting = Some(active);
        old(self).same_worker_after_pause(*self);
    }

    pub(in crate::pool::size_class_pool) proof fn resume(
        tracked &mut self,
    ) -> (tracked active: InvocationRight)
        requires old(self).valid(), old(self).pending().is_some(),
        ensures
            old(self).same_pool(*final(self)), final(self).changes() == old(self).changes(),
            final(self).observation() == old(self).observation(),
            final(self).pending().is_none(), active == old(self).pending().unwrap(),
    {
        let tracked mut held = None;
        tracked_swap(&mut held, &mut self.waiting);
        old(self).same_worker_after_pause(*self);
        held.tracked_unwrap()
    }

    pub(in crate::pool::size_class_pool) proof fn open_push(
        tracked &self, tracked catalog: &SlotActorCatalog, class: usize, request: nat,
    ) -> (tracked right: InvocationRight)
        requires self.valid(), self.roster_id() == catalog.id(),
        ensures right.instance_id() == catalog.id(),
            right.value() == Invocation::start(Operation::Push(class, request)),
            self.predecessor().is_some() ==> self.predecessor().unwrap() < right.key(),
    {
        let operation = Operation::Push(class, request);
        if self.waiting.is_some() {
            catalog.after_entry(operation, self.waiting.tracked_borrow())
        } else {
            catalog.public_call(operation)
        }
    }

    pub(in crate::pool::size_class_pool) proof fn record_response(
        tracked &self, tracked catalog: &SlotActorCatalog, request: nat, tracked done: InvocationRight,
        tracked publication: ValuePublication, tracked reading: CreditReading, event: CreditReceipt,
    ) -> (tracked posted: ValuePublication)
        requires
            self.valid(), self.roster_id() == catalog.id(), publication.valid(),
            reading.instance_id() == event.instance_id(), reading.element().responses > 0,
            reading.element().admissions.contains(event.element()), event.element().0 == request,
            publication.class() < self.classes(), done.instance_id() == catalog.id(),
            done.value().operation == Operation::Push(publication.class(), request),
            done.value().slot == Some(publication.slot()),
            done.value().result.is_some(), done.value().result.unwrap().0 == 1,
            done.key() < done.value().result.unwrap().1,
            self.predecessor().is_some() ==> self.predecessor().unwrap() < done.key(),
        ensures
            posted.valid(), posted.slot() == publication.slot(), posted.stamp() == publication.stamp(),
            posted.class() == publication.class(), posted.value() == publication.value(),
            posted.includes_decision(event), posted.decisions() == reading.element().totals(),
            posted.pool_id() == publication.pool_id(), posted.head() == publication.head(),
            posted.counts().0 == done.key(), posted.counts().1 == done.value().result.unwrap().1,
            posted.witnessed(self.roster_id(), request, self.predecessor(), self.held_slot(),
                self.changes()((publication.class() as nat, None))),
    {
        let c = publication.class() as nat;
        let tracked sample = if self.waiting.is_some() {
            assert(self.scoped());
            assert(self.roster.changes()(c) == self.changes()((c, None)));
            self.roster.sample_worker(c, &done, self.waiting.tracked_borrow(), catalog)
        } else { done.snapshot(catalog) };
        let tracked ValuePublication { instance, record, .. } = publication;
        ValuePublication {
            progress: publication.progress,
            response: Some((catalog.clone(), Ghost(done.key()), sample, reading)),
            instance, record,
        }
    }

    /// A read under private access witnesses the occupied part of
    /// this class within the whole catalog's transfer counts.
    pub proof fn class_transfer_counts(
        tracked &self, class: nat,
    ) -> (counts: crate::pool::banked_lifo::dispatch::progress::TransferCounts)
        requires self.valid(), self.private(), class < self.classes(),
        ensures counts.bounded(), counts.withdrawn + self.class_count(class) <= counts.published,
    {
        self.roster.occupied(class)
    }

    pub closed spec fn has_worker(self) -> bool { self.worker.is_some() }

    pub open spec fn scoped(self) -> bool { !self.private() && self.has_worker() }

    pub closed spec fn participant(self) -> nat { self.worker.unwrap().key() }

    pub closed spec fn observation(self) -> OrderObservation { self.roster.observation() }

    /// Record a completed worker's observation for the next operation.
    /// This is optional, including when the workers run concurrently.
    pub proof fn follow(tracked &mut self, tracked other: &Self)
        requires
            old(self).valid(), old(self).scoped(), other.valid(), other.scoped(),
            old(self).roster_id() == other.roster_id(), old(self).participant() != other.participant(),
            old(self).observation().revision <= other.observation().revision,
        ensures
            old(self).same_pool(*final(self)), old(self).changes() == final(self).changes(),
            final(self).observation() == old(self).observation().after(other.observation()),
            final(self).predecessor() == old(self).predecessor(),
    {
        self.roster.follow(&other.roster);
        assert forall|c: nat| c < self.classes() implies
            self.roster.changes()(c) == #[trigger] self.changes()((c, None)) by {
            assert(old(self).roster.changes()(c) == old(self).changes()((c, None)));
        }
        assert(self.valid());
    }

    pub closed spec fn changes(self) -> Ledger { self.worker.unwrap().value() }

    pub open spec fn same_worker(self, next: Self) -> bool {
        &&& self.scoped() == next.scoped()
        &&& self.scoped() ==> self.participant() == next.participant()
    }

    pub open spec fn changed(
        self, next: Self, slot: nat, stamp: nat, class: nat, value: u64, amount: int,
    ) -> bool {
        &&& self.same_worker(next)
        &&& self.scoped() ==> next.changes() == record_change(self.changes(), slot, stamp, class, value, amount)
    }

    pub open spec fn drained(
        self, next: Self, class: nat, length: nat, entries: Map<nat, WithdrawnEntry>,
    ) -> bool {
        &&& self.same_worker(next)
        &&& self.scoped() ==> next.changes() == drain_changes(self.changes(), class, length, entries)
    }

    /// Suspend private use until the group has collected every issued permission.
    pub proof fn start_scope(tracked self) -> (tracked group: SizeClassPoolGroup)
        requires self.valid(), self.private(),
        ensures
            group.valid(), group.active() == 0,
            forall|slot: nat| #[trigger] self.live_entries().dom().contains(slot) ==> self.live_entries()[slot].0 < group.first_stamp(),
            group.observation().edits == 0, group.observation().revision == 0,
            forall|class: nat| #[trigger] group.observation().orders[class] == self.order(class),
            group.vault_id() == self.vault_id(), group.roster_id() == self.roster_id(),
            group.classes() == self.classes(), group.capacity() == self.capacity(),
            matches_ledger(self.live_entries(), group.balance()),
            group.balance() == (|key: LedgerKey| tally(self.live_entries(), key)),
            self.live_entries().dom().is_empty() ==> forall|key: LedgerKey| #[trigger] group.balance()(key) == 0,
    {
        let tracked Self { history, private, roster, .. } = self;
        let tracked live = private.tracked_unwrap();
        let tracked (_, Tracked(token)) = history.start_scope(live.value(), live);
        if live.value().dom().is_empty() {
            assert forall|key: LedgerKey| #[trigger] tally(live.value(), key) == 0 by {
                assert(class_slots_of(live.value(), key.0) =~= Set::empty());
            }
        }
        let tracked roster = RosterGroup::start(roster);
        SizeClassPoolGroup { history, token, roster }
    }

    pub closed spec fn vault_id(self) -> InstanceId { self.history.id() }

    pub closed spec fn roster_id(self) -> InstanceId { self.roster.id() }

    pub closed spec fn capacity(self) -> nat { self.history.capacity() }

    pub closed spec fn classes(self) -> nat { self.history.classes() }

    pub closed spec fn private(self) -> bool { self.private.is_some() }

    pub closed spec fn live_entries(self) -> Map<nat, (nat, nat, u64)>
        recommends self.private(),
    {
        self.private.unwrap().value()
    }

    pub open spec fn class_slots(self, class: nat) -> Set<nat>
        recommends self.private(),
    {
        class_slots_of(self.live_entries(), class)
    }

    pub open spec fn class_count(self, class: nat) -> nat
        recommends self.private(),
    {
        self.class_slots(class).len()
    }

    pub open spec fn total_live(self) -> nat
        recommends self.private(),
    {
        self.live_entries().dom().len()
    }

    pub(in crate::pool::size_class_pool) closed spec fn vault_valid(self) -> bool {
        &&& self.waiting.is_some() ==> {
            let active = self.waiting.unwrap();
            &&& self.worker.is_some() && active.instance_id() == self.roster_id()
            &&& active.value().result.is_none() && active.value().banked
        }
        &&& self.private.is_some() == (self.shared.is_none() && self.worker.is_none())
        &&& self.worker.is_some() ==> self.shared.is_none() && self.worker.unwrap().instance_id() == self.vault_id()
        &&& self.roster.head_count() == self.history.classes()
        &&& self.private.is_some() ==> {
            let token = self.private.unwrap();
            let live = token.value();
            &&& token.instance_id() == self.history.id()
            &&& forall|slot: nat| #[trigger] live.dom().contains(slot) ==>
                slot < self.history.capacity() && live[slot].1 < self.history.classes()
        }
        &&& self.shared.is_some() ==> {
            &&& self.shared.unwrap().instance_id() == self.history.id()
            &&& self.shared.unwrap().key() == ()
        }
    }

    pub closed spec fn valid(self) -> bool {
        &&& self.vault_valid()
        &&& self.roster.valid()
        &&& self.roster.scoped() == self.scoped()
        &&& self.scoped() ==> {
            &&& self.roster.participant() == self.participant()
            &&& forall|c: nat| c < self.classes() ==>
                self.roster.changes()(c) == #[trigger] self.changes()((c, None))
        }
        &&& self.roster.private() == self.private.is_some()
        &&& self.roster.head_count() == self.history.classes()
        &&& self.private.is_some() ==> {
            let live = self.private.unwrap().value();
            forall|c: nat| c < self.history.classes() ==>
                self.roster.count(c) == #[trigger] class_slots_of(live, c).len()
        }
    }

    pub open spec fn starts(
        self, vault_id: InstanceId, roster_id: InstanceId, capacity: nat, classes: nat,
    ) -> bool {
        &&& self.valid()
        &&& self.private()
        &&& self.vault_id() == vault_id
        &&& self.roster_id() == roster_id
        &&& self.capacity() == capacity
        &&& self.classes() == classes
        &&& self.live_entries() == Map::<nat, (nat, nat, u64)>::empty()
    }

    pub open spec fn same_pool(self, other: Self) -> bool {
        &&& other.valid()
        &&& other.vault_id() == self.vault_id()
        &&& other.roster_id() == self.roster_id()
        &&& other.capacity() == self.capacity()
        &&& other.classes() == self.classes()
        &&& other.private() == self.private()
        &&& self.same_worker(other)
    }

    pub closed spec fn order(self, class: nat) -> Seq<u32> {
        self.roster.order(class)
    }


    pub open spec fn ordered(self, class: nat) -> bool {
        let order = self.order(class);
        &&& order.len() == self.class_count(class)
        &&& order.no_duplicates()
        &&& forall|slot: nat| #[trigger] self.class_slots(class).contains(slot)
            <==> slot < EMPTY_INDEX && order.contains(slot as u32)
    }

    pub open spec fn ordered_push(self, next: Self, class: nat, slot: u32) -> bool {
        &&& self.scoped() ==> self.observation().installed(next.observation(), class, slot, self.participant())
        &&& self.private() ==> {
            &&& self.ordered(class) && next.ordered(class)
            &&& next.order(class) == seq![slot] + self.order(class)
            &&& forall|c: nat| c != class ==> #[trigger] next.order(c) == self.order(c)
        }
    }

    pub open spec fn ordered_pop(self, next: Self, class: nat, slot: u32) -> bool {
        &&& self.scoped() ==> self.observation().withdrawn(next.observation(), class, 1, self.participant())
        &&& self.private() ==> {
            &&& self.ordered(class) && next.ordered(class)
            &&& self.order(class) == seq![slot] + next.order(class)
            &&& forall|c: nat| c != class ==> #[trigger] next.order(c) == self.order(c)
        }
    }

    pub(in crate::pool::size_class_pool) proof fn push_order(
        self, next: Self, class: nat, slot: u32, stamp: nat, value: u64,
    )
        requires
            self.after_push(next, slot as nat, stamp, class, value),
            self.private() ==> self.ordered(class) && next.ordered(class),
            self.roster_state().advanced(next.roster_state(), class, 1int),
            self.roster_state().installed(next.roster_state(), class, slot),
        ensures self.ordered_push(next, class, slot),
    {
        if self.private() {
            assert(next.class_slots(class).contains(slot as nat));
            assert(!self.class_slots(class).contains(slot as nat));
            let prior = self.order(class);
            let order = next.order(class);
            assert(order.contains(slot));
            let i = choose|i: int| 0 <= i < order.len() && order[i] == slot;
            if i > 0 {
                assert(prior[i - 1] == slot);
                assert(prior.contains(slot));
            }
            assert(order =~= seq![slot] + prior);
        }
    }

    pub(in crate::pool::size_class_pool) proof fn pop_order(
        self, next: Self, class: nat, slot: u32, stamp: nat, value: u64,
    )
        requires
            self.after_pop(next, slot as nat, stamp, class, value),
            self.private() ==> self.ordered(class) && next.ordered(class),
            self.roster_state().advanced(next.roster_state(), class, -1int),
        ensures self.ordered_pop(next, class, slot),
    {
        if self.private() {
            assert(self.class_slots(class).contains(slot as nat));
            assert(!next.class_slots(class).contains(slot as nat));
            let order = self.order(class);
            let remaining = next.order(class);
            assert(order.contains(slot));
            let i = choose|i: int| 0 <= i < order.len() && order[i] == slot;
            if i > 0 {
                assert(remaining[i - 1] == slot);
                assert(remaining.contains(slot));
            }
            assert(order =~= seq![slot] + remaining);
        }
    }

    pub open spec fn after_push(
        self, next: Self, slot: nat, stamp: nat, class: nat, value: u64,
    ) -> bool {
        &&& self.changed(next, slot, stamp, class, value, 1)
        &&& self.same_pool(next)
        &&& self.private() ==> {
            &&& !self.live_entries().dom().contains(slot)
            &&& next.live_entries() == self.live_entries().insert(slot, (stamp, class, value))
        }
    }

    pub open spec fn after_empty(self, next: Self, class: nat) -> bool {
        &&& self.same_pool(next)
        &&& self.pending() == next.pending()
        &&& self.predecessor() == next.predecessor()
        &&& self.held_slot() == next.held_slot()
        &&& !self.scoped() ==> self == next
        &&& self.scoped() ==> {
            &&& self.changes() == next.changes()
            &&& self.observation().observed_empty(next.observation(), class)
        }
    }

    pub open spec fn after_pop(
        self, next: Self, slot: nat, stamp: nat, class: nat, value: u64,
    ) -> bool {
        &&& self.changed(next, slot, stamp, class, value, -1)
        &&& self.same_pool(next)
        &&& self.private() ==> {
            &&& self.live_entries().dom().contains(slot)
            &&& self.live_entries()[slot] == (stamp, class, value)
            &&& next.live_entries() == self.live_entries().remove(slot)
        }
    }

    pub open spec fn after_drain(
        self, next: Self, class: nat, order: Seq<u32>, entries: Map<nat, WithdrawnEntry>,
    ) -> bool {
        &&& self.drained(next, class, order.len(), entries)
        &&& order.len() == 0 ==> self.after_empty(next, class)
        &&& self.scoped() && order.len() > 0 ==> {
            &&& self.observation().withdrawn(next.observation(), class, order.len(), self.participant())
            &&& next.observation().prior[class] == order
            &&& next.observation().orders[class].len() == 0
        }
        &&& self.same_pool(next)
        &&& self.private() ==> {
            &&& order == self.order(class)
            &&& next.order(class).len() == 0
            &&& forall|c: nat| c != class ==> #[trigger] next.order(c) == self.order(c)
            &&& order.len() == self.class_count(class)
            &&& forall|k: int| 0 <= k < order.len() ==> {
                let slot = (#[trigger] order[k]) as nat;
                let e = entries[slot];
                &&& self.live_entries().dom().contains(slot)
                &&& self.live_entries()[slot] == (e.stamp(), class, e.value())
            }
            &&& next.live_entries() == self.live_entries().remove_keys(self.class_slots(class))
            &&& next.class_slots(class).is_empty()
            &&& forall|slot: nat| #[trigger] self.live_entries().dom().contains(slot)
                && self.live_entries()[slot].1 != class ==>
                next.live_entries().dom().contains(slot)
                    && next.live_entries()[slot] == self.live_entries()[slot]
        }
    }

    pub(in crate::pool::size_class_pool) closed spec fn roster_state(self) -> RosterAccess {
        self.roster
    }

    /// Permanently transitions from private mode into shared mode and splits into two handles.
    pub proof fn share(tracked self) -> (tracked pair: (Self, Self))
        requires self.valid(), !self.scoped(),
        ensures
            pair.0.valid(), pair.1.valid(),
            !pair.0.private(), !pair.1.private(), !pair.0.scoped(), !pair.1.scoped(),
            pair.0.vault_id() == self.vault_id(), pair.1.vault_id() == self.vault_id(),
            pair.0.roster_id() == self.roster_id(), pair.1.roster_id() == self.roster_id(),
            pair.0.capacity() == self.capacity(), pair.1.capacity() == self.capacity(),
            pair.0.classes() == self.classes(), pair.1.classes() == self.classes(),
    {
        let tracked Self { history, private, shared, roster, .. } = self;
        let tracked shared_tok = if private.is_some() {
            let tracked known = private.tracked_unwrap();
            history.publish(known.value(), known)
        } else {
            shared.tracked_unwrap()
        };
        let tracked (left_roster, right_roster) = roster.share();
        let tracked right = Self {
            waiting: None,
            history: history.clone(),
            private: None,
            worker: None,
            shared: Some(shared_tok.clone()),
            roster: right_roster,
        };
        let tracked left = Self {
            waiting: None,
            history,
            private: None,
            worker: None,
            shared: Some(shared_tok),
            roster: left_roster,
        };
        (left, right)
    }

    /// Clones a shared access handle.
    pub proof fn clone_shared(tracked &self) -> (tracked peer: Self)
        requires self.valid(), !self.private(), !self.scoped(),
        ensures peer == *self,
    {
        let tracked right = self.shared.tracked_borrow().clone();
        let tracked roster = self.roster.clone_shared();
        Self { waiting: None, history: self.history.clone(), private: None, shared: Some(right), worker: None, roster }
    }

    /// A private access handle cannot coexist with a shared access handle for the same pool.
    pub proof fn excludes_shared(tracked &self, tracked other: &Self)
        requires
            self.valid(), other.valid(),
            self.vault_id() == other.vault_id(),
            self.private(), !other.private(),
        ensures false,
    {
        let tracked p = self.private.tracked_borrow();
        if other.scoped() {
            let tracked worker = other.worker.tracked_borrow();
            self.history.incompatible_worker(p.value(), worker.key(), worker.value(), p, worker);
        } else {
            self.history.incompatible(p.value(), p, other.shared.tracked_borrow());
        }
    }

    /// In private mode, a class has count 0 iff no live entries belong to it.
    pub proof fn class_count_zero_iff_empty(self, class: nat)
        requires self.valid(), self.private(), class < self.classes(),
        ensures self.class_count(class) == 0 <==> self.class_slots(class).is_empty(),
    {}

    /// In private mode, the total number of live entries never exceeds pool capacity.
    pub proof fn live_bound(self)
        requires self.valid(), self.private(),
        ensures self.total_live() <= self.capacity(),
    {
        let dom = self.live_entries().dom();
        let all = Set::<nat>::range(0, self.capacity());
        vstd::set_lib::range_set_properties(0, self.capacity());
        assert(dom.subset_of(all)) by {
            assert forall|slot: nat| #[trigger] dom.contains(slot) implies all.contains(slot) by {
                assert(slot < self.capacity());
            };
        };
        subset_len_le(dom, all);
    }

    /// In private mode, if `slot` is the sole live entry in `class`, `class_count(class) == 1`.
    pub proof fn unique_class_entry(self, class: nat, slot: nat)
        requires
            self.valid(), self.private(), class < self.classes(),
            self.live_entries().dom().contains(slot),
            self.live_entries()[slot].1 == class,
            forall|other: nat| #[trigger] self.live_entries().dom().contains(other)
                && self.live_entries()[other].1 == class ==> other == slot,
        ensures
            self.class_slots(class) =~= Set::empty().insert(slot),
            self.class_count(class) == 1,
    {
        assert(self.class_slots(class) =~= Set::empty().insert(slot));
    }

    pub(in crate::pool::size_class_pool) closed spec fn same_vault_parts(self, other: Self) -> bool {
        &&& self.waiting == other.waiting
        &&& self.history == other.history
        &&& self.private == other.private
        &&& self.shared == other.shared
        &&& self.worker == other.worker
    }

    pub(in crate::pool::size_class_pool) proof fn same_vault_parts_trans(a: Self, b: Self, c: Self)
        requires a.same_vault_parts(b), b.same_vault_parts(c),
        ensures a.same_vault_parts(c),
    {}

    pub(in crate::pool::size_class_pool) proof fn take_roster(tracked &mut self) -> (tracked out: RosterAccess)
        requires old(self).valid(),
        ensures
            out == old(self).roster_state(),
            out.scoped() == old(self).scoped(),
            out.valid(),
            out.id() == old(self).roster_id(),
            out.private() == old(self).private(),
            out.head_count() == old(self).classes(),
            final(self).same_vault_parts(*old(self)), final(self).pending() == old(self).pending(),
            old(self).same_worker(*final(self)), final(self).changes() == old(self).changes(),
            final(self).vault_valid(),
            final(self).vault_id() == old(self).vault_id(),
            final(self).roster_id() == old(self).roster_id(),
            final(self).capacity() == old(self).capacity(),
            final(self).classes() == old(self).classes(),
            final(self).private() == old(self).private(),
            old(self).private() ==> {
                &&& final(self).live_entries() == old(self).live_entries()
                &&& forall|c: nat| c < old(self).classes() ==>
                    out.count(c) == #[trigger] class_slots_of(old(self).live_entries(), c).len()
            },
    {
        self.roster.take_out()
    }

    pub(in crate::pool::size_class_pool) proof fn put_roster(tracked &mut self, tracked roster: RosterAccess)
        requires
            old(self).vault_valid(),
            roster.valid(),
            roster.id() == old(self).roster_id(),
            roster.head_count() == old(self).classes(),
            roster.private() == old(self).private(),
        ensures
            final(self).same_vault_parts(*old(self)), final(self).pending() == old(self).pending(),
            old(self).same_worker(*final(self)), final(self).changes() == old(self).changes(),
            final(self).vault_valid(),
            final(self).roster_state() == roster,
            final(self).observation() == roster.observation(),
            final(self).vault_id() == old(self).vault_id(),
            final(self).roster_id() == old(self).roster_id(),
            final(self).capacity() == old(self).capacity(),
            final(self).classes() == old(self).classes(),
            final(self).private() == old(self).private(),
            old(self).private() ==> final(self).live_entries() == old(self).live_entries(),
    {
        self.roster.put_back(roster);
    }

    pub(in crate::pool::size_class_pool) proof fn eq_from_parts(self, other: Self)
        requires
            self.same_vault_parts(other),
            self.roster_state() == other.roster_state(),
        ensures self == other,
    {}

    pub(in crate::pool::size_class_pool) proof fn rebalance_after_push(
        before: Self, after: Self, slot: nat, stamp: nat, class: nat, value: u64,
    )
        requires
            before.valid(),
            after.vault_valid(),
            after.vault_id() == before.vault_id(),
            after.roster_id() == before.roster_id(),
            after.capacity() == before.capacity(),
            after.classes() == before.classes(),
            before.changed(after, slot, stamp, class, value, 1),
            after.private() == before.private(),
            slot < before.capacity(),
            class < before.classes(),
            before.roster_state().advanced(
                after.roster_state(), class, 1int,
            ),
            before.private() ==> {
                &&& !before.live_entries().dom().contains(slot)
                &&& after.live_entries() == before.live_entries().insert(slot, (stamp, class, value))
            },
        ensures
            after.valid(),
            before.after_push(after, slot, stamp, class, value),
    {
        if before.private() {
            let old_live = before.live_entries();
            let new_live = after.live_entries();
            assert forall|c: nat| c < after.classes() implies
                after.roster_state().count(c) == #[trigger] class_slots_of(new_live, c).len()
            by {
                if c == class {
                    assert(!class_slots_of(old_live, c).contains(slot));
                    assert(class_slots_of(new_live, c) =~= class_slots_of(old_live, c).insert(slot));
                } else {
                    assert(class_slots_of(new_live, c) =~= class_slots_of(old_live, c));
                }
            };
        }
    }

    pub(in crate::pool::size_class_pool) proof fn empty_order(self, next: Self, class: nat)
        requires
            self.valid(), next.same_vault_parts(self),
            self.roster_state().after_empty(next.roster_state(), class),
        ensures self.after_empty(next, class),
    {
        if self.scoped() {
            assert forall|c: nat| c < next.classes() implies
                next.roster.changes()(c) == #[trigger] next.changes()((c, None)) by {
                assert(self.roster.changes()(c) == self.changes()((c, None)));
            }
        } else {
            next.eq_from_parts(self);
        }
    }

    pub(in crate::pool::size_class_pool) proof fn rebalance_after_pop(
        before: Self, after: Self, slot: nat, stamp: nat, class: nat, value: u64,
    )
        requires
            before.valid(),
            after.vault_valid(),
            after.vault_id() == before.vault_id(),
            after.roster_id() == before.roster_id(),
            after.capacity() == before.capacity(),
            after.classes() == before.classes(),
            before.changed(after, slot, stamp, class, value, -1),
            after.private() == before.private(),
            class < before.classes(),
            before.private() ==> before.roster_state().count(class) > 0,
            before.roster_state().advanced(
                after.roster_state(), class, -1int,
            ),
            before.private() ==> {
                &&& before.live_entries().dom().contains(slot)
                &&& before.live_entries()[slot] == (stamp, class, value)
                &&& after.live_entries() == before.live_entries().remove(slot)
            },
        ensures
            after.valid(),
            before.after_pop(after, slot, stamp, class, value),
    {
        if before.private() {
            let old_live = before.live_entries();
            let new_live = after.live_entries();
            assert forall|c: nat| c < after.classes() implies
                after.roster_state().count(c) == #[trigger] class_slots_of(new_live, c).len()
            by {
                if c == class {
                    assert(class_slots_of(old_live, c).contains(slot));
                    assert(class_slots_of(new_live, c) =~= class_slots_of(old_live, c).remove(slot));
                } else {
                    assert(class_slots_of(new_live, c) =~= class_slots_of(old_live, c));
                }
            };
        }
    }

    pub(in crate::pool::size_class_pool) proof fn drain_empty(self, next: Self, class: nat)
        requires self.after_empty(next, class),
        ensures self.drained(next, class, 0, Map::empty()),
    {
        empty_drain(self.changes(), class);
    }

    pub(in crate::pool::size_class_pool) proof fn rebalance_after_drain(
        before: Self,
        after: Self,
        class: nat,
        order: Seq<u32>,
        dom: Set<nat>,
        entries: Map<nat, WithdrawnEntry>,
    )
        requires
            before.valid(),
            after.vault_valid(),
            after.vault_id() == before.vault_id(),
            after.roster_id() == before.roster_id(),
            after.capacity() == before.capacity(),
            after.classes() == before.classes(),
            before.drained(after, class, order.len(), entries),
            order.len() > 0,
            before.scoped() ==> after.roster_state().observation().prior[class] == order,
            after.private() == before.private(),
            class < before.classes(),
            order.no_duplicates(),
            forall|slot: nat| #[trigger] dom.contains(slot) <==> slot < EMPTY_INDEX && order.contains(slot as u32),
            forall|at: int| 0 <= at < order.len() ==> (#[trigger] order[at]) < EMPTY_INDEX,
            before.private() ==> before.roster_state().count(class) == order.len(),
            before.private() ==> before.roster_state().order(class) == order,
            before.roster_state().advanced(after.roster_state(), class, -(order.len() as int)),
            before.private() ==> {
                &&& forall|at: int| 0 <= at < order.len() ==> {
                    let slot = (#[trigger] order[at]) as nat;
                    let e = entries[slot];
                    &&& before.live_entries().dom().contains(slot)
                    &&& before.live_entries()[slot] == (e.stamp(), class, e.value())
                }
                &&& after.live_entries() == before.live_entries().remove_keys(dom)
            },
        ensures
            after.valid(),
            before.after_drain(after, class, order, entries),
    {
        if before.private() {
            let old_live = before.live_entries();
            let new_live = after.live_entries();
            let cls_slots = class_slots_of(old_live, class);
            seq_u32_to_nat_set_len(order, dom);
            assert(dom.subset_of(cls_slots)) by {
                assert forall|slot: nat| #[trigger] dom.contains(slot) implies cls_slots.contains(slot) by {
                    assert(slot < EMPTY_INDEX && order.contains(slot as u32));
                    let at = choose|at: int| 0 <= at < order.len() && order[at] == slot as u32;
                    assert(order[at] as nat == slot);
                    assert(old_live.dom().contains(slot));
                    assert(old_live[slot].1 == class);
                };
            };
            assert(dom.len() == cls_slots.len());
            subset_same_len_eq(dom, cls_slots);
            assert(new_live =~= old_live.remove_keys(cls_slots));
            assert(class_slots_of(new_live, class) =~= Set::empty());
            assert forall|c: nat| c < after.classes() implies
                after.roster_state().count(c) == #[trigger] class_slots_of(new_live, c).len()
            by {
                if c == class {
                    assert(class_slots_of(new_live, c).len() == 0);
                } else {
                    assert(class_slots_of(new_live, c) =~= class_slots_of(old_live, c)) by {
                        assert forall|slot: nat|
                            #[trigger] class_slots_of(new_live, c).contains(slot)
                            <==> class_slots_of(old_live, c).contains(slot)
                        by {
                            if class_slots_of(old_live, c).contains(slot) {
                                assert(!cls_slots.contains(slot));
                            }
                        };
                    };
                }
            };
        }
    }
}

pub(in crate::pool::size_class_pool) type VaultKey = (
    InstanceId,
    InstanceId,
    InstanceId,
    InstanceId,
    Seq<CellId>,
    nat,
);

pub(in crate::pool::size_class_pool) type VaultState = (
    (slot_attachment::Instance, slot_attachment::attached),
    (
        (value_history::Instance, (value_history::next_stamp, value_history::live)),
        (vault_storage::Instance, vault_storage::resident),
    ),
);

struct VaultPred;

impl InvariantPredicate<VaultKey, VaultState> for VaultPred {
    closed spec fn inv(key: VaultKey, state: VaultState) -> bool {
        let ((att_inst, attached), ((hist_inst, (next_stamp, live)), (store_inst, resident))) = state;
        &&& att_inst.id() == key.0
        &&& attached.instance_id() == key.0
        &&& hist_inst.id() == key.1
        &&& hist_inst.capacity() == key.4.len()
        &&& hist_inst.classes() == key.5
        &&& next_stamp.instance_id() == key.1
        &&& live.instance_id() == key.1
        &&& store_inst.id() == key.2
        &&& resident.instance_id() == key.2
        &&& attached.value().dom() == live.value().dom()
        &&& resident.value().dom() == live.value().dom()
        &&& forall|slot: nat| #[trigger] live.value().dom().contains(slot) ==> {
            let (stamp, class, val) = live.value()[slot];
            let (att_stamp, att_class, att_view) = attached.value()[slot];
            let published = resident.value()[slot];
            &&& slot < key.4.len()
            &&& class < key.5
            &&& att_stamp == stamp
            &&& att_class == class
            &&& att_view == published.view
            &&& ValueSlots::published_at(key.3, key.4, slot as u32, published)
            &&& published.lease.value_owner().value == val
        }
    }
}

type VaultInvariant = ObjectiveInvariant<VaultKey, VaultState, VaultPred>;

/// Proof-only vault holding published slot values while their links live inside `BankedLifo`.
pub(in crate::pool::size_class_pool) tracked struct ValueVault {
    tracked invariant: VaultInvariant,
}

impl SizeClassPoolAccess {
    proof fn order_covers_class(self, class: nat)
        requires
            self.valid(), self.private(), class < self.classes(),
            self.order(class).no_duplicates(),
            self.order(class).len() == self.class_count(class),
            forall|i: int| 0 <= i < self.order(class).len() ==> {
                let slot = (#[trigger] self.order(class)[i]) as nat;
                slot < EMPTY_INDEX && self.class_slots(class).contains(slot)
            },
        ensures self.ordered(class),
    {
        let source = self.order(class);
        let slots = Seq::new(source.len(), |i: int| source[i] as nat);
        assert forall|i: int, j: int| 0 <= i < slots.len() && 0 <= j < slots.len() && i != j implies
            #[trigger] slots[i] != #[trigger] slots[j] by {
            assert(source[i] != source[j]);
        }
        slots.unique_seq_to_set();
        assert forall|slot: nat| #[trigger] slots.to_set().contains(slot) implies
            self.class_slots(class).contains(slot) by {
            let i = choose|i: int| 0 <= i < slots.len() && slots[i] == slot;
            assert(source[i] as nat == slot);
        }
        subset_same_len_eq(slots.to_set(), self.class_slots(class));
        assert forall|slot: nat| #[trigger] self.class_slots(class).contains(slot)
            <==> slot < EMPTY_INDEX && source.contains(slot as u32) by {
            if self.class_slots(class).contains(slot) {
                let i = choose|i: int| 0 <= i < slots.len() && slots[i] == slot;
                assert(source[i] as nat == slot);
            } else if slot < EMPTY_INDEX && source.contains(slot as u32) {
                let i = choose|i: int| 0 <= i < source.len() && source[i] == slot as u32;
                assert(slots[i] == slot);
                assert(slots.contains(slot));
            }
        }
    }
}

impl ValueVault {
    pub(in crate::pool::size_class_pool) proof fn project_order(
        tracked &self, tracked head: &LifoHead, lifo: &BankedLifo, link_ns: int,
        tracked access: &SizeClassPoolAccess, tracked vault_credit: OpenInvariantCredit,
        tracked head_credit: OpenInvariantCredit,
    )
        requires
            head.uses(lifo, link_ns), lifo.attachment() == Some(self.attachment_id()),
            self.namespace() != head.cohort_namespace(),
            access.vault_id() == self.history_id(), access.roster_id() == lifo.slot_actor_id(),
            access.valid(), head.actor_ordinal() < access.classes(), access.capacity() <= EMPTY_INDEX,
        ensures access.private() ==> access.ordered(head.actor_ordinal()),
        opens_invariants [self.namespace(), head.cohort_namespace()]
    {
        if access.private() {
            let class = head.actor_ordinal();
            let order = access.order(class);
            open_atomic_invariant_in_proof!(vault_credit => self.invariant.inner() => state => {
                let tracked token = access.private.tracked_borrow();
                state.1.0.0.current_live(token.value(), &state.1.0.1.1, token);
                head.project_order(lifo, link_ns, &access.roster, &state.0.0, &state.0.1, head_credit);
                assert forall|i: int| 0 <= i < order.len() implies {
                    let slot = (#[trigger] order[i]) as nat;
                    slot < EMPTY_INDEX && access.class_slots(class).contains(slot)
                } by {
                    let slot = order[i] as nat;
                    assert(state.0.1.value().dom().contains(slot));
                    assert(state.1.0.1.1.value().dom().contains(slot));
                }
            });
            access.order_covers_class(class);
        }
    }


    pub(in crate::pool::size_class_pool) closed spec fn attachment_id(self) -> InstanceId {
        self.invariant.constant().0
    }

    pub(in crate::pool::size_class_pool) closed spec fn history_id(self) -> InstanceId {
        self.invariant.constant().1
    }

    pub(in crate::pool::size_class_pool) closed spec fn slots_id(self) -> InstanceId {
        self.invariant.constant().3
    }

    pub(in crate::pool::size_class_pool) closed spec fn value_locations(self) -> Seq<CellId> {
        self.invariant.constant().4
    }

    pub(in crate::pool::size_class_pool) closed spec fn classes(self) -> nat {
        self.invariant.constant().5
    }

    pub(in crate::pool::size_class_pool) closed spec fn namespace(self) -> int {
        self.invariant.namespace()
    }

    pub(in crate::pool::size_class_pool) open spec fn matches_slots(self, slots: &ValueSlots) -> bool {
        &&& self.slots_id() == slots.identity()
        &&& self.value_locations() == slots.value_locations()
    }

    pub(in crate::pool::size_class_pool) proof fn from_attachment(
        tracked att_inst: slot_attachment::Instance,
        tracked att_attached: slot_attachment::attached,
        slots_id: InstanceId,
        value_locs: Seq<CellId>,
        classes: nat,
        tracked roster: RosterAccess,
        namespace: int,
    ) -> (tracked out: (Self, SizeClassPoolAccess))
        requires
            att_attached.instance_id() == att_inst.id(),
            att_attached.value() == Map::<nat, (nat, nat, ThreadView)>::empty(),
            roster.valid(),
            roster.private(),
            roster.head_count() == classes,
            forall|c: nat| c < classes ==> #[trigger] roster.count(c) == 0,
        ensures
            out.0.attachment_id() == att_inst.id(),
            out.0.slots_id() == slots_id,
            out.0.value_locations() == value_locs,
            out.0.classes() == classes,
            out.0.namespace() == namespace,
            out.1.starts(out.0.history_id(), roster.id(), value_locs.len(), classes),
    {
        let tracked (Tracked(hist_inst), Tracked(next_stamp), Tracked(_recs), Tracked(live), Tracked(_withdrawn), Tracked(priv_live), Tracked(_shared), _, _) =
            value_history::Instance::initialize(value_locs.len(), classes);
        let tracked (Tracked(store_inst), Tracked(resident)) =
            vault_storage::Instance::initialize(Map::tracked_empty());
        let key: VaultKey = (att_inst.id(), hist_inst.id(), store_inst.id(), slots_id, value_locs, classes);
        let tracked invariant = VaultInvariant::new(
            key,
            ((att_inst, att_attached), ((hist_inst.clone(), (next_stamp, live)), (store_inst, resident))),
            namespace,
        );
        let tracked access = SizeClassPoolAccess {
            waiting: None,
            history: hist_inst,
            private: priv_live,
            shared: None,
            worker: None,
            roster,
        };
        assert forall|c: nat| c < classes implies
            access.roster.count(c) == #[trigger] class_slots_of(Map::<nat, (nat, nat, u64)>::empty(), c).len()
        by {
            assert(class_slots_of(Map::<nat, (nat, nat, u64)>::empty(), c) =~= Set::empty());
        };
        (Self { invariant }, access)
    }

    /// Deposits a newly written `PublishedValue` into the vault and mints its attachment ticket
    /// and persistent `ValuePublication`.
    pub(in crate::pool::size_class_pool) proof fn deposit(
        tracked &self,
        slot: u32,
        class: usize,
        value: u64,
        tracked mut published: PublishedValue,
        tracked access: &mut SizeClassPoolAccess,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked out: (SlotAttachment, ValuePublication))
        requires
            (slot as nat) < self.value_locations().len(),
            (class as nat) < self.classes(),
            ValueSlots::published_at(self.slots_id(), self.value_locations(), slot, published),
            published.lease.value_owner().value == value,
            old(access).vault_valid(),
            old(access).vault_id() == self.history_id(),
            old(access).capacity() == self.value_locations().len(),
            old(access).classes() == self.classes(),
        ensures
            out.0.instance_id() == self.attachment_id(),
            out.0.key() == slot as nat,
            out.0.value() == (out.1.stamp(), class as nat, published.view),
            out.1.valid(),
            out.1.pool_id() == self.history_id(),
            out.1.slot() == slot,
            out.1.class() == class,
            out.1.value() == value,
            old(access).changed(*final(access), slot as nat, out.1.stamp(), class as nat, value, 1),
            final(access).vault_valid(),
            final(access).vault_id() == old(access).vault_id(),
            final(access).roster_id() == old(access).roster_id(),
            final(access).capacity() == old(access).capacity(),
            final(access).classes() == old(access).classes(),
            final(access).private() == old(access).private(),
            final(access).pending() == old(access).pending(),
            final(access).roster_state() == old(access).roster_state(),
            old(access).private() ==> {
                &&& !old(access).live_entries().dom().contains(slot as nat)
                &&& final(access).live_entries() == old(access).live_entries().insert(
                    slot as nat, (out.1.stamp(), class as nat, value),
                )
            },
        opens_invariants [self.namespace()]
    {
        let tracked ticket;
        let tracked pub_rec;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked ((att_inst, mut attached), ((hist_inst, (mut next_stamp, mut live)), (store_inst, mut resident))) = state;
            if live.value().dom().contains(slot as nat) {
                let tracked existing = store_inst.withdraw_value(slot as nat, &mut resident);
                published.lease.word.point.disjoint(&existing.lease.word.point);
                assert(false);
            }
            let stamp = next_stamp.value();
            let tracked record = if access.private.is_some() {
                let tracked mut taken = None;
                tracked_swap(&mut taken, &mut access.private);
                let tracked priv_tok = taken.tracked_unwrap();
                let tracked (Tracked(rec), Tracked(updated_priv)) = hist_inst.deposit_private(
                    slot as nat, class as nat, value, priv_tok.value(), &mut next_stamp, &mut live, priv_tok,
                );
                access.private = Some(updated_priv);
                rec
            } else if access.worker.is_some() {
                let tracked mut taken = None;
                tracked_swap(&mut taken, &mut access.worker);
                let tracked worker = taken.tracked_unwrap();
                let tracked (Tracked(rec), Tracked(updated)) = hist_inst.deposit_scoped(
                    slot as nat, class as nat, value, worker.key(), worker.value(), &mut next_stamp, &mut live, worker,
                );
                access.worker = Some(updated);
                rec
            } else {
                hist_inst.deposit_shared(
                    slot as nat, class as nat, value, &mut next_stamp, &mut live, access.shared.tracked_borrow(),
                )
            };
            ticket = att_inst.attach(slot as nat, stamp, class as nat, published.view, &mut attached);
            store_inst.deposit_value(slot as nat, published, &mut resident, published);
            pub_rec = ValuePublication { progress: None, response: None, instance: hist_inst.clone(), record };
            state = ((att_inst, attached), ((hist_inst, (next_stamp, live)), (store_inst, resident)));
        });
        (ticket, pub_rec)
    }

    /// Withdraws one `PublishedValue` and mints its linear `WithdrawnEntry` using the slot's
    /// attachment ticket returned by `BankedLifo::pop`.
    pub(in crate::pool::size_class_pool) proof fn withdraw_one(
        tracked &self,
        slot: u32,
        class: usize,
        tracked ticket: SlotAttachment,
        tracked access: &mut SizeClassPoolAccess,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked out: (PublishedValue, WithdrawnEntry))
        requires
            (class as nat) < self.classes(),
            ticket.instance_id() == self.attachment_id(),
            ticket.key() == slot as nat,
            ticket.value().1 == class as nat,
            old(access).vault_valid(),
            old(access).vault_id() == self.history_id(),
        ensures
            (slot as nat) < self.value_locations().len(),
            ValueSlots::published_at(self.slots_id(), self.value_locations(), slot, out.0),
            out.0.view == ticket.value().2,
            out.0.lease.value_owner().value == out.1.value(),
            out.1.valid(),
            out.1.pool_id() == self.history_id(),
            out.1.stamp() == ticket.value().0,
            out.1.slot() == slot,
            out.1.class() == class,
            old(access).changed(*final(access), slot as nat, out.1.stamp(), class as nat, out.1.value(), -1),
            final(access).vault_valid(),
            final(access).vault_id() == old(access).vault_id(),
            final(access).roster_id() == old(access).roster_id(),
            final(access).capacity() == old(access).capacity(),
            final(access).classes() == old(access).classes(),
            final(access).private() == old(access).private(),
            final(access).roster_state() == old(access).roster_state(),
            old(access).private() ==> {
                &&& old(access).live_entries().dom().contains(slot as nat)
                &&& old(access).live_entries()[slot as nat] == (out.1.stamp(), class as nat, out.1.value())
                &&& final(access).live_entries() == old(access).live_entries().remove(slot as nat)
            },
        opens_invariants [self.namespace()]
    {
        let tracked published;
        let tracked entry;
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            let tracked ((att_inst, mut attached), ((hist_inst, (next_stamp, mut live)), (store_inst, mut resident))) = state;
            let (stamp, _att_class, att_view) = ticket.value();
            att_inst.detach(slot as nat, stamp, class as nat, att_view, &mut attached, ticket);
            assert(live.value().dom().contains(slot as nat));
            let val = live.value()[slot as nat].2;
            published = store_inst.withdraw_value(slot as nat, &mut resident);
            let tracked (rec_tok, w_tok) = if access.private.is_some() {
                let tracked mut taken = None;
                tracked_swap(&mut taken, &mut access.private);
                let tracked priv_tok = taken.tracked_unwrap();
                let tracked (Tracked(r), Tracked(w), Tracked(updated_priv)) = hist_inst.withdraw_private(
                    slot as nat, stamp, class as nat, val, priv_tok.value(), &mut live, priv_tok,
                );
                access.private = Some(updated_priv);
                (r, w)
            } else if access.worker.is_some() {
                let tracked mut taken = None;
                tracked_swap(&mut taken, &mut access.worker);
                let tracked worker = taken.tracked_unwrap();
                let tracked (Tracked(r), Tracked(w), Tracked(updated)) = hist_inst.withdraw_scoped(
                    slot as nat, stamp, class as nat, val, worker.key(), worker.value(), &mut live, worker,
                );
                access.worker = Some(updated);
                (r, w)
            } else {
                let tracked (Tracked(r), Tracked(w)) = hist_inst.withdraw_shared(
                    slot as nat, stamp, class as nat, val, &mut live, access.shared.tracked_borrow(),
                );
                (r, w)
            };
            entry = WithdrawnEntry { instance: hist_inst.clone(), ticket: w_tok, record: rec_tok };
            state = ((att_inst, attached), ((hist_inst, (next_stamp, live)), (store_inst, resident)));
        });
        (published, entry)
    }

    proof fn withdraw_one_in_state(
        key: VaultKey,
        slots: &ValueSlots,
        bitmap_ns: int,
        slot: u32,
        class: usize,
        view: ThreadView,
        tracked mut link: crate::pool::banked_lifo::trusted::LinkOwner,
        tracked state: &mut VaultState,
        tracked access: &mut SizeClassPoolAccess,
    ) -> (tracked out: (SlotPair, WithdrawnEntry))
        requires
            VaultPred::inv(key, *old(state)),
            slots.well_formed(bitmap_ns),
            key.3 == slots.identity(),
            key.4 == slots.value_locations(),
            (class as nat) < key.5,
            old(access).vault_valid(),
            old(access).vault_id() == key.1,
            crate::pool::banked_lifo::trusted::owns_write(slots.link_directory(), slot as nat, link, view),
            link.attached_to(Some(key.0), slot as nat, class as nat, view),
        ensures
            VaultPred::inv(key, *final(state)),
            (slot as nat) < slots.capacity(),
            out.0.held(slots, slot, view),
            out.0.link.write == link.write,
            out.0.link.point == link.point,
            out.0.link.log == link.log,
            out.0.link.payload.is_none(),
            out.1.valid(),
            out.1.pool_id() == key.1,
            out.1.slot() == slot,
            out.1.class() == class,
            out.1.value() == out.0.value.lease.value_owner().value,
            old(access).changed(*final(access), slot as nat, out.1.stamp(), class as nat, out.1.value(), -1),
            final(access).vault_valid(),
            final(access).vault_id() == old(access).vault_id(),
            final(access).roster_id() == old(access).roster_id(),
            final(access).capacity() == old(access).capacity(),
            final(access).classes() == old(access).classes(),
            final(access).private() == old(access).private(),
            final(access).roster_state() == old(access).roster_state(),
            old(access).private() ==> {
                &&& old(access).live_entries().dom().contains(slot as nat)
                &&& old(access).live_entries()[slot as nat] == (out.1.stamp(), class as nat, out.1.value())
                &&& final(access).live_entries() == old(access).live_entries().remove(slot as nat)
            },
    {
        let tracked ticket = link.take_attachment();
        let (stamp, _att_class, att_view) = ticket.value();
        state.0.0.detach(slot as nat, stamp, class as nat, att_view, &mut state.0.1, ticket);
        assert(state.1.0.1.1.value().dom().contains(slot as nat));
        let val = state.1.0.1.1.value()[slot as nat].2;
        let tracked published = state.1.1.0.withdraw_value(slot as nat, &mut state.1.1.1);
        let tracked (rec_tok, w_tok) = if access.private.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.private);
            let tracked priv_tok = taken.tracked_unwrap();
            let tracked (Tracked(r), Tracked(w), Tracked(updated_priv)) = state.1.0.0.withdraw_private(
                slot as nat, stamp, class as nat, val, priv_tok.value(), &mut state.1.0.1.1, priv_tok,
            );
            access.private = Some(updated_priv);
            (r, w)
        } else if access.worker.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.worker);
            let tracked worker = taken.tracked_unwrap();
            let tracked (Tracked(r), Tracked(w), Tracked(updated)) = state.1.0.0.withdraw_scoped(
                slot as nat, stamp, class as nat, val, worker.key(), worker.value(), &mut state.1.0.1.1, worker,
            );
            access.worker = Some(updated);
            (r, w)
        } else {
            let tracked (Tracked(r), Tracked(w)) = state.1.0.0.withdraw_shared(
                slot as nat, stamp, class as nat, val, &mut state.1.0.1.1, access.shared.tracked_borrow(),
            );
            (r, w)
        };
        let tracked entry = WithdrawnEntry {
            instance: state.1.0.0.clone(),
            ticket: w_tok,
            record: rec_tok,
        };
        slots.published_from_at(bitmap_ns, slot, published);
        slots.published_in_range(slot, published);
        let tracked pair = SlotPair::join(published, link, slots, slot, view);
        (pair, entry)
    }

    #[verifier::spinoff_prover]
    proof fn withdraw_chain_inner(
        key: VaultKey,
        slots: &ValueSlots,
        bitmap_ns: int,
        class: usize,
        view: ThreadView,
        tracked chain: OwnedChain,
        tracked state: &mut VaultState,
        tracked access: &mut SizeClassPoolAccess,
    ) -> (tracked out: (PairChain, Map<nat, WithdrawnEntry>))
        requires
            VaultPred::inv(key, *old(state)),
            slots.well_formed(bitmap_ns),
            key.3 == slots.identity(),
            key.4 == slots.value_locations(),
            (class as nat) < key.5,
            old(access).vault_valid(),
            old(access).vault_id() == key.1,
            chain.valid(slots.link_directory(), view),
            chain.attached(Some(key.0), class as nat, view),
        ensures
            VaultPred::inv(key, *final(state)),
            out.0.valid(slots),
            out.0.order == chain.order,
            out.0.view == view,
            out.1.dom() == chain.owners.dom(),
            forall|at: int| 0 <= at < chain.order.len() ==> {
                let slot = (#[trigger] chain.order[at]) as nat;
                let e = out.1[slot];
                &&& slot < slots.capacity()
                &&& e.valid()
                &&& e.pool_id() == key.1
                &&& e.slot() == slot as u32
                &&& e.class() == class
                &&& e.value() == out.0.pairs[slot].value.lease.value_owner().value
                &&& e.value() == chain_values(out.0)[at]
            },
            old(access).drained(*final(access), class as nat, chain.order.len(), out.1),
            final(access).vault_valid(),
            final(access).vault_id() == old(access).vault_id(),
            final(access).roster_id() == old(access).roster_id(),
            final(access).capacity() == old(access).capacity(),
            final(access).classes() == old(access).classes(),
            final(access).private() == old(access).private(),
            final(access).roster_state() == old(access).roster_state(),
            old(access).private() ==> {
                &&& forall|at: int| 0 <= at < chain.order.len() ==> {
                    let slot = (#[trigger] chain.order[at]) as nat;
                    let e = out.1[slot];
                    &&& old(access).live_entries().dom().contains(slot)
                    &&& old(access).live_entries()[slot] == (e.stamp(), class as nat, e.value())
                }
                &&& final(access).live_entries() == old(access).live_entries().remove_keys(chain.owners.dom())
            },
        decreases chain.order.len(),
    {
        if chain.order.len() == 0 {
            assert(chain.owners.dom() =~= Set::empty());
            if access.private() {
                assert(access.live_entries().remove_keys(Set::empty()) =~= access.live_entries());
            }
            empty_drain(access.changes(), class as nat);
            let tracked pairs = PairChain {
                pairs: Map::tracked_empty(),
                order: Seq::empty(),
                view,
            };
            return (pairs, Map::tracked_empty());
        }
        let slot = chain.order[0];
        let ghost orig_order = chain.order;
        let ghost orig_dom = chain.owners.dom();
        let tracked mut owners = chain.owners;
        assert(orig_order[0] == slot);
        assert(orig_order.contains(slot));
        assert(owners.dom().contains(slot as nat));
        let tracked link = owners.tracked_remove(slot as nat);
        assert(link.attached_to(Some(key.0), slot as nat, class as nat, view));
        let ghost before_live = if access.private() { access.live_entries() } else { Map::empty() };
        let tracked (head_pair, entry) = Self::withdraw_one_in_state(
            key, slots, bitmap_ns, slot, class, view, link, state, access,
        );
        let tail_order = orig_order.drop_first();
        assert(tail_order.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < tail_order.len() && 0 <= j < tail_order.len() && i != j implies
                #[trigger] tail_order[i] != #[trigger] tail_order[j] by {
                assert(tail_order[i] == orig_order[i + 1] && tail_order[j] == orig_order[j + 1]);
            }
        };
        assert(!tail_order.contains(slot)) by {
            if tail_order.contains(slot) {
                let k = choose|k: int| 0 <= k < tail_order.len() && tail_order[k] == slot;
                assert(orig_order[k + 1] == orig_order[0]);
            }
        };
        let tracked rest_chain = OwnedChain { owners, order: tail_order };
        assert forall|s: nat| #[trigger] rest_chain.owners.dom().contains(s) <==>
            s < EMPTY_INDEX && tail_order.contains(s as u32)
        by {
            if rest_chain.owners.dom().contains(s) {
                assert(orig_dom.contains(s) && s != slot as nat);
                assert(orig_order.contains(s as u32));
                let k = choose|k: int| 0 <= k < orig_order.len() && orig_order[k] == s as u32;
                assert(k > 0);
                assert(tail_order[k - 1] == s as u32);
            }
            if s < EMPTY_INDEX && tail_order.contains(s as u32) {
                let k = choose|k: int| 0 <= k < tail_order.len() && tail_order[k] == s as u32;
                assert(orig_order[k + 1] == s as u32);
                assert(orig_order.contains(s as u32));
                assert(s as u32 != slot);
            }
        };
        assert forall|at: int| 0 <= at < tail_order.len() implies {
            let node = (#[trigger] tail_order[at]) as nat;
            &&& node < EMPTY_INDEX
            &&& crate::pool::banked_lifo::trusted::owns_write(
                slots.link_directory(), node, rest_chain.owners[node], view,
            )
            &&& rest_chain.owners[node].write.value().successor == chain_successor(tail_order, at)
            &&& rest_chain.owners[node].attached_to(Some(key.0), node, class as nat, view)
        } by {
            assert(tail_order[at] == orig_order[at + 1]);
            assert(orig_order[at + 1] != slot);
            assert(rest_chain.owners[tail_order[at] as nat] == chain.owners[orig_order[at + 1] as nat]);
            if at + 1 < tail_order.len() {
                assert(tail_order[at + 1] == orig_order[at + 2]);
            }
        };
        let tracked (mut rest_pairs, mut rest_entries) = Self::withdraw_chain_inner(
            key, slots, bitmap_ns, class, view, rest_chain, state, access,
        );
        rest_pairs.pairs.tracked_insert(slot as nat, head_pair);
        if access.scoped() {
            extend_drain(old(access).changes(), slot as nat, entry, class as nat, tail_order.len(), rest_entries);
        }
        rest_entries.tracked_insert(slot as nat, entry);
        let tracked full_pairs = PairChain {
            pairs: rest_pairs.pairs,
            order: orig_order,
            view,
        };
        assert(full_pairs.pairs.dom() =~= orig_dom);
        assert(rest_entries.dom() =~= orig_dom);
        assert forall|at: int| 0 <= at < orig_order.len() implies {
            let node = #[trigger] orig_order[at];
            &&& node < EMPTY_INDEX
            &&& full_pairs.pairs[node as nat].held(slots, node, view)
            &&& full_pairs.pairs[node as nat].link.write.value().successor == successor(orig_order, at)
        } by {
            if at == 0 {
                assert(orig_order[0] == slot);
                assert(full_pairs.pairs[slot as nat] == head_pair);
                if orig_order.len() == 1 {
                    assert(successor(orig_order, 0) == EMPTY_INDEX);
                } else {
                    assert(successor(orig_order, 0) == orig_order[1]);
                }
            } else {
                assert(orig_order[at] == tail_order[at - 1]);
                assert(orig_order[at] != slot);
                if at + 1 < orig_order.len() {
                    assert(orig_order[at + 1] == tail_order[at]);
                }
            }
        };
        assert forall|at: int| 0 <= at < orig_order.len() implies {
            let node = (#[trigger] orig_order[at]) as nat;
            let e = rest_entries[node];
            &&& node < slots.capacity()
            &&& e.valid()
            &&& e.pool_id() == key.1
            &&& e.slot() == node as u32
            &&& e.class() == class
            &&& e.value() == full_pairs.pairs[node].value.lease.value_owner().value
            &&& e.value() == chain_values(full_pairs)[at]
        } by {
            if at == 0 {
                assert(orig_order[0] == slot);
            } else {
                assert(orig_order[at] == tail_order[at - 1]);
                assert(orig_order[at] != slot);
            }
        };
        if access.private() {
            assert(access.live_entries() =~= before_live.remove_keys(orig_dom)) by {
                assert(orig_dom =~= rest_chain.owners.dom().insert(slot as nat));
            };
            assert forall|at: int| 0 <= at < orig_order.len() implies {
                let node = (#[trigger] orig_order[at]) as nat;
                let e = rest_entries[node];
                &&& before_live.dom().contains(node)
                &&& before_live[node] == (e.stamp(), class as nat, e.value())
            } by {
                if at > 0 {
                    assert(orig_order[at] == tail_order[at - 1]);
                    assert(orig_order[at] != slot);
                }
            };
        }
        (full_pairs, rest_entries)
    }

    /// Atomically withdraws every published value of a detached chain and pairs it with its
    /// link owner, returning both the `PairChain` and one linear `WithdrawnEntry` per slot.
    pub(in crate::pool::size_class_pool) proof fn withdraw_chain(
        tracked &self,
        slots: &ValueSlots,
        bitmap_ns: int,
        class: usize,
        tracked chain: OwnedChain,
        view: ThreadView,
        tracked access: &mut SizeClassPoolAccess,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked out: (PairChain, Map<nat, WithdrawnEntry>))
        requires
            slots.well_formed(bitmap_ns),
            self.matches_slots(slots),
            (class as nat) < self.classes(),
            old(access).vault_valid(),
            old(access).vault_id() == self.history_id(),
            chain.valid(slots.link_directory(), view),
            chain.attached(Some(self.attachment_id()), class as nat, view),
        ensures
            out.0.valid(slots),
            out.0.order == chain.order,
            out.0.view == view,
            out.1.dom() == chain.owners.dom(),
            forall|at: int| 0 <= at < chain.order.len() ==> {
                let slot = (#[trigger] chain.order[at]) as nat;
                let e = out.1[slot];
                &&& slot < slots.capacity()
                &&& e.valid()
                &&& e.pool_id() == self.history_id()
                &&& e.slot() == slot as u32
                &&& e.class() == class
                &&& e.value() == out.0.pairs[slot].value.lease.value_owner().value
                &&& e.value() == chain_values(out.0)[at]
            },
            old(access).drained(*final(access), class as nat, chain.order.len(), out.1),
            final(access).vault_valid(),
            final(access).vault_id() == old(access).vault_id(),
            final(access).roster_id() == old(access).roster_id(),
            final(access).capacity() == old(access).capacity(),
            final(access).classes() == old(access).classes(),
            final(access).private() == old(access).private(),
            final(access).roster_state() == old(access).roster_state(),
            old(access).private() ==> {
                &&& forall|at: int| 0 <= at < chain.order.len() ==> {
                    let slot = (#[trigger] chain.order[at]) as nat;
                    let e = out.1[slot];
                    &&& old(access).live_entries().dom().contains(slot)
                    &&& old(access).live_entries()[slot] == (e.stamp(), class as nat, e.value())
                }
                &&& final(access).live_entries() == old(access).live_entries().remove_keys(chain.owners.dom())
            },
        opens_invariants [self.namespace()]
    {
        let tracked res;
        let key = self.invariant.constant();
        open_atomic_invariant_in_proof!(credit => self.invariant.inner() => state => {
            res = Self::withdraw_chain_inner(key, slots, bitmap_ns, class, view, chain, &mut state, access);
        });
        res
    }
}

} // verus!
