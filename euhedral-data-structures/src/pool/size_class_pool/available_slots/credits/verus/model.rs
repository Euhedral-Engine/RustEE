// verus: proven
//! Refinement of physical word bits to reserved and checked-out slots.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use euhedral_weak_memory::objective_tokens;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;

verus! {

/// The count edge a caller's affine authorization may be used on.
pub ghost enum CreditRequest {
    Reserve,
    Return,
}

pub ghost struct CreditEvent {
    pub before: nat,
    pub returned_slot: Option<nat>,
    pub completed_returns: Set<nat>,
}

impl CreditEvent {
    pub open spec fn admission(before: nat, completed_returns: Set<nat>) -> Self {
        Self { before, returned_slot: None, completed_returns }
    }

    pub open spec fn full(self) -> bool {
        self.before == 0 && self.returned_slot.is_none()
    }

    pub open spec fn granted(self) -> bool {
        self.before != 0 && self.returned_slot.is_none()
    }
}

pub type WordValue = (u64, nat);

/// Cumulative physical traffic while holding a word or credit permission.
pub ghost struct Snapshot {
    pub edits: nat,
    pub credit_time: nat,
    pub words: Map<nat, WordValue>,
    pub admissions: Set<Receipt>,
    pub pending: nat,
    pub responses: nat,
}

impl Snapshot {
    pub open spec fn accounted(self) -> bool {
        self.admissions.len() == self.responses + self.pending
    }

    pub open spec fn totals(self) -> (nat, nat, nat) {
        (self.admissions.len(), self.pending, self.responses)
    }

    pub open spec fn follows(self, prior: Self) -> bool {
        &&& prior.edits <= self.edits
        &&& prior.edits == self.edits ==> self.words == prior.words
    }

    pub open spec fn active(self, capacity: nat) -> bool {
        &&& self.accounted()
        &&& self.edits <= 2 * self.admissions.len()
        &&& exists|idx: nat| idx < capacity
            && is_free((#[trigger] self.words[word_of(idx)]).0, bit_of(idx))
    }
}

pub type Receipt = (nat, nat, CreditEvent);

pub open spec fn grants(events: Set<Receipt>) -> Set<Receipt> {
    events.filter(|e: Receipt| e.2.granted())
}

pub open spec fn admissions(events: Set<Receipt>) -> Set<Receipt> {
    events.filter(|e: Receipt| e.2.returned_slot.is_none())
}

pub type Stamp = (nat, ThreadView);
pub type WordStamps = Map<u64, Stamp>;

pub open spec fn covers(stamp: Option<Stamp>, earlier: Stamp) -> bool {
    stamp is Some && (stamp->0).0 >= earlier.0 && (stamp->0).1.contains(earlier.1)
}

pub open spec fn word_of(idx: nat) -> nat {
    idx / 64
}

pub open spec fn bit_of(idx: nat) -> u64 {
    (idx % 64) as u64
}

pub open spec fn is_free(word: u64, bit: u64) -> bool {
    (word >> bit) & 1 == 1
}

pub open spec fn initial_words(words: Map<nat, u64>, capacity: nat) -> bool {
    &&& forall|word: nat| #[trigger] words.dom().contains(word) <==> word * 64 < capacity
    &&& forall|idx: nat| idx < capacity ==> #[trigger] is_free(words[word_of(idx)], bit_of(idx))
    &&& forall|word: nat, bit: u64|
        words.dom().contains(word) && bit < 64 && word * 64 + bit >= capacity
            ==> !(#[trigger] is_free(words[word], bit))
}

pub open spec fn word_count(capacity: nat) -> nat {
    (capacity + 63) / 64
}

pub open spec fn configured_bits(capacity: nat, word: nat) -> u32 {
    if capacity >= (word + 1) * 64 {
        64
    } else {
        (capacity - word * 64) as u32
    }
}

pub open spec fn word_value(capacity: nat, word: nat) -> u64 {
    let count = configured_bits(capacity, word);
    if count == 64 { u64::MAX } else { ((1u64 << count as u64) - 1) as u64 }
}

pub open spec fn initial_bitmap(capacity: nat) -> Map<nat, u64> {
    Map::new(Set::<nat>::range(0, word_count(capacity)), |word: nat| word_value(capacity, word))
}

proof fn initial_bit_at(capacity: nat, word: nat, bit: u64)
    requires word < word_count(capacity), bit < 64,
    ensures is_free(word_value(capacity, word), bit) == (word * 64 + bit < capacity),
{
    assert(word * 64 < capacity);
    let count = configured_bits(capacity, word);
    let value = word_value(capacity, word);
    if count != 64 {
        assert(count < 64);
        assert(is_free(value, bit) == (bit < count)) by (bit_vector)
            requires count < 64, bit < 64,
                value == ((1u64 << count as u64) - 1) as u64;
    } else {
        assert(is_free(u64::MAX, bit)) by (bit_vector) requires bit < 64;
    }
}

pub proof fn initial_bitmap_valid(capacity: nat)
    ensures initial_words(initial_bitmap(capacity), capacity),
{
    let words = initial_bitmap(capacity);
    range_set_properties(0nat, word_count(capacity));
    assert forall|word: nat| #[trigger] words.dom().contains(word)
        <==> word * 64 < capacity by {}
    assert forall|idx: nat| idx < capacity
        implies #[trigger] is_free(words[word_of(idx)], bit_of(idx)) by {
        let word = word_of(idx);
        let bit = bit_of(idx);
        assert(word * 64 + bit == idx);
        initial_bit_at(capacity, word, bit);
    }
    assert forall|word: nat, bit: u64|
        words.dom().contains(word) && bit < 64 && word * 64 + bit >= capacity
            implies !(#[trigger] is_free(words[word], bit)) by {
        initial_bit_at(capacity, word, bit);
    }
}

proof fn change_bit(old: u64, new: u64, idx: nat, other: nat, set: bool)
    requires
        word_of(idx) == word_of(other),
        new == if set { old | (1u64 << bit_of(idx)) } else { old & !(1u64 << bit_of(idx)) },
    ensures is_free(new, bit_of(other))
        == if idx == other { set } else { is_free(old, bit_of(other)) },
{
    let changed = bit_of(idx);
    let inspect = bit_of(other);
    assert(changed < 64 && inspect < 64);
    if idx == other {
        assert(is_free(new, inspect) == set) by (bit_vector)
            requires changed == inspect, changed < 64,
                new == if set { old | (1u64 << changed) } else { old & !(1u64 << changed) };
    } else {
        assert(idx == word_of(idx) * 64 + bit_of(idx));
        assert(other == word_of(other) * 64 + bit_of(other));
        assert(changed != inspect);
        assert(is_free(new, inspect) == is_free(old, inspect)) by (bit_vector)
            requires changed != inspect, changed < 64, inspect < 64,
                new == if set { old | (1u64 << changed) } else { old & !(1u64 << changed) };
    }
}

} // verus!

tokenized_state_machine! {
    Availability {
        fields {
            #[sharding(constant)]
            pub capacity: nat,

            #[sharding(variable)]
            pub available: nat,

            #[sharding(count)]
            pub reserved: nat,

            #[sharding(map)]
            pub owned: Map<nat, Option<Stamp>>,

            #[sharding(map)]
            pub words: Map<nat, WordValue>,

            #[sharding(constant)]
            pub first_credit: nat,

            #[sharding(not_tokenized)]
            pub edits: nat,

            #[sharding(persistent_set)]
            pub snapshots: Set<Snapshot>,

            #[sharding(multiset)]
            pub pending_credit: Multiset<nat>,

            #[sharding(persistent_set)]
            pub events: Set<(nat, nat, CreditEvent)>,

            // Each decision holds one right until its push records the result.
            #[sharding(set)]
            pub awaiting: Set<Receipt>,

            #[sharding(not_tokenized)]
            pub responses: nat,

            #[sharding(variable)]
            pub last_credit: (nat, Set<nat>),

            #[sharding(not_tokenized)]
            pub grant_count: nat,

            #[sharding(not_tokenized)]
            pub refusal_count: nat,

            #[sharding(variable)]
            pub issued: nat,

            #[sharding(map)]
            pub calls: Map<nat, CreditRequest>,

            #[sharding(map)]
            pub stamps: Map<nat, WordStamps>,

            #[sharding(persistent_set)]
            pub publications: Set<(nat, Stamp)>,
        }

        #[invariant]
        pub fn partition(&self) -> bool {
            self.available + self.reserved + self.pending_credit.len() + self.owned.dom().len()
                == self.capacity
        }

        #[invariant]
        pub fn valid_slots(&self) -> bool {
            forall|idx: nat| #[trigger] self.owned.dom().contains(idx) ==> idx < self.capacity
        }

        #[invariant]
        pub fn word_range(&self) -> bool {
            forall|word: nat| #[trigger] self.words.dom().contains(word)
                <==> word * 64 < self.capacity
        }

        #[invariant]
        pub fn bits_are_ownership(&self) -> bool {
            forall|idx: nat| idx < self.capacity
                ==> #[trigger] self.owned.dom().contains(idx)
                    == !is_free(self.words[word_of(idx)].0, bit_of(idx))
        }

        #[invariant]
        pub fn tail_has_no_free_bits(&self) -> bool {
            forall|word: nat, bit: u64|
                self.words.dom().contains(word) && bit < 64 && word * 64 + bit >= self.capacity
                    ==> !(#[trigger] is_free(self.words[word].0, bit))
        }

        #[invariant]
        pub fn traffic(&self) -> bool {
            &&& self.edits + self.owned.dom().len() + 2 * self.reserved == 2 * self.grant_count
            &&& admissions(self.events).len() == self.grant_count + self.refusal_count
            &&& self.awaiting.subset_of(admissions(self.events))
            &&& self.awaiting.len() + self.responses == self.grant_count + self.refusal_count
            &&& self.last_credit.0 == self.first_credit + self.grant_count
                + self.refusal_count + self.last_credit.1.len()
            &&& forall|w: nat| #[trigger] self.words.dom().contains(w) ==> self.words[w].1 <= self.edits
            &&& forall|s: Snapshot| #[trigger] self.snapshots.contains(s)
                ==> s.accounted() && s.responses <= self.responses
                        && s.edits <= self.edits && (s.edits == self.edits ==> s.words == self.words)
        }

        // Every decrement consumes a separate call. A credit can only become
        // available again by consuming another call for its return.
        #[invariant]
        pub fn credit_budget(&self) -> bool {
            &&& self.capacity + self.calls.dom().len() <= self.issued + self.available
            &&& self.available + self.calls.dom().len() + 2 * grants(self.events).len() <= self.capacity + self.issued
        }

        #[invariant]
        pub fn refusal_follows_capacity(&self) -> bool {
            forall|event: Receipt| #[trigger] self.events.contains(event) && event.2.full()
                ==> self.capacity + self.calls.dom().len() < self.issued
        }

        #[invariant]
        pub fn return_history_valid(&self) -> bool {
            forall|t: nat| #[trigger] self.last_credit.1.contains(t) ==> t <= self.last_credit.0
        }

        #[invariant]
        pub fn exact_credit_conservation(&self) -> bool {
            &&& self.calls.dom().len() + self.grant_count + self.refusal_count + self.last_credit.1.len()
                == self.issued
            &&& self.available + self.grant_count == self.capacity + self.last_credit.1.len()
        }

        #[invariant]
        pub fn event_timestamps_unique(&self) -> bool {
            &&& forall|e: Receipt| #[trigger] self.events.contains(e) ==> self.first_credit < e.1 <= self.last_credit.0
            &&& forall|a: Receipt, b: Receipt|
                #[trigger] self.events.contains(a) && #[trigger] self.events.contains(b) && a.1 == b.1
                    ==> a == b
        }

        #[invariant]
        pub fn event_returns_recorded(&self) -> bool {
            forall|e: Receipt| #[trigger] self.events.contains(e) ==> {
                &&& e.2.completed_returns.subset_of(self.last_credit.1)
                &&& (forall|t: nat| #[trigger] self.last_credit.1.contains(t) && t < e.1
                    ==> e.2.completed_returns.contains(t))
                &&& (e.2.returned_slot.is_some() ==> self.last_credit.1.contains(e.1))
            }
        }

        #[invariant]
        pub fn returns_before_later_events(&self) -> bool {
            forall|ret: Receipt, later: Receipt|
                #[trigger] self.events.contains(ret) && #[trigger] self.events.contains(later)
                    && ret.2.returned_slot.is_some() && ret.1 < later.1
                    ==> later.2.completed_returns.contains(ret.1)
        }

        #[invariant]
        pub fn refusal_follows_recycled_capacity(&self) -> bool {
            forall|event: Receipt| #[trigger] self.events.contains(event) && event.2.full()
                ==> self.capacity + 2 * event.2.completed_returns.len() + self.calls.dom().len()
                    < self.issued
        }

        #[invariant]
        pub fn issued_calls(&self) -> bool {
            forall|id: nat| #[trigger] self.calls.dom().contains(id) ==> id < self.issued
        }

        #[invariant]
        pub fn ownership_has_current_stamp(&self) -> bool {
            forall|idx: nat| #[trigger] self.owned.dom().contains(idx) ==>
                self.owned[idx] == self.stamps[word_of(idx)].get(bit_of(idx))
        }

        #[invariant]
        pub fn publications_are_covered(&self) -> bool {
            forall|entry: (nat, Stamp)| #[trigger] self.publications.contains(entry) ==>
                covers(self.stamps[word_of(entry.0)].get(bit_of(entry.0)), entry.1)
        }

        init! {
            new(capacity: nat, words: Map<nat, u64>, first: nat) {
                require initial_words(words, capacity);
                init capacity = capacity;
                init available = capacity;
                init reserved = 0;
                init owned = Map::empty();
                init words = words.map_values(|bits: u64| (bits, 0nat));
                init first_credit = first;
                init edits = 0;
                init snapshots = Set::empty();
                init pending_credit = Multiset::empty();
                init events = Set::empty();
                init awaiting = Set::empty();
                init responses = 0;
                init last_credit = (first, Set::empty());
                init grant_count = 0;
                init refusal_count = 0;
                init issued = 0;
                init calls = Map::empty();
                init stamps = words.map_values(|_: u64| Map::empty());
                init publications = Set::empty();
            }
        }

        transition! {
            issue(request: CreditRequest) {
                add calls += [pre.issued => request];
                update issued = pre.issued + 1;
            }
        }

        transition! {
            reserve(call: nat, timestamp: nat) {
                require timestamp == pre.last_credit.0 + 1;
                update last_credit = (timestamp, pre.last_credit.1);
                remove calls -= [call => CreditRequest::Reserve];
                require pre.available > 0;
                update available = (pre.available - 1) as nat;
                update grant_count = pre.grant_count + 1;
                add reserved += (1);
                add events (union)= set { (call, timestamp, CreditEvent::admission(pre.available, pre.last_credit.1)) };
                add awaiting += set { (call, timestamp, CreditEvent::admission(pre.available, pre.last_credit.1)) };
            }
        }

        transition! {
            refuse(call: nat, timestamp: nat) {
                require timestamp == pre.last_credit.0 + 1;
                update last_credit = (timestamp, pre.last_credit.1);
                remove calls -= [call => CreditRequest::Reserve];
                require pre.available == 0;
                update refusal_count = pre.refusal_count + 1;
                add events (union)= set { (call, timestamp, CreditEvent::admission(0, pre.last_credit.1)) };
                add awaiting += set { (call, timestamp, CreditEvent::admission(0, pre.last_credit.1)) };
            }
        }

        transition! {
            first_sample(index: nat, word: WordValue) {
                have words >= [index => word];
                have reserved >= (1);
                birds_eye let observed = Snapshot {
                    edits: pre.edits, credit_time: pre.last_credit.0, words: pre.words, admissions: admissions(pre.events),
                    pending: pre.awaiting.len(), responses: pre.responses,
                };
                assert observed.active(pre.capacity) by {
                    reserved_has_free_bit(pre);
                    let slot = choose|idx: nat| idx < pre.capacity
                        && is_free(#[trigger] pre.words[word_of(idx)].0, bit_of(idx));
                    assert(is_free(observed.words[word_of(slot)].0, bit_of(slot)));
                    assert(observed.edits <= 2 * observed.admissions.len());
                };
                assert observed.words.dom().contains(index) && observed.words[index] == word;
                assert word.1 <= observed.edits;
                add snapshots (union)= set { observed };
            }
        }

        transition! {
            sample_word(index: nat, word: WordValue, prior: Snapshot) {
                have words >= [index => word];
                have reserved >= (1);
                have snapshots >= set { prior };
                birds_eye let observed = Snapshot {
                    edits: pre.edits, credit_time: pre.last_credit.0, words: pre.words, admissions: admissions(pre.events),
                    pending: pre.awaiting.len(), responses: pre.responses,
                };
                assert observed.active(pre.capacity) by {
                    reserved_has_free_bit(pre);
                    let slot = choose|idx: nat| idx < pre.capacity
                        && is_free(#[trigger] pre.words[word_of(idx)].0, bit_of(idx));
                    assert(is_free(observed.words[word_of(slot)].0, bit_of(slot)));
                    assert(observed.edits <= 2 * observed.admissions.len());
                };
                assert observed.words.dom().contains(index) && observed.words[index] == word;
                assert word.1 <= observed.edits;
                assert observed.follows(prior);
                add snapshots (union)= set { observed };
            }
        }

        transition! {
            sample_credit(time: nat) {
                require pre.last_credit.0 == time;
                birds_eye let observed = Snapshot {
                    edits: pre.edits, credit_time: pre.last_credit.0, words: pre.words, admissions: admissions(pre.events),
                    pending: pre.awaiting.len(), responses: pre.responses,
                };
                assert observed.accounted();
                assert time <= pre.first_credit + 2 * observed.admissions.len();
                add snapshots (union)= set { observed };
            }
        }

        transition! {
            inspect_credit(event: Receipt, issued: nat) {
                have events >= set { event };
                require event.2.returned_slot.is_none();
                require pre.issued == issued;
                birds_eye let observed = Snapshot {
                    edits: pre.edits, credit_time: pre.last_credit.0, words: pre.words, admissions: admissions(pre.events),
                    pending: pre.awaiting.len(), responses: pre.responses,
                };
                assert observed.accounted();
                assert observed.admissions.contains(event);
                assert observed.admissions.len() <= issued;
                assert observed.edits <= 2 * observed.admissions.len();
                assert pre.first_credit < event.1 <= observed.credit_time;
                assert observed.credit_time <= pre.first_credit + issued;
                assert observed.credit_time <= pre.first_credit + 2 * observed.admissions.len();
                add snapshots (union)= set { observed };
            }
        }

        transition! {
            respond(event: Receipt, issued: nat) {
                remove awaiting -= set { event };
                require pre.issued == issued;
                update responses = pre.responses + 1;
                birds_eye let observed = Snapshot {
                    edits: pre.edits, credit_time: pre.last_credit.0, words: pre.words, admissions: admissions(pre.events),
                    pending: (pre.awaiting.len() - 1) as nat, responses: pre.responses + 1,
                };
                assert observed.accounted() && observed.responses > 0;
                assert observed.admissions.contains(event) && observed.admissions.len() <= issued;
                assert observed.edits <= 2 * observed.admissions.len();
                add snapshots (union)= set { observed };
            }
        }

        transition! {
            while_awaiting(event: Receipt, prior: Snapshot, issued: nat) {
                have awaiting >= set { event };
                have snapshots >= set { prior };
                require pre.issued == issued;
                birds_eye let observed = Snapshot {
                    edits: pre.edits, credit_time: pre.last_credit.0, words: pre.words, admissions: admissions(pre.events),
                    pending: pre.awaiting.len(), responses: pre.responses,
                };
                assert observed.accounted() && observed.pending > 0;
                assert observed.responses >= prior.responses && observed.admissions.contains(event);
                assert observed.admissions.len() <= issued;
                add snapshots (union)= set { observed };
            }
        }

        #[inductive(respond)]
        fn respond_inductive(pre: Self, post: Self, event: Receipt, issued: nat) {}

        #[inductive(while_awaiting)]
        fn while_awaiting_inductive(pre: Self, post: Self, event: Receipt, prior: Snapshot, issued: nat) {}

        #[inductive(inspect_credit)]
        fn inspect_credit_inductive(pre: Self, post: Self, event: Receipt, issued: nat) {}

        #[inductive(first_sample)]
        fn first_sample_inductive(pre: Self, post: Self, index: nat, word: WordValue) {}

        #[inductive(sample_word)]
        fn sample_word_inductive(pre: Self, post: Self, index: nat, word: WordValue, prior: Snapshot) {}

        #[inductive(sample_credit)]
        fn sample_credit_inductive(pre: Self, post: Self, time: nat) {}

        transition! {
            claim(idx: nat, old: u64, count: nat, stamped: WordStamps) {
                require idx < pre.capacity;
                have stamps >= [word_of(idx) => stamped];
                require is_free(old, bit_of(idx));
                remove words -= [word_of(idx) => (old, count)];
                update edits = pre.edits + 1;
                remove reserved -= (1);
                add owned += [idx => stamped.get(bit_of(idx))];
                add words += [word_of(idx) => (old & !(1u64 << bit_of(idx)), count + 1)];
            }
        }

        transition! {
            publish_return(idx: nat, old: u64, count: nat, stamped: WordStamps, publication: Stamp) {
                remove owned -= [idx => stamped.get(bit_of(idx))];
                remove stamps -= [word_of(idx) => stamped];
                require !stamped.dom().contains(bit_of(idx))
                    || covers(Some(publication), stamped[bit_of(idx)]);
                add stamps += [word_of(idx) => stamped.insert(bit_of(idx), publication)];
                add publications (union)= set { (idx, publication) };
                remove words -= [word_of(idx) => (old, count)];
                update edits = pre.edits + 1;
                add words += [word_of(idx) => (old | (1u64 << bit_of(idx)), count + 1)];
                add pending_credit += (Multiset::singleton(idx));
            }
        }

        transition! {
            credit_return(idx: nat, call: nat, timestamp: nat) {
                require timestamp == pre.last_credit.0 + 1;
                update last_credit = (timestamp, pre.last_credit.1.insert(timestamp));
                remove calls -= [call => CreditRequest::Return];
                remove pending_credit -= (Multiset::singleton(idx));
                update available = pre.available + 1;
                add events (union)= set { (call, timestamp, CreditEvent {
                    before: pre.available,
                    returned_slot: Some(idx),
                    completed_returns: pre.last_credit.1,
                }) };
            }
        }

        property! {
            free_bit_is_valid(word: nat, word_value: u64, count: nat, bit: u64) {
                have words >= [word => (word_value, count)];
                require bit < 64;
                require is_free(word_value, bit);
                assert(word * 64 + bit < pre.capacity) by {
                    assert(is_free(pre.words[word].0, bit));
                };
            }
        }

        property! {
            owned_bit_is_clear(idx: nat, word_value: u64, count: nat, stamp: Option<Stamp>) {
                have owned >= [idx => stamp];
                have words >= [word_of(idx) => (word_value, count)];
                assert(!is_free(word_value, bit_of(idx)));
            }
        }

        property! {
            owned_stamp(idx: nat, current: Option<Stamp>, word: WordStamps) {
                have owned >= [idx => current];
                have stamps >= [word_of(idx) => word];
                assert(current == word.get(bit_of(idx)));
            }
        }

        property! {
            owned_view_covers_publication(idx: nat, current: Option<Stamp>, previous: Stamp) {
                have owned >= [idx => current];
                have publications >= set { (idx, previous) };
                assert(covers(current, previous));
            }
        }

        property! {
            refusal_bound(event: Receipt) {
                have events >= set { event };
                require event.2.full();
                assert(pre.capacity < pre.issued);
            }
        }

        property! {
            unspent_refusal_bound(event: Receipt, call: nat, request: CreditRequest) {
                have events >= set { event };
                have calls >= [call => request];
                require event.2.full();
                assert(pre.capacity + 1 < pre.issued) by {
                    assert(pre.calls.dom().contains(call));
                    assert(pre.calls.dom().remove(call).len() + 1 == pre.calls.dom().len());
                };
            }
        }

        property! {
            return_recorded(ret: Receipt, event: Receipt) {
                have events >= set { ret };
                have events >= set { event };
                require ret.2.returned_slot.is_some();
                require ret.1 < event.1;
                assert(event.2.completed_returns.contains(ret.1));
            }
        }

        property! {
            distinct_event_timestamps(first: Receipt, second: Receipt) {
                have events >= set { first };
                have events >= set { second };
                require first.0 != second.0;
                assert(first.1 != second.1);
            }
        }

        property! {
            recycled_refusal_bound(event: Receipt) {
                have events >= set { event };
                require event.2.full();
                assert(pre.capacity + 2 * event.2.completed_returns.len() < pre.issued);
            }
        }

        property! {
            unspent_recycled_refusal_bound(event: Receipt, call: nat, request: CreditRequest) {
                have events >= set { event };
                have calls >= [call => request];
                require event.2.full();
                assert(pre.capacity + 2 * event.2.completed_returns.len() + 1 < pre.issued) by {
                    assert(pre.calls.dom().contains(call));
                    assert(pre.calls.dom().remove(call).len() + 1 == pre.calls.dom().len());
                };
            }
        }

        property! {
            distinct_grants(first: Receipt, second: Receipt) {
                have events >= set { first };
                have events >= set { second };
                require first.2.granted() && second.2.granted() && first != second;
                assert(4 <= pre.capacity + pre.issued) by {
                    let all = grants(pre.events);
                    assert(all.contains(first) && all.contains(second));
                    assert(all.remove(first).contains(second));
                    assert(all.remove(first).len() + 1 == all.len());
                    assert(all.remove(first).len() > 0);
                };
            }
        }

        property! {
            unspent_distinct_grants(first: Receipt, second: Receipt, call: nat, request: CreditRequest) {
                have events >= set { first };
                have events >= set { second };
                have calls >= [call => request];
                require first.2.granted() && second.2.granted() && first != second;
                assert(5 <= pre.capacity + pre.issued) by {
                    assert(pre.calls.dom().contains(call));
                    assert(pre.calls.dom().remove(call).len() + 1 == pre.calls.dom().len());
                    let all = grants(pre.events);
                    assert(all.contains(first) && all.contains(second));
                    assert(all.remove(first).contains(second));
                    assert(all.remove(first).len() + 1 == all.len());
                    assert(all.remove(first).len() > 0);
                };
            }
        }

        property! {
            credit_count_valid() {
                assert(pre.available <= pre.capacity);
            }
        }

        property! {
            credit_has_room(idx: nat) {
                have pending_credit >= (Multiset::singleton(idx));
                assert(pre.available < pre.capacity);
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self, capacity: nat, words: Map<nat, u64>, first: nat) {
            assert(grants(post.events) =~= Set::<Receipt>::empty());
            assert(admissions(post.events) =~= Set::<Receipt>::empty());
            assert(Set::<nat>::empty().len() == 0);
            assert(Multiset::<nat>::empty().len() == 0);
        }

        #[inductive(issue)]
        fn issue_inductive(pre: Self, post: Self, request: CreditRequest) {
            assert(post.calls.dom() =~= pre.calls.dom().insert(pre.issued));
        }

        #[inductive(reserve)]
        fn reserve_inductive(pre: Self, post: Self, call: nat, timestamp: nat) {
            assert(post.calls.dom() =~= pre.calls.dom().remove(call));
            let event = (call, timestamp, CreditEvent::admission(pre.available, pre.last_credit.1));
            assert(!pre.events.contains(event));
            assert(!admissions(pre.events).contains(event));
            assert(admissions(post.events) =~= admissions(pre.events).insert(event));
            assert(grants(post.events) =~= grants(pre.events).insert(event));
            assert forall|ret: Receipt, later: Receipt|
                #[trigger] post.events.contains(ret) && #[trigger] post.events.contains(later)
                    && ret.2.returned_slot.is_some() && ret.1 < later.1
                implies later.2.completed_returns.contains(ret.1) by {
                if later == event {
                    assert(pre.events.contains(ret));
                    assert(pre.last_credit.1.contains(ret.1));
                }
            };
        }

        #[inductive(refuse)]
        fn refuse_inductive(pre: Self, post: Self, call: nat, timestamp: nat) {
            assert(post.calls.dom() =~= pre.calls.dom().remove(call));
            assert(grants(post.events) =~= grants(pre.events));
            let event = (call, timestamp, CreditEvent::admission(0, pre.last_credit.1));
            assert(!pre.events.contains(event));
            assert(!admissions(pre.events).contains(event));
            assert(admissions(post.events) =~= admissions(pre.events).insert(event));
            assert forall|ret: Receipt, later: Receipt|
                #[trigger] post.events.contains(ret) && #[trigger] post.events.contains(later)
                    && ret.2.returned_slot.is_some() && ret.1 < later.1
                implies later.2.completed_returns.contains(ret.1) by {
                if later == event {
                    assert(pre.events.contains(ret));
                    assert(pre.last_credit.1.contains(ret.1));
                }
            };
        }

        #[inductive(claim)]
        fn claim_inductive(pre: Self, post: Self, idx: nat, old: u64, count: nat, stamped: WordStamps) {
            let word = word_of(idx);
            let new = old & !(1u64 << bit_of(idx));
            assert(post.words =~= pre.words.insert(word, (new, count + 1)));
            assert forall|w: nat| #[trigger] post.words.dom().contains(w) implies post.words[w].1 <= post.edits by {
                assert(pre.words.dom().contains(w));
            }
            assert(post.owned.dom() =~= pre.owned.dom().insert(idx));
            assert(post.owned.dom().len() == pre.owned.dom().len() + 1);
            assert forall|other: nat| other < post.capacity implies
                #[trigger] post.owned.dom().contains(other)
                    == !is_free(post.words[word_of(other)].0, bit_of(other)) by {
                if word_of(other) == word {
                    change_bit(old, new, idx, other, false);
                }
            }
            assert forall|w: nat, bit: u64|
                post.words.dom().contains(w) && bit < 64 && w * 64 + bit >= post.capacity
                    implies !(#[trigger] is_free(post.words[w].0, bit)) by {
                if w == word {
                    let changed = bit_of(idx);
                    assert(is_free(new, bit) ==> is_free(old, bit)) by (bit_vector)
                        requires new == old & !(1u64 << changed), bit < 64;
                }
            }
        }

        #[inductive(publish_return)]
        fn publish_return_inductive(pre: Self, post: Self, idx: nat, old: u64, count: nat,
            stamped: WordStamps, publication: Stamp)
        {
            assert forall|entry: (nat, Stamp)| #[trigger] post.publications.contains(entry)
                implies covers(post.stamps[word_of(entry.0)].get(bit_of(entry.0)), entry.1) by {
                if entry == (idx, publication) {
                    ThreadView::contains_refl(publication.1);
                } else {
                    assert(pre.publications.contains(entry));
                    if entry.0 == idx {
                        assert(covers(stamped.get(bit_of(idx)), entry.1));
                        assert(covers(Some(publication), stamped[bit_of(idx)]));
                        ThreadView::contains_trans(publication.1, stamped[bit_of(idx)].1, entry.1.1);
                    } else if word_of(entry.0) == word_of(idx) {
                        assert(bit_of(entry.0) != bit_of(idx));
                    }
                }
            }
            assert forall|other: nat| #[trigger] post.owned.dom().contains(other) implies
                post.owned[other] == post.stamps[word_of(other)].get(bit_of(other)) by {
                if word_of(other) == word_of(idx) {
                    assert(other != idx);
                    assert(bit_of(other) != bit_of(idx));
                }
            }
            assert(post.pending_credit.len() == pre.pending_credit.len() + 1);
            let word = word_of(idx);
            let new = old | (1u64 << bit_of(idx));
            assert(post.words =~= pre.words.insert(word, (new, count + 1)));
            assert forall|w: nat| #[trigger] post.words.dom().contains(w) implies post.words[w].1 <= post.edits by {
                assert(pre.words.dom().contains(w));
            }
            assert(post.owned.dom() =~= pre.owned.dom().remove(idx));
            assert(post.owned.dom().len() + 1 == pre.owned.dom().len());
            assert forall|other: nat| other < post.capacity implies
                #[trigger] post.owned.dom().contains(other)
                    == !is_free(post.words[word_of(other)].0, bit_of(other)) by {
                if word_of(other) == word {
                    change_bit(old, new, idx, other, true);
                }
            }
            assert forall|w: nat, bit: u64|
                post.words.dom().contains(w) && bit < 64 && w * 64 + bit >= post.capacity
                    implies !(#[trigger] is_free(post.words[w].0, bit)) by {
                if w == word {
                    assert(idx == word * 64 + bit_of(idx));
                    assert(bit != bit_of(idx));
                    let changed = bit_of(idx);
                    assert(is_free(new, bit) == is_free(old, bit)) by (bit_vector)
                        requires new == old | (1u64 << changed), bit != changed, bit < 64;
                }
            }
        }

        #[inductive(credit_return)]
        fn credit_return_inductive(pre: Self, post: Self, idx: nat, call: nat, timestamp: nat) {
            assert(post.pending_credit.len() + 1 == pre.pending_credit.len());
            assert(post.calls.dom() =~= pre.calls.dom().remove(call));
            assert(grants(post.events) =~= grants(pre.events));
            assert(admissions(post.events) =~= admissions(pre.events));
            assert(!pre.last_credit.1.contains(timestamp));
            assert(post.last_credit.1.len() == pre.last_credit.1.len() + 1);
            let event = (call, timestamp, CreditEvent {
                before: pre.available,
                returned_slot: Some(idx),
                completed_returns: pre.last_credit.1,
            });
            assert forall|e: Receipt| #[trigger] post.events.contains(e) implies {
                &&& e.2.completed_returns.subset_of(post.last_credit.1)
                &&& (forall|t: nat| #[trigger] post.last_credit.1.contains(t) && t < e.1
                    ==> e.2.completed_returns.contains(t))
                &&& (e.2.returned_slot.is_some() ==> post.last_credit.1.contains(e.1))
            } by {
                if e == event {
                    assert(e.2.completed_returns.subset_of(post.last_credit.1));
                } else {
                    assert(pre.events.contains(e));
                    assert(e.1 <= pre.last_credit.0);
                    assert(e.2.completed_returns.subset_of(post.last_credit.1));
                }
            };
            assert forall|ret: Receipt, later: Receipt|
                #[trigger] post.events.contains(ret) && #[trigger] post.events.contains(later)
                    && ret.2.returned_slot.is_some() && ret.1 < later.1
                implies later.2.completed_returns.contains(ret.1) by {
                if later == event {
                    assert(pre.events.contains(ret));
                    assert(pre.last_credit.1.contains(ret.1));
                }
            };
        }
    }
}

objective_tokens!(Availability {
    available,
    reserved,
    owned,
    words,
    pending_credit,
    events,
    awaiting,
    last_credit,
    stamps,
    snapshots,
    publications
});

verus! {

pub type AvailabilityState = Availability::State;

pub proof fn subset_len_le(a: Set<nat>, b: Set<nat>)
    requires
        a.subset_of(b),
    ensures
        a.len() <= b.len(),
    decreases b.len(),
{
    if !a.is_empty() {
        let x = a.choose();
        assert(b.contains(x));
        subset_len_le(a.remove(x), b.remove(x));
    }
}

pub proof fn reserved_has_free_bit(state: AvailabilityState)
    requires
        state.partition(),
        state.valid_slots(),
        state.bits_are_ownership(),
        state.reserved > 0,
    ensures exists|idx: nat| idx < state.capacity
        && is_free(#[trigger] state.words[word_of(idx)].0, bit_of(idx)),
{
    let range = Set::<nat>::range(0, state.capacity);
    range_set_properties(0nat, state.capacity);
    if !(exists|idx: nat| idx < state.capacity
        && is_free(#[trigger] state.words[word_of(idx)].0, bit_of(idx))) {
        assert forall|idx: nat| #[trigger] range.contains(idx) <==> state.owned.dom().contains(idx) by {
            if idx < state.capacity {
                assert(!is_free(state.words[word_of(idx)].0, bit_of(idx)));
                assert(state.owned.dom().contains(idx));
            }
        }
        assert(state.owned.dom() =~= range);
        assert(state.owned.dom().len() == state.capacity);
    }
}

} // verus!
