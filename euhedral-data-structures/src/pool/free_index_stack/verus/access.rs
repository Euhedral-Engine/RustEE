// verus: proven
//! A private caller tracks the bitmap until the owner permits shared updates.

use super::{initial_value, set_bit, word_count, word_width};
use crate::pool::banked_lifo::dispatch::RosterAccess;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

euhedral_weak_memory::objective_tokens!(bitmap_access {
    Instance,
    words,
    private,
    shared
});

tokenized_state_machine! {
    bitmap_access {
        fields {
            #[sharding(map)]
            pub words: Map<nat, u64>,
            #[sharding(option)]
            pub private: Option<Map<nat, u64>>,
            #[sharding(persistent_map)]
            pub shared: Map<(), ()>,
        }

        #[invariant]
        pub fn exclusive(&self) -> bool {
            self.private.is_some() == !self.shared.dom().contains(())
        }

        #[invariant]
        pub fn current(&self) -> bool {
            self.private.is_some() ==> self.private.unwrap() == self.words
        }

        init! {
            initialize(bits: Map<nat, u64>) {
                init words = bits;
                init private = Some(bits);
                init shared = Map::empty();
            }
        }

        transition! {
            update_private(word: nat, before: u64, after: u64, known: Map<nat, u64>) {
                remove words -= [word => before];
                remove private -= Some(known);
                assert(known.dom().contains(word));
                assert(known[word] == before);
                add words += [word => after];
                add private += Some(known.insert(word, after));
            }
        }

        transition! {
            publish(known: Map<nat, u64>) {
                remove private -= Some(known);
                add shared (union)= [() => ()];
            }
        }

        transition! {
            update_shared(word: nat, before: u64, after: u64) {
                remove words -= [word => before];
                have shared >= [() => ()];
                add words += [word => after];
            }
        }

        property! {
            agrees(word: nat, bits: u64, known: Map<nat, u64>) {
                have words >= [word => bits];
                have private >= Some(known);
                assert(known.dom().contains(word) && known[word] == bits);
            }
        }

        property! {
            incompatible(known: Map<nat, u64>) {
                have private >= Some(known);
                have shared >= [() => ()];
                assert(false);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, bits: Map<nat, u64>) {}

        #[inductive(update_private)]
        fn update_private_inductive(pre: Self, post: Self, word: nat, before: u64, after: u64, known: Map<nat, u64>) {
            assert(post.words =~= known.insert(word, after));
        }

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, known: Map<nat, u64>) {}

        #[inductive(update_shared)]
        fn update_shared_inductive(pre: Self, post: Self, word: nat, before: u64, after: u64) {}
    }
}

verus! {

pub(in crate::pool) type WordRight = bitmap_access::words;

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

pub(in crate::pool) open spec fn initial_words(capacity: nat, full: bool) -> Map<nat, u64> {
    Map::new(Set::<nat>::range(0, word_count(capacity)), |i: nat| initial_value(word_width(capacity, i), full))
}

/// The constructor gives one private permission. Sharing permanently ends its exclusive phase.
pub tracked struct FreeIndexAccess {
    tracked instance: bitmap_access::Instance,
    tracked private: Option<bitmap_access::private>,
    tracked shared: Option<bitmap_access::shared>,
    tracked roster: RosterAccess,
    ghost capacity: u32,
}

impl FreeIndexAccess {
    pub closed spec fn private(self) -> bool { self.private.is_some() }

    pub(in crate::pool) closed spec fn bitmap_id(self) -> InstanceId { self.instance.id() }

    pub(in crate::pool) closed spec fn roster_id(self) -> InstanceId { self.roster.id() }

    pub(in crate::pool) closed spec fn capacity(self) -> u32 { self.capacity }

    pub closed spec fn id(self) -> (InstanceId, InstanceId, u32) {
        (self.instance.id(), self.roster.id(), self.capacity)
    }

    pub(in crate::pool) closed spec fn roster_state(self) -> RosterAccess { self.roster }

    pub(in crate::pool) closed spec fn bitmap_tokens(
        self,
    ) -> (bitmap_access::Instance, Option<bitmap_access::private>, Option<bitmap_access::shared>, u32) {
        (self.instance, self.private, self.shared, self.capacity)
    }

    pub(in crate::pool) closed spec fn bitmap_tokens_valid(self) -> bool {
        &&& self.private.is_some() == self.shared.is_none()
        &&& self.private.is_some() ==> self.private.unwrap().instance_id() == self.bitmap_id()
        &&& self.shared.is_some() ==> self.shared.unwrap().instance_id() == self.bitmap_id()
    }

    pub(in crate::pool) closed spec fn bitmap_valid(self) -> bool {
        &&& self.bitmap_tokens_valid()
        &&& self.roster.valid() && !self.roster.scoped()
        &&& self.roster.private() == self.private()
        &&& self.roster.head_count() == 1
    }

    pub(in crate::pool) closed spec fn words(self) -> Map<nat, u64> {
        self.private.unwrap().value()
    }

    /// The private permission tracks each in-range bit until the caller shares it.
    pub closed spec fn checked_out(self, idx: u32) -> bool
        recommends self.private(),
    {
        let word = idx as nat / 64;
        self.words().dom().contains(word) && set_bit(self.words()[word], idx & 63)
    }

    /// Available indices in pop order, while the caller retains exclusive access.
    pub closed spec fn order(self) -> Seq<u32> {
        self.roster.order(0)
    }

    pub(in crate::pool) proof fn observe_bit(
        tracked &self, idx: u32, tracked right: &WordRight,
    )
        requires
            self.bitmap_valid(), self.private(), right.instance_id() == self.bitmap_id(),
            right.key() == idx as nat / 64,
        ensures self.checked_out(idx) == set_bit(right.value(), idx & 63),
    {
        self.instance.agrees(right.key(), right.value(), self.words(), right, self.private.tracked_borrow());
    }

    pub(in crate::pool) proof fn project_bitmap(self)
        requires self.bitmap_valid(),
        ensures
            self.id() == (self.bitmap_id(), self.roster_id(), self.capacity()),
            self.order() == self.roster_state().order(0),
    {}

    /// Whether every in-range index is currently checked out.
    pub open spec fn all_checked_out(self, capacity: u32) -> bool
        recommends self.private(),
    {
        forall|idx: u32| idx < capacity ==> #[trigger] self.checked_out(idx)
    }

    pub(in crate::pool) open spec fn checked_out_set(self) -> Set<nat> {
        Set::<nat>::range(0, self.capacity() as nat).filter(|idx: nat| self.checked_out(idx as u32))
    }

    pub(in crate::pool) closed spec fn balanced(self) -> bool {
        &&& self.words().dom() == Set::<nat>::range(0, word_count(self.capacity as nat))
        &&& self.order().len() == self.roster.count(0)
        &&& self.roster.count(0) + self.checked_out_set().len() == self.capacity as nat
        &&& forall|idx: u32| idx < self.capacity ==> !self.checked_out(idx) == #[trigger] self.order().contains(idx)
    }

    pub closed spec fn valid(self) -> bool {
        &&& self.bitmap_valid()
        &&& self.private() ==> self.balanced()
    }

    pub(in crate::pool) proof fn eq_from_parts(self, other: Self)
        requires
            self.bitmap_tokens() == other.bitmap_tokens(),
            self.roster_state() == other.roster_state(),
        ensures
            self == other,
    {}

    pub(in crate::pool) proof fn project_valid(self)
        requires self.valid(),
        ensures
            self.bitmap_valid(),
            self.id() == (self.bitmap_id(), self.roster_id(), self.capacity()),
            self.private() ==> self.balanced(),
            self.order() == self.roster_state().order(0),
    {}

    pub(in crate::pool) proof fn start(
        tracked instance: bitmap_access::Instance, tracked private: Option<bitmap_access::private>,
        tracked roster: RosterAccess, capacity: u32, full: bool,
    ) -> (tracked access: Self)
        requires
            private.is_some(),
            private.unwrap().instance_id() == instance.id(),
            private.unwrap().value() == initial_words(capacity as nat, full),
            roster.valid(), roster.private(), roster.head_count() == 1,
            roster.count(0) == if full { capacity as nat } else { 0nat },
            roster.order(0).len() == roster.count(0),
            forall|i: int| 0 <= i < roster.order(0).len() ==> #[trigger] roster.order(0)[i] == i,
        ensures
            access.valid(), access.private(),
            access.words() == private.unwrap().value(),
            access.bitmap_id() == instance.id(),
            access.roster_id() == roster.id(),
            access.capacity() == capacity,
            access.id() == (instance.id(), roster.id(), capacity),
            access.starts(access.id(), capacity, full),
    {
        let tracked access = Self { instance, private, shared: None, roster, capacity };
        range_set_properties(0, capacity as nat);
        assert forall|idx: u32| idx < capacity implies #[trigger] access.checked_out(idx) == !full by {
            access.initial_index(capacity as nat, full, idx);
        };
        assert forall|idx: u32| idx < capacity implies !access.checked_out(idx) == #[trigger] access.order().contains(idx) by {
            if full {
                assert(access.order()[idx as int] == idx);
            }
        }
        if full {
            assert(access.checked_out_set() =~= Set::empty());
        } else {
            assert(access.checked_out_set() =~= Set::<nat>::range(0, capacity as nat));
        }
        access
    }

    /// Consume either the initial permission or one shared permission to authorize two callers.
    pub proof fn share(tracked self) -> (tracked pair: (Self, Self))
        requires self.valid(),
        ensures
            pair.0.valid(), pair.1.valid(), !pair.0.private(), !pair.1.private(),
            pair.0.id() == self.id(), pair.1.id() == self.id(),
    {
        let tracked Self { instance, private, shared, roster, capacity } = self;
        let tracked right = if private.is_some() {
            let tracked known = private.tracked_unwrap();
            instance.publish(known.value(), known)
        } else {
            shared.tracked_unwrap()
        };
        let tracked (roster_left, roster_right) = roster.share();
        let tracked peer = Self {
            instance: instance.clone(), private: None, shared: Some(right.clone()),
            roster: roster_right, capacity,
        };
        (Self { instance, private: None, shared: Some(right), roster: roster_left, capacity }, peer)
    }

    pub proof fn excludes_shared(tracked &self, tracked peer: &Self)
        requires self.valid(), peer.valid(), self.id() == peer.id(), self.private(),
        ensures peer.private(),
    {
        if !peer.private() {
            self.instance.incompatible(self.words(), self.private.tracked_borrow(), peer.shared.tracked_borrow());
        }
    }

    pub(in crate::pool) proof fn take_roster(tracked &mut self) -> (tracked out: RosterAccess)
        requires old(self).bitmap_valid(),
        ensures
            out == old(self).roster_state(),
            out.valid(), !out.scoped(), out.id() == old(self).roster_id(),
            out.head_count() == 1, out.private() == old(self).private(),
            final(self).bitmap_tokens_valid(),
            final(self).bitmap_tokens() == old(self).bitmap_tokens(),
            final(self).bitmap_id() == old(self).bitmap_id(),
            final(self).roster_id() == old(self).roster_id(),
            final(self).capacity() == old(self).capacity(),
            final(self).id() == old(self).id(),
            final(self).private() == old(self).private(),
            final(self).roster_state().id() == old(self).roster_id(),
            final(self).roster_state().head_count() == 1,
    {
        self.roster.take_out()
    }

    pub(in crate::pool) proof fn put_roster(tracked &mut self, tracked value: RosterAccess)
        requires
            old(self).bitmap_tokens_valid(),
            old(self).roster_state().head_count() == 1,
            value.valid(), !value.scoped(), value.id() == old(self).roster_id(),
            value.head_count() == 1, value.private() == old(self).private(),
        ensures
            final(self).bitmap_valid(),
            final(self).bitmap_tokens() == old(self).bitmap_tokens(),
            final(self).bitmap_id() == old(self).bitmap_id(),
            final(self).roster_id() == old(self).roster_id(),
            final(self).capacity() == old(self).capacity(),
            final(self).id() == old(self).id(),
            final(self).private() == old(self).private(),
            final(self).roster_state() == value,
    {
        self.roster.put_back(value);
    }

    pub(in crate::pool) proof fn advance(tracked &mut self, tracked word: WordRight, after: u64) -> (tracked next: WordRight)
        requires old(self).bitmap_valid(), word.instance_id() == old(self).bitmap_id(),
        ensures
            final(self).id() == old(self).id(), final(self).bitmap_valid(),
            final(self).bitmap_id() == old(self).bitmap_id(),
            final(self).roster_id() == old(self).roster_id(),
            final(self).capacity() == old(self).capacity(),
            final(self).private() == old(self).private(),
            final(self).roster_state() == old(self).roster_state(),
            next.instance_id() == word.instance_id(), next.key() == word.key(), next.value() == after,
            old(self).private() ==> {
                &&& old(self).words().dom().contains(word.key())
                &&& old(self).words()[word.key()] == word.value()
                &&& final(self).words() == old(self).words().insert(word.key(), after)
            },
    {
        if self.private.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut self.private);
            let tracked known = taken.tracked_unwrap();
            let tracked (Tracked(updated), Tracked(private)) =
                self.instance.update_private(word.key(), word.value(), after, known.value(), word, known);
            self.private = Some(private);
            updated
        } else {
            self.instance.update_shared(word.key(), word.value(), after, word, self.shared.tracked_borrow())
        }
    }
}

impl FreeIndexAccess {
    pub(in crate::pool) open spec fn advanced(self, next: Self, word: nat, before: u64, after: u64) -> bool {
        &&& next.bitmap_valid() && next.id() == self.id() && next.private() == self.private()
        &&& next.bitmap_id() == self.bitmap_id() && next.roster_id() == self.roster_id() && next.capacity() == self.capacity()
        &&& next.roster_state() == self.roster_state()
        &&& self.private() ==> {
            &&& self.words().dom().contains(word) && self.words()[word] == before
            &&& next.words() == self.words().insert(word, after)
        }
    }

    pub open spec fn starts(self, id: (InstanceId, InstanceId, u32), capacity: u32, full: bool) -> bool {
        &&& self.valid() && self.id() == id && self.private()
        &&& self.order().len() == if full { capacity as nat } else { 0nat }
        &&& forall|i: int| 0 <= i < self.order().len() ==> #[trigger] self.order()[i] == i
        &&& forall|idx: u32| idx < capacity ==> #[trigger] self.checked_out(idx) == !full
    }

    pub open spec fn after_return(self, next: Self, idx: u32, capacity: u32, accepted: bool) -> bool {
        &&& next.valid() && next.id() == self.id() && next.private() == self.private()
        &&& self.private() && accepted ==> next.order().len() > 0 && next.order()[0] == idx
        &&& self.private() ==> next.order() == if accepted { seq![idx] + self.order() } else { self.order() }
        &&& idx >= capacity ==> !accepted && next == self
        &&& self.private() && idx < capacity ==> {
            &&& accepted == self.checked_out(idx) && !next.checked_out(idx)
            &&& forall|other: u32| other < capacity && other != idx ==> #[trigger] next.checked_out(other) == self.checked_out(other)
        }
    }

    pub open spec fn after_checkout(self, next: Self, idx: u32, capacity: u32) -> bool {
        &&& next.valid() && next.id() == self.id() && next.private() == self.private()
        &&& self.private() ==> {
            &&& self.order().len() > 0 && self.order()[0] == idx
            &&& self.order() == seq![idx] + next.order()
            &&& !self.checked_out(idx) && next.checked_out(idx)
            &&& forall|other: u32| other < capacity && other != idx ==> #[trigger] next.checked_out(other) == self.checked_out(other)
        }
    }

    pub(in crate::pool) open spec fn bitmap_after_return(self, next: Self, idx: u32, capacity: u32, accepted: bool) -> bool {
        &&& next.bitmap_valid() && next.id() == self.id() && next.private() == self.private()
        &&& next.bitmap_id() == self.bitmap_id() && next.roster_id() == self.roster_id() && next.capacity() == self.capacity()
        &&& next.roster_state() == self.roster_state()
        &&& self.private() ==> next.words().dom() == self.words().dom()
        &&& idx >= capacity ==> !accepted && next == self
        &&& self.private() && idx < capacity ==> {
            &&& accepted == self.checked_out(idx) && !next.checked_out(idx)
            &&& forall|other: u32| other < capacity && other != idx ==> #[trigger] next.checked_out(other) == self.checked_out(other)
        }
    }

    pub(in crate::pool) open spec fn bitmap_after_checkout(self, next: Self, idx: u32, capacity: u32) -> bool {
        &&& next.bitmap_valid() && next.id() == self.id() && next.private() == self.private()
        &&& next.bitmap_id() == self.bitmap_id() && next.roster_id() == self.roster_id() && next.capacity() == self.capacity()
        &&& next.roster_state() == self.roster_state()
        &&& self.private() ==> next.words().dom() == self.words().dom()
        &&& self.private() ==> {
            &&& !self.checked_out(idx) && next.checked_out(idx)
            &&& forall|other: u32| other < capacity && other != idx ==> #[trigger] next.checked_out(other) == self.checked_out(other)
        }
    }

    pub(in crate::pool) proof fn rebalance_after_return(self, mid: Self, next: Self, idx: u32, accepted: bool)
        requires
            self.valid(),
            self.bitmap_after_return(mid, idx, self.capacity(), accepted),
            next.bitmap_valid(),
            if accepted {
                &&& next.bitmap_tokens() == mid.bitmap_tokens()
                &&& next.id() == self.id()
                &&& self.roster_state().advanced(next.roster_state(), 0, 1int)
                &&& self.private() ==> {
                    let first = next.order()[0];
                    &&& next.order().no_duplicates()
                    &&& first < self.capacity()
                    &&& !next.checked_out(first)
                }
            } else {
                next == mid
            },
        ensures
            self.after_return(next, idx, self.capacity(), accepted),
    {
        if self.private() && idx < self.capacity() {
            let full_range = Set::<nat>::range(0, self.capacity() as nat);
            range_set_properties(0, self.capacity() as nat);
            assert(self.checked_out_set().subset_of(full_range));
            subset_len_le(self.checked_out_set(), full_range);
            assert forall|k: u32| k < self.capacity() implies #[trigger] next.checked_out(k) == mid.checked_out(k) by {}
            if accepted {
                let first = next.order()[0];
                if first != idx {
                    assert(!self.checked_out(first));
                    assert(self.order().contains(first));
                    let i = choose|i: int| 0 <= i < self.order().len() && self.order()[i] == first;
                    assert(next.order()[i + 1] == first);
                    assert(false);
                }
                assert(next.order() =~= seq![idx] + self.order());
                assert forall|k: u32| k < self.capacity() implies !next.checked_out(k) == #[trigger] next.order().contains(k) by {
                    assert(next.order().contains(k) == (k == idx || self.order().contains(k))) by {
                        if next.order().contains(k) {
                            let i = choose|i: int| 0 <= i < next.order().len() && next.order()[i] == k;
                            if i > 0 {
                                assert(self.order()[i - 1] == k);
                            }
                        } else if self.order().contains(k) {
                            let i = choose|i: int| 0 <= i < self.order().len() && self.order()[i] == k;
                            assert(next.order()[i + 1] == k);
                        }
                    }
                }
                assert(self.checked_out_set().contains(idx as nat));
                assert forall|k: nat| #[trigger] next.checked_out_set().contains(k)
                    <==> self.checked_out_set().remove(idx as nat).contains(k) by {
                    if k < self.capacity() as nat {
                        let k32 = k as u32;
                        assert(k32 as nat == k);
                        assert(next.checked_out(k32) == mid.checked_out(k32));
                    }
                }
                assert(next.checked_out_set() =~= self.checked_out_set().remove(idx as nat));
                assert(next.checked_out_set().len() + 1 == self.checked_out_set().len());
            } else {
                assert(!self.checked_out_set().contains(idx as nat));
                assert(next.checked_out_set() =~= self.checked_out_set());
                assert(next.order() == self.order());
                assert forall|k: u32| k < self.capacity() implies !next.checked_out(k) == #[trigger] next.order().contains(k) by {
                    assert(next.checked_out(k) == self.checked_out(k));
                    assert(!self.checked_out(k) == self.order().contains(k));
                }
            }
            assert(next.balanced());
        } else if idx >= self.capacity() {
            assert(next == self);
        }
    }

    pub(in crate::pool) proof fn rebalance_after_checkout(self, mid: Self, next: Self, idx: u32)
        requires
            self.valid(),
            idx < self.capacity(),
            mid.bitmap_valid(),
            mid.bitmap_tokens() == self.bitmap_tokens(),
            mid.id() == self.id(),
            self.private() ==> self.roster_state().count(0) > 0,
            self.roster_state().advanced(mid.roster_state(), 0, -1int),
            mid.bitmap_after_checkout(next, idx, self.capacity()),
            self.private() ==> !next.order().contains(idx),
        ensures
            self.after_checkout(next, idx, self.capacity()),
    {
        if self.private() {
            let full_range = Set::<nat>::range(0, self.capacity() as nat);
            range_set_properties(0, self.capacity() as nat);
            assert(self.checked_out_set().subset_of(full_range));
            subset_len_le(self.checked_out_set(), full_range);
            assert(self.order().contains(idx));
            let pos = choose|pos: int| 0 <= pos < self.order().len() && self.order()[pos] == idx;
            if pos != 0 {
                assert(next.order()[pos - 1] == idx);
                assert(false);
            }
            assert(self.order() =~= seq![idx] + next.order());
            assert forall|k: u32| k < self.capacity() implies !next.checked_out(k) == #[trigger] next.order().contains(k) by {
                if k != idx {
                    if self.order().contains(k) {
                        let i = choose|i: int| 0 <= i < self.order().len() && self.order()[i] == k;
                        assert(next.order()[i - 1] == k);
                    } else if next.order().contains(k) {
                        let i = choose|i: int| 0 <= i < next.order().len() && next.order()[i] == k;
                        assert(self.order()[i + 1] == k);
                    }
                }
            }
            assert(!self.checked_out_set().contains(idx as nat));
            assert(next.checked_out_set() =~= self.checked_out_set().insert(idx as nat));
            assert(next.checked_out_set().len() == self.checked_out_set().len() + 1);
            assert(next.balanced());
        }
    }

    pub(in crate::pool) proof fn empty_implies_all_checked_out(self)
        requires
            self.valid(),
            self.private(),
            self.roster_state().count(0) == 0,
        ensures
            self.all_checked_out(self.capacity()), self.order().len() == 0,
    {
        let full_range = Set::<nat>::range(0, self.capacity() as nat);
        range_set_properties(0, self.capacity() as nat);
        assert(self.checked_out_set().subset_of(full_range));
        assert(self.checked_out_set().len() == self.capacity() as nat);
        assert forall|idx: u32| idx < self.capacity() implies #[trigger] self.checked_out(idx) by {
            if !self.checked_out(idx) {
                let reduced = full_range.remove(idx as nat);
                assert(full_range.contains(idx as nat));
                assert(self.checked_out_set().subset_of(reduced));
                subset_len_le(self.checked_out_set(), reduced);
                assert(reduced.len() + 1 == self.capacity() as nat);
                assert(false);
            }
        }
    }

    pub(in crate::pool) proof fn initial_index(self, capacity: nat, full: bool, idx: u32)
        requires self.private(), self.words() == initial_words(capacity, full), idx < capacity,
        ensures self.checked_out(idx) == !full,
    {
        let word = (idx as usize) >> 6;
        let bit = idx & 63;
        super::word_for_index(capacity, idx, word, bit);
        range_set_properties(0, word_count(capacity));
        let width = word_width(capacity, word as nat);
        super::initial_bits(initial_value(width, full), width, full);
    }

    pub(in crate::pool) proof fn updated_index(self, next: Self, idx: u32, before: u64, checkout: bool)
        requires
            self.advanced(next, idx as nat / 64, before, if checkout {
                before | (1u64 << (idx & 63))
            } else { before & !(1u64 << (idx & 63)) }),
            self.private(),
        ensures
            self.checked_out(idx) == set_bit(before, idx & 63),
            next.checked_out(idx) == checkout,
            next.words().dom() == self.words().dom(),
            forall|other: u32| other != idx ==> #[trigger] next.checked_out(other) == self.checked_out(other),
    {
        let bit = idx & 63;
        let after = if checkout { before | (1u64 << bit) } else { before & !(1u64 << bit) };
        assert(next.words().dom() =~= self.words().dom());
        assert(set_bit(after, bit) == checkout) by (bit_vector)
            requires bit == idx & 63, after == if checkout { before | (1u64 << bit) } else { before & !(1u64 << bit) };
        assert forall|other: u32| other != idx implies #[trigger] next.checked_out(other) == self.checked_out(other) by {
            if other as nat / 64 == idx as nat / 64 {
                let mask = other & 63;
                assert(mask != bit) by (bit_vector)
                    requires other != idx, other / 64 == idx / 64, mask == other & 63, bit == idx & 63;
                assert(set_bit(after, mask) == set_bit(before, mask)) by (bit_vector)
                    requires mask != bit, mask == other & 63, bit == idx & 63,
                        after == if checkout { before | (1u64 << bit) } else { before & !(1u64 << bit) };
            }
        }
    }
}
} // verus!
