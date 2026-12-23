// verus: proven
//! A private caller tracks the bitmap until the owner permits shared updates.

use super::{initial_value, set_bit, word_count, word_width};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::modes::tracked_swap;
use vstd::prelude::*;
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

pub(in crate::pool) open spec fn initial_words(capacity: nat, full: bool) -> Map<nat, u64> {
    Map::new(Set::<nat>::range(0, word_count(capacity)), |i: nat| initial_value(word_width(capacity, i), full))
}

/// The constructor gives one private permission. Sharing permanently ends its exclusive phase.
pub tracked struct FreeIndexAccess {
    tracked instance: bitmap_access::Instance,
    tracked private: Option<bitmap_access::private>,
    tracked shared: Option<bitmap_access::shared>,
}

impl FreeIndexAccess {
    pub closed spec fn private(self) -> bool { self.private.is_some() }

    pub closed spec fn id(self) -> InstanceId { self.instance.id() }

    pub closed spec fn valid(self) -> bool {
        &&& self.private.is_some() == self.shared.is_none()
        &&& self.private.is_some() ==> self.private.unwrap().instance_id() == self.id()
        &&& self.shared.is_some() ==> self.shared.unwrap().instance_id() == self.id()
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

    pub(in crate::pool) proof fn start(
        tracked instance: bitmap_access::Instance, tracked private: Option<bitmap_access::private>,
    ) -> (tracked access: Self)
        requires private.is_some(), private.unwrap().instance_id() == instance.id(),
        ensures access.valid(), access.private(), access.words() == private.unwrap().value(), access.id() == instance.id(),
    {
        Self { instance, private, shared: None }
    }

    /// Consume either the initial permission or one shared permission to authorize two callers.
    pub proof fn share(tracked self) -> (tracked pair: (Self, Self))
        requires self.valid(),
        ensures
            pair.0.valid(), pair.1.valid(), !pair.0.private(), !pair.1.private(),
            pair.0.id() == self.id(), pair.1.id() == self.id(),
    {
        let tracked Self { instance, private, shared } = self;
        let tracked right = if private.is_some() {
            let tracked known = private.tracked_unwrap();
            instance.publish(known.value(), known)
        } else {
            shared.tracked_unwrap()
        };
        let tracked peer = Self { instance: instance.clone(), private: None, shared: Some(right.clone()) };
        (Self { instance, private: None, shared: Some(right) }, peer)
    }

    pub proof fn excludes_shared(tracked &self, tracked peer: &Self)
        requires self.valid(), peer.valid(), self.id() == peer.id(), self.private(),
        ensures peer.private(),
    {
        if !peer.private() {
            self.instance.incompatible(self.words(), self.private.tracked_borrow(), peer.shared.tracked_borrow());
        }
    }

    pub(in crate::pool) proof fn advance(tracked &mut self, tracked word: WordRight, after: u64) -> (tracked next: WordRight)
        requires old(self).valid(), word.instance_id() == old(self).id(),
        ensures
            final(self).id() == old(self).id(), final(self).valid(), final(self).private() == old(self).private(),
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
        &&& next.valid() && next.id() == self.id() && next.private() == self.private()
        &&& self.private() ==> {
            &&& self.words().dom().contains(word) && self.words()[word] == before
            &&& next.words() == self.words().insert(word, after)
        }
    }

    pub open spec fn starts(self, id: InstanceId, capacity: u32, full: bool) -> bool {
        &&& self.valid() && self.id() == id && self.private()
        &&& forall|idx: u32| idx < capacity ==> #[trigger] self.checked_out(idx) == !full
    }

    pub(in crate::pool) proof fn project_initial(self, capacity: u32, full: bool)
        requires self.valid(), self.private(), self.words() == initial_words(capacity as nat, full),
        ensures self.starts(self.id(), capacity, full),
    {
        assert forall|idx: u32| idx < capacity implies #[trigger] self.checked_out(idx) == !full by {
            self.initial_index(capacity as nat, full, idx);
        }
    }

    pub open spec fn after_return(self, next: Self, idx: u32, capacity: u32, accepted: bool) -> bool {
        &&& next.valid() && next.id() == self.id() && next.private() == self.private()
        &&& idx >= capacity ==> !accepted && next == self
        &&& self.private() && idx < capacity ==> {
            &&& accepted == self.checked_out(idx) && !next.checked_out(idx)
            &&& forall|other: u32| other < capacity && other != idx ==> #[trigger] next.checked_out(other) == self.checked_out(other)
        }
    }

    pub(in crate::pool) open spec fn after_checkout(self, next: Self, idx: u32, capacity: u32) -> bool {
        &&& next.valid() && next.id() == self.id() && next.private() == self.private()
        &&& self.private() ==> {
            &&& !self.checked_out(idx) && next.checked_out(idx)
            &&& forall|other: u32| other < capacity && other != idx ==> #[trigger] next.checked_out(other) == self.checked_out(other)
        }
    }

    pub(in crate::pool) proof fn initial_index(self, capacity: nat, full: bool, idx: u32)
        requires self.private(), self.words() == initial_words(capacity, full), idx < capacity,
        ensures self.checked_out(idx) == !full,
    {
        let word = (idx as usize) >> 6;
        let bit = idx & 63;
        super::word_for_index(capacity, idx, word, bit);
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
            forall|other: u32| other != idx ==> #[trigger] next.checked_out(other) == self.checked_out(other),
    {
        let bit = idx & 63;
        let after = if checkout { before | (1u64 << bit) } else { before & !(1u64 << bit) };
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
