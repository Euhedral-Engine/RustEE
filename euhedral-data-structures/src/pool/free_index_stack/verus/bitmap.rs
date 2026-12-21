// verus: proven
//! Relates the current physical word to exclusive ownership of its checked-out links.

use std::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;
use vstd::tokens::UniqueValueToken;

use crate::pool::banked_lifo::trusted::{LinkDirectory, LinkOwner, owns_write};

euhedral_weak_memory::objective_tokens!(bitmap_owners { Instance, resident });

tokenized_state_machine! {
    bitmap_owners {
        fields {
            #[sharding(variable)]
            pub resident: Map<u32, LinkOwner>,
            #[sharding(storage_map)]
            pub custody: Map<u32, LinkOwner>,
        }

        #[invariant]
        pub fn matches_custody(&self) -> bool {
            self.resident == self.custody
        }

        init! {
            initialize(owners: Map<u32, LinkOwner>) {
                init resident = owners;
                init custody = owners;
            }
        }

        transition! {
            deposit_owner(bit: u32, owner: LinkOwner) {
                require(!pre.resident.dom().contains(bit));
                deposit custody += [bit => owner];
                update resident = pre.resident.insert(bit, owner);
            }
        }

        transition! {
            withdraw_owner(bit: u32) {
                require(pre.resident.dom().contains(bit));
                withdraw custody -= [bit => pre.resident[bit]];
                update resident = pre.resident.remove(bit);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, owners: Map<u32, LinkOwner>) {}

        #[inductive(deposit_owner)]
        fn deposit_owner_inductive(pre: Self, post: Self, bit: u32, owner: LinkOwner) {
            assert(post.resident =~= post.custody);
        }

        #[inductive(withdraw_owner)]
        fn withdraw_owner_inductive(pre: Self, post: Self, bit: u32) {
            assert(post.resident =~= post.custody);
        }
    }
}

verus! {

broadcast use group_view_history;

pub(in crate::pool) type Owners = Map<u32, LinkOwner>;
pub(in crate::pool) type Key = (CellId, nat, nat, u32, LinkDirectory, InstanceId, WordInitialization);
pub(in crate::pool) type State = (AtomicPointsTo<u64>, bitmap_owners::resident);

pub(in crate::pool) open spec fn word_count(capacity: nat) -> nat {
    ((capacity + 63) / 64) as nat
}

pub(in crate::pool) open spec fn word_width(capacity: nat, word: nat) -> u32 {
    let remaining = capacity - word * 64;
    if remaining < 64 { remaining as u32 } else { 64 }
}

pub(in crate::pool) proof fn word_for_index(
    capacity: nat, idx: u32, word: usize, bit: u32,
)
    requires
        idx < capacity, word == (idx as usize) >> 6, bit == idx & 63,
    ensures
        word == idx / 64, word < word_count(capacity),
        bit < word_width(capacity, word as nat) <= 64,
        index(word as nat, bit) == idx,
{
    assert(word == idx / 64) by (bit_vector) requires word == (idx as usize) >> 6;
    assert(bit == idx % 64) by (bit_vector) requires bit == idx & 63;
    assert(index(word as nat, bit) == idx && word < word_count(capacity)
        && bit < word_width(capacity, word as nat) <= 64) by (nonlinear_arith)
        requires idx < capacity, word == idx as int / 64, bit == idx as int % 64;
}

pub(in crate::pool) open spec fn index(word: nat, bit: u32) -> nat {
    (word * 64 + bit) as nat
}

pub(in crate::pool) open spec fn set_bit(bits: u64, bit: u32) -> bool {
    (bits >> bit) & 1 == 1
}

pub(in crate::pool) open spec fn valid_owners(
    owners: Owners, directory: LinkDirectory, word: nat, width: u32, view: ThreadView,
) -> bool {
    forall|bit: u32| #[trigger] owners.dom().contains(bit) ==>
        bit < width && owns_write(directory, index(word, bit), owners[bit], view)
}

pub(in crate::pool) open spec fn matches_word(
    owners: Owners, directory: LinkDirectory, word: nat, width: u32, bits: u64, view: ThreadView,
) -> bool {
    &&& valid_owners(owners, directory, word, width, view)
    &&& forall|bit: u32| bit < 64 ==> #[trigger] set_bit(bits, bit) == owners.dom().contains(bit)
}

pub(in crate::pool) open spec fn initial_owners(
    owners: Owners, directory: LinkDirectory, word: nat, width: u32, full: bool, view: ThreadView,
) -> bool {
    &&& valid_owners(owners, directory, word, width, view)
    &&& forall|bit: u32| #[trigger] owners.dom().contains(bit) == (!full && bit < width)
}

pub(in crate::pool) ghost struct WordInitialization {
    pub point: AtomicPointsTo<u64>,
    pub bits: u64,
    pub view: ThreadView,
    pub owners: Owners,
    pub full: bool,
}

pub(in crate::pool) open spec fn initial_value(width: u32, full: bool) -> u64 {
    if full { 0 } else { u64::MAX >> ((64 - width) as u32) }
}

pub(in crate::pool) open spec fn indexed_owners(
    local: Owners, original: Map<nat, LinkOwner>, word: nat,
) -> bool {
    forall|bit: u32| #[trigger] local.dom().contains(bit) ==>
        original.dom().contains(index(word, bit)) && local[bit] == original[index(word, bit)]
}

pub(in crate::pool) proof fn carry_link(
    directory: LinkDirectory, index: nat, owner: LinkOwner, before: ThreadView, after: ThreadView,
)
    requires owns_write(directory, index, owner, before), after.contains(before),
    ensures owns_write(directory, index, owner, after),
{
    owner.point.get_timestamp_monotonic(after, before);
}

pub(in crate::pool) proof fn carry_word(
    owners: Owners, directory: LinkDirectory, word: nat, width: u32, before: ThreadView, after: ThreadView,
)
    requires valid_owners(owners, directory, word, width, before), after.contains(before),
    ensures valid_owners(owners, directory, word, width, after),
{
    assert forall|bit: u32| #[trigger] owners.dom().contains(bit) implies
        bit < width && owns_write(directory, index(word, bit), owners[bit], after) by {
        carry_link(directory, index(word, bit), owners[bit], before, after);
    }
}

pub(in crate::pool) proof fn install_owner(
    tracked storage: &bitmap_owners::Instance,
    tracked owners: &mut bitmap_owners::resident,
    tracked mut owner: LinkOwner,
    directory: LinkDirectory, word: nat, width: u32,
    bit: u32, before: u64, message: ThreadView, store: ThreadView,
)
    requires
        width <= 64, bit < width,
        old(owners).instance_id() == storage.id(),
        matches_word(old(owners).value(), directory, word, width, before, message),
        store.contains(message),
        owns_write(directory, index(word, bit), owner, store),
    ensures
        !set_bit(before, bit),
        final(owners).value().dom().contains(bit),
        final(owners).value()[bit] == owner,
        final(owners).instance_id() == storage.id(),
        matches_word(final(owners).value(), directory, word, width, before | (1u64 << bit), store),
{
    if owners.value().dom().contains(bit) {
        let tracked duplicate = storage.withdraw_owner(bit, owners);
        assert(owns_write(directory, index(word, bit), duplicate, message));
        owner.write.unique(&duplicate.write);
        assert(false);
    }
    let previous = owners.value();
    assert(!set_bit(before, bit));
    carry_word(previous, directory, word, width, message, store);
    storage.deposit_owner(bit, owner, owners, owner);
    let after = before | (1u64 << bit);
    assert forall|other: u32| #[trigger] owners.value().dom().contains(other) implies
        other < width && owns_write(directory, index(word, other), owners.value()[other], store) by {
        if other != bit {
            assert(previous.dom().contains(other));
        }
    }
    assert forall|other: u32| other < 64 implies #[trigger] set_bit(after, other)
        == owners.value().dom().contains(other) by {
        assert(set_bit(after, other) == (other == bit || set_bit(before, other))) by (bit_vector)
            requires after == before | (1u64 << bit), other < 64, bit < 64;
    }
}

pub(in crate::pool) proof fn withdraw_owner(
    tracked storage: &bitmap_owners::Instance,
    tracked owners: &mut bitmap_owners::resident,
    directory: LinkDirectory, word: nat, width: u32,
    bit: u32, before: u64, message: ThreadView, store: ThreadView, acquired: ThreadView,
) -> (tracked owner: Option<LinkOwner>)
    requires
        width <= 64, bit < width,
        old(owners).instance_id() == storage.id(),
        matches_word(old(owners).value(), directory, word, width, before, message),
        store.contains(message), acquired.contains(message),
    ensures
        owner.is_some() == set_bit(before, bit),
        owner.is_some() ==> {
            &&& old(owners).value().dom().contains(bit)
            &&& owner.unwrap() == old(owners).value()[bit]
            &&& owns_write(directory, index(word, bit), owner.unwrap(), message)
            &&& owns_write(directory, index(word, bit), owner.unwrap(), acquired)
        },
        final(owners).instance_id() == storage.id(),
        matches_word(final(owners).value(), directory, word, width, before & !(1u64 << bit), store),
{
    let previous = owners.value();
    carry_word(previous, directory, word, width, message, store);
    let tracked owner = if set_bit(before, bit) {
        let tracked owner = storage.withdraw_owner(bit, owners);
        carry_link(directory, index(word, bit), owner, message, acquired);
        Some(owner)
    } else {
        None
    };
    let after = before & !(1u64 << bit);
    assert forall|other: u32| #[trigger] owners.value().dom().contains(other) implies
        other < width && owns_write(directory, index(word, other), owners.value()[other], store) by {
        assert(previous.dom().contains(other));
    }
    assert forall|other: u32| other < 64 implies #[trigger] set_bit(after, other)
        == owners.value().dom().contains(other) by {
        assert(set_bit(after, other) == (other != bit && set_bit(before, other))) by (bit_vector)
            requires after == before & !(1u64 << bit), other < 64, bit < 64;
    }
    owner
}

pub(in crate::pool) open spec fn pending_owners(
    remaining: Map<nat, LinkOwner>, original: Map<nat, LinkOwner>, directory: LinkDirectory, start: nat,
    capacity: nat, full: bool, view: ThreadView,
) -> bool {
    &&& forall|idx: nat| #[trigger] remaining.dom().contains(idx) <==> !full && start <= idx < capacity
    &&& forall|idx: nat| #[trigger] remaining.dom().contains(idx) ==>
        original.dom().contains(idx) && remaining[idx] == original[idx]
            && owns_write(directory, idx, remaining[idx], view)
}

pub(in crate::pool) proof fn extract_owners(
    tracked remaining: &mut Map<nat, LinkOwner>, original: Map<nat, LinkOwner>, directory: LinkDirectory,
    word: nat, capacity: nat, full: bool, initial: ThreadView, current: ThreadView,
) -> (tracked owners: Owners)
    requires
        word < word_count(capacity),
        pending_owners(*old(remaining), original, directory, index(word, 0), capacity, full, initial),
        current.contains(initial),
    ensures
        initial_owners(owners, directory, word, word_width(capacity, word), full, current),
        indexed_owners(owners, original, word),
        pending_owners(*final(remaining), original, directory, index(word + 1, 0), capacity, full, initial),
{
    let prior = *remaining;
    let width = word_width(capacity, word);
    assert(word * 64 < capacity) by (nonlinear_arith)
        requires word < word_count(capacity);
    let count = if full { 0 } else { width };
    let bits = Seq::new(count as nat, |idx: int| idx as u32);
    let keys = Map::new(bits.to_set(), |bit: u32| index(word, bit));
    assert forall|bit: u32| #[trigger] keys.dom().contains(bit) <==> bit < count by {
        if keys.dom().contains(bit) {
            assert(bits.contains(bit));
            let idx = choose|idx: int| 0 <= idx < bits.len() && #[trigger] bits[idx] == bit;
            assert(bits[idx] == idx);
        }
        if bit < count {
            assert(bits[bit as int] == bit);
            assert(bits.contains(bit));
        }
    }
    let start = index(word, 0);
    let end = (start + count) as nat;
    range_set_properties(start, end);
    let selected = Set::<nat>::range(start, end);
    assert(selected.subset_of(prior.dom())) by {
        assert forall|idx: nat| #[trigger] selected.contains(idx) implies prior.dom().contains(idx) by {}
    };
    let tracked local = remaining.tracked_remove_keys(selected);
    assert forall|bit: u32| #[trigger] keys.dom().contains(bit) implies local.dom().contains(keys[bit]) by {
        assert(keys[bit] == index(word, bit));
        assert(selected.contains(keys[bit]));
    }
    assert forall|a: u32, b: u32| a != b && #[trigger] keys.dom().contains(a) && #[trigger] keys.dom().contains(b)
        implies keys[a] != keys[b] by {}
    assert forall|idx: nat| #[trigger] local.dom().contains(idx) implies
        exists|bit: u32| #[trigger] keys.dom().contains(bit) && keys[bit] == idx by {
        let bit = (idx - word * 64) as u32;
        assert(bit < width && keys.dom().contains(bit));
        assert(keys[bit] == idx);
    }
    let tracked owners = Map::tracked_map_keys(local, keys);
    assert forall|bit: u32| #[trigger] owners.dom().contains(bit) implies
        bit < width && original.dom().contains(index(word, bit))
            && owners[bit] == original[index(word, bit)]
            && owns_write(directory, index(word, bit), owners[bit], current) by {
        assert(keys.dom().contains(bit));
        assert(owners[bit] == prior[index(word, bit)]);
        carry_link(directory, index(word, bit), owners[bit], initial, current);
    }
    assert(pending_owners(*remaining, original, directory, index(word + 1, 0), capacity, full, initial));
    owners
}

pub(in crate::pool) proof fn initial_bits(bits: u64, width: u32, full: bool)
    requires
        0 < width <= 64,
        bits == initial_value(width, full),
    ensures
        forall|bit: u32| bit < 64 ==> #[trigger] set_bit(bits, bit) == (!full && bit < width),
{
    assert forall|bit: u32| bit < 64 implies #[trigger] set_bit(bits, bit) == (!full && bit < width) by {
        assert(set_bit(bits, bit) == (!full && bit < width)) by (bit_vector)
            requires 0 < width <= 64, bit < 64,
                bits == initial_value(width, full);
    }
}

pub(in crate::pool) ghost struct WordMutation {
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub bit: u32,
    pub observed: u64,
}

impl WordMutation {
    pub(in crate::pool) open spec fn checks(
        self, location: CellId, entry: ThreadView, exit: ThreadView, resulting: u64, order: Ordering,
    ) -> bool {
        &&& self.before.loc() == location
        &&& self.after.loc() == location
        &&& self.event.success_order == order
        &&& self.event.failure_order.is_none()
        &&& self.event.weak.is_none()
        &&& self.before.hist().is_max_timestamp(self.event.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.event.load_timestamp + 1)
        &&& update_success(self.before, self.after, entry, exit, self.observed, resulting, order, self.event)
    }
}

} // verus!
