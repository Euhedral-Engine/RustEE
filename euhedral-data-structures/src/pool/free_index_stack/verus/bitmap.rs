// verus: proven
//! Relates the current physical word to exclusive ownership of its checked-out links.

pub(in crate::pool) mod access;
pub(in crate::pool) mod log;

use std::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;
use vstd::tokens::UniqueValueToken;

use crate::pool::banked_lifo::dispatch::{Popped, Pushed, installed_slot};
pub(in crate::pool) use crate::pool::banked_lifo::dispatch::{SlotCustody, slot_custody};
use crate::pool::banked_lifo::trusted::{
    ActorPhase, LinkDirectory, LinkOwner, SlotActorPermits, owns_write,
};

euhedral_weak_memory::objective_tokens!(bitmap_owners { Instance, resident });

tokenized_state_machine! {
    bitmap_owners {
        fields {
            #[sharding(variable)]
            pub resident: Map<u32, SlotCustody>,
            #[sharding(storage_map)]
            pub custody: Map<u32, SlotCustody>,
        }

        #[invariant]
        pub fn matches_custody(&self) -> bool {
            self.resident == self.custody
        }

        init! {
            initialize(owners: Map<u32, SlotCustody>) {
                init resident = owners;
                init custody = owners;
            }
        }

        transition! {
            deposit_owner(bit: u32, owner: SlotCustody) {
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
        fn initialize_inductive(post: Self, owners: Map<u32, SlotCustody>) {}

        #[inductive(deposit_owner)]
        fn deposit_owner_inductive(pre: Self, post: Self, bit: u32, owner: SlotCustody) {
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

pub(in crate::pool) type SlotOwners = Map<u32, SlotCustody>;
pub(in crate::pool) type Owners = (SlotOwners, access::WordRight);
pub(in crate::pool) type Key = (CellId, nat, nat, u32, LinkDirectory, InstanceId, WordInitialization, InstanceId);
pub(in crate::pool) type State = (AtomicPointsTo<u64>, ((bitmap_owners::resident, access::WordRight), (log::bitmap_log::Instance, log::bitmap_log::latest)));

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

pub(in crate::pool) open spec fn outside(
    owner: SlotCustody, directory: LinkDirectory, catalog: InstanceId, slot: nat, view: ThreadView,
) -> bool {
    slot_custody(owner, directory, catalog, slot, ActorPhase::Outside(slot as u32), view)
        && owner.0.payload.is_none()
}

pub(in crate::pool) open spec fn valid_owners(
    owners: SlotOwners, directory: LinkDirectory, catalog: InstanceId, word: nat, width: u32, view: ThreadView,
) -> bool {
    forall|bit: u32| #[trigger] owners.dom().contains(bit) ==>
        bit < width && outside(owners[bit], directory, catalog, index(word, bit), view)
}

pub(in crate::pool) open spec fn matches_word(
    owners: SlotOwners, directory: LinkDirectory, catalog: InstanceId, word: nat, width: u32, bits: u64,
    view: ThreadView,
) -> bool {
    &&& valid_owners(owners, directory, catalog, word, width, view)
    &&& forall|bit: u32| bit < 64 ==> #[trigger] set_bit(bits, bit) == owners.dom().contains(bit)
}

pub(in crate::pool) open spec fn initial_owners(
    owners: SlotOwners, directory: LinkDirectory, catalog: InstanceId, word: nat, width: u32, full: bool,
    view: ThreadView,
) -> bool {
    &&& valid_owners(owners, directory, catalog, word, width, view)
    &&& forall|bit: u32| #[trigger] owners.dom().contains(bit) == (!full && bit < width)
}

pub(in crate::pool) proof fn join_initial_owners(
    tracked mut links: Map<nat, LinkOwner>, tracked mut permits: SlotActorPermits, catalog: InstanceId,
) -> (tracked owners: Map<nat, SlotCustody>)
    requires
        permits.0.instance_id() == catalog, permits.1.instance_id() == catalog,
        permits.0.dom() == links.dom(), permits.1.dom() == links.dom(),
        forall|idx: nat| #[trigger] links.dom().contains(idx) ==>
            permits.0.map()[idx] == ActorPhase::Outside(idx as u32) && permits.1.map()[idx].is_none(),
    ensures
        owners.dom() == links.dom(),
        forall|idx: nat| #[trigger] owners.dom().contains(idx) ==> {
            &&& owners[idx].0 == links[idx]
            &&& owners[idx].1.instance_id() == catalog && owners[idx].1.key() == idx
            &&& owners[idx].1.value() == ActorPhase::Outside(idx as u32)
            &&& owners[idx].2.instance_id() == catalog && owners[idx].2.key() == idx
            &&& owners[idx].2.value().is_none()
        },
    decreases links.dom().len(),
{
    if links.dom().is_empty() {
        Map::tracked_empty()
    } else {
        let idx = links.dom().choose();
        let tracked link = links.tracked_remove(idx);
        let tracked actor = permits.0.remove(idx);
        let tracked raw = permits.1.remove(idx);
        let tracked mut remaining = join_initial_owners(links, permits, catalog);
        remaining.tracked_insert(idx, (link, actor, raw));
        remaining
    }
}

pub(in crate::pool) ghost struct WordInitialization {
    pub point: AtomicPointsTo<u64>,
    pub first: nat,
    pub bits: u64,
    pub view: ThreadView,
    pub owners: SlotOwners,
    pub full: bool,
    pub access: InstanceId,
    pub log: InstanceId,
}

pub(in crate::pool) open spec fn initial_value(width: u32, full: bool) -> u64 {
    if full { 0 } else { u64::MAX >> ((64 - width) as u32) }
}

pub(in crate::pool) open spec fn indexed_owners(
    local: SlotOwners, original: Map<nat, SlotCustody>, word: nat,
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
    owners: SlotOwners, directory: LinkDirectory, catalog: InstanceId, word: nat, width: u32, before: ThreadView, after: ThreadView,
)
    requires valid_owners(owners, directory, catalog, word, width, before), after.contains(before),
    ensures valid_owners(owners, directory, catalog, word, width, after),
{
    assert forall|bit: u32| #[trigger] owners.dom().contains(bit) implies
        bit < width && outside(owners[bit], directory, catalog, index(word, bit), after) by {
        carry_link(directory, index(word, bit), owners[bit].0, before, after);
    }
}

pub(in crate::pool) proof fn install_owner(
    tracked storage: &bitmap_owners::Instance,
    tracked owners: &mut bitmap_owners::resident,
    tracked mut owner: SlotCustody,
    directory: LinkDirectory, catalog: InstanceId, word: nat, width: u32,
    bit: u32, before: u64, message: ThreadView, store: ThreadView,
)
    requires
        width <= 64, bit < width,
        old(owners).instance_id() == storage.id(),
        matches_word(old(owners).value(), directory, catalog, word, width, before, message),
        store.contains(message),
        outside(owner, directory, catalog, index(word, bit), store),
    ensures
        !set_bit(before, bit),
        final(owners).value().dom().contains(bit),
        final(owners).value()[bit] == owner,
        final(owners).instance_id() == storage.id(),
        matches_word(final(owners).value(), directory, catalog, word, width, before | (1u64 << bit), store),
{
    if owners.value().dom().contains(bit) {
        let tracked duplicate = storage.withdraw_owner(bit, owners);
        assert(owns_write(directory, index(word, bit), duplicate.0, message));
        owner.0.write.unique(&duplicate.0.write);
        assert(false);
    }
    let previous = owners.value();
    assert(!set_bit(before, bit));
    carry_word(previous, directory, catalog, word, width, message, store);
    storage.deposit_owner(bit, owner, owners, owner);
    let after = before | (1u64 << bit);
    assert forall|other: u32| #[trigger] owners.value().dom().contains(other) implies
        other < width && outside(owners.value()[other], directory, catalog, index(word, other), store) by {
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
    directory: LinkDirectory, catalog: InstanceId, word: nat, width: u32,
    bit: u32, before: u64, message: ThreadView, store: ThreadView, acquired: ThreadView,
) -> (tracked owner: Option<SlotCustody>)
    requires
        width <= 64, bit < width,
        old(owners).instance_id() == storage.id(),
        matches_word(old(owners).value(), directory, catalog, word, width, before, message),
        store.contains(message), acquired.contains(message),
    ensures
        owner.is_some() == set_bit(before, bit),
        owner.is_some() ==> {
            &&& old(owners).value().dom().contains(bit)
            &&& owner.unwrap() == old(owners).value()[bit]
            &&& outside(owner.unwrap(), directory, catalog, index(word, bit), message)
            &&& outside(owner.unwrap(), directory, catalog, index(word, bit), acquired)
        },
        final(owners).instance_id() == storage.id(),
        matches_word(final(owners).value(), directory, catalog, word, width, before & !(1u64 << bit), store),
{
    let previous = owners.value();
    carry_word(previous, directory, catalog, word, width, message, store);
    let tracked owner = if set_bit(before, bit) {
        let tracked owner = storage.withdraw_owner(bit, owners);
        carry_link(directory, index(word, bit), owner.0, message, acquired);
        Some(owner)
    } else {
        None
    };
    let after = before & !(1u64 << bit);
    assert forall|other: u32| #[trigger] owners.value().dom().contains(other) implies
        other < width && outside(owners.value()[other], directory, catalog, index(word, other), store) by {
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
    remaining: Map<nat, SlotCustody>, original: Map<nat, SlotCustody>, directory: LinkDirectory, catalog: InstanceId, start: nat,
    capacity: nat, full: bool, view: ThreadView,
) -> bool {
    &&& forall|idx: nat| #[trigger] remaining.dom().contains(idx) <==> !full && start <= idx < capacity
    &&& forall|idx: nat| #[trigger] remaining.dom().contains(idx) ==>
        original.dom().contains(idx) && remaining[idx] == original[idx]
            && outside(remaining[idx], directory, catalog, idx, view)
}

pub(in crate::pool) proof fn extract_owners(
    tracked remaining: &mut Map<nat, SlotCustody>, original: Map<nat, SlotCustody>, directory: LinkDirectory,
    catalog: InstanceId,
    word: nat, capacity: nat, full: bool, initial: ThreadView, current: ThreadView,
) -> (tracked owners: SlotOwners)
    requires
        word < word_count(capacity),
        pending_owners(*old(remaining), original, directory, catalog, index(word, 0), capacity, full, initial),
        current.contains(initial),
    ensures
        initial_owners(owners, directory, catalog, word, word_width(capacity, word), full, current),
        indexed_owners(owners, original, word),
        pending_owners(*final(remaining), original, directory, catalog, index(word + 1, 0), capacity, full, initial),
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
            && outside(owners[bit], directory, catalog, index(word, bit), current) by {
        assert(keys.dom().contains(bit));
        assert(owners[bit] == prior[index(word, bit)]);
        carry_link(directory, index(word, bit), owners[bit].0, initial, current);
    }
    assert(pending_owners(*remaining, original, directory, catalog, index(word + 1, 0), capacity, full, initial));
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

/// The reservation is linked to the selector publication and unique bitmap modification step.
pub tracked struct FreeIndexPush<'a> {
    pub(in crate::pool) ghost progress: Option<crate::pool::banked_lifo::dispatch::progress::HeadChanges>,
    pub(in crate::pool) tracked done: crate::pool::banked_lifo::dispatch::progress::InvocationRight,
    pub(in crate::pool) ghost bitmap: Option<WordMutation>,
    pub(in crate::pool) tracked step: Option<log::BitmapStep>,
    pub(in crate::pool) ghost checked: ThreadView,
    pub(in crate::pool) ghost publication: Option<(SlotCustody, Pushed<'a>)>,
}

impl FreeIndexPush<'_> {
    pub closed spec fn entry(self) -> nat { self.done.key() }

    /// A read under the physical head guard after successful publication
    /// and before this invocation recorded its response.
    pub closed spec fn head(self) -> Option<crate::pool::banked_lifo::dispatch::progress::HeadChanges> {
        self.progress
    }

    /// Cohort attempts that failed, selector edits, initial occupied
    /// records and new claims in this call's observation intervals.
    pub closed spec fn publication_delays(self) -> (nat, nat, nat, nat) {
        if self.publication.is_some() {
            crate::pool::banked_lifo::dispatch::publication_delays(self.publication.unwrap().1)
        } else { (0, 0, 0, 0) }
    }

    pub(in crate::pool) proof fn identify_delays(self)
        ensures
            self.publication.is_some() ==> self.publication_delays() ==
                crate::pool::banked_lifo::dispatch::publication_delays(self.publication.unwrap().1),
            self.publication.is_none() ==> self.publication_delays() == (0nat, 0nat, 0nat, 0nat),
    {
    }

    pub(in crate::pool) proof fn project(self)
        ensures
            self.head() == self.progress, self.entry() == self.done.key(),
            self.installed() == if self.publication.is_some() {
                Some(installed_slot(self.publication.unwrap().1))
            } else { None },
            self.checked_out() == if self.bitmap.is_some() {
                Some(set_bit(self.bitmap.unwrap().observed, self.bitmap.unwrap().bit))
            } else { None },
            self.modification_timestamp() == if self.step.is_some() {
                Some(self.step.unwrap().timestamp())
            } else { None },
            self.word_location() == if self.step.is_some() {
                Some(self.step.unwrap().loc())
            } else { None },
            self.word_log_id() == if self.step.is_some() {
                Some(self.step.unwrap().log_id())
            } else { None },
            self.before_bits() == if self.step.is_some() {
                Some(self.step.unwrap().step().before)
            } else { None },
            self.after_bits() == if self.step.is_some() {
                Some(self.step.unwrap().step().after)
            } else { None },
            self.word_step() == if self.step.is_some() {
                Some(self.step.unwrap().step())
            } else { None },
            self.word_steps() == if self.step.is_some() {
                Some(self.step.unwrap().steps())
            } else { None },
            self.word_history() == if self.bitmap.is_some() {
                Some(self.bitmap.unwrap().after.hist())
            } else { None },
    {}

    /// The prior checkout bit at the bitmap RMW. Out-of-range requests skip that RMW.
    pub closed spec fn checked_out(self) -> Option<bool> {
        if self.bitmap.is_some() {
            let event = self.bitmap.unwrap();
            Some(set_bit(event.observed, event.bit))
        } else { None }
    }

    /// The tip installed by this push. A concurrent pop can remove it before return.
    pub closed spec fn installed(self) -> Option<u32> {
        if self.publication.is_some() { Some(installed_slot(self.publication.unwrap().1)) } else { None }
    }

    /// The modification-order timestamp of the bitmap RMW for an in-range push.
    pub closed spec fn modification_timestamp(self) -> Option<nat> {
        if self.step.is_some() { Some(self.step.unwrap().timestamp()) } else { None }
    }

    /// The physical bitmap word location touched by an in-range push.
    pub closed spec fn word_location(self) -> Option<CellId> {
        if self.step.is_some() { Some(self.step.unwrap().loc()) } else { None }
    }

    /// The per-word modification log identity touched by an in-range push.
    pub closed spec fn word_log_id(self) -> Option<InstanceId> {
        if self.step.is_some() { Some(self.step.unwrap().log_id()) } else { None }
    }

    /// The bitmap word value observed immediately before an in-range return RMW.
    pub closed spec fn before_bits(self) -> Option<u64> {
        if self.step.is_some() { Some(self.step.unwrap().step().before) } else { None }
    }

    /// The bitmap word value written by an in-range return RMW.
    pub closed spec fn after_bits(self) -> Option<u64> {
        if self.step.is_some() { Some(self.step.unwrap().step().after) } else { None }
    }

    /// The modification-order step recorded by an in-range return RMW.
    pub closed spec fn word_step(self) -> Option<log::WordStep> {
        if self.step.is_some() { Some(self.step.unwrap().step()) } else { None }
    }

    /// The per-word modification-order prefix recorded up to an in-range return RMW.
    pub closed spec fn word_steps(self) -> Option<Map<nat, log::WordStep>> {
        if self.step.is_some() { Some(self.step.unwrap().steps()) } else { None }
    }

    /// The physical bitmap word history immediately after an in-range return RMW.
    pub closed spec fn word_history(self) -> Option<AtomicHistory<u64>> {
        if self.bitmap.is_some() { Some(self.bitmap.unwrap().after.hist()) } else { None }
    }
}

/// Receipt tying a winning stack pop to its unique checkout bit set in the bitmap.
pub tracked struct FreeIndexPop {
    pub(in crate::pool) tracked done: crate::pool::banked_lifo::dispatch::progress::InvocationRight,
    pub(in crate::pool) ghost popped: Popped,
    pub(in crate::pool) ghost custody: Option<SlotCustody>,
    pub(in crate::pool) ghost removed_at: ThreadView,
    pub(in crate::pool) ghost index: Option<u32>,
    pub(in crate::pool) ghost bitmap: Option<WordMutation>,
    pub(in crate::pool) tracked step: Option<log::BitmapStep>,
}

impl FreeIndexPop {
    /// A private empty checkout needs neither an admission retry nor a record proposal.
    pub closed spec fn quiet(self) -> bool {
        crate::pool::banked_lifo::dispatch::quiet_pop(self.popped)
    }

    pub(in crate::pool) proof fn project_quiet(self)
        ensures self.quiet() == crate::pool::banked_lifo::dispatch::quiet_pop(self.popped),
    {}

    pub(in crate::pool) proof fn project(self)
        ensures
            self.quiet() == crate::pool::banked_lifo::dispatch::quiet_pop(self.popped),
            self.removed() == self.index,
            self.checked_out_before() == if self.bitmap.is_some() {
                Some(set_bit(self.bitmap.unwrap().observed, self.bitmap.unwrap().bit))
            } else { None },
            self.modification_timestamp() == if self.step.is_some() {
                Some(self.step.unwrap().timestamp())
            } else { None },
            self.word_location() == if self.step.is_some() {
                Some(self.step.unwrap().loc())
            } else { None },
            self.word_log_id() == if self.step.is_some() {
                Some(self.step.unwrap().log_id())
            } else { None },
            self.before_bits() == if self.step.is_some() {
                Some(self.step.unwrap().step().before)
            } else { None },
            self.after_bits() == if self.step.is_some() {
                Some(self.step.unwrap().step().after)
            } else { None },
            self.word_step() == if self.step.is_some() {
                Some(self.step.unwrap().step())
            } else { None },
            self.word_steps() == if self.step.is_some() {
                Some(self.step.unwrap().steps())
            } else { None },
            self.word_history() == if self.bitmap.is_some() {
                Some(self.bitmap.unwrap().after.hist())
            } else { None },
    {}

    /// The index returned by this pop, if any.
    pub closed spec fn removed(self) -> Option<u32> {
        self.index
    }

    /// The checkout bit immediately before setting it on a successful pop.
    pub closed spec fn checked_out_before(self) -> Option<bool> {
        if self.bitmap.is_some() {
            let event = self.bitmap.unwrap();
            Some(set_bit(event.observed, event.bit))
        } else { None }
    }

    /// The unique modification-order timestamp of the checkout bit set, if a slot was popped.
    pub closed spec fn modification_timestamp(self) -> Option<nat> {
        if self.step.is_some() { Some(self.step.unwrap().timestamp()) } else { None }
    }

    /// The physical bitmap word location updated by this pop.
    pub closed spec fn word_location(self) -> Option<CellId> {
        if self.step.is_some() { Some(self.step.unwrap().loc()) } else { None }
    }

    /// The per-word modification log identity updated by this pop.
    pub closed spec fn word_log_id(self) -> Option<InstanceId> {
        if self.step.is_some() { Some(self.step.unwrap().log_id()) } else { None }
    }

    /// The bitmap word value observed immediately before setting the checkout bit.
    pub closed spec fn before_bits(self) -> Option<u64> {
        if self.step.is_some() { Some(self.step.unwrap().step().before) } else { None }
    }

    /// The bitmap word value written when setting the checkout bit.
    pub closed spec fn after_bits(self) -> Option<u64> {
        if self.step.is_some() { Some(self.step.unwrap().step().after) } else { None }
    }

    /// The modification-order step recorded by a winning checkout RMW.
    pub closed spec fn word_step(self) -> Option<log::WordStep> {
        if self.step.is_some() { Some(self.step.unwrap().step()) } else { None }
    }

    /// The per-word modification-order prefix recorded up to a winning checkout RMW.
    pub closed spec fn word_steps(self) -> Option<Map<nat, log::WordStep>> {
        if self.step.is_some() { Some(self.step.unwrap().steps()) } else { None }
    }

    /// The physical bitmap word history immediately after a winning checkout RMW.
    pub closed spec fn word_history(self) -> Option<AtomicHistory<u64>> {
        if self.bitmap.is_some() { Some(self.bitmap.unwrap().after.hist()) } else { None }
    }

    pub(in crate::pool) proof fn distinct_checkouts(tracked &mut self, tracked other: &Self)
        requires
            old(self).step.is_some(), other.step.is_some(),
            old(self).step.unwrap().ticket.instance_id() == old(self).step.unwrap().instance.id(),
            other.step.unwrap().ticket.instance_id() == other.step.unwrap().instance.id(),
            old(self).word_log_id() == other.word_log_id(),
        ensures
            *final(self) == *old(self),
            final(self).modification_timestamp().unwrap() != other.modification_timestamp().unwrap(),
    {
        self.step.tracked_borrow_mut().distinct_from(other.step.tracked_borrow());
    }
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
