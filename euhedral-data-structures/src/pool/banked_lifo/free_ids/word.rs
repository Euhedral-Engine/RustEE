// verus: proven
//! Transfers of exclusive bitmap IDs at their physical atomic updates.

use core::sync::atomic::Ordering;

#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::slot_actors::BitmapFunding;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, contiguous, last_is_unique, last_of};

#[cfg(verus_keep_ghost)]
use super::super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::super::trusted::RawActorRight;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{BackingInvariant, BackingPred};
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_anchors::EpochAnchorNumber;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::super::trusted::id_model::IdRelease;
#[cfg(verus_keep_ghost)]
use super::super::trusted::id_model::{
    IdLease, advance_stamps, changes, contained, extend_word, first_word, has_bit, toggle,
    toggle_bit, valid_stamps,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::inventory::{
    ChargeSample, InventoryChange, InventorySample, Revision, bitmap_inventory, occupied_in_word,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::metadata::MetadataVacancy;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{Inventory, create_open_invariant_credit};
use super::super::trusted::{InventoryWord, MetadataKey, WordIds, ZeroStorage};
#[cfg(verus_keep_ghost)]
use super::proof::verus::progress::{ObservedWord, WordConflict};
#[cfg(verus_keep_ghost)]
use super::{ceil_words, prefix_mask, prefix_mask_bits};
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use proof::CandidateLoan;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;

#[cfg(verus_keep_ghost)]
mod proof;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Keys = Map<u32, MetadataKey>;
type Key = (CellId, nat, InstanceId, u64, Keys, InstanceId, InstanceId, (InstanceId, nat, nat));
type State = (AtomicPointsTo<u64>, (WordIds::free, (WordIds::stamps, (ZeroStorage::ready, (InventoryWord, WordIds::writes)))));
type WordInvariant = ObjectiveInvariant<Key, State, FreeWordPred>;

pub(in crate::pool::banked_lifo) struct FreeWord {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "ID ownership is read only by the proofs")]
    ids: Tracked<WordIds::Instance>,
    #[allow(dead_code, reason = "only proofs transfer zero-count custody")]
    zero_storage: Tracked<ZeroStorage::Instance>,
    #[allow(dead_code, reason = "physical availability is shared between proof transitions")]
    invariant: Tracked<WordInvariant>,
}

struct FreeWordPred;

spec fn zeroes_match(
    keys: Keys, zeroes: Map<u32, MetadataVacancy>, bits: u64, point: AtomicPointsTo<u64>, stamps: Seq<nat>,
) -> bool {
    &&& forall|bit: u32| #[trigger] zeroes.dom().contains(bit) <==>
        keys.dom().contains(bit) && has_bit(bits, bit)
    &&& forall|bit: u32| #[trigger] zeroes.dom().contains(bit) ==> {
        &&& bit < 64
        &&& zeroes[bit].ready_at(keys[bit], point.hist().thread_view(stamps[bit as int]))
    }
}

pub(in crate::pool::banked_lifo) open spec fn initial_zeroes(
    keys: Keys, zeroes: Map<u32, MetadataVacancy>, bits: u64, view: ThreadView,
) -> bool {
    &&& keys.dom() == zeroes.dom()
    &&& forall|bit: u32| #[trigger] keys.dom().contains(bit) ==> {
        &&& bit < 64 && has_bit(bits, bit)
        &&& zeroes[bit].ready_at(keys[bit], view)
    }
}

impl InvariantPredicate<Key, State> for FreeWordPred {
    closed spec fn inv(key: Key, state: State) -> bool {
        let (point, (free, (stamps, (zeroes, (bitmap, writes))))) = state;
        let last = last_of(point, key.1);
        &&& point.loc() == key.0
        &&& free.instance_id() == key.2
        &&& writes.instance_id() == key.2 && writes.value() == point.hist()
        &&& stamps.instance_id() == key.2
        &&& valid_stamps(point, key.1, last, free.value(), stamps.value())
        &&& forall|bit: u32| #[trigger] key.4.dom().contains(bit) ==> bit < 64 && has_bit(key.3, bit)
        &&& bitmap.instance_id() == key.7.0 && bitmap.key() == key.7.1
        &&& bitmap.value() == (Some(key.0), free.value(), last, changes(point.hist(), last).len())
        &&& zeroes.instance_id() == key.5
        &&& zeroes_match(key.4, zeroes.value(), free.value(), point, stamps.value())
    }
}

impl FreeWord {
    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.atomic.loc()
        &&& self.invariant@.constant().2 == self.ids@.id()
        &&& self.invariant@.constant().3 == self.ids@.allowed()
        &&& self.invariant@.constant().5 == self.zero_storage@.id()
        &&& self.word_index() < ceil_words(self.inventory_capacity())
        &&& self.allowed() == prefix_mask(self.inventory_capacity(), self.word_index())
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub(super) closed spec fn identity(&self) -> InstanceId {
        self.ids@.id()
    }

    pub(super) closed spec fn allowed(&self) -> u64 {
        self.ids@.allowed()
    }

    pub(in crate::pool::banked_lifo) closed spec fn keys(&self) -> Keys {
        self.invariant@.constant().4
    }

    pub(super) closed spec fn history_start(&self) -> nat {
        self.invariant@.constant().1
    }

    pub(super) proof fn read_progress(
        &self, tracked previous: &ObservedWord, tracked next: &ObservedWord, entered: ThreadView,
    ) -> (conflict: WordConflict)
        requires
            previous.witnessed(self.identity(), self.loc()), next.witnessed(self.identity(), self.loc()),
            entered.contains(previous.view),
            load_timestamp_in_view(next.point, entered, next.view, next.at()),
            previous.bits() != next.bits(),
            next.point.hist().get_value(previous.at()) == Some(previous.bits()),
            previous.count() == changes(next.point.hist(), previous.at()).len(),
            next.measured(self.inventory_id()),
            contiguous(next.point.hist(), self.history_start(), last_of(next.point, self.history_start())),
        ensures
            conflict.point == next.point, previous.at() < conflict.at <= next.at(), conflict.changed(),
            previous.count() < next.count(), conflict.limit == next.count(),
            conflict.charged(self.inventory_id(), next.count()),
            conflict.observed == next.snapshot.unwrap(),
    {
        next.changed_since(previous, entered, self.history_start(), last_of(next.point, self.history_start()))
    }

    pub(super) closed spec fn start_id(&self) -> InstanceId { self.invariant@.constant().6 }

    pub(super) closed spec fn inventory_id(&self) -> InstanceId { self.invariant@.constant().7.0 }

    pub(super) closed spec fn word_index(&self) -> nat { self.invariant@.constant().7.1 }

    pub(super) closed spec fn inventory_capacity(&self) -> nat { self.invariant@.constant().7.2 }

    pub(super) open spec fn matches_inventory(&self, inventory: &Inventory) -> bool {
        &&& inventory.valid()
        &&& inventory.id() == self.inventory_id()
        &&& inventory.capacity() == self.inventory_capacity()
        &&& inventory.namespace() != self.namespace()
        &&& self.word_index() < inventory.locations().len()
        &&& inventory.locations()[self.word_index() as int] == self.loc()
    }

    pub(super) closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }
}

} // verus!

#[verus_verify]
impl FreeWord {
    #[verus_spec(word =>
        with Ghost(ns): Ghost<int>, Tracked(initial): Tracked<ViewSeen>, Ghost(keys): Ghost<Keys>,
            Tracked(zeroes): Tracked<Map<u32, MetadataVacancy>>, Ghost(start): Ghost<InstanceId>,
            Tracked(inventory): Tracked<&bitmap_inventory::Instance>, Tracked(bitmap): Tracked<InventoryWord>, Ghost(index): Ghost<nat>
            -> installed: Tracked<ViewSeen>
        requires initial_zeroes(keys, zeroes, bits, initial@),
            index < ceil_words(inventory.capacity()), bits == prefix_mask(inventory.capacity(), index),
            bitmap.instance_id() == inventory.id(), bitmap.key() == index, bitmap.value() == (None, bits, 0nat, 0nat),
        ensures word.wf(), word.allowed() == bits, word.namespace() == ns,
            word.keys() == keys, word.start_id() == start, installed@@.contains(initial@),
            word.inventory_id() == inventory.id(), word.inventory_capacity() == inventory.capacity(),
            word.word_index() == index,
    )]
    #[inline]
    pub(super) fn new(bits: u64) -> Self {
        proof_decl! { let tracked installed; }
        let word = verus_exec_expr! {{
            let (atomic, Tracked(point), Tracked(new_view), Ghost(first)) = PAtomicWeakU64::new_incl(bits, Tracked(initial));
            let tracked (Tracked(ids), Tracked(free), _, Tracked(stamps), _, Tracked(writes)) =
                WordIds::Instance::new(bits, first, new_view@);
            let ghost initial_stamps = stamps.value();
            proof {
                assert(contiguous(point.hist(), first, first));
                assert(writes.value().0 =~= point.hist().0);
                assert(writes.value() == point.hist());
                first_word(point.hist(), first);
                last_is_unique(point, first, first);
                assert forall|bit: u32| bit < 64 && #[trigger] has_bit(bits, bit) implies {
                    &&& first <= initial_stamps[bit as int] <= first
                    &&& has_bit(point.hist().value(initial_stamps[bit as int]), bit)
                    &&& forall|time: nat| point.hist().contains_timestamp(time) && initial_stamps[bit as int] <= time <= first
                        ==> #[trigger] has_bit(point.hist().value(time), bit)
                    &&& point.hist().thread_view(first).contains(point.hist().thread_view(initial_stamps[bit as int]))
                } by {
                    assert(point.hist().get(first) == Some((bits, new_view@)));
                }
                assert forall|bit: u32| #[trigger] zeroes.dom().contains(bit) implies {
                    &&& bit < 64
                    &&& zeroes[bit].ready_at(keys[bit], point.hist().thread_view(initial_stamps[bit as int]))
                } by {
                    assert(keys.dom().contains(bit));
                    zeroes[bit].forward(keys[bit], initial@, new_view@);
                    assert(point.hist().get(first) == Some((bits, new_view@)));
                }
                installed = new_view;
            }
            let tracked (Tracked(zero_storage), Tracked(ready)) = ZeroStorage::Instance::initialize(zeroes, zeroes);
            let tracked bitmap = inventory.bind(index, bits, atomic.loc(), first, bitmap);
            let tracked invariant = WordInvariant::new(
                (atomic.loc(), first, ids.id(), bits, keys, zero_storage.id(), start,
                    (inventory.id(), index, inventory.capacity())),
                (point, (free, (stamps, (ready, (bitmap, writes))))), ns,
            );
            Self { atomic, ids: Tracked(ids), zero_storage: Tracked(zero_storage), invariant: Tracked(invariant) }
        }};
        proof_with! { |= Tracked(installed) }
        word
    }

    #[inline]
    #[verus_spec(bits =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> evidence: Tracked<(Ghost<(AtomicPointsTo<u64>, LoadData)>, ObservedWord)>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            evidence@.0@.1.order == Ordering::Relaxed,
            evidence@.1.witnessed(self.identity(), self.loc()),
            evidence@.1.point == evidence@.0@.0 && evidence@.1.view == final(vs)@,
            evidence@.1.at() == evidence@.0@.1.timestamp && evidence@.1.bits() == bits,
            load_relaxed(evidence@.0@.0, old(vs)@, final(vs)@, bits,
                evidence@.0@.1.timestamp, evidence@.0@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn read(&self) -> u64 {
        proof_decl! { let tracked evidence; }
        let bits = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => state => {
                let tracked (point, (_, (_, (_, (_, writes))))) = &state;
                let (bits, Ghost(event)) = self.atomic.load(Ordering::Relaxed, Tracked(vs), Tracked(point));
                result = bits;
                proof {
                    let tracked sample = self.ids.borrow().record_sample(event.timestamp, bits, writes);
                    evidence = (Ghost((*point, event)), ObservedWord { sample, point: *point, view: vs@, snapshot: None });
                }
            });
            result
        }};
        proof_with! { |= Tracked(evidence) }
        bits
    }

    #[inline]
    #[verus_spec(bits =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(inventory): Tracked<&Inventory>,
            Tracked(previous): Tracked<Option<&bitmap_inventory::samples>>, Tracked(requester): Tracked<Option<epoch_charges::slots>>,
            Tracked(previous_read): Tracked<&ObservedWord>
            -> seen: Tracked<(WordIds::samples, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>,
                bitmap_inventory::samples, Ghost<Option<ChargeSample>>, Option<epoch_charges::slots>, ObservedWord)>
        requires self.wf(), self.matches_inventory(inventory), inventory.accepts_charge(requester),
            previous.is_some() ==> previous.unwrap().instance_id() == inventory.id(),
            previous_read.witnessed(self.identity(), self.loc()),
        ensures ({
            let evidence = seen@.1@;
            &&& final(vs)@.contains(old(vs)@)
            &&& evidence.0.loc() == self.loc()
            &&& evidence.1.loc() == self.loc()
            &&& evidence.0.hist().is_max_timestamp(evidence.2.load_timestamp)
            &&& evidence.1.hist().is_max_timestamp(evidence.2.load_timestamp + 1)
            &&& seen@.0.instance_id() == self.identity()
            &&& seen@.0.element() == (evidence.2.load_timestamp + 1, bits, changes(evidence.1.hist(), evidence.2.load_timestamp + 1).len())
            &&& evidence.0.hist().get_value(previous_read.at()) == Some(previous_read.bits())
            &&& contiguous(evidence.0.hist(), self.history_start(), last_of(evidence.0, self.history_start()))
            &&& seen@.5.witnessed(self.identity(), self.loc())
            &&& seen@.5.measured(self.inventory_id()) && seen@.5.snapshot == Some(seen@.2)
            &&& previous_read.count() <= seen@.2.key()
            &&& previous_read.count() == changes(evidence.0.hist(), previous_read.at()).len()
            &&& seen@.5.point == evidence.0 && seen@.5.view == evidence.2.intermediate_thread_view
            &&& seen@.5.at() == evidence.2.load_timestamp && seen@.5.bits() == bits
            &&& load_timestamp_in_view(evidence.0, old(vs)@, seen@.5.view, seen@.5.at())
            &&& evidence.2.success_order == Ordering::Relaxed
            &&& evidence.2.failure_order.is_none() && evidence.2.weak.is_none()
            &&& update_success(evidence.0, evidence.1, old(vs)@, final(vs)@, bits, bits, Ordering::Relaxed, evidence.2)
            &&& seen@.2.instance_id() == inventory.id()
            &&& seen@.2.key() == seen@.2.value().revision && seen@.2.value().valid()
            &&& seen@.4 == requester && seen@.3@.is_some() == requester.is_some()
            &&& requester.is_some() ==> seen@.3@.unwrap().describes(
                Revision::of(seen@.2), InventorySample {
                    bits, before: evidence.0, after: evidence.1, event: evidence.2,
                    entered: old(vs)@, returned: final(vs)@,
                }, requester.unwrap(), inventory.anchor_budget().unwrap().1)
            &&& seen@.2.value().change.is_some() ==>
                seen@.2.value().change.unwrap().registered(inventory.capacity(), inventory.locations())
            &&& occupied_in_word(seen@.2.value().occupied, inventory.capacity(), self.word_index(), bits)
            &&& previous.is_some() ==> {
                let prior = previous.unwrap();
                &&& prior.key() <= seen@.2.key()
                &&& prior.key() == seen@.2.key() ==> prior.value() == seen@.2.value()
                &&& seen@.2.value().carries_older_occupations(prior.value())
            }
        }),
        opens_invariants [self.namespace(), inventory.namespace()]
        no_unwind
    )]
    pub(super) fn sample(&self) -> u64 {
        proof_decl! {
            let tracked receipt; let ghost evidence; let tracked observed;
            let tracked charges; let tracked retained; let tracked loaded;
        }
        let bits = verus_exec_expr! {{
            let tracked credit = create_open_invariant_credit();
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => state => {
                let tracked (mut point, (free, (stamps, (ready, (bitmap, mut writes))))) = state;
                let ghost before = point;
                let ghost entered = vs@;
                let (bits, Ghost(event)) = self.atomic.fetch_or(0, Ordering::Relaxed, Tracked(vs), Tracked(&mut point));
                result = bits;
                proof {
                    let first = self.invariant@.constant().1;
                    let last = last_of(before, first);
                    assert(bits | 0u64 == bits) by (bit_vector);
                    advance(before, point, first, last, bits, bits, event);
                    extend_word(before, point, first, last);
                    last_is_unique(point, first, last + 1);
                    ThreadView::contains_strict_contains(event.store_message_view, event.load_message_view);
                    advance_stamps(before, point, first, last, bits, bits, stamps.value(), None);
                    evidence = (before, point, event);
                    self.ids.borrow().sample_in_history(previous_read.sample.element(), &previous_read.sample, &writes);
                    contained(before.hist(), previous_read.at(), last);
                    let tracked sample = self.ids.borrow().record_sample(last, bits, &writes);
                    let tracked observed_word = sample;
                    self.ids.borrow().record_write(last + 1, bits, event.store_message_view, &mut writes);
                    receipt = self.ids.borrow().record_sample(last + 1, bits, &writes);
                    let sample = InventorySample { bits, before, after: point, event, entered, returned: vs@ };
                    let tracked (bitmap, latest, accounting, held) = inventory.observe(credit, bitmap, sample, previous, requester);
                    loaded = ObservedWord { sample: observed_word, point: before, view: event.intermediate_thread_view,
                        snapshot: Some(latest.clone()) };
                    observed = latest;
                    charges = accounting;
                    retained = held;
                    state = (point, (free, (stamps, (ready, (bitmap, writes)))));
                }
            });
            result
        }};
        proof_with! { |= Tracked((receipt, Ghost(evidence), observed, charges, retained, loaded)) }
        bits
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&IdStart::ready>,
            Tracked(inventory): Tracked<&Inventory>, Tracked(charge): Tracked<Option<epoch_charges::slots>>,
            Tracked(previous_read): Tracked<&ObservedWord>, Tracked(sponsor): Tracked<BitmapFunding>,
            Tracked(backing): Tracked<Option<&BackingInvariant>>
            -> receipt: Tracked<(
                Option<IdLease>, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>,
                Option<MetadataVacancy>, Option<bitmap_inventory::samples>, Option<epoch_charges::slots>,
                Option<EpochAnchorNumber>, ObservedWord, Option<CandidateLoan>, Option<BitmapFunding>,
            )>
        requires self.wf(), self.matches_inventory(inventory), inventory.accepts_charge(charge),
            sponsor.0.is_some() == charge.is_none(), backing.is_some() == sponsor.0.is_some(),
            sponsor.1.is_some() == charge.is_some(), sponsor.2.id() == inventory.claim_catalog(),
            sponsor.1.is_some() ==> sponsor.1.unwrap().count() == 1 && sponsor.1.unwrap().instance_id() == sponsor.2.id(),
            sponsor.0.is_some() ==> {
                &&& CandidateLoan::accepts(sponsor.0.unwrap().0) && sponsor.0.unwrap().1.count() == 1
                    &&& sponsor.0.unwrap().1.instance_id() == sponsor.0.unwrap().0.instance_id() && inventory.proposal_registry().is_some()
                &&& inventory.proposal_registry().unwrap().0 == sponsor.0.unwrap().0.instance_id()
                &&& backing.unwrap().constant().1 == inventory.proposal_registry().unwrap().1
                &&& backing.unwrap().constant().2 == sponsor.0.unwrap().0.instance_id()
                &&& backing.unwrap().namespace() != self.namespace()
                &&& backing.unwrap().namespace() != inventory.namespace()
            },
            bit < 64, has_bit(expected, bit), ready.instance_id() == self.start_id(),
            previous_read.witnessed(self.identity(), self.loc()),
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.1@.0.loc() == self.loc(), receipt@.1@.1.loc() == self.loc(),
            receipt@.1@.2.success_order == Ordering::AcqRel,
            receipt@.1@.2.failure_order == Some(Ordering::Relaxed),
            receipt@.1@.2.weak == Some(false),
            receipt@.6.witnessed(self.identity(), self.loc()),
            receipt@.6.point == receipt@.1@.0,
            previous_read.count() == changes(receipt@.6.point.hist(), previous_read.at()).len(),
            receipt@.6.at() == receipt@.1@.2.load_timestamp,
            receipt@.6.point.hist().get_value(previous_read.at()) == Some(previous_read.bits()),
            contiguous(receipt@.6.point.hist(), self.history_start(), last_of(receipt@.6.point, self.history_start())),
            receipt@.6.bits() == if out.is_ok() { out.unwrap() } else { out.unwrap_err() },
            match out {
                Ok(observed) => {
                    let lease = receipt@.0.unwrap();
                    let (before, after, event) = receipt@.1@;
                    &&& observed == expected
                    &&& previous_read.count() < receipt@.3.unwrap().key()
                    &&& receipt@.3.unwrap().value().counted()
                    &&& receipt@.0.is_some() && receipt@.4.is_none()
                    &&& receipt@.7.is_some() == sponsor.0.is_some() && receipt@.8.is_none()
                    &&& sponsor.0.is_some() ==> {
                        &&& receipt@.7.unwrap().issued(sponsor.0.unwrap().0, lease, receipt@.3.unwrap())
                        &&& receipt@.7.unwrap().belongs_to(inventory.id(), inventory.proposal_registry())
                    }
                    &&& inventory.owns_number(lease, receipt@.5) && lease.census_matches()
                    &&& charge.is_some() ==> receipt@.5.unwrap().value() == charge.unwrap().element()
                    &&& lease.instance_id() == self.identity()
                    &&& lease.bit() == bit
                    &&& lease.occupation_id().inventory == inventory.id()
                    &&& lease.occupation_id().index == 64 * self.word_index() + bit
                    &&& lease.occupation_id().birth == receipt@.3.unwrap().key()
                    &&& receipt@.3.unwrap().value().changed_birth == Some(lease.occupation_id().birth)
                    &&& receipt@.3.unwrap().value().change.unwrap().acquired(lease, old(vs)@, final(vs)@)
                    &&& receipt@.2.is_some() == self.keys().dom().contains(bit)
                    &&& receipt@.2.is_some() ==> receipt@.2.unwrap().ready_at(self.keys()[bit], final(vs)@)
                    &&& update_success(before, after, old(vs)@, final(vs)@, expected,
                        toggle(expected, bit, false), Ordering::AcqRel, event)
                    &&& receipt@.3.is_some() && receipt@.3.unwrap().instance_id() == inventory.id()
                    &&& receipt@.3.unwrap().value().valid()
                    &&& receipt@.3.unwrap().key() == receipt@.3.unwrap().value().revision
                    &&& receipt@.3.unwrap().value().change == Some(InventoryChange {
                        word: self.word_index(), bit, available: false, prior: expected, before, after, event,
                        record_sponsor: CandidateLoan::sponsor_origin(sponsor.0),
                        entered: old(vs)@, returned: final(vs)@,
                    })
                },
                Err(actual) => receipt@.7.is_none() && receipt@.8 == Some(sponsor) && receipt@.0.is_none() && receipt@.2.is_none() && receipt@.3.is_none()
                    && receipt@.5.is_none() && actual != expected && receipt@.4 == charge
                    && receipt@.6.view == final(vs)@ && receipt@.6.measured(self.inventory_id())
                    && load_timestamp_in_view(receipt@.6.point, old(vs)@, receipt@.6.view, receipt@.6.at())
                    && update_fail(receipt@.1@.0, receipt@.1@.1, old(vs)@, final(vs)@, actual, Ordering::Relaxed, receipt@.1@.2),
            },
        opens_invariants iset![self.namespace(), inventory.namespace()].union(MetadataVacancy::retirement_namespaces(backing))
        no_unwind
    )]
    pub(super) fn claim(&self, expected: u64, bit: u32) -> Result<u64, u64> {
        let next = expected & !(1u64 << bit);
        proof_decl! {
            let tracked lease;
            let tracked returned;
            let ghost evidence;
            let tracked revision;
            let tracked retained_charge;
            let tracked anchor_number;
            let tracked loaded;
            let tracked loan;
            let tracked returned_sponsor;
        }
        let result = verus_exec_expr! {{
            let tracked credit = create_open_invariant_credit();
            let tracked backing_credit = create_open_invariant_credit();
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => state => {
                let tracked (mut point, (mut free, (stamps, (mut ready, (bitmap, mut writes))))) = state;
                let ghost before = point;
                let ghost caller = vs@;
                let (result_value, Ghost(event)) = self.atomic.compare_exchange(
                    expected, next, Ordering::AcqRel, Ordering::Relaxed, Tracked(vs), Tracked(&mut point),
                );
                result = result_value;
                proof {
                    let first = self.invariant@.constant().1;
                    let last = last_of(before, first);
                    let observed = if result_value.is_ok() { expected } else { result_value.unwrap_err() };
                    self.ids.borrow().sample_in_history(previous_read.sample.element(), &previous_read.sample, &writes);
                    let tracked sample = self.ids.borrow().record_sample(event.load_timestamp, observed, &writes);
                    let view = if result_value.is_ok() { event.intermediate_thread_view } else { vs@ };
                    if result_value.is_ok() {
                        contained(before.hist(), previous_read.at(), last);
                        loaded = ObservedWord { sample, point: before, view, snapshot: None };
                        advance(before, point, first, last, expected, next, event);
                        extend_word(before, point, first, last);
                        self.ids.borrow().record_write(last + 1, next, event.store_message_view, &mut writes);
                        last_is_unique(point, first, last + 1);
                        ThreadView::contains_strict_contains(event.store_message_view, event.load_message_view);
                        let prior_stamps = stamps.value();
                        let at = prior_stamps[bit as int];
                        let tracked token = self.ids.borrow().claim(bit, &mut free);
                        self.ids.borrow().can_return(bit, &free, &token);
                        prefix_mask_bits(self.inventory_capacity(), self.word_index(), bit);
                        let change = InventoryChange {
                            word: self.word_index(), bit, available: false, prior: expected, before, after: point, event,
                            record_sponsor: CandidateLoan::sponsor_origin(sponsor.0),
                            entered: caller, returned: vs@,
                        };
                        let ghost sponsor_actor = sponsor.0;
                        let tracked (bitmap, observed, occupation, census, anchor, number, proposal) = if charge.is_some() {
                            let tracked (bitmap, observed, occupation, census, anchor, number) =
                                inventory.reserve_epoch(credit, bitmap, change, charge.tracked_unwrap(), sponsor.1.tracked_unwrap());
                            (bitmap, observed, occupation, census, Some(anchor), Some(number), None)
                        } else {
                            let tracked backing = *backing.tracked_borrow();
                            let tracked reserved;
                            open_atomic_invariant_in_proof!(backing_credit => backing.inner() => registered => {
                                BackingPred::opened(backing.constant(), &registered);
                                let tracked (actor, grant) = sponsor.0.tracked_unwrap();
                                reserved = inventory.reserve(credit, bitmap, change, actor, grant, &mut registered);
                            });
                            let tracked (bitmap, observed, occupation, census, proposal) = reserved;
                            (bitmap, observed, occupation, census, None, None, Some(proposal))
                        };
                        retained_charge = None;
                        anchor_number = number;
                        advance_stamps(before, point, first, last, expected, next, prior_stamps, Some((bit, false)));
                        let tracked acquired = IdLease { token, occupation, census, anchor, released_at: at, release_view: before.hist().thread_view(at) };
                        assert(first <= at <= event.load_timestamp);
                        assert(at > 0 && before.hist().contains_timestamp((at - 1) as nat) ==> at != first);
                        assert(change.acquired(acquired, caller, vs@));
                        loan = if sponsor_actor.is_some() {
                            Some(CandidateLoan::reserve(sponsor_actor.unwrap().0, acquired, observed.clone(), proposal.tracked_unwrap()))
                        } else { None };
                        returned_sponsor = None;
                        revision = Some(observed);
                        lease = Some(acquired);
                        let keys = self.keys();
                        let ghost old_zeroes = ready.value();
                        if keys.dom().contains(bit) {
                            assert(old_zeroes.dom().contains(bit));
                            assert(old_zeroes[bit].ready_at(keys[bit], before.hist().thread_view(at)));
                            let tracked zero = self.zero_storage.borrow().take(bit, &mut ready);
                            assert(zero == old_zeroes[bit]);
                            zero.forward(keys[bit], before.hist().thread_view(at), vs@);
                            returned = Some(zero);
                        } else {
                            returned = None;
                        }
                        let zeroes = ready.value();
                        toggle_bit(expected, bit, false);
                        assert forall|other: u32| #[trigger] zeroes.dom().contains(other) <==>
                            keys.dom().contains(other) && has_bit(next, other) by {
                            if keys.dom().contains(other) && other != bit {
                                assert(other < 64);
                                assert(has_bit(next, other) == has_bit(expected, other));
                            }
                        }
                        assert forall|other: u32| #[trigger] zeroes.dom().contains(other) implies {
                            &&& other < 64
                            &&& zeroes[other].ready_at(keys[other], point.hist().thread_view(prior_stamps[other as int]))
                        } by {
                            assert(old_zeroes.dom().contains(other));
                            assert(zeroes[other] == old_zeroes[other]);
                            assert(point.hist().thread_view(prior_stamps[other as int]) ==
                                before.hist().thread_view(prior_stamps[other as int]));
                        }
                        state = (point, (free, (stamps, (ready, (bitmap, writes)))));
                    } else {
                        lease = None;
                        returned = None;
                        assert(before.hist().contains_timestamp(event.load_timestamp));
                        contained(before.hist(), event.load_timestamp, last);
                        let tracked measured = inventory.conflict(credit, &bitmap);
                        loaded = ObservedWord { sample, point: before, view, snapshot: Some(measured) };
                        assert(loaded.measured(self.inventory_id()));
                        revision = None;
                        retained_charge = charge;
                        loan = None;
                        returned_sponsor = Some(sponsor);
                        anchor_number = None;
                        state = (point, (free, (stamps, (ready, (bitmap, writes)))));
                    }
                    evidence = (before, point, event);
                }
            });
            result
        }};
        proof_with! { |= Tracked((lease, Ghost(evidence), returned, revision, retained_charge, anchor_number, loaded, loan, returned_sponsor)) }
        result
    }

    #[inline]
    #[verus_spec(before =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(lease): Tracked<IdLease>,
            Tracked(zero): Tracked<Option<MetadataVacancy>>, Tracked(inventory): Tracked<&Inventory>,
            Tracked(number): Tracked<Option<EpochAnchorNumber>>, Tracked(backing): Tracked<Option<&BackingInvariant>>
            -> released: Tracked<(Ghost<IdRelease>, bitmap_inventory::samples, Option<epoch_charges::slots>,
                Ghost<Option<MetadataVacancy>>, Option<RawActorRight>)>
        requires self.wf(), self.matches_inventory(inventory), inventory.owns_number(lease, number), lease.census_matches(),
            bit < 64, lease.instance_id() == self.identity(), lease.bit() == bit,
            lease.occupation_id().inventory == inventory.id(),
            lease.occupation_id().index == 64 * self.word_index() + bit,
            zero.is_some() == self.keys().dom().contains(bit),
            zero.is_some() ==> zero.unwrap().returnable(self.keys()[bit], old(vs)@,
                lease.occupation_id(), MetadataVacancy::retirement_registry(backing)),
            backing.is_some() ==> backing.unwrap().namespace() != self.namespace(),
        ensures
            final(vs)@.contains(old(vs)@), !has_bit(before, bit),
            released@.0@.prior == before,
            released@.0@.witnessed(self.loc(), self.identity(), bit, old(vs)@, final(vs)@),
            released@.3@.is_some() == zero.is_some(),
            released@.3@.is_some() ==> released@.3@.unwrap().ready_at(self.keys()[bit], released@.0@.event.store_message_view),
            released@.1.instance_id() == inventory.id() && released@.1.value().valid(),
            released@.1.key() == released@.1.value().revision,
            inventory.accepts_charge(released@.2),
            number.is_some() ==> released@.2.unwrap().element() == number.unwrap().value(),
            released@.0@.occupation == lease.occupation_id(),
            released@.4.is_some() == (zero.is_some() && zero.unwrap().rejected_birth().is_some()),
            released@.4.is_some() ==> zero.unwrap().idle_final_right(released@.4.unwrap()),
            zero.is_some() ==> {
                let vacancy = zero.unwrap();
                let returned = released@.3@.unwrap().returned_rejection();
                &&& returned.is_some() == vacancy.rejected_birth().is_some()
                &&& returned.is_some() ==> {
                    let attribution = returned.unwrap();
                    &&& MetadataVacancy::retirement_registry(backing) == Some(attribution.instance_id())
                    &&& attribution.key() == vacancy.rejected_birth().unwrap()
                    &&& vacancy.retiring_actor().is_some()
                    &&& attribution.value() == (released@.0@.occupation, vacancy.retiring_actor().unwrap())
                }
            },
            released@.1.value().changed_birth == Some(lease.occupation_id().birth),
            released@.1.value().change == Some(InventoryChange {
                word: self.word_index(), bit, available: true, prior: before, record_sponsor: None,
                before: released@.0@.before, after: released@.0@.after, event: released@.0@.event,
                entered: old(vs)@, returned: final(vs)@,
            }),
        opens_invariants iset![self.namespace(), inventory.namespace()].union(MetadataVacancy::retirement_namespaces(backing))
        no_unwind
    )]
    pub(super) fn release(&self, bit: u32) -> u64 {
        let mask = 1u64 << bit;
        proof_decl! { let tracked released; }
        let prior = verus_exec_expr! {{
            let tracked credit = create_open_invariant_credit();
            let tracked retirement_credit = create_open_invariant_credit();
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => state => {
                let tracked (mut point, (mut free, (mut stamps, (mut ready, (bitmap, mut writes))))) = state;
                let ghost before = point;
                let ghost caller = vs@;
                let (word, Ghost(event)) = self.atomic.fetch_or(mask, Ordering::Release, Tracked(vs), Tracked(&mut point));
                result = word;
                proof {
                    let first = self.invariant@.constant().1;
                    let last = last_of(before, first);
                    let next = word | mask;
                    advance(before, point, first, last, word, next, event);
                    extend_word(before, point, first, last);
                    self.ids.borrow().record_write(last + 1, next, event.store_message_view, &mut writes);
                    last_is_unique(point, first, last + 1);
                    self.ids.borrow().can_return(bit, &free, &lease.token);
                    prefix_mask_bits(self.inventory_capacity(), self.word_index(), bit);
                    let change = InventoryChange {
                        word: self.word_index(), bit, available: true, prior: word, before, after: point, event,
                        record_sponsor: None,
                        entered: caller, returned: vs@,
                    };
                    let ghost occupation = lease.occupation_id();
                    let tracked (bitmap, observed, charge) = if lease.anchor.is_some() {
                        let tracked (bitmap, observed, charge) = inventory.retire_epoch(
                            credit, bitmap, change, lease.occupation, lease.census, lease.anchor.tracked_unwrap(),
                            number.tracked_unwrap());
                        (bitmap, observed, Some(charge))
                    } else {
                        let tracked (bitmap, observed) = inventory.retire(credit, bitmap, change, lease.occupation, lease.census);
                        (bitmap, observed, None)
                    };
                    let prior_stamps = stamps.value();
                    self.ids.borrow().give_back(bit, last + 1, &mut free, lease.token, &mut stamps);
                    ThreadView::contains_strict_contains(event.store_message_view, event.load_message_view);
                    advance_stamps(before, point, first, last, word, next, prior_stamps, Some((bit, true)));
                    let keys = self.keys();
                    let ghost old_zeroes = ready.value();
                    let ghost added;
                    let tracked returned_pin;
                    if zero.is_some() {
                        let tracked (put, pin) = zero.tracked_unwrap().finish_return(keys[bit], caller,
                            occupation, &observed, backing, retirement_credit);
                        returned_pin = pin;
                        put.forward(keys[bit], caller, event.store_message_view);
                        added = Some(put);
                        self.zero_storage.borrow().put(bit, put, &mut ready, put);
                    } else {
                        added = None;
                        returned_pin = None;
                    }
                    let zeroes = ready.value();
                    toggle_bit(word, bit, true);
                    assert forall|other: u32| #[trigger] zeroes.dom().contains(other) <==>
                        keys.dom().contains(other) && has_bit(next, other) by {
                        if keys.dom().contains(other) && other != bit {
                            assert(other < 64);
                            assert(has_bit(next, other) == has_bit(word, other));
                        }
                    }
                    assert forall|other: u32| #[trigger] zeroes.dom().contains(other) implies {
                        &&& other < 64
                        &&& zeroes[other].ready_at(keys[other], point.hist().thread_view(stamps.value()[other as int]))
                    } by {
                        if other == bit {
                            assert(added.is_some());
                            assert(zeroes[other] == added.unwrap());
                            assert(point.hist().thread_view(last + 1) == event.store_message_view);
                        } else {
                            assert(old_zeroes.dom().contains(other));
                            assert(zeroes[other] == old_zeroes[other]);
                            assert(stamps.value()[other as int] == prior_stamps[other as int]);
                            assert(point.hist().thread_view(prior_stamps[other as int]) ==
                                before.hist().thread_view(prior_stamps[other as int]));
                        }
                    }
                    released = (Ghost(IdRelease { occupation, instance: self.identity(), bit, before, after: point, event, prior: word }),
                        observed, charge, Ghost(added), returned_pin);
                    state = (point, (free, (stamps, (ready, (bitmap, writes)))));
                }
            });
            result
        }};
        proof_with! { |= Tracked(released) }
        prior
    }
}
