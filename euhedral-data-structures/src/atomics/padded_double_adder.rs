// verus: proven
#[cfg(verus_keep_ghost)]
use super::atomic_double::FloatAddWitness;
use super::{PaddedAtomicDoubleArray, binary64, thread_random};
use core::sync::atomic::Ordering;
use std::ops::Deref;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::atomic_long::WordCursors;
use super::atomic_long::{LoadWitness, UpdateWitness};
#[cfg(verus_keep_ghost)]
use super::padded_atomic_double_array::DoubleStoreObservation;
#[cfg(verus_keep_ghost)]
use super::thread_random::RandomStep;
#[cfg(verus_keep_ghost)]
use super::verus::float::{
    add_result, div_result, integer_result, is_finite, max_result, min_result,
};
#[cfg(verus_keep_ghost)]
use super::verus::word::{exchanged_at, read_from, replaced_at};
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

#[cfg(verus_keep_ghost)]
use super::verus::word::{append_view, chained_views};

verus! {

pub type DoubleObservation = (f64, LoadWitness<u64>, ThreadView, ThreadView);
pub type DoubleReset = (f64, UpdateWitness<u64>, ThreadView, ThreadView);

/// A striped f64 counter. Reductions skip nonfinite values and read each slot in order.
#[derive(Debug)]
pub struct PaddedDoubleAdder {
    array: PaddedAtomicDoubleArray,
}

impl PaddedDoubleAdder {
    pub closed spec fn array(&self) -> PaddedAtomicDoubleArray {
        self.array
    }

    pub open spec fn reads(&self, reads: Seq<DoubleObservation>) -> bool {
        forall|idx: int| 0 <= idx < reads.len() ==> {
            let (value, receipt, before, after) = #[trigger] reads[idx];
            read_from(receipt, self.array().logical_word(idx).location(), before, after, value.to_bits_spec(), Ordering::Acquire)
        }
    }

    pub open spec fn resets(&self, writes: Seq<DoubleReset>) -> bool {
        forall|idx: int| 0 <= idx < writes.len() ==> {
            let (value, receipt, before, after) = #[trigger] writes[idx];
            replaced_at(receipt, self.array().logical_word(idx).location(), before, after, value.to_bits_spec(), 0u64, Ordering::SeqCst)
        }
    }
}

impl Deref for PaddedDoubleAdder {
    type Target = PaddedAtomicDoubleArray;

    #[inline]
    fn deref(&self) -> (array: &PaddedAtomicDoubleArray)
        ensures *array == self.array(),
    {
        &self.array
    }
}


pub open spec fn sum_step(old: f64, value: f64, next: f64) -> bool {
    if is_finite(value.to_bits_spec()) {
        add_result(old.to_bits_spec(), value.to_bits_spec(), next.to_bits_spec())
    } else {
        next == old
    }
}

pub open spec fn min_step(old: f64, value: f64, next: f64) -> bool {
    if is_finite(value.to_bits_spec()) {
        min_result(old.to_bits_spec(), value.to_bits_spec(), next.to_bits_spec())
    } else {
        next == old
    }
}

pub open spec fn max_step(old: f64, value: f64, next: f64) -> bool {
    if is_finite(value.to_bits_spec()) {
        max_result(old.to_bits_spec(), value.to_bits_spec(), next.to_bits_spec())
    } else {
        next == old
    }
}

pub open spec fn finite_count(values: Seq<f64>) -> nat
    decreases values.len(),
{
    if values.len() == 0 { 0 }
    else {
        finite_count(values.drop_last()) + if is_finite(values.last().to_bits_spec()) { 1nat } else { 0nat }
    }
}

} // verus!

#[verus_verify]
impl PaddedDoubleAdder {
    /// One slot per available CPU, with one slot on query failure.
    #[verus_spec(adder =>
        with Ghost(namespace): Ghost<int>, Ghost(padding): Ghost<int>, Ghost(ordered): Ghost<bool>
            -> initial: Tracked<(ViewSeen, WordCursors<u64>, Option<usize>)>
        requires namespace != padding,
        ensures
            adder.array().starts(ordered, initial@.1, initial@.0@),
            adder.array().layout().logical_length() == match initial@.2 {
                Some(reported) => reported,
                None => 1usize,
            },
            adder.array().valid(), adder.array().layout().logical_length() > 0,
            adder.array().layout().configured_for(adder.array().layout().logical_length(), true, false),
            adder.array().namespace() == namespace, adder.array().padding_namespace() == padding,
    )]
    pub fn new() -> Self {
        let detected = super::parallelism::available_stripes();
        let length = detected.unwrap_or(1);
        proof_decl! { let tracked access; }
        let adder = {
            proof_with! { Ghost(namespace), Ghost(padding), Ghost(ordered) => Tracked(access) }
            Self::with_length(length)
        };
        proof_decl! {
            let tracked (view, cursors) = access;
            let tracked sized = (view, cursors, detected);
        }
        proof_with! { |= Tracked(sized) }
        adder
    }

    /// Creates a striped counter with logical indexing and 64-byte spacing.
    #[verus_spec(adder =>
        with Ghost(namespace): Ghost<int>, Ghost(padding): Ghost<int>, Ghost(ordered): Ghost<bool>
            -> initial: Tracked<(ViewSeen, WordCursors<u64>)>
        requires length <= (i32::MAX as usize) / 2, namespace != padding,
        ensures
            adder.array().starts(ordered, initial@.1, initial@.0@),
            adder.array().valid(), adder.array().layout().configured_for(length, true, false),
            adder.array().namespace() == namespace, adder.array().padding_namespace() == padding,
    )]
    pub fn with_length(length: usize) -> Self {
        proof_decl! { let tracked access; }
        let adder = {
            proof_with! { Ghost(namespace), Ghost(padding), Ghost(ordered) => Tracked(access) }
            Self::with_options(length, true, false)
        };
        proof_with! { |= Tracked(access) }
        adder
    }

    /// Creates a striped counter with the selected indexing mode and spacing.
    #[verus_spec(adder =>
        with Ghost(namespace): Ghost<int>, Ghost(padding): Ghost<int>, Ghost(ordered): Ghost<bool>
            -> initial: Tracked<(ViewSeen, WordCursors<u64>)>
        requires length <= (i32::MAX as usize) / 2, namespace != padding,
        ensures
            adder.array().starts(ordered, initial@.1, initial@.0@),
            adder.array().valid(), adder.array().layout().configured_for(length, bounds_check, pad128),
            adder.array().namespace() == namespace, adder.array().padding_namespace() == padding,
    )]
    pub fn with_options(length: usize, bounds_check: bool, pad128: bool) -> Self {
        proof_decl! { let tracked access; }
        let array = {
            proof_with! { Ghost(namespace), Ghost(padding), Ghost(ordered) => Tracked(access) }
            PaddedAtomicDoubleArray::with_options(length, bounds_check, pad128)
        };
        proof_with! { |= Tracked(access) }
        Self { array }
    }

    /// Adds with release ordering to a per-thread selected logical slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<(FloatAddWitness, u64, RandomStep)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().layout().logical_length() > 0,
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            self.array().raw_word(thread_random::signed(receipt@.1)).key().observed(*old(cursors), receipt@.0.previous.to_bits_spec()),
            self.array().raw_word(thread_random::signed(receipt@.1)).key().wrote(*old(cursors), *final(cursors), receipt@.0.stored.to_bits_spec()),
            {
                let p = self.array().raw_word(thread_random::signed(receipt@.1)).key().index;
                let i = super::padded_index::raw_index(thread_random::signed(receipt@.1), self.array().layout().logical_length());
                &&& 0 <= i < self.array().layout().logical_length()
                &&& p == self.array().layout().logical_index(i)
                &&& self.array().raw_word(thread_random::signed(receipt@.1)).key() == self.array().physical_key(p)
            },
            add_result(receipt@.0.previous.to_bits_spec(), value.to_bits_spec(), receipt@.0.stored.to_bits_spec()),
            exchanged_at(receipt@.0.exchange, self.array().raw_word(thread_random::signed(receipt@.1)).location(), receipt@.0.before_exchange,
                final(view)@, receipt@.0.previous.to_bits_spec(), receipt@.0.stored.to_bits_spec(),
                Ordering::Release, Ordering::Relaxed, true, Ok(receipt@.0.previous.to_bits_spec())),
            receipt@.1 == thread_random::mix(receipt@.2.after),
            receipt@.2.after == receipt@.2.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64),
        opens_invariants [self.array().namespace()]

    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn add(&self, value: f64) {
        proof_decl! { let ghost step; }
        let random = {
            proof_with! { => Ghost(step) }
            thread_random::next_u64()
        };
        let raw = thread_random::signed_word(random);
        let (_, _write) = verus_exec_expr! {{
            let slot = self.array.raw_slot(raw);
            let ghost before = view@;
            let ghost held = *cursors;
            proof { assert(self.array().physical_key(slot.key().index).ready(held, before)); }
            let result = slot.add_with(value, Ordering::Release, Tracked(view), Tracked(cursors));
            proof { self.array().retain_others(slot.key().index, held, *cursors, before, view@); }
            result
        }};
        proof_decl! { let ghost trace = (_write@, random, step); }
        proof_with! { |= Ghost(trace) }
        ()
    }

    /// Adds with release ordering to the indexed slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires
            self.array().key(idx).ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().valid_index(idx),
        ensures
            final(view)@.contains(old(view)@),
            self.array().key(idx).ready(*final(cursors), final(view)@),
            self.array().key(idx).observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.array().key(idx).wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.array().location(idx), receipt@.before_exchange,
                final(view)@, receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::Release, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),

        opens_invariants [self.array().index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn add_at(&self, idx: usize, value: f64) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
        self.array.get_and_add_release(idx, value);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Adds with release ordering to a per-thread selected logical slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<(FloatAddWitness, u64, RandomStep)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().layout().logical_length() > 0,
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            self.array().raw_word(thread_random::signed(receipt@.1)).key().observed(*old(cursors), receipt@.0.previous.to_bits_spec()),
            self.array().raw_word(thread_random::signed(receipt@.1)).key().wrote(*old(cursors), *final(cursors), receipt@.0.stored.to_bits_spec()),
            {
                let p = self.array().raw_word(thread_random::signed(receipt@.1)).key().index;
                let i = super::padded_index::raw_index(thread_random::signed(receipt@.1), self.array().layout().logical_length());
                &&& 0 <= i < self.array().layout().logical_length()
                &&& p == self.array().layout().logical_index(i)
                &&& self.array().raw_word(thread_random::signed(receipt@.1)).key() == self.array().physical_key(p)
            },
            add_result(receipt@.0.previous.to_bits_spec(), 1.0f64.to_bits_spec(), receipt@.0.stored.to_bits_spec()),
            exchanged_at(receipt@.0.exchange, self.array().raw_word(thread_random::signed(receipt@.1)).location(), receipt@.0.before_exchange,
                final(view)@, receipt@.0.previous.to_bits_spec(), receipt@.0.stored.to_bits_spec(),
                Ordering::Release, Ordering::Relaxed, true, Ok(receipt@.0.previous.to_bits_spec())),
            receipt@.1 == thread_random::mix(receipt@.2.after),
            receipt@.2.after == receipt@.2.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64),
        opens_invariants [self.array().namespace()]

    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn increment(&self) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
        self.add(1.0f64);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Adds with release ordering to the indexed slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires
            self.array().key(idx).ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().valid_index(idx),
        ensures
            final(view)@.contains(old(view)@),
            self.array().key(idx).ready(*final(cursors), final(view)@),
            self.array().key(idx).observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.array().key(idx).wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), 1.0f64.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.array().location(idx), receipt@.before_exchange,
                final(view)@, receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::Release, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),

        opens_invariants [self.array().index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn increment_at(&self, idx: usize) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
        self.add_at(idx, 1.0f64);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Adds with release ordering to a per-thread selected logical slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<(FloatAddWitness, u64, RandomStep)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().layout().logical_length() > 0,
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            self.array().raw_word(thread_random::signed(receipt@.1)).key().observed(*old(cursors), receipt@.0.previous.to_bits_spec()),
            self.array().raw_word(thread_random::signed(receipt@.1)).key().wrote(*old(cursors), *final(cursors), receipt@.0.stored.to_bits_spec()),
            {
                let p = self.array().raw_word(thread_random::signed(receipt@.1)).key().index;
                let i = super::padded_index::raw_index(thread_random::signed(receipt@.1), self.array().layout().logical_length());
                &&& 0 <= i < self.array().layout().logical_length()
                &&& p == self.array().layout().logical_index(i)
                &&& self.array().raw_word(thread_random::signed(receipt@.1)).key() == self.array().physical_key(p)
            },
            add_result(receipt@.0.previous.to_bits_spec(), (-1.0f64).to_bits_spec(), receipt@.0.stored.to_bits_spec()),
            exchanged_at(receipt@.0.exchange, self.array().raw_word(thread_random::signed(receipt@.1)).location(), receipt@.0.before_exchange,
                final(view)@, receipt@.0.previous.to_bits_spec(), receipt@.0.stored.to_bits_spec(),
                Ordering::Release, Ordering::Relaxed, true, Ok(receipt@.0.previous.to_bits_spec())),
            receipt@.1 == thread_random::mix(receipt@.2.after),
            receipt@.2.after == receipt@.2.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64),
        opens_invariants [self.array().namespace()]

    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn decrement(&self) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
        self.add(-1.0f64);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Adds with release ordering to the indexed slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires
            self.array().key(idx).ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().valid_index(idx),
        ensures
            final(view)@.contains(old(view)@),
            self.array().key(idx).ready(*final(cursors), final(view)@),
            self.array().key(idx).observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.array().key(idx).wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), (-1.0f64).to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.array().location(idx), receipt@.before_exchange,
                final(view)@, receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::Release, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),

        opens_invariants [self.array().index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn decrement_at(&self, idx: usize) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
        self.add_at(idx, -1.0f64);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Returns the smallest finite observation, or f64::MAX when none are finite.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> trace: Ghost<(Seq<f64>, Seq<DoubleObservation>, Seq<f64>)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i].to_bits_spec()),
            *final(cursors) == *old(cursors),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.reads(trace@.1),
            chained_views(trace@.1, |event: DoubleObservation| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            trace@.2.len() == trace@.0.len() + 1,
            trace@.2[0].to_bits_spec() == 0x7fef_ffff_ffff_ffffu64,
            forall|i: int| 0 <= i < trace@.0.len() ==>
                min_step(#[trigger] trace@.2[i], trace@.0[i], #[trigger] trace@.2[i + 1]),
            answer == trace@.2.last(),
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn min(&self) -> f64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = f64::from_bits(0x7fef_ffff_ffff_ffff);
            assert(is_finite(0x7fef_ffff_ffff_ffffu64)) by (compute);
            let mut idx = 0;

            let ghost mut values = Seq::<f64>::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<DoubleObservation>::empty();
            let ghost mut partial = seq![result];
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    *cursors == *old(cursors),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i].to_bits_spec()),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize, idx <= count,
                    values.len() == idx, observations.len() == idx,
                    self.reads(observations),
                    chained_views(observations, |event: DoubleObservation| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    partial.len() == idx + 1, result == partial.last(),
                    partial[0].to_bits_spec() == 0x7fef_ffff_ffff_ffffu64,
                    forall|i: int| 0 <= i < idx ==> min_step(#[trigger] partial[i], values[i], #[trigger] partial[i + 1]),

                    is_finite(result.to_bits_spec()),
                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).load_with(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().retain_others(position, held, *cursors, before, view@);
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value.to_bits_spec()));
                }
                if binary64::finite(value) {
                    result = result.min(value);

                }
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: DoubleObservation| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    values = values.push(value);
                    partial = partial.push(result);
                }
                idx += 1;
            }
            (result, Ghost((values, observations, partial)))
        }};
        proof_with! { |= _trace }
        answer
    }

    /// Returns the largest finite observation, or f64::MIN when none are finite.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> trace: Ghost<(Seq<f64>, Seq<DoubleObservation>, Seq<f64>)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i].to_bits_spec()),
            *final(cursors) == *old(cursors),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.reads(trace@.1),
            chained_views(trace@.1, |event: DoubleObservation| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            trace@.2.len() == trace@.0.len() + 1,
            trace@.2[0].to_bits_spec() == 0xffef_ffff_ffff_ffffu64,
            forall|i: int| 0 <= i < trace@.0.len() ==>
                max_step(#[trigger] trace@.2[i], trace@.0[i], #[trigger] trace@.2[i + 1]),
            answer == trace@.2.last(),
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn max(&self) -> f64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = f64::from_bits(0xffef_ffff_ffff_ffff);
            assert(is_finite(0xffef_ffff_ffff_ffffu64)) by (compute);
            let mut idx = 0;

            let ghost mut values = Seq::<f64>::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<DoubleObservation>::empty();
            let ghost mut partial = seq![result];
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    *cursors == *old(cursors),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i].to_bits_spec()),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize, idx <= count,
                    values.len() == idx, observations.len() == idx,
                    self.reads(observations),
                    chained_views(observations, |event: DoubleObservation| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    partial.len() == idx + 1, result == partial.last(),
                    partial[0].to_bits_spec() == 0xffef_ffff_ffff_ffffu64,
                    forall|i: int| 0 <= i < idx ==> max_step(#[trigger] partial[i], values[i], #[trigger] partial[i + 1]),

                    is_finite(result.to_bits_spec()),
                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).load_with(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().retain_others(position, held, *cursors, before, view@);
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value.to_bits_spec()));
                }
                if binary64::finite(value) {
                    result = result.max(value);

                }
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: DoubleObservation| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    values = values.push(value);
                    partial = partial.push(result);
                }
                idx += 1;
            }
            (result, Ghost((values, observations, partial)))
        }};
        proof_with! { |= _trace }
        answer
    }

    /// Returns the in-order binary64 sum of the finite observations.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> trace: Ghost<(Seq<f64>, Seq<DoubleObservation>, Seq<f64>)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i].to_bits_spec()),
            *final(cursors) == *old(cursors),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.reads(trace@.1),
            chained_views(trace@.1, |event: DoubleObservation| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            trace@.2.len() == trace@.0.len() + 1,
            trace@.2[0].to_bits_spec() == 0u64,
            forall|i: int| 0 <= i < trace@.0.len() ==>
                sum_step(#[trigger] trace@.2[i], trace@.0[i], #[trigger] trace@.2[i + 1]),
            answer == trace@.2.last(),
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn sum(&self) -> f64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = 0.0;
            let mut idx = 0;

            let ghost mut values = Seq::<f64>::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<DoubleObservation>::empty();
            let ghost mut partial = seq![result];
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    *cursors == *old(cursors),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i].to_bits_spec()),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize, idx <= count,
                    values.len() == idx, observations.len() == idx,
                    self.reads(observations),
                    chained_views(observations, |event: DoubleObservation| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    partial.len() == idx + 1, result == partial.last(),
                    partial[0].to_bits_spec() == 0u64,
                    forall|i: int| 0 <= i < idx ==> sum_step(#[trigger] partial[i], values[i], #[trigger] partial[i + 1]),


                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).load_with(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().retain_others(position, held, *cursors, before, view@);
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value.to_bits_spec()));
                }
                if binary64::finite(value) {
                    result = binary64::add(result, value);

                }
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: DoubleObservation| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    values = values.push(value);
                    partial = partial.push(result);
                }
                idx += 1;
            }
            (result, Ghost((values, observations, partial)))
        }};
        proof_with! { |= _trace }
        answer
    }

    /// Returns the binary64 mean of the finite observations, or positive zero when none are finite.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> trace: Ghost<(Seq<f64>, Seq<DoubleObservation>, Seq<f64>, f64)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i].to_bits_spec()),
            *final(cursors) == *old(cursors),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.reads(trace@.1),
            chained_views(trace@.1, |event: DoubleObservation| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            trace@.2.len() == trace@.0.len() + 1,
            trace@.2[0].to_bits_spec() == 0u64,
            forall|i: int| 0 <= i < trace@.0.len() ==>
                sum_step(#[trigger] trace@.2[i], trace@.0[i], #[trigger] trace@.2[i + 1]),
            finite_count(trace@.0) == 0 ==> answer.to_bits_spec() == 0,
            finite_count(trace@.0) > 0 ==>
                integer_result(finite_count(trace@.0) as int, trace@.3.to_bits_spec())
                    && div_result(trace@.2.last().to_bits_spec(), trace@.3.to_bits_spec(), answer.to_bits_spec()),
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn mean(&self) -> f64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = 0.0;
            let mut idx = 0;
            let mut finite_slots = 0u32;
            let ghost mut values = Seq::<f64>::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<DoubleObservation>::empty();
            let ghost mut partial = seq![result];
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    *cursors == *old(cursors),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i].to_bits_spec()),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize, idx <= count,
                    values.len() == idx, observations.len() == idx,
                    self.reads(observations),
                    chained_views(observations, |event: DoubleObservation| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    partial.len() == idx + 1, result == partial.last(),
                    partial[0].to_bits_spec() == 0u64,
                    forall|i: int| 0 <= i < idx ==> sum_step(#[trigger] partial[i], values[i], #[trigger] partial[i + 1]),
                    finite_slots == finite_count(values), finite_slots <= idx,

                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).load_with(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().retain_others(position, held, *cursors, before, view@);
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value.to_bits_spec()));
                }
                if binary64::finite(value) {
                    result = binary64::add(result, value);
                    finite_slots += 1;
                }
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: DoubleObservation| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    let prefix = values;
                    values = values.push(value);
                    assert(values.drop_last() =~= prefix);
                    assert(values.last() == value);
                    assert(finite_count(values) == finite_count(prefix)
                        + (if is_finite(value.to_bits_spec()) { 1nat } else { 0nat }));
                    partial = partial.push(result);
                }
                idx += 1;
            }
            if finite_slots == 0 {
                (0.0, Ghost((values, observations, partial, 0.0)))
            } else {
                let divisor = binary64::from_i128(finite_slots as i128);
                let mean = binary64::divide(result, divisor);
                (mean, Ghost((values, observations, partial, divisor)))
            }
        }};
        proof_with! { |= _trace }
        answer
    }

    /// Swaps positive zero into every logical slot and sums the finite previous values.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> trace: Ghost<(Seq<f64>, Seq<DoubleReset>, Seq<f64>)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i].to_bits_spec()),
            self.array().filled(*old(cursors), *final(cursors), self.array().layout().logical_length() as int, 0u64),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.resets(trace@.1),
            chained_views(trace@.1, |event: DoubleReset| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            trace@.2.len() == trace@.0.len() + 1,
            trace@.2[0].to_bits_spec() == 0u64,
            forall|i: int| 0 <= i < trace@.0.len() ==>
                sum_step(#[trigger] trace@.2[i], trace@.0[i], #[trigger] trace@.2[i + 1]),
            answer == trace@.2.last(),
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn sum_and_reset(&self) -> f64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = 0.0;
            let mut idx = 0;

            let ghost mut values = Seq::<f64>::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<DoubleReset>::empty();
            let ghost mut partial = seq![result];
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    self.array().ready(*old(cursors), entry_view),
                    self.array().filled(*old(cursors), *cursors, idx as int, 0u64),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i].to_bits_spec()),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize, idx <= count,
                    values.len() == idx, observations.len() == idx,
                    self.resets(observations),
                    chained_views(observations, |event: DoubleReset| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    partial.len() == idx + 1, result == partial.last(),
                    partial[0].to_bits_spec() == 0u64,
                    forall|i: int| 0 <= i < idx ==> sum_step(#[trigger] partial[i], values[i], #[trigger] partial[i + 1]),


                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).swap_with(0.0, Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().extend_fill(idx as int, *old(cursors), held, *cursors, before, view@, 0u64);
                    if self.array().physical_key(position).ordered() {
                        assert(self.array().physical_key(position).ready(*old(cursors), entry_view));
                        assert(old(cursors)[position] == held[position]);
                    }
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value.to_bits_spec()));
                }
                if binary64::finite(value) {
                    result = binary64::add(result, value);

                }
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: DoubleReset| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    values = values.push(value);
                    partial = partial.push(result);
                }
                idx += 1;
            }
            (result, Ghost((values, observations, partial)))
        }};
        proof_with! { |= _trace }
        answer
    }
    /// Stores zero with release ordering in every logical slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> trace: Ghost<Seq<DoubleStoreObservation>>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            self.array().filled(*old(cursors), *final(cursors), self.array().layout().logical_length() as int, 0u64),
            trace@.len() == self.array().layout().logical_length(),
            self.array().stored_logical(trace@, 0.0, Ordering::Release),
            chained_views(trace@, |event: DoubleStoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    pub fn reset(&self) {
        proof_decl! { let ghost trace; }
        proof_with! { Tracked(view), Tracked(cursors) => Ghost(trace) }
        self.array.fill_release(0.0);
        proof_with! { |= Ghost(trace) }
        ()
    }
}

#[verus_verify]
impl Default for PaddedDoubleAdder {
    #[verus_spec(adder =>
        ensures
            forall|p: int| 0 <= p < adder.array().layout().physical_length()
                ==> !(#[trigger] adder.array().physical_key(p).ordered()),
            adder.array().valid(), adder.array().layout().logical_length() > 0,
            adder.array().layout().configured_for(adder.array().layout().logical_length(), true, false),
            adder.array().namespace() == 0, adder.array().padding_namespace() == 1,
    )]
    fn default() -> Self {
        proof_with! { Ghost(0), Ghost(1), Ghost(false) => _ }
        Self::new()
    }
}
