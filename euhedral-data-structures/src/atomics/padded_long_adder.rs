// verus: proven
use super::{PaddedAtomicLongArray, binary64, thread_random};
use core::sync::atomic::Ordering;
use std::ops::Deref;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::atomic_long::WordCursors;
use super::atomic_long::{LoadWitness, UpdateWitness};
#[cfg(verus_keep_ghost)]
use super::padded_atomic_long_array::StoreObservation;
#[cfg(verus_keep_ghost)]
use super::thread_random::RandomStep;
#[cfg(verus_keep_ghost)]
use super::verus::float::{div_result, integer_result};
#[cfg(verus_keep_ghost)]
use super::verus::word::{read_from, replaced_at};
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

#[cfg(verus_keep_ghost)]
use super::verus::word::{append_view, chained_views};

verus! {

pub type IntegerObservation = (i64, LoadWitness<i64>, ThreadView, ThreadView);
pub type IntegerReset = (i64, UpdateWitness<i64>, ThreadView, ThreadView);

/// A striped i64 counter. Each reduction observes the slots in order while writers can continue.
#[derive(Debug)]
pub struct PaddedLongAdder {
    array: PaddedAtomicLongArray,
}

impl PaddedLongAdder {
    pub closed spec fn array(&self) -> PaddedAtomicLongArray {
        self.array
    }

    pub open spec fn reads(&self, reads: Seq<IntegerObservation>) -> bool {
        forall|idx: int| 0 <= idx < reads.len() ==> {
            let (value, receipt, before, after) = #[trigger] reads[idx];
            read_from(receipt, self.array().logical_word(idx).location(), before, after, value, Ordering::Acquire)
        }
    }

    pub open spec fn resets(&self, writes: Seq<IntegerReset>) -> bool {
        forall|idx: int| 0 <= idx < writes.len() ==> {
            let (value, receipt, before, after) = #[trigger] writes[idx];
            replaced_at(receipt, self.array().logical_word(idx).location(), before, after, value, 0, Ordering::SeqCst)
        }
    }
}

impl Deref for PaddedLongAdder {
    type Target = PaddedAtomicLongArray;

    #[inline]
    fn deref(&self) -> (array: &PaddedAtomicLongArray)
        ensures *array == self.array(),
    {
        &self.array
    }
}

pub open spec fn wrapping_sum(values: Seq<i64>) -> i64
    decreases values.len(),
{
    if values.len() == 0 { 0 }
    else { wrapping_add(wrapping_sum(values.drop_last()), values.last()) }
}

pub open spec fn exact_sum(values: Seq<i64>) -> int
    decreases values.len(),
{
    if values.len() == 0 { 0 }
    else { exact_sum(values.drop_last()) + values.last() as int }
}

} // verus!

#[verus_verify]
impl PaddedLongAdder {
    /// One slot per available CPU, with one slot on query failure.
    #[verus_spec(adder =>
        with Ghost(namespace): Ghost<int>, Ghost(padding): Ghost<int>, Ghost(ordered): Ghost<bool>
            -> initial: Tracked<(ViewSeen, WordCursors<i64>, Option<usize>)>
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
            -> initial: Tracked<(ViewSeen, WordCursors<i64>)>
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
            -> initial: Tracked<(ViewSeen, WordCursors<i64>)>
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
            PaddedAtomicLongArray::with_options(length, bounds_check, pad128)
        };
        proof_with! { |= Tracked(access) }
        Self { array }
    }

    /// Adds with wrapping and release ordering to a per-thread selected logical slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<(i64, UpdateWitness<i64>, u64, RandomStep)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().layout().logical_length() > 0,
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            self.array().raw_word(thread_random::signed(receipt@.2)).key().observed(*old(cursors), receipt@.0),
            self.array().raw_word(thread_random::signed(receipt@.2)).key().wrote(*old(cursors), *final(cursors), wrapping_add(receipt@.0, value)),
            {
                let p = self.array().raw_word(thread_random::signed(receipt@.2)).key().index;
                let i = super::padded_index::raw_index(thread_random::signed(receipt@.2), self.array().layout().logical_length());
                &&& 0 <= i < self.array().layout().logical_length()
                &&& p == self.array().layout().logical_index(i)
                &&& self.array().raw_word(thread_random::signed(receipt@.2)).key() == self.array().physical_key(p)
            },
            replaced_at(receipt@.1, self.array().raw_word(thread_random::signed(receipt@.2)).location(), old(view)@, final(view)@,
                receipt@.0, wrapping_add(receipt@.0, value), Ordering::Release),
            receipt@.2 == thread_random::mix(receipt@.3.after),
            receipt@.3.after == receipt@.3.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64),
        opens_invariants [self.array().namespace()]

    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn add(&self, value: i64) {
        proof_decl! { let ghost step; }
        let random = {
            proof_with! { => Ghost(step) }
            thread_random::next_u64()
        };
        let raw = thread_random::signed_word(random);
        let (_previous, _write) = verus_exec_expr! {{
            let slot = self.array.raw_slot(raw);
            let ghost before = view@;
            let ghost held = *cursors;
            proof { assert(self.array().physical_key(slot.key().index).ready(held, before)); }
            let result = slot.fetch_add(value, Ordering::Release, Tracked(view), Tracked(cursors));
            proof { self.array().retain_others(slot.key().index, held, *cursors, before, view@); }
            result
        }};
        proof_decl! { let ghost trace = (_previous, _write@, random, step); }
        proof_with! { |= Ghost(trace) }
        ()
    }

    /// Adds with wrapping and release ordering to the indexed slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<(i64, UpdateWitness<i64>)>
        requires
            self.array().key(idx).ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().valid_index(idx),
        ensures
            final(view)@.contains(old(view)@),
            self.array().key(idx).ready(*final(cursors), final(view)@),
            self.array().key(idx).observed(*old(cursors), receipt@.0),
            self.array().key(idx).wrote(*old(cursors), *final(cursors), wrapping_add(receipt@.0, value)),
            replaced_at(receipt@.1, self.array().location(idx), old(view)@, final(view)@,
                receipt@.0, wrapping_add(receipt@.0, value), Ordering::Release),

        opens_invariants [self.array().index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn add_at(&self, idx: usize, value: i64) {
        proof_decl! { let ghost write; }
        let _previous = {
            proof_with! { Tracked(view), Tracked(cursors) => Ghost(write) }
            self.array.get_and_add_release(idx, value)
        };
        proof_with! { |= Ghost((_previous, write)) }
        ()
    }

    /// Adds with wrapping and release ordering to a per-thread selected logical slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<(i64, UpdateWitness<i64>, u64, RandomStep)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().layout().logical_length() > 0,
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            self.array().raw_word(thread_random::signed(receipt@.2)).key().observed(*old(cursors), receipt@.0),
            self.array().raw_word(thread_random::signed(receipt@.2)).key().wrote(*old(cursors), *final(cursors), wrapping_add(receipt@.0, 1)),
            {
                let p = self.array().raw_word(thread_random::signed(receipt@.2)).key().index;
                let i = super::padded_index::raw_index(thread_random::signed(receipt@.2), self.array().layout().logical_length());
                &&& 0 <= i < self.array().layout().logical_length()
                &&& p == self.array().layout().logical_index(i)
                &&& self.array().raw_word(thread_random::signed(receipt@.2)).key() == self.array().physical_key(p)
            },
            replaced_at(receipt@.1, self.array().raw_word(thread_random::signed(receipt@.2)).location(), old(view)@, final(view)@,
                receipt@.0, wrapping_add(receipt@.0, 1), Ordering::Release),
            receipt@.2 == thread_random::mix(receipt@.3.after),
            receipt@.3.after == receipt@.3.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64),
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
        self.add(1);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Adds with wrapping and release ordering to the indexed slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<(i64, UpdateWitness<i64>)>
        requires
            self.array().key(idx).ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().valid_index(idx),
        ensures
            final(view)@.contains(old(view)@),
            self.array().key(idx).ready(*final(cursors), final(view)@),
            self.array().key(idx).observed(*old(cursors), receipt@.0),
            self.array().key(idx).wrote(*old(cursors), *final(cursors), wrapping_add(receipt@.0, 1)),
            replaced_at(receipt@.1, self.array().location(idx), old(view)@, final(view)@,
                receipt@.0, wrapping_add(receipt@.0, 1), Ordering::Release),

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
        self.add_at(idx, 1);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Adds with wrapping and release ordering to a per-thread selected logical slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<(i64, UpdateWitness<i64>, u64, RandomStep)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().layout().logical_length() > 0,
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            self.array().raw_word(thread_random::signed(receipt@.2)).key().observed(*old(cursors), receipt@.0),
            self.array().raw_word(thread_random::signed(receipt@.2)).key().wrote(*old(cursors), *final(cursors), wrapping_add(receipt@.0, -1i64)),
            {
                let p = self.array().raw_word(thread_random::signed(receipt@.2)).key().index;
                let i = super::padded_index::raw_index(thread_random::signed(receipt@.2), self.array().layout().logical_length());
                &&& 0 <= i < self.array().layout().logical_length()
                &&& p == self.array().layout().logical_index(i)
                &&& self.array().raw_word(thread_random::signed(receipt@.2)).key() == self.array().physical_key(p)
            },
            replaced_at(receipt@.1, self.array().raw_word(thread_random::signed(receipt@.2)).location(), old(view)@, final(view)@,
                receipt@.0, wrapping_add(receipt@.0, -1i64), Ordering::Release),
            receipt@.2 == thread_random::mix(receipt@.3.after),
            receipt@.3.after == receipt@.3.before.wrapping_add(0x9e37_79b9_7f4a_7c15u64),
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
        self.add(-1i64);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Adds with wrapping and release ordering to the indexed slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<(i64, UpdateWitness<i64>)>
        requires
            self.array().key(idx).ready(*old(cursors), old(view)@),
            self.array().valid(), self.array().valid_index(idx),
        ensures
            final(view)@.contains(old(view)@),
            self.array().key(idx).ready(*final(cursors), final(view)@),
            self.array().key(idx).observed(*old(cursors), receipt@.0),
            self.array().key(idx).wrote(*old(cursors), *final(cursors), wrapping_add(receipt@.0, -1i64)),
            replaced_at(receipt@.1, self.array().location(idx), old(view)@, final(view)@,
                receipt@.0, wrapping_add(receipt@.0, -1i64), Ordering::Release),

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
        self.add_at(idx, -1i64);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Returns the smallest observed value, or i64::MAX for zero slots.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> trace: Ghost<(Seq<i64>, Seq<IntegerObservation>)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i]),
            *final(cursors) == *old(cursors),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.reads(trace@.1),
            chained_views(trace@.1, |event: IntegerObservation| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            forall|i: int| 0 <= i < trace@.0.len() ==> answer <= #[trigger] trace@.0[i],
            if trace@.0.len() == 0 { answer == i64::MAX } else { exists|i: int| 0 <= i < trace@.0.len() && #[trigger] trace@.0[i] == answer },
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn min(&self) -> i64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = i64::MAX;
            let mut idx = 0;
            let ghost mut values = Seq::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<IntegerObservation>::empty();
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    *cursors == *old(cursors),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i]),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize,
                    idx <= count,
                    values.len() == idx,
                    observations.len() == idx,
                    self.reads(observations),
                    chained_views(observations, |event: IntegerObservation| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    forall|i: int| 0 <= i < values.len() ==> result <= #[trigger] values[i],
                    if values.len() == 0 { result == i64::MAX } else { exists|i: int| 0 <= i < values.len() && #[trigger] values[i] == result },
                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).load(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().retain_others(position, held, *cursors, before, view@);
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value));
                }
                let ghost best = if idx == 0 || value < result {
                    idx as int
                } else {
                    choose|i: int| 0 <= i < values.len() && #[trigger] values[i] == result
                };
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: IntegerObservation| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    values = values.push(value);
                }

                result = if value < result { value } else { result };
                proof {
                    assert(0 <= best <= idx && values[best] == result);
                }
                idx += 1;
            }
            (result, Ghost((values, observations)))
        }};
        proof_with! { |= _trace }
        answer
    }

    /// Returns the largest observed value, or i64::MIN for zero slots.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> trace: Ghost<(Seq<i64>, Seq<IntegerObservation>)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i]),
            *final(cursors) == *old(cursors),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.reads(trace@.1),
            chained_views(trace@.1, |event: IntegerObservation| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            forall|i: int| 0 <= i < trace@.0.len() ==> answer >= #[trigger] trace@.0[i],
            if trace@.0.len() == 0 { answer == i64::MIN } else { exists|i: int| 0 <= i < trace@.0.len() && #[trigger] trace@.0[i] == answer },
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn max(&self) -> i64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = i64::MIN;
            let mut idx = 0;
            let ghost mut values = Seq::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<IntegerObservation>::empty();
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    *cursors == *old(cursors),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i]),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize,
                    idx <= count,
                    values.len() == idx,
                    observations.len() == idx,
                    self.reads(observations),
                    chained_views(observations, |event: IntegerObservation| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    forall|i: int| 0 <= i < values.len() ==> result >= #[trigger] values[i],
                    if values.len() == 0 { result == i64::MIN } else { exists|i: int| 0 <= i < values.len() && #[trigger] values[i] == result },
                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).load(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().retain_others(position, held, *cursors, before, view@);
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value));
                }
                let ghost best = if idx == 0 || value > result {
                    idx as int
                } else {
                    choose|i: int| 0 <= i < values.len() && #[trigger] values[i] == result
                };
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: IntegerObservation| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    values = values.push(value);
                }

                result = if value > result { value } else { result };
                proof {
                    assert(0 <= best <= idx && values[best] == result);
                }
                idx += 1;
            }
            (result, Ghost((values, observations)))
        }};
        proof_with! { |= _trace }
        answer
    }

    /// Returns the wrapping sum of one observation of each logical slot.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> trace: Ghost<(Seq<i64>, Seq<IntegerObservation>)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i]),
            *final(cursors) == *old(cursors),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.reads(trace@.1),
            chained_views(trace@.1, |event: IntegerObservation| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            answer == wrapping_sum(trace@.0),
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn sum(&self) -> i64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = 0i64;
            let mut idx = 0;
            let ghost mut values = Seq::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<IntegerObservation>::empty();
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    *cursors == *old(cursors),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i]),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize,
                    idx <= count,
                    values.len() == idx,
                    observations.len() == idx,
                    self.reads(observations),
                    chained_views(observations, |event: IntegerObservation| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    result == wrapping_sum(values),
                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).load(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().retain_others(position, held, *cursors, before, view@);
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value));
                }
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: IntegerObservation| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    let prefix = values;
                    values = values.push(value);
                    assert(values.drop_last() =~= prefix);
                    assert(values.last() == value);
                    assert(wrapping_sum(values) == wrapping_add(wrapping_sum(prefix), value));
                }

                result = result.wrapping_add(value);
                idx += 1;
            }
            (result, Ghost((values, observations)))
        }};
        proof_with! { |= _trace }
        answer
    }

    /// Swaps zero into each logical slot and returns the wrapping sum of the previous values.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> trace: Ghost<(Seq<i64>, Seq<IntegerReset>)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i]),
            self.array().filled(*old(cursors), *final(cursors), self.array().layout().logical_length() as int, 0i64),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.resets(trace@.1),
            chained_views(trace@.1, |event: IntegerReset| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            answer == wrapping_sum(trace@.0),
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn sum_and_reset(&self) -> i64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = 0i64;
            let mut idx = 0;
            let ghost mut values = Seq::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<IntegerReset>::empty();
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    self.array().ready(*old(cursors), entry_view),
                    self.array().filled(*old(cursors), *cursors, idx as int, 0i64),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i]),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize,
                    idx <= count,
                    values.len() == idx,
                    observations.len() == idx,
                    self.resets(observations),
                    chained_views(observations, |event: IntegerReset| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    result == wrapping_sum(values),
                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).swap(0, Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().extend_fill(idx as int, *old(cursors), held, *cursors, before, view@, 0i64);
                    if self.array().physical_key(position).ordered() {
                        assert(self.array().physical_key(position).ready(*old(cursors), entry_view));
                        assert(old(cursors)[position] == held[position]);
                    }
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value));
                }
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: IntegerReset| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    let prefix = values;
                    values = values.push(value);
                    assert(values.drop_last() =~= prefix);
                    assert(values.last() == value);
                    assert(wrapping_sum(values) == wrapping_add(wrapping_sum(prefix), value));
                }

                result = result.wrapping_add(value);
                idx += 1;
            }
            (result, Ghost((values, observations)))
        }};
        proof_with! { |= _trace }
        answer
    }

    /// Accumulates exactly as i128, then converts to f64 and divides with rounding. An empty adder returns zero.
    #[verus_spec(answer =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> trace: Ghost<(Seq<i64>, Seq<IntegerObservation>, f64, f64)>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            forall|i: int| 0 <= i < trace@.0.len()
                ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] trace@.0[i]),
            *final(cursors) == *old(cursors),
            trace@.0.len() == self.array().layout().logical_length(),
            trace@.1.len() == trace@.0.len(),
            self.reads(trace@.1),
            chained_views(trace@.1, |event: IntegerObservation| (event.2, event.3), old(view)@, final(view)@),
            forall|i: int| 0 <= i < trace@.0.len() ==> #[trigger] trace@.0[i] == trace@.1[i].0,
            trace@.0.len() == 0 ==> answer.to_bits_spec() == 0,
            trace@.0.len() > 0 ==> integer_result(exact_sum(trace@.0), trace@.2.to_bits_spec())
                && integer_result(trace@.0.len() as int, trace@.3.to_bits_spec())
                && div_result(trace@.2.to_bits_spec(), trace@.3.to_bits_spec(), answer.to_bits_spec()),
        opens_invariants [self.array().namespace()]
        no_unwind
    )]
    pub fn mean(&self) -> f64 {
        let count = self.array.length();
        let (answer, _trace) = verus_exec_expr! {{
            let mut result = 0i128;
            let mut idx = 0;
            let ghost mut values = Seq::empty();
            let ghost entry_view = view@;
            let ghost mut observations = Seq::<IntegerObservation>::empty();
            proof { ThreadView::contains_refl(view@); }
            while idx < count
                invariant
                    self.array().valid(),
                    self.array().ready(*cursors, view@), view@.contains(entry_view),
                    *cursors == *old(cursors),
                    forall|i: int| 0 <= i < values.len()
                        ==> self.array().logical_word(i).key().observed(*old(cursors), #[trigger] values[i]),
                    count == self.array().layout().logical_length(),
                    count <= i32::MAX as usize,
                    idx <= count,
                    values.len() == idx,
                    observations.len() == idx,
                    self.reads(observations),
                    chained_views(observations, |event: IntegerObservation| (event.2, event.3), entry_view, view@),
                    forall|i: int| 0 <= i < idx ==> #[trigger] values[i] == observations[i].0,
                    result == exact_sum(values),
                    (idx as int) * (i64::MIN as int) <= result <= (idx as int) * (i64::MAX as int),
                decreases count - idx,
            {
                let ghost before = view@;
                let ghost held = *cursors;
                let ghost position = self.array().layout().logical_index(idx as int);
                proof {
                    self.array().logical_key(idx as int);
                    assert(self.array().physical_key(position).ready(held, before));
                }
                let (value, Ghost(receipt)) = self.array.logical_slot(idx).load(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));
                proof {
                    ThreadView::contains_trans(view@, before, entry_view);
                    self.array().retain_others(position, held, *cursors, before, view@);
                    assert(self.array().logical_word(idx as int).key().observed(*old(cursors), value));
                }
                proof {
                    let event = (value, receipt, before, view@);
                    append_view(observations, event, |event: IntegerObservation| (event.2, event.3), entry_view, before, view@);
                    observations = observations.push(event);
                    let prefix = values;
                    values = values.push(value);
                    assert(values.drop_last() =~= prefix);
                    assert(values.last() == value);
                    assert(exact_sum(values) == exact_sum(prefix) + value as int);
                }
                proof {
                    assert((idx as int + 1) * (i64::MIN as int) <= result as int + value as int
                        <= (idx as int + 1) * (i64::MAX as int));
                    assert((idx as int + 1) * (i64::MIN as int) >= i128::MIN);
                    assert((idx as int + 1) * (i64::MAX as int) <= i128::MAX);
                }
                result += value as i128;
                idx += 1;
            }
            if count == 0 {
                (0.0, Ghost((values, observations, 0.0, 0.0)))
            } else {
                let numerator = binary64::from_i128(result);
                let denominator = binary64::from_i128(count as i128);
                let mean = binary64::divide(numerator, denominator);
                (mean, Ghost((values, observations, numerator, denominator)))
            }
        }};
        proof_with! { |= _trace }
        answer
    }

    /// Stores zero with release ordering in every logical slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> trace: Ghost<Seq<StoreObservation>>
        requires
            self.array().ready(*old(cursors), old(view)@),
            self.array().valid(),
        ensures
            final(view)@.contains(old(view)@),
            self.array().ready(*final(cursors), final(view)@),
            self.array().filled(*old(cursors), *final(cursors), self.array().layout().logical_length() as int, 0i64),
            trace@.len() == self.array().layout().logical_length(),
            self.array().stored_logical(trace@, 0, Ordering::Release),
            chained_views(trace@, |event: StoreObservation| (event.1, event.2), old(view)@, final(view)@),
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
        self.array.fill_release(0);
        proof_with! { |= Ghost(trace) }
        ()
    }
}

#[verus_verify]
impl Default for PaddedLongAdder {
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
