// verus: proven
use super::atomic_double::AtomicDouble;
#[cfg(verus_keep_ghost)]
use super::atomic_double::{FloatAddWitness, FloatCallbackWitness};
use super::atomic_long::StoreWitness;
#[cfg(verus_keep_ghost)]
use super::atomic_long::{LoadWitness, UpdateWitness};
use super::binary64;
use super::padded_index::PaddedLayout;
use super::padded_slots::PaddedSlots;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::padded_index::raw_index;
#[cfg(verus_keep_ghost)]
use super::verus::float::add_result;
#[cfg(verus_keep_ghost)]
use super::verus::word::{exchanged_at, read_from, replaced_at, stored_to};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

#[cfg(verus_keep_ghost)]
use super::verus::word::{append_view, chained_views};

#[cfg(verus_keep_ghost)]
use super::verus::word::{earlier_attempts_failed, retry_chain};

verus! {

broadcast use group_view_history;

pub type DoubleStoreObservation = (StoreWitness<u64>, ThreadView, ThreadView);

/// A fixed array of cache-line-spaced atomic f64 values.
///
/// Logical mode indexes the elements. Physical mode indexes the entire backing array,
/// including padding. Padding is initialized to zero, and fills only visit logical elements.
pub struct PaddedAtomicDoubleArray {
    pub(crate) slots: PaddedSlots<AtomicDouble>,
    #[allow(dead_code, reason = "ghost namespaces, used only by proofs")]
    namespaces: Ghost<(int, int)>,
}

impl PaddedAtomicDoubleArray {
    pub closed spec fn valid(&self) -> bool {
        &&& self.slots.valid()
        &&& self.namespaces@.0 != self.namespaces@.1
        &&& forall|index: int| 0 <= index < self.slots.values().len() ==> {
            let word = #[trigger] self.slots.values()[index];
            &&& word.namespace() == self.physical_namespace(index)
            &&& word.initial_bits() == 0
        }
    }

    pub closed spec fn layout(&self) -> PaddedLayout {
        self.slots.layout()
    }

    pub closed spec fn namespace(&self) -> int {
        self.namespaces@.0
    }

    pub closed spec fn padding_namespace(&self) -> int {
        self.namespaces@.1
    }

    pub open spec fn physical_namespace(&self, physical: int) -> int {
        if self.layout().element_position(physical) {
            self.namespace()
        } else {
            self.padding_namespace()
        }
    }

    pub open spec fn valid_index(&self, idx: usize) -> bool {
        self.layout().resolve(idx).is_some()
    }

    pub open spec fn index_namespace(&self, idx: usize) -> int
        recommends self.valid_index(idx),
    {
        self.physical_namespace(self.layout().resolve(idx).unwrap())
    }

    pub closed spec fn location(&self, idx: usize) -> CellId
        recommends self.valid_index(idx),
    {
        self.slots.values()[self.layout().resolve(idx).unwrap()].location()
    }

    pub closed spec fn logical_word(&self, idx: int) -> AtomicDouble
        recommends 0 <= idx < self.layout().logical_length(),
    {
        self.slots.values()[self.layout().logical_index(idx)]
    }

    pub closed spec fn raw_word(&self, raw: i64) -> AtomicDouble
        recommends self.layout().logical_length() > 0,
    {
        let index = raw_index(raw, self.layout().logical_length());
        self.logical_word(index)
    }

    pub(crate) fn logical_slot(&self, idx: usize) -> (slot: &AtomicDouble)
        requires self.valid(), idx < self.layout().logical_length(),
        ensures *slot == self.logical_word(idx as int), slot.namespace() == self.namespace(),
        opens_invariants none
        no_unwind
    {
        let slot = self.slots.logical_slot(idx);
        assert(self.layout().element_position(self.layout().logical_index(idx as int))) by {
            assert(self.layout().logical_index(idx as int) == self.layout().logical_index(idx as int));
        }
        slot
    }
    #[inline]
    pub(crate) fn raw_slot(&self, raw: i64) -> (slot: &AtomicDouble)
        requires self.valid(), self.layout().logical_length() > 0,
        ensures *slot == self.raw_word(raw), slot.namespace() == self.namespace(),
        opens_invariants none
        no_unwind
    {
        let slot = self.slots.physical_slot_for_raw(raw);
        proof {
            let index = raw_index(raw, self.layout().logical_length());
            assert(self.layout().element_position(self.layout().logical_index(index)));
        }
        slot
    }

    fn build(length: usize, bounds_check: bool, pad128: bool, Ghost(namespaces): Ghost<(int, int)>)
        -> (array: Self)
        requires length <= (i32::MAX as usize) / 2, namespaces.0 != namespaces.1,
        ensures array.valid(), array.layout().configured_for(length, bounds_check, pad128),
            array.namespace() == namespaces.0, array.padding_namespace() == namespaces.1,
    {
        let layout = PaddedLayout::new(length, bounds_check, pad128);
        let count = layout.physical_len();
        let mut words = Vec::with_capacity(count);
        let mut physical = 0;
        while physical < count
            invariant
                layout.valid(), layout.physical_length() == count,
                words@.len() == physical, physical <= count,
                forall|i: int| 0 <= i < physical ==> {
                    let word = #[trigger] words@[i];
                    &&& word.initial_bits() == 0
                    &&& word.namespace() == if layout.element_position(i) { namespaces.0 } else { namespaces.1 }
                },
            decreases count - physical,
        {
            let ghost ns = if layout.element_position(physical as int) { namespaces.0 } else { namespaces.1 };
            words.push(AtomicDouble::from_bits_in(0, Ghost(ns)));
            physical += 1;
        }
        let slots = PaddedSlots::from_initialized(layout, words);
        Self { slots, namespaces: Ghost(namespaces) }
    }

    pub open spec fn stored_logical(&self, trace: Seq<DoubleStoreObservation>, value: f64, order: Ordering) -> bool {
        forall|i: int| 0 <= i < trace.len() ==> {
            let (receipt, before, after) = #[trigger] trace[i];
            stored_to(receipt, self.logical_word(i).location(), before, after, value.to_bits_spec(), order)
        }
    }

    #[inline]
    fn fill_with(
        &self,
        value: f64,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (trace: Ghost<Seq<DoubleStoreObservation>>)
        requires self.valid(),
            order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
            trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, order),
            chained_views(trace@, |event: DoubleStoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let length = self.slots.length();
        let mut idx = 0;
        let ghost entry_view = view@;
        let ghost mut trace = Seq::empty();
        while idx < length
            invariant
                self.valid(),
                length == self.layout().logical_length(),
                order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
                idx == trace.len(),
                idx <= length,
                self.stored_logical(trace, value, order),
                chained_views(trace, |event: DoubleStoreObservation| (event.1, event.2), entry_view, view@),
            decreases length - idx,
        {
            let ghost before = view@;
            let Ghost(receipt) = self.logical_slot(idx).store_with(value, order, Tracked(&mut *view));
            proof {
                let event = (receipt, before, view@);
                append_view(trace, event, |event: DoubleStoreObservation| (event.1, event.2), entry_view, before, view@);
                trace = trace.push(event);
            }
            idx += 1;
        }
        Ghost(trace)
    }

}

} // verus!

#[verus_verify]
impl PaddedAtomicDoubleArray {
    /// Creates zero-initialized slots with logical indexing and 64-byte spacing.
    #[verus_spec(array =>
        with Ghost(namespace): Ghost<int>, Ghost(padding): Ghost<int>
        requires length <= (i32::MAX as usize) / 2, namespace != padding,
        ensures array.valid(), array.layout().configured_for(length, true, false),
            array.namespace() == namespace, array.padding_namespace() == padding,
    )]
    pub fn new(length: usize) -> Self {
        proof_with! { Ghost(namespace), Ghost(padding) }
        Self::with_options(length, true, false)
    }

    /// Creates zero-initialized slots with the selected indexing mode and spacing.
    #[verus_spec(array =>
        with Ghost(namespace): Ghost<int>, Ghost(padding): Ghost<int>
        requires length <= (i32::MAX as usize) / 2, namespace != padding,
        ensures array.valid(), array.layout().configured_for(length, bounds_check, pad128),
            array.namespace() == namespace, array.padding_namespace() == padding,
    )]
    pub fn with_options(length: usize, bounds_check: bool, pad128: bool) -> Self {
        verus_exec_expr! { Self::build(length, bounds_check, pad128, Ghost((namespace, padding))) }
    }

    /// Loads with `SeqCst` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<LoadWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            read_from(receipt@, self.location(idx), old(view)@, final(view)@, result.to_bits_spec(), Ordering::SeqCst),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get(&self, idx: usize) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).get()
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Loads with `Acquire` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<LoadWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            read_from(receipt@, self.location(idx), old(view)@, final(view)@, result.to_bits_spec(), Ordering::Acquire),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_acquire(&self, idx: usize) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).get_acquire()
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Loads with `Relaxed` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<LoadWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            read_from(receipt@, self.location(idx), old(view)@, final(view)@, result.to_bits_spec(), Ordering::Relaxed),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_opaque(&self, idx: usize) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).get_opaque()
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Loads with `Relaxed` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<LoadWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            read_from(receipt@, self.location(idx), old(view)@, final(view)@, result.to_bits_spec(), Ordering::Relaxed),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_plain(&self, idx: usize) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).get_plain()
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Stores with `SeqCst` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            stored_to(receipt@, self.location(idx), old(view)@, final(view)@, value.to_bits_spec(), Ordering::SeqCst),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set(&self, idx: usize, value: f64) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view) => Ghost(receipt) }
        self.slots.slot(idx).set(value);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Stores with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            stored_to(receipt@, self.location(idx), old(view)@, final(view)@, value.to_bits_spec(), Ordering::Release),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_release(&self, idx: usize, value: f64) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view) => Ghost(receipt) }
        self.slots.slot(idx).set_release(value);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Stores with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            stored_to(receipt@, self.location(idx), old(view)@, final(view)@, value.to_bits_spec(), Ordering::Release),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn lazy_set(&self, idx: usize, value: f64) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view) => Ghost(receipt) }
        self.slots.slot(idx).lazy_set(value);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Stores with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            stored_to(receipt@, self.location(idx), old(view)@, final(view)@, value.to_bits_spec(), Ordering::Relaxed),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_opaque(&self, idx: usize, value: f64) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view) => Ghost(receipt) }
        self.slots.slot(idx).set_opaque(value);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Stores with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            stored_to(receipt@, self.location(idx), old(view)@, final(view)@, value.to_bits_spec(), Ordering::Relaxed),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_plain(&self, idx: usize, value: f64) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view) => Ghost(receipt) }
        self.slots.slot(idx).set_plain(value);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Swaps with `SeqCst` ordering and returns the exact previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            replaced_at(receipt@, self.location(idx), old(view)@, final(view)@,
                result.to_bits_spec(), value.to_bits_spec(), Ordering::SeqCst),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_set(&self, idx: usize, value: f64) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).get_and_set(value)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Uses a bitwise `SeqCst` compare-and-exchange.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            exchanged_at(receipt@, self.location(idx), old(view)@, final(view)@,
                expected.to_bits_spec(), next.to_bits_spec(), Ordering::SeqCst, Ordering::SeqCst, false,
                if result { Ok(expected.to_bits_spec()) }
                else { Err(receipt@.0.hist().value(receipt@.2.load_timestamp)) }),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn compare_and_set(&self, idx: usize, expected: f64, next: f64) -> bool {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).compare_and_set(expected, next)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Uses a bitwise `SeqCst` compare-and-exchange.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            exchanged_at(receipt@, self.location(idx), old(view)@, final(view)@,
                expected.to_bits_spec(), next.to_bits_spec(), Ordering::SeqCst, Ordering::SeqCst, true,
                if result { Ok(expected.to_bits_spec()) }
                else { Err(receipt@.0.hist().value(receipt@.2.load_timestamp)) }),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn weak_compare_and_set(&self, idx: usize, expected: f64, next: f64) -> bool {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).weak_compare_and_set(expected, next)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Returns the exact witness, equal in bits to the expectation when exchanged.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<u64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            exchanged_at(receipt@, self.location(idx), old(view)@, final(view)@,
                expected.to_bits_spec(), next.to_bits_spec(), Ordering::SeqCst, Ordering::SeqCst, false,
                if result.to_bits_spec() == expected.to_bits_spec() { Ok(expected.to_bits_spec()) }
                else { Err(result.to_bits_spec()) }),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn compare_and_exchange(&self, idx: usize, expected: f64, next: f64) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).compare_and_exchange(expected, next)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Returns the previous value from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatAddWitness>
        requires self.valid(), self.valid_index(idx),
        ensures
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            result == receipt@.previous,
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_add(&self, idx: usize, value: f64) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).get_and_add(value)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Returns the previous value from a `Release` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatAddWitness>
        requires self.valid(), self.valid_index(idx),
        ensures
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::Release, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            result == receipt@.previous,
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_add_release(&self, idx: usize, value: f64) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).get_and_add_release(value)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Returns the binary64 sum from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatAddWitness>
        requires self.valid(), self.valid_index(idx),
        ensures
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), result.to_bits_spec()),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn add_and_get(&self, idx: usize, value: f64) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).add_and_get(value)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Returns the previous value from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatAddWitness>
        requires self.valid(), self.valid_index(idx),
        ensures
            add_result(receipt@.previous.to_bits_spec(), 1.0f64.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            result == receipt@.previous,
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_increment(&self, idx: usize) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).get_and_increment()
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Returns the previous value from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatAddWitness>
        requires self.valid(), self.valid_index(idx),
        ensures
            add_result(receipt@.previous.to_bits_spec(), (-1.0f64).to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            result == receipt@.previous,
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_decrement(&self, idx: usize) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).get_and_decrement()
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Returns the binary64 sum from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatAddWitness>
        requires self.valid(), self.valid_index(idx),
        ensures
            add_result(receipt@.previous.to_bits_spec(), 1.0f64.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            add_result(receipt@.previous.to_bits_spec(), 1.0f64.to_bits_spec(), result.to_bits_spec()),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn increment_and_get(&self, idx: usize) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).increment_and_get()
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Returns the binary64 sum from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatAddWitness>
        requires self.valid(), self.valid_index(idx),
        ensures
            add_result(receipt@.previous.to_bits_spec(), (-1.0f64).to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            add_result(receipt@.previous.to_bits_spec(), (-1.0f64).to_bits_spec(), result.to_bits_spec()),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn decrement_and_get(&self, idx: usize) -> f64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.slots.slot(idx).decrement_and_get()
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Applies a callback with `SeqCst` compare-and-exchange and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatCallbackWitness<F>>
        requires self.valid(), self.valid_index(idx),
            forall|seen: f64| #[trigger] call_requires(update, (seen,)),
        ensures
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(idx), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input,), output),
                Ordering::Acquire, Ordering::SeqCst, true, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(idx), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), Ordering::Acquire),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            result == receipt@.previous,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous,), receipt@.next),
            receipt@.load.1.order == Ordering::Acquire,
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.next.to_bits_spec(),
                Ordering::SeqCst, Ordering::SeqCst, true, Ok(receipt@.previous.to_bits_spec())),
    )]
    #[inline]
    pub fn get_and_update<F: FnMut(f64) -> f64>(&self, idx: usize, update: F) -> f64 {
        let (result, _, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).transform::<true, F>(update, Ordering::Acquire, Tracked(view))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with `SeqCst` compare-and-exchange and returns the next value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatCallbackWitness<F>>
        requires self.valid(), self.valid_index(idx),
            forall|seen: f64| #[trigger] call_requires(update, (seen,)),
        ensures
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(idx), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input,), output),
                Ordering::Acquire, Ordering::SeqCst, true, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(idx), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), Ordering::Acquire),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            result == receipt@.next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous,), receipt@.next),
            receipt@.load.1.order == Ordering::Acquire,
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.next.to_bits_spec(),
                Ordering::SeqCst, Ordering::SeqCst, true, Ok(receipt@.previous.to_bits_spec())),
    )]
    #[inline]
    pub fn update_and_get<F: FnMut(f64) -> f64>(&self, idx: usize, update: F) -> f64 {
        let (_, result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).transform::<true, F>(update, Ordering::Acquire, Tracked(view))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with `SeqCst` compare-and-exchange and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatCallbackWitness<F>>
        requires self.valid(), self.valid_index(idx),
            forall|seen: f64| #[trigger] call_requires(update, (seen, value)),
        ensures
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(idx), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input, value), output),
                Ordering::Acquire, Ordering::SeqCst, false, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(idx), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), Ordering::Acquire),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            result == receipt@.previous,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous, value), receipt@.next),
            receipt@.load.1.order == Ordering::Acquire,
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.next.to_bits_spec(),
                Ordering::SeqCst, Ordering::SeqCst, false, Ok(receipt@.previous.to_bits_spec())),
    )]
    #[inline]
    pub fn get_and_accumulate<F: FnMut(f64, f64) -> f64>(
        &self,
        idx: usize,
        value: f64,
        update: F,
    ) -> f64 {
        let (result, _, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).combine::<false, F>(value, update, Ordering::Acquire, Tracked(view))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with `SeqCst` compare-and-exchange and returns the next value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatCallbackWitness<F>>
        requires self.valid(), self.valid_index(idx),
            forall|seen: f64| #[trigger] call_requires(update, (seen, value)),
        ensures
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(idx), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input, value), output),
                Ordering::Acquire, Ordering::SeqCst, false, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(idx), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), Ordering::Acquire),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            result == receipt@.next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous, value), receipt@.next),
            receipt@.load.1.order == Ordering::Acquire,
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.next.to_bits_spec(),
                Ordering::SeqCst, Ordering::SeqCst, false, Ok(receipt@.previous.to_bits_spec())),
    )]
    #[inline]
    pub fn accumulate_and_get<F: FnMut(f64, f64) -> f64>(
        &self,
        idx: usize,
        value: f64,
        update: F,
    ) -> f64 {
        let (_, result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).combine::<false, F>(value, update, Ordering::Acquire, Tracked(view))
        };
        proof_with! { |= _receipt }
        result
    }
    /// Returns the number of logical elements in this array.
    #[verus_spec(length => ensures length == self.layout().logical_length(), self.valid() ==> length <= i32::MAX as usize, opens_invariants none no_unwind)]
    #[inline]
    pub fn length(&self) -> usize {
        self.slots.length()
    }

    /// Maps a raw hash or counter onto the physical slot of one logical element.
    #[verus_spec(slot =>
        requires self.valid(), self.layout().logical_length() > 0,
        ensures slot == self.layout().logical_index(raw_index(raw, self.layout().logical_length())),
            slot < self.layout().physical_length(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub fn physical_idx_for_raw(&self, raw: i64) -> usize {
        self.slots.physical_idx_for_raw(raw)
    }

    /// Stores the value in every logical slot with `SeqCst` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<DoubleStoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::SeqCst),
            chained_views(trace@, |event: DoubleStoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn fill(&self, value: f64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::SeqCst, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    /// Stores the value in every logical slot with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<DoubleStoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::Release),
            chained_views(trace@, |event: DoubleStoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn lazy_fill(&self, value: f64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::Release, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    /// Stores the value in every logical slot with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<DoubleStoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::Release),
            chained_views(trace@, |event: DoubleStoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn fill_release(&self, value: f64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::Release, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    /// Stores the value in every logical slot with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<DoubleStoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::Relaxed),
            chained_views(trace@, |event: DoubleStoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn fill_opaque(&self, value: f64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::Relaxed, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    /// Stores the value in every logical slot with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<DoubleStoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::Relaxed),
            chained_views(trace@, |event: DoubleStoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn fill_plain(&self, value: f64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::Relaxed, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    /// Returns the binary64 sum from a `Release` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<FloatAddWitness>
        requires self.valid(), self.valid_index(idx),
        ensures
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(idx), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::Release, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), result.to_bits_spec()),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn add_release_and_get(&self, idx: usize, value: f64) -> f64 {
        let (previous, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).add_with(value, Ordering::Release, Tracked(view))
        };
        proof_with! { |= _receipt }
        binary64::add(previous, value)
    }
}
