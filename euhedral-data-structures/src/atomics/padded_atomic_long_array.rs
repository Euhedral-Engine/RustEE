// verus: proven
use super::atomic_long::{AtomicLong, StoreWitness};
use super::padded_index::PaddedLayout;
use super::padded_slots::PaddedSlots;
use core::sync::atomic::Ordering;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::atomic_long::{CallbackWitness, LoadWitness, UpdateWitness};
#[cfg(verus_keep_ghost)]
use super::padded_index::raw_index;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    group_view_history, load_acquire, load_relaxed, store_relaxed, store_release, update_fail,
    update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

#[cfg(verus_keep_ghost)]
use super::verus::word::{append_view, chained_views};

#[cfg(verus_keep_ghost)]
use super::verus::word::{earlier_attempts_failed, read_from, retry_chain};

verus! {

broadcast use group_view_history;

pub type StoreObservation = (StoreWitness<i64>, ThreadView, ThreadView);

/// A fixed array of cache-line-spaced atomic i64 values.
///
/// Logical mode indexes the elements. Physical mode indexes the entire backing array,
/// including padding. Padding is initialized to zero, and fills only visit logical elements.
pub struct PaddedAtomicLongArray {
    pub(crate) slots: PaddedSlots<AtomicLong>,
    #[allow(dead_code, reason = "ghost namespaces, used only by proofs")]
    namespaces: Ghost<(int, int)>,
}

impl PaddedAtomicLongArray {
    pub closed spec fn valid(&self) -> bool {
        &&& self.slots.valid()
        &&& self.namespaces@.0 != self.namespaces@.1
        &&& forall|index: int| 0 <= index < self.slots.values().len() ==> {
            let word = #[trigger] self.slots.values()[index];
            &&& word.namespace() == self.physical_namespace(index)
            &&& word.initial_value() == 0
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

    /// The timestamp of the initial message of the slot at `idx`, which holds zero.
    pub closed spec fn first_timestamp(&self, idx: usize) -> nat
        recommends self.valid_index(idx),
    {
        self.slots.values()[self.layout().resolve(idx).unwrap()].first_timestamp()
    }

    proof fn initial_is_zero(&self, idx: usize)
        requires
            self.valid(),
            self.valid_index(idx),
            0 <= self.layout().resolve(idx).unwrap() < self.slots.values().len(),
        ensures
            self.slots.values()[self.layout().resolve(idx).unwrap()].initial_value() == 0,
    {
    }

    pub closed spec fn logical_word(&self, idx: int) -> AtomicLong
        recommends 0 <= idx < self.layout().logical_length(),
    {
        self.slots.values()[self.layout().logical_index(idx)]
    }

    pub closed spec fn raw_word(&self, raw: i64) -> AtomicLong
        recommends self.layout().logical_length() > 0,
    {
        let index = raw_index(raw, self.layout().logical_length());
        self.logical_word(index)
    }

    pub(crate) fn logical_slot(&self, idx: usize) -> (slot: &AtomicLong)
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
    pub(crate) fn raw_slot(&self, raw: i64) -> (slot: &AtomicLong)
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
                    &&& word.initial_value() == 0
                    &&& word.namespace() == if layout.element_position(i) { namespaces.0 } else { namespaces.1 }
                },
            decreases count - physical,
        {
            let ghost ns = if layout.element_position(physical as int) { namespaces.0 } else { namespaces.1 };
            words.push(AtomicLong::new(0, Ghost(ns)));
            physical += 1;
        }
        let slots = PaddedSlots::from_initialized(layout, words);
        Self { slots, namespaces: Ghost(namespaces) }
    }

    pub open spec fn stored_logical(&self, trace: Seq<StoreObservation>, value: i64, order: Ordering) -> bool {
        forall|i: int| 0 <= i < trace.len() ==> {
            let (receipt, before, after) = #[trigger] trace[i];
            &&& receipt.0.loc() == self.logical_word(i).location()
            &&& receipt.2.order == order
            &&& match order {
                Ordering::Release | Ordering::SeqCst => store_release(
                    receipt.0, receipt.1, before, after, value, receipt.2.timestamp, receipt.2.message_view,
                ),
                Ordering::Relaxed => store_relaxed(
                    receipt.0, receipt.1, before, after, value, receipt.2.timestamp, receipt.2.message_view,
                ),
                _ => false,
            }
        }
    }

    #[inline]
    fn fill_with(
        &self,
        value: i64,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (trace: Ghost<Seq<StoreObservation>>)
        requires self.valid(),
            order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
            trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, order),
            chained_views(trace@, |event: StoreObservation| (event.1, event.2), old(view)@, final(view)@),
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
                chained_views(trace, |event: StoreObservation| (event.1, event.2), entry_view, view@),
            decreases length - idx,
        {
            let ghost before = view@;
            let Ghost(receipt) = self.logical_slot(idx).store(value, order, Tracked(&mut *view));
            proof {
                let event = (receipt, before, view@);
                append_view(trace, event, |event: StoreObservation| (event.1, event.2), entry_view, before, view@);
                trace = trace.push(event);
            }
            idx += 1;
        }
        Ghost(trace)
    }

}

} // verus!

#[verus_verify]
impl PaddedAtomicLongArray {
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

    /// Loads the current value with `SeqCst` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<LoadWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.0.hist().get_value(self.first_timestamp(idx)) == Some(0i64),
            receipt@.1.order == Ordering::SeqCst,
            load_acquire(receipt@.0, old(view)@, final(view)@, result, receipt@.1.timestamp, receipt@.1.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get(&self, idx: usize) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).load(Ordering::SeqCst, Tracked(view))
        };
        proof! { self.initial_is_zero(idx); }
        proof_with! { |= _receipt }
        result
    }

    /// Loads the current value with `Acquire` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<LoadWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.0.hist().get_value(self.first_timestamp(idx)) == Some(0i64),
            receipt@.1.order == Ordering::Acquire,
            load_acquire(receipt@.0, old(view)@, final(view)@, result, receipt@.1.timestamp, receipt@.1.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_acquire(&self, idx: usize) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).load(Ordering::Acquire, Tracked(view))
        };
        proof! { self.initial_is_zero(idx); }
        proof_with! { |= _receipt }
        result
    }

    /// Loads the current value with `Relaxed` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<LoadWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.0.hist().get_value(self.first_timestamp(idx)) == Some(0i64),
            receipt@.1.order == Ordering::Relaxed,
            load_relaxed(receipt@.0, old(view)@, final(view)@, result, receipt@.1.timestamp, receipt@.1.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_opaque(&self, idx: usize) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).load(Ordering::Relaxed, Tracked(view))
        };
        proof! { self.initial_is_zero(idx); }
        proof_with! { |= _receipt }
        result
    }

    /// Loads the current value with `Relaxed` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<LoadWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.0.hist().get_value(self.first_timestamp(idx)) == Some(0i64),
            receipt@.1.order == Ordering::Relaxed,
            load_relaxed(receipt@.0, old(view)@, final(view)@, result, receipt@.1.timestamp, receipt@.1.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_plain(&self, idx: usize) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).load(Ordering::Relaxed, Tracked(view))
        };
        proof! { self.initial_is_zero(idx); }
        proof_with! { |= _receipt }
        result
    }

    /// Stores the value with `SeqCst` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.order == Ordering::SeqCst,
            store_release(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set(&self, idx: usize, value: i64) {
        let _receipt = verus_exec_expr! {
            self.slots.slot(idx).store(value, Ordering::SeqCst, Tracked(view))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores the value with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.order == Ordering::Release,
            store_release(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn lazy_set(&self, idx: usize, value: i64) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view) => Ghost(receipt) }
        self.set_release(idx, value);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Stores the value with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.order == Ordering::Release,
            store_release(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_release(&self, idx: usize, value: i64) {
        let _receipt = verus_exec_expr! {
            self.slots.slot(idx).store(value, Ordering::Release, Tracked(view))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores the value with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.order == Ordering::Relaxed,
            store_relaxed(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_opaque(&self, idx: usize, value: i64) {
        let _receipt = verus_exec_expr! {
            self.slots.slot(idx).store(value, Ordering::Relaxed, Tracked(view))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores the value with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.order == Ordering::Relaxed,
            store_relaxed(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_plain(&self, idx: usize, value: i64) {
        let _receipt = verus_exec_expr! {
            self.slots.slot(idx).store(value, Ordering::Relaxed, Tracked(view))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Swaps in a value with `SeqCst` ordering and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, value,
                Ordering::SeqCst, receipt@.2),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_set(&self, idx: usize, value: i64) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).swap(value, Ordering::SeqCst, Tracked(view))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Adds with wrapping and `SeqCst` ordering, returning the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, wrapping_add(result, delta),
                Ordering::SeqCst, receipt@.2),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_add(&self, idx: usize, delta: i64) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).fetch_add(delta, Ordering::SeqCst, Tracked(view))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Adds with wrapping and `Release` ordering, returning the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::Release,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, wrapping_add(result, delta),
                Ordering::Release, receipt@.2),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_add_release(&self, idx: usize, delta: i64) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).fetch_add(delta, Ordering::Release, Tracked(view))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Adds with wrapping and `SeqCst` ordering, returning the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, receipt@.0.hist().value(receipt@.2.load_timestamp), result,
                Ordering::SeqCst, receipt@.2),
            result == wrapping_add(receipt@.0.hist().value(receipt@.2.load_timestamp), delta),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn add_and_get(&self, idx: usize, delta: i64) -> i64 {
        proof_decl! { let ghost receipt; }
        let previous = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.get_and_add(idx, delta)
        };
        proof_with! { |= Ghost(receipt) }
        previous.wrapping_add(delta)
    }

    /// Applies a wrapping `SeqCst` increment and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, wrapping_add(result, 1),
                Ordering::SeqCst, receipt@.2),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_increment(&self, idx: usize) -> i64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.get_and_add(idx, 1)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Applies a wrapping `SeqCst` increment and returns the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, receipt@.0.hist().value(receipt@.2.load_timestamp), result,
                Ordering::SeqCst, receipt@.2),
            result == wrapping_add(receipt@.0.hist().value(receipt@.2.load_timestamp), 1),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn increment_and_get(&self, idx: usize) -> i64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.add_and_get(idx, 1)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Applies a wrapping `SeqCst` decrement and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, wrapping_add(result, -1i64),
                Ordering::SeqCst, receipt@.2),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn get_and_decrement(&self, idx: usize) -> i64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.get_and_add(idx, -1)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Applies a wrapping `SeqCst` decrement and returns the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, receipt@.0.hist().value(receipt@.2.load_timestamp), result,
                Ordering::SeqCst, receipt@.2),
            result == wrapping_add(receipt@.0.hist().value(receipt@.2.load_timestamp), -1i64),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn decrement_and_get(&self, idx: usize) -> i64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.add_and_get(idx, -1)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Replaces the current value exactly when it equals `expected` using `SeqCst` on both outcomes.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            receipt@.2.failure_order == Some(Ordering::SeqCst),
            receipt@.2.weak == Some(false),
            if result {
                update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, expected, next,
                    Ordering::SeqCst, receipt@.2)
            } else {
                &&& receipt@.0.hist().value(receipt@.2.load_timestamp) != expected
                &&& update_fail(receipt@.0, receipt@.1, old(view)@, final(view)@, receipt@.0.hist().value(receipt@.2.load_timestamp),
                    Ordering::SeqCst, receipt@.2)
            },
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn compare_and_set(&self, idx: usize, expected: i64, next: i64) -> bool {
        let (outcome, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).compare_exchange::<false>(
                expected, next, Ordering::SeqCst, Ordering::SeqCst, Tracked(view),
            )
        };
        proof_with! { |= _receipt }
        #[allow(
            clippy::redundant_pattern_matching,
            reason = "Verus has no specification of the invariants is_ok opens"
        )]
        match outcome {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    /// Attempts a weak `SeqCst` compare-and-exchange. A matching value can still fail spuriously.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            receipt@.2.failure_order == Some(Ordering::SeqCst),
            receipt@.2.weak == Some(true),
            if result {
                update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, expected, next,
                    Ordering::SeqCst, receipt@.2)
            } else {

                &&& update_fail(receipt@.0, receipt@.1, old(view)@, final(view)@, receipt@.0.hist().value(receipt@.2.load_timestamp),
                    Ordering::SeqCst, receipt@.2)
            },
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn weak_compare_and_set(&self, idx: usize, expected: i64, next: i64) -> bool {
        let (outcome, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).compare_exchange::<true>(
                expected, next, Ordering::SeqCst, Ordering::SeqCst, Tracked(view),
            )
        };
        proof_with! { |= _receipt }
        #[allow(
            clippy::redundant_pattern_matching,
            reason = "Verus has no specification of the invariants is_ok opens"
        )]
        match outcome {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    /// Returns the witnessed value, equal to `expected` exactly when the exchange succeeded.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures
            receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::SeqCst,
            receipt@.2.failure_order == Some(Ordering::SeqCst),
            receipt@.2.weak == Some(false),
            if (result == expected) {
                update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, expected, next,
                    Ordering::SeqCst, receipt@.2)
            } else {

                &&& update_fail(receipt@.0, receipt@.1, old(view)@, final(view)@, result,
                    Ordering::SeqCst, receipt@.2)
            },
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn compare_and_exchange(&self, idx: usize, expected: i64, next: i64) -> i64 {
        let (outcome, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).compare_exchange::<false>(
                expected, next, Ordering::SeqCst, Ordering::SeqCst, Tracked(view),
            )
        };
        proof_with! { |= _receipt }
        match outcome {
            Ok(value) | Err(value) => value,
        }
    }
    /// Applies a callback with a `SeqCst` CAS loop, returning the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<CallbackWitness<i64, F>>
        requires self.valid(), self.valid_index(idx),
            forall|observed: i64| #[trigger] call_requires(update, (observed,)),
        ensures
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(idx), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input,), output),
                Ordering::Acquire, Ordering::Relaxed, true, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(idx), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, Ordering::Acquire),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            result == receipt@.previous,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous,), receipt@.next),
            receipt@.load.0.loc() == self.location(idx),
            receipt@.load.1.order == Ordering::Acquire,
            receipt@.exchange.0.loc() == self.location(idx),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(Ordering::Relaxed),
            receipt@.exchange.2.weak == Some(true),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, receipt@.previous, receipt@.next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    )]
    #[inline]
    pub fn get_and_update<F: FnMut(i64) -> i64>(&self, idx: usize, update: F) -> i64 {
        let (result, _, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).transform::<true, F>(
                update, Ordering::Acquire, Ordering::Relaxed, Tracked(view),
            )
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with a `SeqCst` CAS loop, returning the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<CallbackWitness<i64, F>>
        requires self.valid(), self.valid_index(idx),
            forall|observed: i64| #[trigger] call_requires(update, (observed,)),
        ensures
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(idx), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input,), output),
                Ordering::Acquire, Ordering::Relaxed, true, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(idx), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, Ordering::Acquire),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            result == receipt@.next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous,), receipt@.next),
            receipt@.load.0.loc() == self.location(idx),
            receipt@.load.1.order == Ordering::Acquire,
            receipt@.exchange.0.loc() == self.location(idx),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(Ordering::Relaxed),
            receipt@.exchange.2.weak == Some(true),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, receipt@.previous, receipt@.next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    )]
    #[inline]
    pub fn update_and_get<F: FnMut(i64) -> i64>(&self, idx: usize, update: F) -> i64 {
        let (_, result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).transform::<true, F>(
                update, Ordering::Acquire, Ordering::Relaxed, Tracked(view),
            )
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with a `SeqCst` CAS loop, returning the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<CallbackWitness<i64, F>>
        requires self.valid(), self.valid_index(idx),
            forall|observed: i64| #[trigger] call_requires(update, (observed, value)),
        ensures
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(idx), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input, value), output),
                Ordering::Acquire, Ordering::Relaxed, false, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(idx), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, Ordering::Acquire),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            result == receipt@.previous,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous, value), receipt@.next),
            receipt@.load.0.loc() == self.location(idx),
            receipt@.load.1.order == Ordering::Acquire,
            receipt@.exchange.0.loc() == self.location(idx),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(Ordering::Relaxed),
            receipt@.exchange.2.weak == Some(false),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, receipt@.previous, receipt@.next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    )]
    #[inline]
    pub fn get_and_accumulate<F: FnMut(i64, i64) -> i64>(
        &self,
        idx: usize,
        value: i64,
        update: F,
    ) -> i64 {
        let (result, _, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).combine::<false, F>(
                value, update, Ordering::Acquire, Ordering::Relaxed, Tracked(view),
            )
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with a `SeqCst` CAS loop, returning the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<CallbackWitness<i64, F>>
        requires self.valid(), self.valid_index(idx),
            forall|observed: i64| #[trigger] call_requires(update, (observed, value)),
        ensures
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(idx), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input, value), output),
                Ordering::Acquire, Ordering::Relaxed, false, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(idx), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, Ordering::Acquire),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            result == receipt@.next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous, value), receipt@.next),
            receipt@.load.0.loc() == self.location(idx),
            receipt@.load.1.order == Ordering::Acquire,
            receipt@.exchange.0.loc() == self.location(idx),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(Ordering::Relaxed),
            receipt@.exchange.2.weak == Some(false),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, receipt@.previous, receipt@.next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    )]
    #[inline]
    pub fn accumulate_and_get<F: FnMut(i64, i64) -> i64>(
        &self,
        idx: usize,
        value: i64,
        update: F,
    ) -> i64 {
        let (_, result, _receipt) = verus_exec_expr! {
            self.slots.slot(idx).combine::<false, F>(
                value, update, Ordering::Acquire, Ordering::Relaxed, Tracked(view),
            )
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
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<StoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::SeqCst),
            chained_views(trace@, |event: StoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn fill(&self, value: i64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::SeqCst, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    /// Stores the value in every logical slot with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<StoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::Release),
            chained_views(trace@, |event: StoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn lazy_fill(&self, value: i64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::Release, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    /// Stores the value in every logical slot with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<StoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::Release),
            chained_views(trace@, |event: StoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn fill_release(&self, value: i64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::Release, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    /// Stores the value in every logical slot with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<StoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::Relaxed),
            chained_views(trace@, |event: StoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn fill_opaque(&self, value: i64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::Relaxed, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    /// Stores the value in every logical slot with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> trace: Ghost<Seq<StoreObservation>>
        requires self.valid(),
        ensures trace@.len() == self.layout().logical_length(),
            self.stored_logical(trace@, value, Ordering::Relaxed),
            chained_views(trace@, |event: StoreObservation| (event.1, event.2), old(view)@, final(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn fill_plain(&self, value: i64) {
        let _trace = verus_exec_expr! {
            self.fill_with(value, Ordering::Relaxed, Tracked(view))
        };
        proof_with! { |= _trace }
        ()
    }

    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<UpdateWitness<i64>>
        requires self.valid(), self.valid_index(idx),
        ensures receipt@.0.loc() == self.location(idx),
            receipt@.2.success_order == Ordering::Release,
            result == wrapping_add(receipt@.0.hist().value(receipt@.2.load_timestamp), delta),
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@,
                receipt@.0.hist().value(receipt@.2.load_timestamp), result, Ordering::Release, receipt@.2),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[inline]
    pub fn add_release_and_get(&self, idx: usize, delta: i64) -> i64 {
        proof_decl! { let ghost receipt; }
        let previous = {
            proof_with! { Tracked(view) => Ghost(receipt) }
            self.get_and_add_release(idx, delta)
        };
        proof_with! { |= Ghost(receipt) }
        previous.wrapping_add(delta)
    }

    /// Uses a relaxed load followed by a release store. The caller owns the only writer.
    #[verus_spec(next =>
        with Tracked(view): Tracked<&mut ViewSeen> ->
            trace: Ghost<(LoadWitness<i64>, StoreWitness<i64>, ThreadView, ThreadView, i64, F)>
        requires self.valid(), self.valid_index(idx),
            forall|observed: i64| #[trigger] call_requires(update, (observed,)),
        ensures
            trace@.0.0.loc() == self.location(idx),
            trace@.0.1.order == Ordering::Relaxed,
            load_relaxed(trace@.0.0, old(view)@, trace@.2, trace@.4, trace@.0.1.timestamp, trace@.0.1.message_view),
            trace@.5 == update,
            call_ensures(trace@.5, (trace@.4,), next),
            trace@.1.0.loc() == self.location(idx),
            trace@.1.2.order == Ordering::Release,
            store_release(trace@.1.0, trace@.1.1, trace@.3, final(view)@,
                next, trace@.1.2.timestamp, trace@.1.2.message_view),
    )]
    #[inline]
    pub fn update_owned_release<F: FnOnce(i64) -> i64>(&self, idx: usize, update: F) -> i64 {
        let (next, _trace) = verus_exec_expr! {{
            let slot = self.slots.slot(idx);
            let (previous, Ghost(load)) = slot.load(Ordering::Relaxed, Tracked(&mut *view));
            let ghost after_load = view@;
            let ghost callback = update;
            let next = update(previous);
            let ghost before_store = view@;
            let Ghost(store) = slot.store(next, Ordering::Release, Tracked(view));
            (next, Ghost((load, store, after_load, before_store, previous, callback)))
        }};
        proof_with! { |= _trace }
        next
    }

    /// Wraps on overflow. The caller owns the only writer of this slot.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> ->
            trace: Ghost<(LoadWitness<i64>, StoreWitness<i64>, ThreadView, i64)>
        requires self.valid(), self.valid_index(idx),
        ensures
            trace@.0.0.loc() == self.location(idx),
            trace@.0.1.order == Ordering::Relaxed,
            load_relaxed(trace@.0.0, old(view)@, trace@.2, trace@.3, trace@.0.1.timestamp, trace@.0.1.message_view),
            trace@.1.0.loc() == self.location(idx),
            trace@.1.2.order == Ordering::Release,
            store_release(trace@.1.0, trace@.1.1, trace@.2, final(view)@,
                wrapping_add(trace@.3, 1), trace@.1.2.timestamp, trace@.1.2.message_view),
        opens_invariants [self.index_namespace(idx)]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn increment_owned_release(&self, idx: usize) {
        let _trace = verus_exec_expr! {{
            let slot = self.slots.slot(idx);
            let (previous, Ghost(load)) = slot.load(Ordering::Relaxed, Tracked(&mut *view));
            let ghost after_load = view@;
            let Ghost(store) = slot.store(previous.wrapping_add(1), Ordering::Release, Tracked(view));
            Ghost((load, store, after_load, previous))
        }};
        proof_with! { |= _trace }
        ()
    }

    #[verus_spec(value =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<LoadWitness<i64>>
        requires self.valid(), idx < self.layout().logical_length(),
        ensures
            receipt@.0.loc() == self.logical_word(idx as int).location(),
            receipt@.1.order == Ordering::Acquire,
            load_acquire(receipt@.0, old(view)@, final(view)@, value, receipt@.1.timestamp, receipt@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub(crate) fn load_logical(&self, idx: usize) -> i64 {
        let (value, _receipt) = verus_exec_expr! {
            self.logical_slot(idx).load(Ordering::Acquire, Tracked(view))
        };
        proof_with! { |= _receipt }
        value
    }
}
