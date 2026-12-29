// verus: proven
use super::atomic_long::AtomicLong;
use super::padding::{CachePadded, padded_get};
use core::sync::atomic::Ordering;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::atomic_long::{CallbackWitness, LoadWitness, StoreWitness, UpdateWitness};
#[cfg(verus_keep_ghost)]
use super::verus::padding::padded_inner;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    group_view_history, load_acquire, load_relaxed, store_relaxed, store_release, update_fail,
    update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

#[cfg(verus_keep_ghost)]
use super::verus::word::{earlier_attempts_failed, read_from, retry_chain};

#[cfg(verus_keep_ghost)]
use super::atomic_long::{WordCursors, WordKey};

verus! {

broadcast use group_view_history;

/// An atomic i64 on its own cache line. Arithmetic wraps on overflow.
pub struct PaddedAtomicLong {
    value: CachePadded<AtomicLong>,
}

impl PaddedAtomicLong {
    pub closed spec fn key(&self) -> WordKey<i64> {
        padded_inner(self.value).key()
    }

    pub closed spec fn namespace(&self) -> int {
        padded_inner(self.value).namespace()
    }

    pub closed spec fn location(&self) -> CellId {
        padded_inner(self.value).location()
    }

    pub closed spec fn initial_value(&self) -> i64 {
        padded_inner(self.value).initial_value()
    }

    /// The timestamp of the initial message of the history, which holds `initial_value`.
    pub closed spec fn first_timestamp(&self) -> nat {
        padded_inner(self.value).first_timestamp()
    }
}

} // verus!

#[verus_verify]
impl PaddedAtomicLong {
    /// Creates a 128-byte cache-padded i64 atomic initialized to `value`.
    #[verus_spec(atomic =>
        with Ghost(namespace): Ghost<int>, Ghost(ordered): Ghost<bool>
            -> initial: Tracked<(ViewSeen, WordCursors<i64>)>
        ensures
            atomic.key().ordered() == ordered, atomic.key().index == 0,
            atomic.key().ready(initial@.1, initial@.0@),
            atomic.key().observed(initial@.1, value),
            atomic.namespace() == namespace, atomic.initial_value() == value,
    )]
    pub fn new(value: i64) -> Self {
        let (inner, _view, _rights) = verus_exec_expr! {
            AtomicLong::new(value, Ghost(namespace), Ghost(0), Ghost(ordered))
        };
        proof_decl! { let tracked initial = (_view.get(), _rights.get()); }
        proof_with! { |= Tracked(initial) }
        Self {
            value: CachePadded::new(inner),
        }
    }

    /// Loads the current value with `SeqCst` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<LoadWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors),
            self.key().observed(*old(cursors), result),
            receipt@.0.loc() == self.location(),
            receipt@.0.hist().get_value(self.first_timestamp()) == Some(self.initial_value()),
            receipt@.1.order == Ordering::SeqCst,
            load_acquire(receipt@.0, old(view)@, final(view)@, result, receipt@.1.timestamp, receipt@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get(&self) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            padded_get(&self.value).load(Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Loads the current value with `Acquire` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<LoadWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors),
            self.key().observed(*old(cursors), result),
            receipt@.0.loc() == self.location(),
            receipt@.0.hist().get_value(self.first_timestamp()) == Some(self.initial_value()),
            receipt@.1.order == Ordering::Acquire,
            load_acquire(receipt@.0, old(view)@, final(view)@, result, receipt@.1.timestamp, receipt@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_acquire(&self) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            padded_get(&self.value).load(Ordering::Acquire, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Loads the current value with `Relaxed` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<LoadWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors),
            self.key().observed(*old(cursors), result),
            receipt@.0.loc() == self.location(),
            receipt@.0.hist().get_value(self.first_timestamp()) == Some(self.initial_value()),
            receipt@.1.order == Ordering::Relaxed,
            load_relaxed(receipt@.0, old(view)@, final(view)@, result, receipt@.1.timestamp, receipt@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_opaque(&self) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            padded_get(&self.value).load(Ordering::Relaxed, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Loads the current value with `Relaxed` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<LoadWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors),
            self.key().observed(*old(cursors), result),
            receipt@.0.loc() == self.location(),
            receipt@.0.hist().get_value(self.first_timestamp()) == Some(self.initial_value()),
            receipt@.1.order == Ordering::Relaxed,
            load_relaxed(receipt@.0, old(view)@, final(view)@, result, receipt@.1.timestamp, receipt@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_plain(&self) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            padded_get(&self.value).load(Ordering::Relaxed, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Stores the value with `SeqCst` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<StoreWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value),
            receipt@.0.loc() == self.location(),
            receipt@.2.order == Ordering::SeqCst,
            store_release(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set(&self, value: i64) {
        let _receipt = verus_exec_expr! {
            padded_get(&self.value).store(value, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores the value with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<StoreWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value),
            receipt@.0.loc() == self.location(),
            receipt@.2.order == Ordering::Release,
            store_release(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn lazy_set(&self, value: i64) {
        proof_decl! { let ghost receipt; }
        proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
        self.set_release(value);
        proof_with! { |= Ghost(receipt) }
        ()
    }

    /// Stores the value with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<StoreWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value),
            receipt@.0.loc() == self.location(),
            receipt@.2.order == Ordering::Release,
            store_release(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_release(&self, value: i64) {
        let _receipt = verus_exec_expr! {
            padded_get(&self.value).store(value, Ordering::Release, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores the value with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<StoreWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value),
            receipt@.0.loc() == self.location(),
            receipt@.2.order == Ordering::Relaxed,
            store_relaxed(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_opaque(&self, value: i64) {
        let _receipt = verus_exec_expr! {
            padded_get(&self.value).store(value, Ordering::Relaxed, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores the value with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<StoreWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value),
            receipt@.0.loc() == self.location(),
            receipt@.2.order == Ordering::Relaxed,
            store_relaxed(receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_plain(&self, value: i64) {
        let _receipt = verus_exec_expr! {
            padded_get(&self.value).store(value, Ordering::Relaxed, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Swaps in a value with `SeqCst` ordering and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), result),
            self.key().wrote(*old(cursors), *final(cursors), value),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, value,
                Ordering::SeqCst, receipt@.2),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_set(&self, value: i64) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            padded_get(&self.value).swap(value, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Adds with wrapping and `SeqCst` ordering, returning the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), result),
            self.key().wrote(*old(cursors), *final(cursors), wrapping_add(result, delta)),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, wrapping_add(result, delta),
                Ordering::SeqCst, receipt@.2),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_add(&self, delta: i64) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            padded_get(&self.value).fetch_add(delta, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Adds with wrapping and `Release` ordering, returning the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), result),
            self.key().wrote(*old(cursors), *final(cursors), wrapping_add(result, delta)),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == Ordering::Release,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, wrapping_add(result, delta),
                Ordering::Release, receipt@.2),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_add_release(&self, delta: i64) -> i64 {
        let (result, _receipt) = verus_exec_expr! {
            padded_get(&self.value).fetch_add(delta, Ordering::Release, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Adds with wrapping and `SeqCst` ordering, returning the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.0.hist().value(receipt@.2.load_timestamp)),
            self.key().wrote(*old(cursors), *final(cursors), result),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, receipt@.0.hist().value(receipt@.2.load_timestamp), result,
                Ordering::SeqCst, receipt@.2),
            result == wrapping_add(receipt@.0.hist().value(receipt@.2.load_timestamp), delta),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn add_and_get(&self, delta: i64) -> i64 {
        proof_decl! { let ghost receipt; }
        let previous = {
            proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
            self.get_and_add(delta)
        };
        proof_with! { |= Ghost(receipt) }
        previous.wrapping_add(delta)
    }

    /// Applies a wrapping `SeqCst` increment and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), result),
            self.key().wrote(*old(cursors), *final(cursors), wrapping_add(result, 1i64)),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, wrapping_add(result, 1),
                Ordering::SeqCst, receipt@.2),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_increment(&self) -> i64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
            self.get_and_add(1)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Applies a wrapping `SeqCst` increment and returns the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.0.hist().value(receipt@.2.load_timestamp)),
            self.key().wrote(*old(cursors), *final(cursors), result),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, receipt@.0.hist().value(receipt@.2.load_timestamp), result,
                Ordering::SeqCst, receipt@.2),
            result == wrapping_add(receipt@.0.hist().value(receipt@.2.load_timestamp), 1),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn increment_and_get(&self) -> i64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
            self.add_and_get(1)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Applies a wrapping `SeqCst` decrement and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), result),
            self.key().wrote(*old(cursors), *final(cursors), wrapping_add(result, -1i64)),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, result, wrapping_add(result, -1i64),
                Ordering::SeqCst, receipt@.2),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_decrement(&self) -> i64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
            self.get_and_add(-1)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Applies a wrapping `SeqCst` decrement and returns the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.0.hist().value(receipt@.2.load_timestamp)),
            self.key().wrote(*old(cursors), *final(cursors), result),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == Ordering::SeqCst,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, receipt@.0.hist().value(receipt@.2.load_timestamp), result,
                Ordering::SeqCst, receipt@.2),
            result == wrapping_add(receipt@.0.hist().value(receipt@.2.load_timestamp), -1i64),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn decrement_and_get(&self) -> i64 {
        proof_decl! { let ghost receipt; }
        let result = {
            proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
            self.add_and_get(-1)
        };
        proof_with! { |= Ghost(receipt) }
        result
    }

    /// Replaces the current value exactly when it equals `expected` using `SeqCst` on both outcomes.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.0.hist().value(receipt@.2.load_timestamp)),
            if result { self.key().wrote(*old(cursors), *final(cursors), next) } else { *final(cursors) == *old(cursors) },
            receipt@.0.loc() == self.location(),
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
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn compare_and_set(&self, expected: i64, next: i64) -> bool {
        let (outcome, _receipt) = verus_exec_expr! {
            padded_get(&self.value).compare_exchange::<false>(
                expected, next, Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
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
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.0.hist().value(receipt@.2.load_timestamp)),
            if result { self.key().wrote(*old(cursors), *final(cursors), next) } else { *final(cursors) == *old(cursors) },
            receipt@.0.loc() == self.location(),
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
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn weak_compare_and_set(&self, expected: i64, next: i64) -> bool {
        let (outcome, _receipt) = verus_exec_expr! {
            padded_get(&self.value).compare_exchange::<true>(
                expected, next, Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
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
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<UpdateWitness<i64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), result),
            if result == expected { self.key().wrote(*old(cursors), *final(cursors), next) } else { *final(cursors) == *old(cursors) },
            receipt@.0.loc() == self.location(),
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
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn compare_and_exchange(&self, expected: i64, next: i64) -> i64 {
        let (outcome, _receipt) = verus_exec_expr! {
            padded_get(&self.value).compare_exchange::<false>(
                expected, next, Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
            )
        };
        proof_with! { |= _receipt }
        match outcome {
            Ok(value) | Err(value) => value,
        }
    }
    /// Applies a callback with a `SeqCst` CAS loop, returning the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<CallbackWitness<i64, F>>
        requires
            self.key().ready(*old(cursors), old(view)@),
            forall|observed: i64| #[trigger] call_requires(update, (observed,)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input,), output),
                Ordering::SeqCst, Ordering::SeqCst, true, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, Ordering::SeqCst),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            result == receipt@.previous,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous,), receipt@.next),
            receipt@.load.0.loc() == self.location(),
            receipt@.load.1.order == Ordering::SeqCst,
            receipt@.exchange.0.loc() == self.location(),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(Ordering::SeqCst),
            receipt@.exchange.2.weak == Some(true),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, receipt@.previous, receipt@.next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    )]
    #[inline]
    pub fn get_and_update<F: FnMut(i64) -> i64>(&self, update: F) -> i64 {
        let (result, _, _receipt) = verus_exec_expr! {
            padded_get(&self.value).transform::<true, F>(
                update, Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
            )
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with a `SeqCst` CAS loop, returning the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<CallbackWitness<i64, F>>
        requires
            self.key().ready(*old(cursors), old(view)@),
            forall|observed: i64| #[trigger] call_requires(update, (observed,)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input,), output),
                Ordering::SeqCst, Ordering::SeqCst, true, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, Ordering::SeqCst),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            result == receipt@.next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous,), receipt@.next),
            receipt@.load.0.loc() == self.location(),
            receipt@.load.1.order == Ordering::SeqCst,
            receipt@.exchange.0.loc() == self.location(),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(Ordering::SeqCst),
            receipt@.exchange.2.weak == Some(true),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, receipt@.previous, receipt@.next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    )]
    #[inline]
    pub fn update_and_get<F: FnMut(i64) -> i64>(&self, update: F) -> i64 {
        let (_, result, _receipt) = verus_exec_expr! {
            padded_get(&self.value).transform::<true, F>(
                update, Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
            )
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with a `SeqCst` CAS loop, returning the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<CallbackWitness<i64, F>>
        requires
            self.key().ready(*old(cursors), old(view)@),
            forall|observed: i64| #[trigger] call_requires(update, (observed, value)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input, value), output),
                Ordering::SeqCst, Ordering::SeqCst, false, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, Ordering::SeqCst),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            result == receipt@.previous,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous, value), receipt@.next),
            receipt@.load.0.loc() == self.location(),
            receipt@.load.1.order == Ordering::SeqCst,
            receipt@.exchange.0.loc() == self.location(),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(Ordering::SeqCst),
            receipt@.exchange.2.weak == Some(false),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, receipt@.previous, receipt@.next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    )]
    #[inline]
    pub fn get_and_accumulate<F: FnMut(i64, i64) -> i64>(&self, value: i64, update: F) -> i64 {
        let (result, _, _receipt) = verus_exec_expr! {
            padded_get(&self.value).combine::<false, F>(
                value, update, Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
            )
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with a `SeqCst` CAS loop, returning the updated value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
            -> receipt: Ghost<CallbackWitness<i64, F>>
        requires
            self.key().ready(*old(cursors), old(view)@),
            forall|observed: i64| #[trigger] call_requires(update, (observed, value)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input, value), output),
                Ordering::SeqCst, Ordering::SeqCst, false, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, Ordering::SeqCst),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            result == receipt@.next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous, value), receipt@.next),
            receipt@.load.0.loc() == self.location(),
            receipt@.load.1.order == Ordering::SeqCst,
            receipt@.exchange.0.loc() == self.location(),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(Ordering::SeqCst),
            receipt@.exchange.2.weak == Some(false),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, receipt@.previous, receipt@.next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    )]
    #[inline]
    pub fn accumulate_and_get<F: FnMut(i64, i64) -> i64>(&self, value: i64, update: F) -> i64 {
        let (_, result, _receipt) = verus_exec_expr! {
            padded_get(&self.value).combine::<false, F>(
                value, update, Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
            )
        };
        proof_with! { |= _receipt }
        result
    }
}

#[verus_verify]
impl Default for PaddedAtomicLong {
    #[verus_spec(atomic =>
        ensures !atomic.key().ordered(), atomic.namespace() == 0, atomic.initial_value() == 0,
    )]
    fn default() -> Self {
        proof_decl! { let tracked initial; }
        proof_with! { Ghost(0), Ghost(false) => Tracked(initial) }
        Self::new(0)
    }
}
