// verus: proven
use super::atomic_long::{AtomicBits, LoadWitness, RetryAttempt, StoreWitness, UpdateWitness};
use super::binary64;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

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
use super::verus::word::{append_retry, earlier_attempts_failed, retry_chain};

use super::atomic_long::WordCursors;
#[cfg(verus_keep_ghost)]
use super::atomic_long::WordKey;

verus! {

broadcast use group_view_history;

/// The arithmetic result stored by the successful exchange.
#[allow(dead_code, reason = "receipt fields are read only by proofs")]
pub ghost struct FloatAddWitness {
    pub previous: f64,
    pub stored: f64,
    pub before_exchange: ThreadView,
    pub exchange: UpdateWitness<u64>,
}

/// The callback and operands used by the successful exchange.
#[allow(dead_code, reason = "receipt fields are read only by proofs")]
pub ghost struct FloatCallbackWitness<F> {
    pub attempts: Seq<RetryAttempt<f64, u64>>,
    pub load: LoadWitness<u64>,
    pub before_exchange: ThreadView,
    pub callback: F,
    pub previous: f64,
    pub next: f64,
    pub exchange: UpdateWitness<u64>,
}

/// An atomic f64 stored as raw IEEE 754 bits.
///
/// Compare-and-exchange requires identical encodings. NaNs can match, and signed zeros differ.
pub struct AtomicDouble {
    bits: AtomicBits,
}

impl AtomicDouble {
    pub closed spec fn key(&self) -> WordKey<u64> {
        self.bits.key()
    }

    pub closed spec fn namespace(&self) -> int {
        self.bits.namespace()
    }

    pub closed spec fn location(&self) -> CellId {
        self.bits.location()
    }

    pub closed spec fn initial_bits(&self) -> u64 {
        self.bits.initial_value()
    }
}

} // verus!

#[verus_verify]
impl AtomicDouble {
    /// Creates an atomic initialized with the value's exact encoding.
    #[verus_spec(atomic =>
        with Ghost(namespace): Ghost<int>, Ghost(ordered): Ghost<bool>
            -> initial: Tracked<(ViewSeen, WordCursors<u64>)>
        ensures
            atomic.key().ordered() == ordered, atomic.key().index == 0,
            atomic.key().ready(initial@.1, initial@.0@),
            atomic.key().observed(initial@.1, value.to_bits_spec()),
            atomic.namespace() == namespace, atomic.initial_bits() == value.to_bits_spec(),
    )]
    pub fn new(value: f64) -> Self {
        let (bits, _view, _rights) = verus_exec_expr! {
            AtomicBits::new(value.to_bits(), Ghost(namespace), Ghost(0), Ghost(ordered))
        };
        proof_decl! { let tracked initial = (_view.get(), _rights.get()); }
        proof_with! { |= Tracked(initial) }
        Self { bits }
    }

    /// Loads with `SeqCst` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<LoadWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors),
            self.key().observed(*old(cursors), result.to_bits_spec()),
            read_from(receipt@, self.location(), old(view)@, final(view)@, result.to_bits_spec(), Ordering::SeqCst),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get(&self) -> f64 {
        let (bits, _receipt) = verus_exec_expr! {
            self.bits.load(Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        f64::from_bits(bits)
    }

    /// Loads with `Acquire` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<LoadWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors),
            self.key().observed(*old(cursors), result.to_bits_spec()),
            read_from(receipt@, self.location(), old(view)@, final(view)@, result.to_bits_spec(), Ordering::Acquire),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_acquire(&self) -> f64 {
        let (bits, _receipt) = verus_exec_expr! {
            self.bits.load(Ordering::Acquire, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        f64::from_bits(bits)
    }

    /// Loads with `Relaxed` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<LoadWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors),
            self.key().observed(*old(cursors), result.to_bits_spec()),
            read_from(receipt@, self.location(), old(view)@, final(view)@, result.to_bits_spec(), Ordering::Relaxed),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_opaque(&self) -> f64 {
        let (bits, _receipt) = verus_exec_expr! {
            self.bits.load(Ordering::Relaxed, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        f64::from_bits(bits)
    }

    /// Loads with `Relaxed` ordering.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<LoadWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors),
            self.key().observed(*old(cursors), result.to_bits_spec()),
            read_from(receipt@, self.location(), old(view)@, final(view)@, result.to_bits_spec(), Ordering::Relaxed),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_plain(&self) -> f64 {
        let (bits, _receipt) = verus_exec_expr! {
            self.bits.load(Ordering::Relaxed, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        f64::from_bits(bits)
    }

    /// Stores with `SeqCst` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<StoreWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value.to_bits_spec()),
            stored_to(receipt@, self.location(), old(view)@, final(view)@, value.to_bits_spec(), Ordering::SeqCst),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set(&self, value: f64) {
        let _receipt = verus_exec_expr! {
            self.bits.store(value.to_bits(), Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<StoreWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value.to_bits_spec()),
            stored_to(receipt@, self.location(), old(view)@, final(view)@, value.to_bits_spec(), Ordering::Release),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_release(&self, value: f64) {
        let _receipt = verus_exec_expr! {
            self.bits.store(value.to_bits(), Ordering::Release, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores with `Release` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<StoreWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value.to_bits_spec()),
            stored_to(receipt@, self.location(), old(view)@, final(view)@, value.to_bits_spec(), Ordering::Release),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn lazy_set(&self, value: f64) {
        let _receipt = verus_exec_expr! {
            self.bits.store(value.to_bits(), Ordering::Release, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<StoreWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value.to_bits_spec()),
            stored_to(receipt@, self.location(), old(view)@, final(view)@, value.to_bits_spec(), Ordering::Relaxed),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_opaque(&self, value: f64) {
        let _receipt = verus_exec_expr! {
            self.bits.store(value.to_bits(), Ordering::Relaxed, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Stores with `Relaxed` ordering.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<StoreWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value.to_bits_spec()),
            stored_to(receipt@, self.location(), old(view)@, final(view)@, value.to_bits_spec(), Ordering::Relaxed),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    #[inline]
    pub fn set_plain(&self, value: f64) {
        let _receipt = verus_exec_expr! {
            self.bits.store(value.to_bits(), Ordering::Relaxed, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        ()
    }

    /// Swaps with `SeqCst` ordering and returns the exact previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<UpdateWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), result.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), value.to_bits_spec()),
            replaced_at(receipt@, self.location(), old(view)@, final(view)@,
                result.to_bits_spec(), value.to_bits_spec(), Ordering::SeqCst),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_set(&self, value: f64) -> f64 {
        let (bits, _receipt) = verus_exec_expr! {
            self.bits.swap(value.to_bits(), Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        f64::from_bits(bits)
    }

    /// Uses a bitwise `SeqCst` compare-and-exchange.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<UpdateWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.0.hist().value(receipt@.2.load_timestamp)),
            if result { self.key().wrote(*old(cursors), *final(cursors), next.to_bits_spec()) } else { *final(cursors) == *old(cursors) },
            exchanged_at(receipt@, self.location(), old(view)@, final(view)@,
                expected.to_bits_spec(), next.to_bits_spec(), Ordering::SeqCst, Ordering::SeqCst, false,
                if result { Ok(expected.to_bits_spec()) }
                else { Err(receipt@.0.hist().value(receipt@.2.load_timestamp)) }),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::redundant_pattern_matching,
        reason = "Verus lacks the invariant effects of is_ok"
    )]
    #[inline]
    pub fn compare_and_set(&self, expected: f64, next: f64) -> bool {
        let (outcome, _receipt) = verus_exec_expr! {
            self.bits.compare_exchange::<false>(
                expected.to_bits(), next.to_bits(), Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
            )
        };
        proof_with! { |= _receipt }
        match outcome {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    /// Uses a bitwise `SeqCst` compare-and-exchange.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<UpdateWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.0.hist().value(receipt@.2.load_timestamp)),
            if result { self.key().wrote(*old(cursors), *final(cursors), next.to_bits_spec()) } else { *final(cursors) == *old(cursors) },
            exchanged_at(receipt@, self.location(), old(view)@, final(view)@,
                expected.to_bits_spec(), next.to_bits_spec(), Ordering::SeqCst, Ordering::SeqCst, true,
                if result { Ok(expected.to_bits_spec()) }
                else { Err(receipt@.0.hist().value(receipt@.2.load_timestamp)) }),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::redundant_pattern_matching,
        reason = "Verus lacks the invariant effects of is_ok"
    )]
    #[inline]
    pub fn weak_compare_and_set(&self, expected: f64, next: f64) -> bool {
        let (outcome, _receipt) = verus_exec_expr! {
            self.bits.compare_exchange::<true>(
                expected.to_bits(), next.to_bits(), Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
            )
        };
        proof_with! { |= _receipt }
        match outcome {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    /// Returns the exact witness, equal in bits to the expectation when exchanged.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<UpdateWitness<u64>>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), result.to_bits_spec()),
            if result.to_bits_spec() == expected.to_bits_spec() { self.key().wrote(*old(cursors), *final(cursors), next.to_bits_spec()) } else { *final(cursors) == *old(cursors) },
            exchanged_at(receipt@, self.location(), old(view)@, final(view)@,
                expected.to_bits_spec(), next.to_bits_spec(), Ordering::SeqCst, Ordering::SeqCst, false,
                if result.to_bits_spec() == expected.to_bits_spec() { Ok(expected.to_bits_spec()) }
                else { Err(result.to_bits_spec()) }),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn compare_and_exchange(&self, expected: f64, next: f64) -> f64 {
        let (outcome, _receipt) = verus_exec_expr! {
            self.bits.compare_exchange::<false>(
                expected.to_bits(), next.to_bits(), Ordering::SeqCst, Ordering::SeqCst, Tracked(view), Tracked(cursors),
            )
        };
        proof_with! { |= _receipt }
        match outcome {
            Ok(bits) | Err(bits) => f64::from_bits(bits),
        }
    }

    /// Returns the previous value from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            result == receipt@.previous,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_add(&self, value: f64) -> f64 {
        let (previous, _receipt) = verus_exec_expr! {
            self.add_with(value, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        previous
    }

    /// Returns the previous value from a `Release` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::Release, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            result == receipt@.previous,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_add_release(&self, value: f64) -> f64 {
        let (previous, _receipt) = verus_exec_expr! {
            self.add_with(value, Ordering::Release, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        previous
    }

    /// Returns the binary64 sum from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            add_result(receipt@.previous.to_bits_spec(), value.to_bits_spec(), result.to_bits_spec()),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn add_and_get(&self, value: f64) -> f64 {
        let (previous, _receipt) = verus_exec_expr! {
            self.add_with(value, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        binary64::add(previous, value)
    }

    /// Returns the previous value from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), 1.0f64.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            result == receipt@.previous,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_increment(&self) -> f64 {
        let (previous, _receipt) = verus_exec_expr! {
            self.add_with(1.0f64, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        previous
    }

    /// Returns the previous value from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), (-1.0f64).to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            result == receipt@.previous,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn get_and_decrement(&self) -> f64 {
        let (previous, _receipt) = verus_exec_expr! {
            self.add_with(-1.0f64, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        previous
    }

    /// Returns the binary64 sum from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), 1.0f64.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            add_result(receipt@.previous.to_bits_spec(), 1.0f64.to_bits_spec(), result.to_bits_spec()),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn increment_and_get(&self) -> f64 {
        let (previous, _receipt) = verus_exec_expr! {
            self.add_with(1.0f64, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        binary64::add(previous, 1.0f64)
    }

    /// Returns the binary64 sum from a `SeqCst` add.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatAddWitness>
        requires self.key().ready(*old(cursors), old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            add_result(receipt@.previous.to_bits_spec(), (-1.0f64).to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.stored.to_bits_spec(),
                Ordering::SeqCst, Ordering::Relaxed, true, Ok(receipt@.previous.to_bits_spec())),
            add_result(receipt@.previous.to_bits_spec(), (-1.0f64).to_bits_spec(), result.to_bits_spec()),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub fn decrement_and_get(&self) -> f64 {
        let (previous, _receipt) = verus_exec_expr! {
            self.add_with(-1.0f64, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        binary64::add(previous, -1.0f64)
    }

    /// Applies a callback with `SeqCst` compare-and-exchange and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatCallbackWitness<F>>
        requires
            self.key().ready(*old(cursors), old(view)@),
            forall|seen: f64| #[trigger] call_requires(update, (seen,)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next.to_bits_spec()),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input,), output),
                Ordering::SeqCst, Ordering::SeqCst, true, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), Ordering::SeqCst),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            result == receipt@.previous,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous,), receipt@.next),
            receipt@.load.1.order == Ordering::SeqCst,
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.next.to_bits_spec(),
                Ordering::SeqCst, Ordering::SeqCst, true, Ok(receipt@.previous.to_bits_spec())),
    )]
    #[inline]
    pub fn get_and_update<F: FnMut(f64) -> f64>(&self, update: F) -> f64 {
        let (result, _, _receipt) = verus_exec_expr! {
            self.transform::<true, F>(update, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with `SeqCst` compare-and-exchange and returns the next value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatCallbackWitness<F>>
        requires
            self.key().ready(*old(cursors), old(view)@),
            forall|seen: f64| #[trigger] call_requires(update, (seen,)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next.to_bits_spec()),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input,), output),
                Ordering::SeqCst, Ordering::SeqCst, true, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), Ordering::SeqCst),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            result == receipt@.next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous,), receipt@.next),
            receipt@.load.1.order == Ordering::SeqCst,
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.next.to_bits_spec(),
                Ordering::SeqCst, Ordering::SeqCst, true, Ok(receipt@.previous.to_bits_spec())),
    )]
    #[inline]
    pub fn update_and_get<F: FnMut(f64) -> f64>(&self, update: F) -> f64 {
        let (_, result, _receipt) = verus_exec_expr! {
            self.transform::<true, F>(update, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with `SeqCst` compare-and-exchange and returns the previous value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatCallbackWitness<F>>
        requires
            self.key().ready(*old(cursors), old(view)@),
            forall|seen: f64| #[trigger] call_requires(update, (seen, value)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next.to_bits_spec()),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input, value), output),
                Ordering::SeqCst, Ordering::SeqCst, false, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), Ordering::SeqCst),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            result == receipt@.previous,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous, value), receipt@.next),
            receipt@.load.1.order == Ordering::SeqCst,
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.next.to_bits_spec(),
                Ordering::SeqCst, Ordering::SeqCst, false, Ok(receipt@.previous.to_bits_spec())),
    )]
    #[inline]
    pub fn get_and_accumulate<F: FnMut(f64, f64) -> f64>(&self, value: f64, update: F) -> f64 {
        let (result, _, _receipt) = verus_exec_expr! {
            self.combine::<false, F>(value, update, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }

    /// Applies a callback with `SeqCst` compare-and-exchange and returns the next value.
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<u64>>
            -> receipt: Ghost<FloatCallbackWitness<F>>
        requires
            self.key().ready(*old(cursors), old(view)@),
            forall|seen: f64| #[trigger] call_requires(update, (seen, value)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next.to_bits_spec()),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input, value), output),
                Ordering::SeqCst, Ordering::SeqCst, false, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), Ordering::SeqCst),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            result == receipt@.next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (receipt@.previous, value), receipt@.next),
            receipt@.load.1.order == Ordering::SeqCst,
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                receipt@.previous.to_bits_spec(), receipt@.next.to_bits_spec(),
                Ordering::SeqCst, Ordering::SeqCst, false, Ok(receipt@.previous.to_bits_spec())),
    )]
    #[inline]
    pub fn accumulate_and_get<F: FnMut(f64, f64) -> f64>(&self, value: f64, update: F) -> f64 {
        let (_, result, _receipt) = verus_exec_expr! {
            self.combine::<false, F>(value, update, Ordering::SeqCst, Tracked(view), Tracked(cursors))
        };
        proof_with! { |= _receipt }
        result
    }
}

verus! {

impl AtomicDouble {
    #[inline]
    pub(crate) fn from_bits_in(
        encoded: u64, Ghost(namespace): Ghost<int>, Ghost(index): Ghost<int>, Ghost(ordered): Ghost<bool>,
    ) -> ((atomic, initial, rights): (Self, Tracked<ViewSeen>, Tracked<WordCursors<u64>>))
        ensures
            atomic.initial_bits() == encoded, atomic.namespace() == namespace,
            atomic.key().ordered() == ordered, atomic.key().index == index,
            atomic.key().ready(rights@, initial@@), atomic.key().observed(rights@, encoded),
            rights@.dom() == if ordered { Set::empty().insert(index) } else { Set::empty() },
    {
        let (bits, initial, rights) = AtomicBits::new(encoded, Ghost(namespace), Ghost(index), Ghost(ordered));
        (Self { bits }, initial, rights)
    }

    #[inline]
    pub(crate) fn load_with(
        &self, order: Ordering, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<u64>>,
    ) -> ((value, receipt): (f64, Ghost<LoadWitness<u64>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            order matches Ordering::Relaxed || order matches Ordering::Acquire || order matches Ordering::SeqCst,
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors),
            self.key().observed(*old(cursors), value.to_bits_spec()),
            read_from(receipt@, self.location(), old(view)@, final(view)@, value.to_bits_spec(), order),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let (bits, receipt) = self.bits.load(order, Tracked(view), Tracked(cursors));
        (f64::from_bits(bits), receipt)
    }

    #[inline]
    pub(crate) fn store_with(
        &self, value: f64, order: Ordering, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<u64>>,
    ) -> (receipt: Ghost<StoreWitness<u64>>)
        requires
            self.key().ready(*old(cursors), old(view)@),
            order matches Ordering::Relaxed || order matches Ordering::Release || order matches Ordering::SeqCst,
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value.to_bits_spec()),
            stored_to(receipt@, self.location(), old(view)@, final(view)@, value.to_bits_spec(), order),
        opens_invariants [self.namespace()]
        no_unwind
    {
        self.bits.store(value.to_bits(), order, Tracked(view), Tracked(cursors))
    }

    #[inline]
    pub(crate) fn swap_with(
        &self, value: f64, order: Ordering, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<u64>>,
    ) -> ((old_value, receipt): (f64, Ghost<UpdateWitness<u64>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            order matches Ordering::AcqRel || order matches Ordering::Acquire
            || order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), old_value.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), value.to_bits_spec()),
            replaced_at(receipt@, self.location(), old(view)@, final(view)@,
            old_value.to_bits_spec(), value.to_bits_spec(), order),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let (bits, receipt) = self.bits.swap(value.to_bits(), order, Tracked(view), Tracked(cursors));
        (f64::from_bits(bits), receipt)
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn add_with(
        &self,
        value: f64,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<u64>>,
    ) -> ((previous, receipt): (f64, Ghost<FloatAddWitness>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            order matches Ordering::SeqCst || order matches Ordering::Release,
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.stored.to_bits_spec()),
            receipt@.previous == previous,
            add_result(previous.to_bits_spec(), value.to_bits_spec(), receipt@.stored.to_bits_spec()),
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                previous.to_bits_spec(), receipt@.stored.to_bits_spec(), order, Ordering::Relaxed,
                true, Ok(previous.to_bits_spec())),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let (mut encoding, Ghost(initial_read)) = self.bits.load(Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut *cursors));
        assert(initial_read.1.order == Ordering::Relaxed);
        loop
            invariant
                view@.contains(old(view)@),
                *cursors == *old(cursors), self.key().ready(*cursors, view@),
                order matches Ordering::SeqCst || order matches Ordering::Release,
        {
            let previous = f64::from_bits(encoding);
            let stored = binary64::add(previous, value);
            let next = stored.to_bits();
            let ghost before_exchange = view@;
            let (outcome, Ghost(exchange)) = self.bits.compare_exchange::<true>(
                encoding, next, order, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut *cursors),
            );
            match outcome {
                Ok(_) => return (previous, Ghost(FloatAddWitness { previous, stored, before_exchange, exchange })),
                Err(witness) => encoding = witness,
            }
        }
    }
}

impl AtomicDouble {
    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn transform<const WEAK: bool, F: FnMut(f64) -> f64>(
        &self,
        update: F,
        load_order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<u64>>,
    ) -> ((previous, next, receipt): (f64, f64, Ghost<FloatCallbackWitness<F>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
            forall|seen: f64| #[trigger] call_requires(update, (seen,)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next.to_bits_spec()),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input,), output),
                load_order, Ordering::SeqCst, WEAK, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), load_order),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            receipt@.previous == previous,
            receipt@.next == next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (previous,), next),
            receipt@.load.0.loc() == self.location(),
            receipt@.load.1.order == load_order,
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                previous.to_bits_spec(), next.to_bits_spec(), Ordering::SeqCst, Ordering::SeqCst,
                WEAK, Ok(previous.to_bits_spec())),
    {
        let mut callable = update;
        let ghost entry = view@;
        let ghost mut attempts = Seq::<RetryAttempt<f64, u64>>::empty();
        loop
            invariant
                entry == old(view)@,
                view@.contains(old(view)@),
                *cursors == *old(cursors), self.key().ready(*cursors, view@),
                callable == update,
                retry_chain(attempts, self.location(), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input,), output),
                    load_order, Ordering::SeqCst, WEAK, entry, view@),
                forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]).outcome.is_err(),
                load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
                forall|seen: f64| #[trigger] call_requires(update, (seen,)),
        {
            let ghost before_load = view@;
            let (word, Ghost(load)) = self.bits.load(load_order, Tracked(&mut *view), Tracked(&mut *cursors));
            let previous = f64::from_bits(word);
            let ghost callback = callable;
            let next = callable(previous);
            let ghost before_exchange = view@;
            let (outcome, Ghost(exchange)) = self.bits.compare_exchange::<WEAK>(
                word, next.to_bits(), Ordering::SeqCst, Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut *cursors),
            );
            proof {
                let attempt = RetryAttempt {
                    before_load, before_exchange, after_exchange: view@,
                    load, previous, next, exchange, outcome,
                };
                append_retry(attempts, attempt, self.location(),
                    |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input,), output),
                    load_order, Ordering::SeqCst, WEAK, entry);
                attempts = attempts.push(attempt);
            }
            if outcome.is_ok() {
                return (previous, next, Ghost(FloatCallbackWitness {
                    attempts, load, before_exchange, callback, previous, next, exchange,
                }));
            }
        }
    }
}

impl AtomicDouble {
    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn combine<const WEAK: bool, F: FnMut(f64, f64) -> f64>(
        &self,
        value: f64, update: F,
        load_order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<u64>>,
    ) -> ((previous, next, receipt): (f64, f64, Ghost<FloatCallbackWitness<F>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
            forall|seen: f64| #[trigger] call_requires(update, (seen, value)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), receipt@.previous.to_bits_spec()),
            self.key().wrote(*old(cursors), *final(cursors), receipt@.next.to_bits_spec()),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input, value), output),
                load_order, Ordering::SeqCst, WEAK, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous.to_bits_spec()),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous.to_bits_spec(), load_order),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous.to_bits_spec(),
            receipt@.previous == previous,
            receipt@.next == next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (previous, value), next),
            receipt@.load.0.loc() == self.location(),
            receipt@.load.1.order == load_order,
            exchanged_at(receipt@.exchange, self.location(), receipt@.before_exchange, final(view)@,
                previous.to_bits_spec(), next.to_bits_spec(), Ordering::SeqCst, Ordering::SeqCst,
                WEAK, Ok(previous.to_bits_spec())),
    {
        let mut callable = update;
        let ghost entry = view@;
        let ghost mut attempts = Seq::<RetryAttempt<f64, u64>>::empty();
        loop
            invariant
                entry == old(view)@,
                view@.contains(old(view)@),
                *cursors == *old(cursors), self.key().ready(*cursors, view@),
                callable == update,
                retry_chain(attempts, self.location(), |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input, value), output),
                    load_order, Ordering::SeqCst, WEAK, entry, view@),
                forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]).outcome.is_err(),
                load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
                forall|seen: f64| #[trigger] call_requires(update, (seen, value)),
        {
            let ghost before_load = view@;
            let (word, Ghost(load)) = self.bits.load(load_order, Tracked(&mut *view), Tracked(&mut *cursors));
            let previous = f64::from_bits(word);
            let ghost callback = callable;
            let next = callable(previous, value);
            let ghost before_exchange = view@;
            let (outcome, Ghost(exchange)) = self.bits.compare_exchange::<WEAK>(
                word, next.to_bits(), Ordering::SeqCst, Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut *cursors),
            );
            proof {
                let attempt = RetryAttempt {
                    before_load, before_exchange, after_exchange: view@,
                    load, previous, next, exchange, outcome,
                };
                append_retry(attempts, attempt, self.location(),
                    |value: f64| value.to_bits_spec(), |input: f64, output: f64| call_ensures(update, (input, value), output),
                    load_order, Ordering::SeqCst, WEAK, entry);
                attempts = attempts.push(attempt);
            }
            if outcome.is_ok() {
                return (previous, next, Ghost(FloatCallbackWitness {
                    attempts, load, before_exchange, callback, previous, next, exchange,
                }));
            }
        }
    }
}
} // verus!

#[verus_verify]
impl Default for AtomicDouble {
    #[verus_spec(atomic =>
        ensures !atomic.key().ordered(), atomic.initial_bits() == 0, atomic.namespace() == 0,
    )]
    fn default() -> Self {
        proof_decl! { let tracked initial; }
        proof_with! { Ghost(0), Ghost(false) => Tracked(initial) }
        Self::new(0.0)
    }
}
