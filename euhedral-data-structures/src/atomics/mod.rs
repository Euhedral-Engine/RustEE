// verus: trusted
//! Cache-line padded `i64` and `f64` atomics, arrays, and striped adders.
//!
//! Access-mode suffixes match Java `VarHandle` orderings: unsuffixed `get`/`set` and default RMW/CAS
//! methods use [`Ordering::SeqCst`](std::sync::atomic::Ordering::SeqCst), `*_acquire` and
//! `*_release` (`lazy_set`) use `Acquire`/`Release`, and `*_opaque`/`*_plain` use `Relaxed`.

pub mod atomic_double;
mod atomic_long;
mod binary64;
pub mod closable_count;
#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/atomics/closable_count.rs"]
mod count_history;
mod formatting;
#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/atomics/ordered_adders.rs"]
mod ordered_adders;
#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/atomics/ordered_arrays.rs"]
mod ordered_arrays;
#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/atomics/ordered_words.rs"]
mod ordered_words;
pub mod padded_atomic_double;
pub mod padded_atomic_double_array;
pub mod padded_atomic_long;
pub mod padded_atomic_long_array;
pub mod padded_double_adder;
mod padded_index;
pub mod padded_long_adder;
mod padded_slots;
pub mod padding;
mod parallelism;
pub mod thread_random;
#[cfg(verus_keep_ghost)]
pub(crate) mod verus;

pub use atomic_double::AtomicDouble;
#[cfg(verus_keep_ghost)]
pub use atomic_double::{FloatAddWitness, FloatCallbackWitness};
#[cfg(verus_keep_ghost)]
pub use atomic_long::{
    AtomicLong, CallbackWitness, LoadWitness, RetryAttempt, StoreWitness, UpdateWitness,
    WordCursors, WordKey,
};
#[cfg(verus_keep_ghost)]
pub use closable_count::CountCursor;
pub use closable_count::{ClosableCount, Leaving};
pub use padded_atomic_double::PaddedAtomicDouble;
#[cfg(verus_keep_ghost)]
pub use padded_atomic_double_array::DoubleStoreObservation;
pub use padded_atomic_double_array::PaddedAtomicDoubleArray;
pub use padded_atomic_long::PaddedAtomicLong;
pub use padded_atomic_long_array::PaddedAtomicLongArray;
#[cfg(verus_keep_ghost)]
pub use padded_atomic_long_array::StoreObservation;
pub use padded_double_adder::PaddedDoubleAdder;
#[cfg(verus_keep_ghost)]
pub use padded_double_adder::{
    DoubleObservation, DoubleReset, finite_count, max_step, min_step, sum_step,
};
#[cfg(verus_keep_ghost)]
pub use padded_index::{
    PaddedLayout, physical_index, raw_index, requested_shift, slot_stride, uses_mask,
};
pub use padded_long_adder::PaddedLongAdder;
#[cfg(verus_keep_ghost)]
pub use padded_long_adder::{IntegerObservation, IntegerReset, exact_sum, wrapping_sum};
pub use padding::CachePadded;
#[cfg(verus_keep_ghost)]
pub use thread_random::RandomStep;
/// The ghost state machine whose tokens the closable count's ghost arguments carry, an entry token's contents and a
/// `Leaving`'s ghost handle, for verified callers; only where Verus builds the crate.
#[cfg(verus_keep_ghost)]
pub use verus::closable_count::{CountMachine, Entry, LeavingHandle};
/// Binary64 result relations for verified consumers of atomic and striped arithmetic.
#[cfg(verus_keep_ghost)]
pub use verus::float::{
    add_result as binary64_add_result, div_result as binary64_div_result,
    integer_result as binary64_integer_result, is_finite as binary64_is_finite,
    max_result as binary64_max_result, min_result as binary64_min_result,
};
/// Spec projection for `CachePadded` values.
#[cfg(verus_keep_ghost)]
pub use verus::padding::padded_inner;
/// Atomic observations, publications, and exchange outcomes for verified callers.
#[cfg(verus_keep_ghost)]
pub use verus::word::{
    chained_views, earlier_attempts_failed, exchanged_at, observed_attempt, read_from, replaced_at,
    retry_chain, retry_views, stored_to,
};
