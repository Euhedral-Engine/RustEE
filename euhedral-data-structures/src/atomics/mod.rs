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
mod formatting;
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
pub use closable_count::{ClosableCount, Leaving};
pub use padded_atomic_double::PaddedAtomicDouble;
pub use padded_atomic_double_array::PaddedAtomicDoubleArray;
pub use padded_atomic_long::PaddedAtomicLong;
pub use padded_atomic_long_array::PaddedAtomicLongArray;
pub use padded_double_adder::PaddedDoubleAdder;
pub use padded_long_adder::PaddedLongAdder;
pub use padding::CachePadded;
/// The ghost state machine whose tokens the closable count's ghost arguments carry, an entry token's contents and a
/// `Leaving`'s ghost handle, for verified callers; only where Verus builds the crate.
#[cfg(verus_keep_ghost)]
pub use verus::closable_count::{CountMachine, Entry, LeavingHandle};
/// Binary64 result relations for verified consumers of atomic and striped arithmetic.
#[cfg(verus_keep_ghost)]
pub use verus::float::{
    add_result as binary64_add_result, div_result as binary64_div_result,
    integer_result as binary64_integer_result,
};
/// Atomic observations, publications, and exchange outcomes for verified callers.
#[cfg(verus_keep_ghost)]
pub use verus::word::{chained_views, exchanged_at, read_from, replaced_at, stored_to};
