//! Cache-line padded `i64` and `f64` atomics, arrays, and striped adders.
//!
//! Access-mode suffixes match Java `VarHandle` orderings: unsuffixed `get`/`set` and default RMW/CAS
//! methods use [`Ordering::SeqCst`](std::sync::atomic::Ordering::SeqCst), `*_acquire` and
//! `*_release` (`lazy_set`) use `Acquire`/`Release`, and `*_opaque`/`*_plain` use `Relaxed`.

pub mod atomic_double;
pub mod closable_count;
mod closable_count_machine;
pub mod padded_atomic_double;
pub mod padded_atomic_double_array;
pub mod padded_atomic_long;
pub mod padded_atomic_long_array;
pub mod padded_double_adder;
pub mod padded_long_adder;
mod padded_slots;
pub mod padding;
pub mod thread_random;

pub use atomic_double::AtomicDouble;
pub use closable_count::{ClosableCount, Leaving};
/// The ghost state machine whose tokens the closable count's proved methods take and return, for verified callers;
/// only where Verus builds the crate.
#[cfg(verus_keep_ghost)]
pub use closable_count_machine::{AUTHORITY_NS, COUNT_NS, CountMachine};
pub use padded_atomic_double::PaddedAtomicDouble;
pub use padded_atomic_double_array::PaddedAtomicDoubleArray;
pub use padded_atomic_long::PaddedAtomicLong;
pub use padded_atomic_long_array::PaddedAtomicLongArray;
pub use padded_double_adder::PaddedDoubleAdder;
pub use padded_long_adder::PaddedLongAdder;
pub use padding::CachePadded;
