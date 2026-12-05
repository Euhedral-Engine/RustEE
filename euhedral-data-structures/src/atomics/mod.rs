//! Cache-line padded `i64` and `f64` atomics, arrays, and striped adders.
//!
//! Access-mode suffixes match Java `VarHandle` orderings: unsuffixed `get`/`set` and default RMW/CAS
//! methods use [`Ordering::SeqCst`](std::sync::atomic::Ordering::SeqCst), `*_acquire` and
//! `*_release` (`lazy_set`) use `Acquire`/`Release`, and `*_opaque`/`*_plain` use `Relaxed`.

mod atomic_double;
mod closable_count;
mod padded_atomic_double;
mod padded_atomic_double_array;
mod padded_atomic_long;
mod padded_atomic_long_array;
mod padded_double_adder;
mod padded_long_adder;
mod padded_slots;
mod padding;
pub mod thread_random;

pub use atomic_double::AtomicDouble;
pub use closable_count::{ClosableCount, Leaving};
pub use padded_atomic_double::PaddedAtomicDouble;
pub use padded_atomic_double_array::PaddedAtomicDoubleArray;
pub use padded_atomic_long::PaddedAtomicLong;
pub use padded_atomic_long_array::PaddedAtomicLongArray;
pub use padded_double_adder::PaddedDoubleAdder;
pub use padded_long_adder::PaddedLongAdder;
pub use padding::CachePadded;
