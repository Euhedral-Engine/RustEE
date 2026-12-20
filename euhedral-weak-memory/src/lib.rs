// verus: trusted
//! Verus specifications of weak-memory atomics (see the README).

#![cfg_attr(verus_keep_ghost, feature(auto_traits, sized_hierarchy))]

// The two modules below keep upstream's bodies as they are, so lints about their style are allowed here.
#[allow(
    unused_imports,
    unused_parens,
    dead_code,
    clippy::needless_lifetimes,
    clippy::too_many_arguments,
    reason = "vendored code, kept as upstream wrote it"
)]
pub mod atomic_weak;
pub mod invariant;
pub mod objective;
#[cfg(verus_keep_ghost)]
mod objective_auto;
#[allow(unused_imports, reason = "vendored code, kept as upstream wrote it")]
pub mod thread_view;
