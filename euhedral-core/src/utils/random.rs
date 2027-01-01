//! Per-thread non-cryptographic SplitMix64 random number generator.

mod splitmix;

use super::local_cell;
use std::cell::Cell;
use std::collections::hash_map::RandomState;
use std::hash::{BuildHasher, Hasher};

thread_local! {
    static STATE: Cell<u64> = local_cell::create(seed());
}

/// Seeds the thread from the standard library.
fn seed() -> u64 {
    RandomState::new().build_hasher().finish()
}

/// Returns the next value from this thread's SplitMix64 stream.
///
/// Thread safe: each thread keeps its own independent state with no synchronization.
pub fn next_u64() -> u64 {
    STATE.with(splitmix::draw)
}
