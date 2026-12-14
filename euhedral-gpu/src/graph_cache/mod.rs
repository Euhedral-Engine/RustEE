//! Recorded-graph caches keyed by caller-defined keys, with pluggable eviction policies.
//!
//! - [`GraphCache`]: single-owner cache for an owned lane (`&mut self`, not thread safe).
//! - [`SharedGraphCache`]: concurrent cache for shared lanes (`&self`, thread safe, `Send + Sync`).
//! - [`EvictionPolicy`], [`LruEviction`] (default), and [`LfuEviction`]: pluggable eviction
//!   policies over dense slab slots.
//! - [`CacheCore`] and [`KeyStates`]: plain single-owner building blocks for custom cache wrappers.
//!
//! A recurring sequence of launches and copies is described once via [`GraphBody`]. A cache hit updates the recorded
//! graph with the unit's arguments and replays it; a miss records the sequence while running it for real; a changed
//! shape re-records it.

pub mod core;
pub mod eviction;
pub mod key_state;
pub mod owned;
pub mod shared;

use crate::{Enqueue, Gpu, GpuError};

pub use core::CacheCore;
pub use eviction::{EvictionPolicy, LfuEviction, LruEviction};
pub use key_state::{FailedOutcome, KeyStates, MarkOutcome, SeeOutcome};
pub use owned::GraphCache;
pub use shared::SharedGraphCache;

/// The enqueue body of a recurring sequence: the same code serves a direct run, a recording and an update.
pub trait GraphBody<G: Gpu> {
    /// Enqueues the sequence's operations on `enq`, in order, with this unit's arguments.
    fn enqueue<E: Enqueue<Kernel = G::Kernel>>(&mut self, enq: &mut E) -> Result<(), GpuError>;
}

/// How a unit ran.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ran {
    /// A recorded graph took the arguments and replayed.
    Replayed,
    /// No graph yet: the body ran for real and was recorded.
    Recorded,
    /// The body's shape changed: it ran for real and the graph was recorded again.
    Rerecorded,
    /// The body ran as direct launches, exactly once: caching is off, the key is not recorded yet or is unrecordable, or a
    /// recording or re-record of it failed. A failed recording is counted in [`GraphStats`] and is not an error.
    Direct,
    /// A warm-up found the key recorded already and did nothing.
    Present,
}

/// What the cache counted.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GraphStats {
    pub replays: u64,
    pub records: u64,
    pub rerecords: u64,
    pub directs: u64,
    /// Re-records that failed (the unit still ran, as direct launches); counted by a shared cache only.
    pub failed_rerecords: u64,
    /// First recordings that failed (the unit still ran, as direct launches); a shared cache's only.
    pub failed_records: u64,
    /// Keys marked unrecordable: a key whose recordings failed [`MAX_FAILED_RECORDINGS`] times, or whose body asked for the
    /// library stream; a shared cache's only.
    pub unrecordable_keys: u64,
    /// Unrecordable marks that aged out after the cache's aging period, freeing their slots and giving those keys a fresh set
    /// of recording attempts; a shared cache's only.
    pub aged_out_unrecordable: u64,
}

/// The most graphs a cache keeps by default.
pub const DEFAULT_GRAPHS: usize = 128;

/// Consecutive failed recordings or re-records of a key after which it is marked unrecordable.
///
/// One transient capture refusal does not cost a key its replay; a key that keeps failing stops paying for captures
/// that run its work and are discarded.
pub const MAX_FAILED_RECORDINGS: u64 = 3;
const _: () = assert!(MAX_FAILED_RECORDINGS >= 1 && MAX_FAILED_RECORDINGS <= u8::MAX as u64);

/// Default number of cache uses after which a failed-recording or unrecordable entry in [`SharedGraphCache`] ages out.
///
/// Callers that want a shorter or longer aging period pass it to [`SharedGraphCache::with_capacity_and_age_out`].
pub const DEFAULT_FAILED_AGE_OUT_USES: u64 = 1024;
const _: () = assert!(DEFAULT_FAILED_AGE_OUT_USES >= 1);
