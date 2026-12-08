//! Lock-free, lazy per-class `u64` value pool with zero upfront heap allocations.
//!
//! Thread safe: [`SizeClassPool`] is `Send + Sync`, and [`push`](SizeClassPool::push),
//! [`pop`](SizeClassPool::pop), and [`drain_class`](SizeClassPool::drain_class) may be called
//! concurrently from any thread.

use std::array;
use std::error::Error;
use std::fmt;
use std::mem::size_of;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use crate::atomics::CachePadded;

use super::{EMPTY_INDEX, pack_tagged, unpack_tagged};

const CHUNK_SHIFT: u32 = 6;
const CHUNK_LEN: usize = 1 << CHUNK_SHIFT;
const CHUNK_MASK: usize = CHUNK_LEN - 1;
const EMPTY_HEAD: u64 = pack_tagged(0, EMPTY_INDEX);

struct Node {
    value: AtomicU64,
    next: AtomicU32,
}

type Chunk = Box<[Node; CHUNK_LEN]>;
type ChunkDir = Box<[OnceLock<Chunk>]>;

const fn max_supported_entries() -> usize {
    let max_chunks = (isize::MAX as usize) / size_of::<OnceLock<Chunk>>();
    let max_by_layout = max_chunks.saturating_mul(CHUNK_LEN);
    let max_by_index = (EMPTY_INDEX - 1) as usize;
    if max_by_layout < max_by_index {
        max_by_layout
    } else {
        max_by_index
    }
}

/// Error returned when [`SizeClassPool::with_max_entries`] receives zero or a limit above
/// [`SizeClassPool::MAX_ENTRIES`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SizeClassPoolCapacityError {
    /// The rejected `max_entries` argument.
    pub requested: usize,
}

impl fmt::Display for SizeClassPoolCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.requested == 0 {
            write!(f, "size-class pool max_entries must be at least 1, got 0")
        } else {
            write!(
                f,
                "size-class pool max_entries {} exceeds maximum {}",
                self.requested,
                max_supported_entries()
            )
        }
    }
}

impl Error for SizeClassPoolCapacityError {}

#[cold]
fn alloc_dir(max_entries: u32) -> ChunkDir {
    let num_chunks = (max_entries as usize).div_ceil(CHUNK_LEN);
    (0..num_chunks).map(|_| OnceLock::new()).collect()
}

#[cold]
fn alloc_chunk() -> Chunk {
    Box::new(array::from_fn(|_| Node {
        value: AtomicU64::new(0),
        next: AtomicU32::new(EMPTY_INDEX),
    }))
}

/// Lock-free, per-class LIFO pool of `u64` values across `CLASSES` size classes.
///
/// Construction performs zero heap allocations; storage grows lazily in chunks on demand up to
/// `max_entries` total live entries across all classes, and popped or drained entries recycle
/// their internal storage without further heap allocations.
///
/// Thread safe (`Send + Sync`).
pub struct SizeClassPool<const CLASSES: usize> {
    heads: [CachePadded<AtomicU64>; CLASSES],
    free_nodes: CachePadded<AtomicU64>,
    next_fresh: AtomicU32,
    chunks: OnceLock<ChunkDir>,
    max_entries: u32,
}

impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Default total entry capacity for [`new`](Self::new) and [`Default::default`].
    pub const DEFAULT_MAX_ENTRIES: usize = 65_536;

    /// Maximum total entry capacity accepted by [`with_max_entries`](Self::with_max_entries).
    pub const MAX_ENTRIES: usize = max_supported_entries();

    /// Creates an empty pool capped at [`DEFAULT_MAX_ENTRIES`](Self::DEFAULT_MAX_ENTRIES) entries.
    ///
    /// Performs zero heap allocations until the first [`push`](Self::push).
    pub fn new() -> Self {
        Self::with_max_entries(Self::DEFAULT_MAX_ENTRIES)
            .expect("DEFAULT_MAX_ENTRIES is a valid size-class pool capacity")
    }

    /// Creates an empty pool capped at `max_entries` total stored values across all classes.
    ///
    /// Performs zero heap allocations until the first [`push`](Self::push).
    ///
    /// # Errors
    ///
    /// Returns [`SizeClassPoolCapacityError`] when `max_entries == 0` or
    /// `max_entries > Self::MAX_ENTRIES`.
    pub fn with_max_entries(max_entries: usize) -> Result<Self, SizeClassPoolCapacityError> {
        if max_entries == 0 || max_entries > Self::MAX_ENTRIES {
            return Err(SizeClassPoolCapacityError {
                requested: max_entries,
            });
        }
        Ok(Self {
            heads: array::from_fn(|_| CachePadded::new(AtomicU64::new(EMPTY_HEAD))),
            free_nodes: CachePadded::new(AtomicU64::new(EMPTY_HEAD)),
            next_fresh: AtomicU32::new(0),
            chunks: OnceLock::new(),
            max_entries: max_entries as u32,
        })
    }

    /// Pushes `value` onto `class` in LIFO order.
    ///
    /// Returns `Err(value)` untouched if `class >= CLASSES` or the pool is at
    /// [`max_entries`](Self::max_entries).
    #[inline]
    pub fn push(&self, class: usize, value: u64) -> Result<(), u64> {
        if class >= CLASSES {
            return Err(value);
        }
        let Some(idx) = self.alloc_node() else {
            return Err(value);
        };
        let node = self.node(idx);
        node.value.store(value, Ordering::Relaxed);
        let head_atomic = &self.heads[class];
        let mut cur = head_atomic.load(Ordering::Acquire);
        loop {
            let (tag, old_head) = unpack_tagged(cur);
            node.next.store(old_head, Ordering::Relaxed);
            let new_head = pack_tagged(tag.wrapping_add(1), idx);
            match head_atomic.compare_exchange_weak(
                cur,
                new_head,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Ok(()),
                Err(actual) => cur = actual,
            }
        }
    }

    /// Pops one value from `class` in LIFO order, or returns `None` if `class >= CLASSES` or the
    /// class is empty.
    #[inline]
    pub fn pop(&self, class: usize) -> Option<u64> {
        if class >= CLASSES {
            return None;
        }
        let head_atomic = &self.heads[class];
        let mut cur = head_atomic.load(Ordering::Acquire);
        loop {
            let (tag, idx) = unpack_tagged(cur);
            if idx == EMPTY_INDEX {
                return None;
            }
            let node = self.node(idx);
            let next = node.next.load(Ordering::Relaxed);
            let new_head = pack_tagged(tag.wrapping_add(1), next);
            match head_atomic.compare_exchange_weak(
                cur,
                new_head,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    // Read `value` strictly after winning CAS so no concurrent push can reuse `idx`.
                    let value = node.value.load(Ordering::Relaxed);
                    self.recycle_node(idx);
                    return Some(value);
                }
                Err(actual) => cur = actual,
            }
        }
    }

    /// Detaches all values currently in `class` and passes each one (LIFO order) to `f`.
    ///
    /// Does nothing if `class >= CLASSES` or the class is empty. If `f` panics, any remaining
    /// detached entries are still recycled before unwinding.
    pub fn drain_class(&self, class: usize, mut f: impl FnMut(u64)) {
        if class >= CLASSES {
            return;
        }
        let head_atomic = &self.heads[class];
        let mut cur = head_atomic.load(Ordering::Acquire);
        let first = loop {
            let (tag, idx) = unpack_tagged(cur);
            if idx == EMPTY_INDEX {
                return;
            }
            let new_head = pack_tagged(tag.wrapping_add(1), EMPTY_INDEX);
            match head_atomic.compare_exchange_weak(
                cur,
                new_head,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => break idx,
                Err(actual) => cur = actual,
            }
        };

        let mut guard = DrainGuard {
            pool: self,
            next: first,
        };
        while guard.next != EMPTY_INDEX {
            let idx = guard.next;
            let node = self.node(idx);
            let value = node.value.load(Ordering::Relaxed);
            guard.next = node.next.load(Ordering::Relaxed);
            self.recycle_node(idx);
            f(value);
        }
    }

    /// Returns the compile-time number of classes (`CLASSES`).
    #[inline]
    pub fn classes(&self) -> usize {
        CLASSES
    }

    /// Returns the maximum total number of stored entries across all classes.
    #[inline]
    pub fn max_entries(&self) -> usize {
        self.max_entries as usize
    }

    #[inline]
    fn node(&self, idx: u32) -> &Node {
        let dir = self.chunks.get_or_init(|| alloc_dir(self.max_entries));
        let chunk_idx = (idx as usize) >> CHUNK_SHIFT;
        let slot_idx = (idx as usize) & CHUNK_MASK;
        let chunk = dir[chunk_idx].get_or_init(alloc_chunk);
        &chunk[slot_idx]
    }

    #[inline]
    fn alloc_node(&self) -> Option<u32> {
        let mut cur = self.free_nodes.load(Ordering::Acquire);
        loop {
            let (tag, idx) = unpack_tagged(cur);
            if idx == EMPTY_INDEX {
                break;
            }
            let next = self.node(idx).next.load(Ordering::Relaxed);
            let new_head = pack_tagged(tag.wrapping_add(1), next);
            match self.free_nodes.compare_exchange_weak(
                cur,
                new_head,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Some(idx),
                Err(actual) => cur = actual,
            }
        }

        let mut fresh = self.next_fresh.load(Ordering::Relaxed);
        loop {
            if fresh >= self.max_entries {
                return None;
            }
            match self.next_fresh.compare_exchange_weak(
                fresh,
                fresh + 1,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => return Some(fresh),
                Err(actual) => fresh = actual,
            }
        }
    }

    #[inline]
    fn recycle_node(&self, idx: u32) {
        let node = self.node(idx);
        let mut cur = self.free_nodes.load(Ordering::Acquire);
        loop {
            let (tag, old_head) = unpack_tagged(cur);
            node.next.store(old_head, Ordering::Relaxed);
            let new_head = pack_tagged(tag.wrapping_add(1), idx);
            match self.free_nodes.compare_exchange_weak(
                cur,
                new_head,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return,
                Err(actual) => cur = actual,
            }
        }
    }
}

struct DrainGuard<'a, const CLASSES: usize> {
    pool: &'a SizeClassPool<CLASSES>,
    next: u32,
}

impl<const CLASSES: usize> Drop for DrainGuard<'_, CLASSES> {
    fn drop(&mut self) {
        let mut idx = self.next;
        while idx != EMPTY_INDEX {
            let next = self.pool.node(idx).next.load(Ordering::Relaxed);
            self.pool.recycle_node(idx);
            idx = next;
        }
    }
}

impl<const CLASSES: usize> Default for SizeClassPool<CLASSES> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const CLASSES: usize> fmt::Debug for SizeClassPool<CLASSES> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SizeClassPool")
            .field("classes", &CLASSES)
            .field("max_entries", &self.max_entries)
            .finish_non_exhaustive()
    }
}
