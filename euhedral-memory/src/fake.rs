//! Fake allocation backends (feature `fake`) for deterministic host-side tests without a GPU.
//!
//! [`FakePinnedHost`] stands in for `cuda::PinnedHost` behind the [`Backend`] trait: it rounds
//! requests to the same power-of-two size classes (minimum 64 KiB), backs each live block with
//! real zeroed host memory at a stable address, tracks live allocation count, held bytes, and peak
//! bytes, enforces an optional capacity limit, supports deterministic failure injection, and
//! checks both address and size on free.

use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::collections::HashMap;
use std::fmt;
use std::ptr::NonNull;
use std::sync::MutexGuard;

use euhedral_data_structures::sync::{HotScope, LifecycleMutex};

use crate::backend::{AllocError, Backend, Block};
use crate::planner::LocationId;

/// The smallest pinned size class (64 KiB), matching `cuda::PinnedHost::PINNED_MIN_CLASS`.
pub const PINNED_MIN_CLASS: u64 = 64 << 10;

/// Alignment in bytes for host backing allocations (64-byte cache-line alignment).
const BACKING_ALIGN: usize = 64;

/// A failure injection: let `skip` allocations that would otherwise succeed pass, then fail
/// `count` allocations.
#[derive(Clone, Copy, Debug, Default)]
struct Injection {
    skip: usize,
    count: usize,
}

impl Injection {
    /// Returns `true` if this call should fail.
    fn hit(&mut self) -> bool {
        if self.skip > 0 {
            self.skip -= 1;
            false
        } else if self.count > 0 {
            self.count -= 1;
            true
        } else {
            false
        }
    }
}

/// Owned zeroed host allocation with a stable address across map moves.
struct Backing {
    ptr: NonNull<u8>,
    layout: Layout,
}

// SAFETY: `Backing` owns its heap allocation exclusively; no aliasing reference is held while it
// sits in the live table.
unsafe impl Send for Backing {}

impl Backing {
    fn alloc_zeroed(bytes: u64) -> Result<Self, AllocError> {
        let size = usize::try_from(bytes).map_err(|_| AllocError {
            what: format!("fake pinned host allocation size {bytes} exceeds usize::MAX"),
        })?;
        let layout = Layout::from_size_align(size, BACKING_ALIGN).map_err(|e| AllocError {
            what: format!("invalid fake pinned host layout for {bytes} bytes: {e}"),
        })?;
        // SAFETY: callers only pass power-of-two classes >= `PINNED_MIN_CLASS`, so `size > 0`.
        let raw = unsafe { alloc_zeroed(layout) };
        let Some(ptr) = NonNull::new(raw) else {
            return Err(AllocError {
                what: format!("host allocation of {bytes} bytes failed"),
            });
        };
        Ok(Self { ptr, layout })
    }

    fn addr(&self) -> u64 {
        self.ptr.as_ptr() as usize as u64
    }
}

impl Drop for Backing {
    fn drop(&mut self) {
        // SAFETY: `self.ptr` was allocated by `alloc_zeroed` with `self.layout` and has not been
        // deallocated.
        unsafe { dealloc(self.ptr.as_ptr(), self.layout) };
    }
}

#[derive(Default)]
struct State {
    live: HashMap<u64, (u64, Backing)>,
    held: u64,
    peak: u64,
    capacity: Option<u64>,
    alloc_failures: Injection,
}

/// A deterministic fake pinned-host [`Backend`] backed by real host memory.
///
/// Matches `cuda::PinnedHost` size-class rounding (power of two, minimum 64 KiB) and
/// non-blocking free reporting (`free_blocks() == false`), while checking live ownership and
/// granted size on [`Backend::free`]. Thread-safe; state is guarded by an internal mutex because
/// this type is a test double standing in for a driver allocator.
pub struct FakePinnedHost {
    location: LocationId,
    state: LifecycleMutex<State>,
}

impl FakePinnedHost {
    /// Creates a fake pinned-host backend at `location` with no capacity limit and no injected
    /// failures.
    pub fn new(location: LocationId) -> Self {
        Self {
            location,
            state: LifecycleMutex::new(State::default()),
        }
    }

    /// Rounds `bytes` up to the backend's power-of-two size class (minimum [`PINNED_MIN_CLASS`]),
    /// saturating to `u64::MAX` on overflow.
    pub fn class_of(bytes: u64) -> u64 {
        Self::checked_class_of(bytes).unwrap_or(u64::MAX)
    }

    fn checked_class_of(bytes: u64) -> Option<u64> {
        bytes.max(PINNED_MIN_CLASS).checked_next_power_of_two()
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        // Test double: `Reaper::reap` runs inside a `HotScope`, so suspend it while locking the
        // fake backend's bookkeeping table.
        let _cold = HotScope::leave();
        self.state.lock()
    }

    /// Number of allocations currently live (allocated and not yet freed).
    pub fn live_allocs(&self) -> usize {
        self.lock().live.len()
    }

    /// Granted bytes currently held across all live allocations.
    pub fn bytes_held(&self) -> u64 {
        self.lock().held
    }

    /// Peak granted bytes held at once since construction.
    pub fn peak_bytes(&self) -> u64 {
        self.lock().peak
    }

    /// Sets an optional capacity limit in bytes; `None` removes the limit. Existing live
    /// allocations are kept.
    pub fn set_capacity(&self, bytes: Option<u64>) {
        self.lock().capacity = bytes;
    }

    /// Remaining bytes under the capacity limit (`capacity.saturating_sub(bytes_held)`), or `None`
    /// when no capacity is set.
    pub fn free_bytes(&self) -> Option<u64> {
        let st = self.lock();
        st.capacity.map(|cap| cap.saturating_sub(st.held))
    }

    /// Injects allocation failures: after `skip` allocations that would otherwise succeed, the
    /// next `count` fail with `Err(AllocError)`. Capacity refusals do not consume `skip`.
    /// Replaces any prior injection.
    pub fn fail_allocs(&self, skip: usize, count: usize) {
        self.lock().alloc_failures = Injection { skip, count };
    }
}

impl fmt::Debug for FakePinnedHost {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let st = self.lock();
        f.debug_struct("FakePinnedHost")
            .field("location", &self.location)
            .field("live_allocs", &st.live.len())
            .field("bytes_held", &st.held)
            .field("peak_bytes", &st.peak)
            .field("capacity", &st.capacity)
            .finish()
    }
}

impl Backend for FakePinnedHost {
    fn location(&self) -> LocationId {
        self.location
    }

    fn granted(&self, bytes: u64) -> u64 {
        Self::class_of(bytes)
    }

    fn alloc(&self, bytes: u64) -> Result<Block, AllocError> {
        let Some(class) = Self::checked_class_of(bytes) else {
            return Err(AllocError {
                what: format!("fake pinned host size {bytes} overflows power-of-two class"),
            });
        };
        let mut st = self.lock();
        let over = st
            .capacity
            .is_some_and(|cap| st.held.saturating_add(class) > cap);
        // A capacity refusal does not consume `skip`, matching `FakeGpu::try_alloc`.
        if over || st.alloc_failures.hit() {
            return Err(AllocError {
                what: format!(
                    "fake pinned host allocation of {class} bytes failed (OUT_OF_MEMORY)"
                ),
            });
        }
        let backing = Backing::alloc_zeroed(class)?;
        let addr = backing.addr();
        st.live.insert(addr, (class, backing));
        st.held += class;
        st.peak = st.peak.max(st.held);
        Ok(Block {
            addr,
            bytes: class,
            handle: 0,
        })
    }

    unsafe fn free(&self, block: Block) {
        let mut st = self.lock();
        let Some(&(recorded, _)) = st.live.get(&block.addr) else {
            panic!(
                "fake pinned host free of unknown or already-freed address {:#x}",
                block.addr
            );
        };
        assert_eq!(
            recorded, block.bytes,
            "fake pinned host free size mismatch at {:#x}: expected {} bytes, got {}",
            block.addr, recorded, block.bytes
        );
        st.live.remove(&block.addr);
        st.held -= recorded;
    }

    fn free_blocks(&self) -> bool {
        false
    }
}
