//! Lock-free host-backed [`FakeSurfacePool`] built on [`FreeIndexStack`], [`MediaBufPool`], and
//! [`ClaimCell`].

use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::{Arc, Weak};

use euhedral_data_structures::pool::FreeIndexStack;
use euhedral_data_structures::sync::ClaimCell;

use crate::buf::MediaBufPool;
use crate::error::MediaError;
use crate::surface::{
    SurfaceGuard, SurfaceLayout, SurfaceMemory, SurfacePool, SurfacePoolSpec, VideoSurface,
};

/// Deterministic lock-free [`SurfacePool`] backed by host [`MediaBuf`](crate::buf::MediaBuf) allocations.
///
/// Thread safety: `Send + Sync`; acquire, release, availability reads, doorbell setup, and wake
/// arming use only lock-free atomics.
pub struct FakeSurfacePool {
    spec: SurfacePoolSpec,
    layout: SurfaceLayout,
    free: FreeIndexStack,
    free_count: AtomicI64,
    buf_pool: MediaBufPool,
    wake_armed: AtomicBool,
    doorbell: ClaimCell<Option<Arc<dyn Fn() + Send + Sync>>>,
    me: Weak<Self>,
}

impl fmt::Debug for FakeSurfacePool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FakeSurfacePool")
            .field("spec", &self.spec)
            .field("available", &self.available())
            .field("wake_armed", &self.wake_armed.load(Ordering::Relaxed))
            .finish()
    }
}

impl FakeSurfacePool {
    /// Creates a fixed-capacity fake surface pool described by `spec`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `spec` is invalid or slot count exceeds
    /// [`FreeIndexStack::MAX_CAPACITY`].
    pub fn new(spec: SurfacePoolSpec) -> Result<Arc<Self>, MediaError> {
        spec.validate()?;
        let layout = SurfaceLayout::tight(spec.width, spec.height, spec.pixel_format)?;
        let total_bytes = usize::try_from(layout.pitched.total_bytes()).map_err(|_| {
            MediaError::InvalidConfig(format!(
                "surface byte size {} overflows usize",
                layout.pitched.total_bytes()
            ))
        })?;
        let free = FreeIndexStack::new_full(spec.slots)
            .map_err(|err| MediaError::InvalidConfig(err.to_string()))?;
        let buf_pool = MediaBufPool::new(spec.slots as usize, total_bytes)?;
        Ok(Arc::new_cyclic(|me| Self {
            spec,
            layout,
            free,
            free_count: AtomicI64::new(i64::from(spec.slots)),
            buf_pool,
            wake_armed: AtomicBool::new(false),
            doorbell: ClaimCell::new(None),
            me: me.clone(),
        }))
    }
}

impl SurfacePool for FakeSurfacePool {
    #[inline]
    fn spec(&self) -> SurfacePoolSpec {
        self.spec
    }

    #[inline]
    fn capacity(&self) -> usize {
        self.spec.slots as usize
    }

    #[inline]
    fn available(&self) -> usize {
        self.free_count.load(Ordering::Acquire).max(0) as usize
    }

    fn try_acquire(&self) -> Option<VideoSurface> {
        let slot = self.free.pop()?;
        self.free_count.fetch_sub(1, Ordering::SeqCst);
        let total_bytes = self.layout.pitched.total_bytes() as usize;
        let mut buf = self.buf_pool.acquire_with_capacity(total_bytes);
        buf.as_mut_vec().resize(total_bytes, 0);
        let guard = match self.me.upgrade() {
            Some(pool) => SurfaceGuard::Slot { pool, slot },
            None => SurfaceGuard::None,
        };
        Some(VideoSurface {
            slot,
            layout: self.layout,
            memory: SurfaceMemory::Host(buf),
            guard,
        })
    }

    fn release(&self, slot: u32) {
        if !self.free.push(slot) {
            return;
        }
        self.free_count.fetch_add(1, Ordering::SeqCst);
        if self.wake_armed.load(Ordering::SeqCst)
            && let Some(guard) = self.doorbell.try_claim()
        {
            let doorbell = guard.clone();
            drop(guard);
            if self.wake_armed.swap(false, Ordering::SeqCst)
                && let Some(doorbell) = doorbell
            {
                doorbell();
            }
        }
    }

    fn set_wake_doorbell(
        &self,
        doorbell: Option<Arc<dyn Fn() + Send + Sync>>,
    ) -> Result<(), Option<Arc<dyn Fn() + Send + Sync>>> {
        let Some(mut slot) = self.doorbell.try_claim() else {
            return Err(doorbell);
        };
        let installed = doorbell.clone();
        *slot = doorbell;
        slot.release_seq_cst();
        if self.free_count.load(Ordering::SeqCst) > 0
            && self.wake_armed.swap(false, Ordering::SeqCst)
            && let Some(cb) = installed
        {
            cb();
        }
        Ok(())
    }

    fn arm_wake(&self) -> bool {
        if self.free_count.load(Ordering::SeqCst) > 0 {
            return false;
        }
        self.wake_armed.store(true, Ordering::SeqCst);
        if self.free_count.load(Ordering::SeqCst) > 0 {
            self.wake_armed.store(false, Ordering::SeqCst);
            return false;
        }
        true
    }
}
