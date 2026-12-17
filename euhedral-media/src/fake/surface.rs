//! Lock-free host-backed [`FakeSurfacePool`] built on [`FreeIndexStack`], [`MediaBufPool`], and
//! [`Mailbox`].

use std::fmt;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, Weak};

use euhedral_data_structures::pool::FreeIndexStack;
use euhedral_data_structures::sync::Mailbox;

use crate::buf::MediaBufPool;
use crate::error::MediaError;
use crate::surface::{
    SurfaceGuard, SurfaceLayout, SurfaceMemory, SurfacePool, SurfacePoolSpec, VideoSurface,
};

/// Deterministic lock-free [`SurfacePool`] backed by host [`MediaBuf`](crate::buf::MediaBuf) allocations.
///
/// Thread safety: `Send + Sync`; acquire, release, and waker registration use only lock-free
/// atomics.
pub struct FakeSurfacePool {
    spec: SurfacePoolSpec,
    layout: SurfaceLayout,
    free: FreeIndexStack,
    free_count: AtomicI64,
    buf_pool: MediaBufPool,
    waker: Mailbox<Arc<dyn Fn() + Send + Sync>>,
    me: Weak<Self>,
}

impl fmt::Debug for FakeSurfacePool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FakeSurfacePool")
            .field("spec", &self.spec)
            .field("available", &self.available())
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
            waker: Mailbox::new(),
            me: me.clone(),
        }))
    }

    /// Number of currently free surface slots.
    #[inline]
    pub fn available(&self) -> usize {
        self.free_count.load(Ordering::Acquire).max(0) as usize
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
        if !self.waker.is_empty_seq_cst()
            && let Some(waker) = self.waker.take()
        {
            waker();
        }
    }

    fn register_waker(&self, waker: Arc<dyn Fn() + Send + Sync>) -> bool {
        if self.free_count.load(Ordering::SeqCst) > 0 {
            return false;
        }
        self.waker.replace_seq_cst(waker);
        if self.free_count.load(Ordering::SeqCst) > 0 {
            let _ = self.waker.take();
            return false;
        }
        true
    }
}
