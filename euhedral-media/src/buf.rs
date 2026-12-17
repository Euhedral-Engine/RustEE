//! Lock-free reusable byte buffer pool ([`MediaBufPool`]) and auto-returning buffer ([`MediaBuf`]).
//!
//! Thread safety: [`MediaBufPool`] and [`MediaBuf`] are `Send + Sync`. Dropping a pooled
//! [`MediaBuf`] clears its length and returns its backing `Vec<u8>` capacity to its pool without
//! taking a lock.

use std::fmt;
use std::ops::Deref;

use euhedral_data_structures::pool::{PoolRecycler, SharedPool};

use crate::error::MediaError;

/// Default maximum buffer capacity retained when returning a [`MediaBuf`] to a [`MediaBufPool`].
/// Oversized outlier buffers above this cap are dropped on return instead of pinning memory.
pub const DEFAULT_MAX_RETAINED_CAPACITY: usize = 4 * 1024 * 1024;

#[derive(Clone)]
struct PoolReturn {
    recycler: PoolRecycler<Vec<u8>>,
    max_retained: usize,
}

/// Lock-free bounded pool of reusable `Vec<u8>` buffers for packets, access units, PCM blocks,
/// and host surfaces.
///
/// Thread safety: `Send + Sync`; any thread may acquire and drop buffers concurrently.
pub struct MediaBufPool {
    pool: SharedPool<Vec<u8>>,
    initial_capacity: usize,
    max_retained_capacity: usize,
}

impl fmt::Debug for MediaBufPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MediaBufPool")
            .field("capacity", &self.pool.capacity())
            .field("initial_capacity", &self.initial_capacity)
            .field("max_retained_capacity", &self.max_retained_capacity)
            .finish()
    }
}

impl MediaBufPool {
    /// Creates a pool holding up to `pool_capacity.next_power_of_two()` recycled buffers, each
    /// initialized with `initial_buf_capacity` bytes of capacity on pool miss.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `pool_capacity` is zero or exceeds the bounded
    /// pool maximum.
    pub fn new(pool_capacity: usize, initial_buf_capacity: usize) -> Result<Self, MediaError> {
        let max_retained = DEFAULT_MAX_RETAINED_CAPACITY.max(initial_buf_capacity);
        Self::with_max_retained(pool_capacity, initial_buf_capacity, max_retained)
    }

    /// Creates a pool with an explicit `max_retained_capacity` cap on returned buffers.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `pool_capacity` is invalid.
    pub fn with_max_retained(
        pool_capacity: usize,
        initial_buf_capacity: usize,
        max_retained_capacity: usize,
    ) -> Result<Self, MediaError> {
        let pool = SharedPool::with_capacity(pool_capacity)
            .map_err(|err| MediaError::InvalidConfig(err.to_string()))?;
        Ok(Self {
            pool,
            initial_capacity: initial_buf_capacity,
            max_retained_capacity,
        })
    }

    /// Maximum number of recycled buffers the pool retains.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.pool.capacity()
    }

    /// Checks out an empty [`MediaBuf`] from the pool, allocating with `initial_capacity` on miss.
    #[inline]
    pub fn acquire(&self) -> MediaBuf {
        let mut buf = self
            .pool
            .get_or_create(|| Vec::with_capacity(self.initial_capacity));
        buf.clear();
        MediaBuf {
            buf: Some(buf),
            ret: Some(PoolReturn {
                recycler: self.pool.recycler(),
                max_retained: self.max_retained_capacity,
            }),
        }
    }

    /// Checks out an empty [`MediaBuf`] with at least `min_capacity` bytes of reserved capacity.
    #[inline]
    pub fn acquire_with_capacity(&self, min_capacity: usize) -> MediaBuf {
        let mut buf = self.acquire();
        if buf.capacity() < min_capacity {
            buf.as_mut_vec().reserve(min_capacity);
        }
        buf
    }

    /// Drops all currently pooled buffers. The pool stays usable at the same capacity.
    pub fn clear(&self) {
        self.pool.clear();
    }
}

/// Owned byte buffer that returns its cleared `Vec<u8>` capacity to its [`MediaBufPool`] on drop,
/// or owns a standalone `Vec<u8>` when constructed with [`MediaBuf::from_vec`].
///
/// Thread safety: `Send + Sync`.
pub struct MediaBuf {
    buf: Option<Vec<u8>>,
    ret: Option<PoolReturn>,
}

impl MediaBuf {
    /// Wraps an existing `Vec<u8>` without associating it with any pool.
    #[inline]
    pub fn from_vec(buf: Vec<u8>) -> Self {
        Self {
            buf: Some(buf),
            ret: None,
        }
    }

    /// Copies `slice` into a new unpooled [`MediaBuf`].
    #[inline]
    pub fn from_slice(slice: &[u8]) -> Self {
        Self::from_vec(slice.to_vec())
    }

    /// Borrows the valid bytes as a slice.
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        self.buf
            .as_deref()
            .expect("MediaBuf holds a buffer until consumed or dropped")
    }

    /// Borrows the underlying `Vec<u8>` for writing.
    #[inline]
    pub fn as_mut_vec(&mut self) -> &mut Vec<u8> {
        self.buf
            .as_mut()
            .expect("MediaBuf holds a buffer until consumed or dropped")
    }

    /// Number of valid bytes stored in the buffer.
    #[inline]
    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    /// Returns `true` when the buffer holds zero bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }

    /// Allocated capacity of the backing `Vec<u8>` in bytes.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.buf
            .as_ref()
            .expect("MediaBuf holds a buffer until consumed or dropped")
            .capacity()
    }

    /// Detaches and returns the backing `Vec<u8>` without returning it to any pool.
    #[inline]
    pub fn into_vec(mut self) -> Vec<u8> {
        self.ret = None;
        self.buf
            .take()
            .expect("MediaBuf holds a buffer until consumed or dropped")
    }
}

impl Default for MediaBuf {
    fn default() -> Self {
        Self::from_vec(Vec::new())
    }
}

impl Deref for MediaBuf {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl AsRef<[u8]> for MediaBuf {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl PartialEq for MediaBuf {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for MediaBuf {}

impl fmt::Debug for MediaBuf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MediaBuf")
            .field("len", &self.len())
            .field("capacity", &self.capacity())
            .field("pooled", &self.ret.is_some())
            .finish()
    }
}

impl Drop for MediaBuf {
    fn drop(&mut self) {
        let Some(mut buf) = self.buf.take() else {
            return;
        };
        if let Some(ret) = self.ret.take()
            && buf.capacity() <= ret.max_retained
        {
            buf.clear();
            let _ = ret.recycler.recycle(buf);
        }
    }
}
