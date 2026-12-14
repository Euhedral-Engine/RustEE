//! Owned byte slices and non-contiguous scatter-gather buffers for vectored socket sends.
//!
//! [`VectoredBuf`] stores up to [`INLINE_IO_SLICES`] slices inline with zero heap allocation and
//! spills additional slices (up to [`MAX_IO_SLICES`]) into an internal `Vec`. All public types in
//! this module are re-exported from the crate root.

use std::fmt;
use std::io;
use std::mem::MaybeUninit;
use std::ptr::{NonNull, drop_in_place, slice_from_raw_parts_mut};

use bytes::Bytes;

use crate::IoMemory;

/// Maximum non-contiguous slices in one inline vectored submission without heap spilling.
pub const INLINE_IO_SLICES: usize = 8;

/// Maximum total slices accepted in one vectored submission (`<= IOV_MAX` on Linux and Windows).
pub const MAX_IO_SLICES: usize = 64;

/// Bridges an owned [`IoMemory`] region into an immutable refcounted owner for
/// [`Bytes::from_owner`].
///
/// Caches `(ptr, len)` once on construction and holds `_mem` until the final `Bytes` clone drops.
struct IoMemoryOwner<M: IoMemory> {
    ptr: *const u8,
    len: usize,
    _mem: M,
}

// SAFETY: `M: IoMemory` is `Send + 'static` and guarantees exclusive ownership of a non-relocating
// region valid until `_mem` drops. Moving `IoMemoryOwner` transfers both the pointer and `_mem`.
unsafe impl<M: IoMemory> Send for IoMemoryOwner<M> {}

// SAFETY: `IoMemoryOwner` exposes only immutable `&[u8]` reads via `AsRef<[u8]>` and never mutates
// the backing region after construction; `Bytes` synchronizes reference counting and drops `_mem`
// only once all references are released.
unsafe impl<M: IoMemory> Sync for IoMemoryOwner<M> {}

impl<M: IoMemory> AsRef<[u8]> for IoMemoryOwner<M> {
    fn as_ref(&self) -> &[u8] {
        // SAFETY: `IoMemory` guarantees `ptr` addresses `len` initialized bytes that remain valid,
        // non-relocating, and exclusively owned by `_mem` until `_mem` drops; for `len == 0`,
        // `ptr` is `NonNull::dangling()`. No mutable reference is created after construction.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

/// An owned byte slice participating in a vectored socket send.
///
/// The backing [`Bytes`] buffer cannot relocate or drop while `OwnedSlice` lives inside an
/// engine's operation slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnedSlice(Bytes);

impl OwnedSlice {
    /// Wraps a [`Bytes`] buffer as an [`OwnedSlice`].
    pub fn from_bytes(bytes: Bytes) -> Self {
        Self(bytes)
    }

    /// Extracts the underlying [`Bytes`] buffer.
    pub fn into_bytes(self) -> Bytes {
        self.0
    }

    /// Bridges an owned [`IoMemory`] region into an immutable refcounted [`OwnedSlice`] without
    /// copying its bytes.
    ///
    /// Caches `(as_mut_ptr(), len())` once before freezing into [`Bytes::from_owner`]; `mem` stays
    /// alive until the last clone of this slice (or of its [`Bytes`]) drops.
    pub fn from_io_memory<M: IoMemory>(mut mem: M) -> Self {
        let len = mem.len();
        let ptr = if len == 0 {
            NonNull::dangling().as_ptr()
        } else {
            mem.as_mut_ptr().cast_const()
        };
        let owner = IoMemoryOwner {
            ptr,
            len,
            _mem: mem,
        };
        Self(Bytes::from_owner(owner))
    }

    /// Returns the slice's readable bytes.
    pub fn as_slice(&self) -> &[u8] {
        &self.0
    }

    /// Returns the length of this slice in bytes.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns `true` if this slice contains no bytes.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl AsRef<[u8]> for OwnedSlice {
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl From<Bytes> for OwnedSlice {
    fn from(bytes: Bytes) -> Self {
        Self::from_bytes(bytes)
    }
}

/// Non-contiguous buffer list owned by the kernel from submission until [`IoDoneVectored`].
///
/// Up to [`INLINE_IO_SLICES`] non-empty slices live inline with zero heap allocation; additional
/// slices up to [`MAX_IO_SLICES`] spill into an internal `Vec`. Empty (0-byte) slices passed to
/// [`push`](Self::push) are ignored without consuming capacity.
pub struct VectoredBuf {
    slices: [MaybeUninit<OwnedSlice>; INLINE_IO_SLICES],
    overflow: Vec<OwnedSlice>,
    count: usize,
    total_bytes: usize,
}

impl VectoredBuf {
    /// Creates an empty [`VectoredBuf`] with zero heap allocation.
    pub const fn new() -> Self {
        Self {
            slices: [const { MaybeUninit::uninit() }; INLINE_IO_SLICES],
            overflow: Vec::new(),
            count: 0,
            total_bytes: 0,
        }
    }

    /// Appends `slice` to this buffer list.
    ///
    /// Empty (0-byte) slices are ignored and return `Ok(())` without consuming a slot. Returns
    /// `Err(slice)` untouched if the buffer already holds [`MAX_IO_SLICES`] slices or if adding
    /// `slice.len()` would overflow `usize`.
    pub fn push(&mut self, slice: OwnedSlice) -> Result<(), OwnedSlice> {
        if slice.is_empty() {
            return Ok(());
        }
        if self.count >= MAX_IO_SLICES {
            return Err(slice);
        }
        let Some(next_total) = self.total_bytes.checked_add(slice.len()) else {
            return Err(slice);
        };
        if self.count < INLINE_IO_SLICES {
            self.slices[self.count].write(slice);
        } else {
            self.overflow.push(slice);
        }
        self.count += 1;
        self.total_bytes = next_total;
        Ok(())
    }

    /// Returns the number of non-empty slices stored in this buffer list.
    pub fn len(&self) -> usize {
        self.count
    }

    /// Returns `true` if no slices are stored.
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Returns the combined byte length of all stored slices.
    pub fn total_bytes(&self) -> usize {
        self.total_bytes
    }

    /// Returns the byte slice at `index`, or `None` if `index >= self.len()`.
    pub fn get(&self, index: usize) -> Option<&[u8]> {
        if index >= self.count {
            return None;
        }
        if index < INLINE_IO_SLICES {
            // SAFETY: `index < self.count.min(INLINE_IO_SLICES)`, so `slices[index]` is initialized.
            Some(unsafe { self.slices[index].assume_init_ref() }.as_slice())
        } else {
            Some(self.overflow[index - INLINE_IO_SLICES].as_slice())
        }
    }

    /// Returns an iterator over the stored byte slices in submission order.
    pub fn iter(&self) -> VectoredBufIter<'_> {
        VectoredBufIter {
            buf: self,
            index: 0,
        }
    }

    /// Drops all stored slices and resets this buffer list to empty while preserving any overflow
    /// capacity already allocated.
    pub fn clear(&mut self) {
        let inline_len = self.count.min(INLINE_IO_SLICES);
        self.count = 0;
        self.total_bytes = 0;
        self.overflow.clear();
        let ptr = self.slices.as_mut_ptr().cast::<OwnedSlice>();
        // SAFETY: `0..inline_len` are contiguous initialized `OwnedSlice` values; `self.count` is
        // already reset to 0 so an unwinding drop cannot cause a double drop in `Drop`.
        unsafe { drop_in_place(slice_from_raw_parts_mut(ptr, inline_len)) };
    }
}

impl Default for VectoredBuf {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for VectoredBuf {
    fn drop(&mut self) {
        self.clear();
    }
}

impl fmt::Debug for VectoredBuf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VectoredBuf")
            .field("len", &self.count)
            .field("total_bytes", &self.total_bytes)
            .finish()
    }
}

/// Iterator over the byte slices of a [`VectoredBuf`].
#[derive(Clone, Debug)]
pub struct VectoredBufIter<'a> {
    buf: &'a VectoredBuf,
    index: usize,
}

impl<'a> Iterator for VectoredBufIter<'a> {
    type Item = &'a [u8];

    fn next(&mut self) -> Option<Self::Item> {
        let slice = self.buf.get(self.index)?;
        self.index += 1;
        Some(slice)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.buf.len().saturating_sub(self.index);
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for VectoredBufIter<'_> {}

impl<'a> IntoIterator for &'a VectoredBuf {
    type Item = &'a [u8];
    type IntoIter = VectoredBufIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// A finished vectored socket send: its [`VectoredBuf`] back, and the total bytes sent or the
/// error.
#[derive(Debug)]
pub struct IoDoneVectored {
    pub buf: VectoredBuf,
    pub result: io::Result<usize>,
}

/// Cursor tracking progress through a [`VectoredBuf`] across short writes and `send_piece`
/// windows.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VectoredCursor {
    slice_idx: usize,
    byte_offset: usize,
}

impl VectoredCursor {
    /// Creates a cursor positioned at the start of a [`VectoredBuf`].
    pub const fn new() -> Self {
        Self {
            slice_idx: 0,
            byte_offset: 0,
        }
    }

    /// Returns the current slice index within the [`VectoredBuf`].
    pub const fn slice_idx(&self) -> usize {
        self.slice_idx
    }

    /// Returns the current byte offset within the slice at [`slice_idx`](Self::slice_idx).
    pub const fn byte_offset(&self) -> usize {
        self.byte_offset
    }

    /// Advances the cursor by up to `bytes` across `buf`, clamping at the end of `buf`, and
    /// returns the number of bytes actually advanced.
    pub fn advance(&mut self, buf: &VectoredBuf, mut bytes: usize) -> usize {
        let mut advanced = 0usize;
        while bytes > 0 && self.slice_idx < buf.len() {
            let slice_len = buf
                .get(self.slice_idx)
                .expect("slice_idx within buf.len()")
                .len();
            let avail = slice_len.saturating_sub(self.byte_offset);
            if bytes < avail {
                self.byte_offset += bytes;
                return advanced + bytes;
            }
            bytes -= avail;
            advanced += avail;
            self.slice_idx += 1;
            self.byte_offset = 0;
        }
        advanced
    }

    /// Visits consecutive byte slices starting at this cursor whose combined length does not
    /// exceed `window_limit` bytes, invoking `emit(slice)` for each non-empty slice.
    /// Returns the number of slices emitted.
    pub fn for_each_window_slice(
        &self,
        buf: &VectoredBuf,
        window_limit: usize,
        mut emit: impl FnMut(&[u8]),
    ) -> usize {
        let mut remaining = window_limit;
        let mut idx = self.slice_idx;
        let mut offset = self.byte_offset;
        let mut emitted = 0usize;
        while remaining > 0 && idx < buf.len() {
            let slice = buf.get(idx).expect("idx within buf.len()");
            let avail = slice.len().saturating_sub(offset);
            if avail > 0 {
                let take = avail.min(remaining);
                emit(&slice[offset..offset + take]);
                emitted += 1;
                remaining -= take;
            }
            idx += 1;
            offset = 0;
        }
        emitted
    }
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<OwnedSlice>();
    assert_send_sync::<VectoredBuf>();
    assert_send_sync::<IoDoneVectored>();
    assert_send_sync::<VectoredCursor>();
};

#[cfg(test)]
#[path = "../tests/unit/vectored.rs"]
mod tests;
