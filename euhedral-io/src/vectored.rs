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
pub(crate) struct VectoredCursor {
    pub(crate) slice_idx: usize,
    pub(crate) byte_offset: usize,
}

impl VectoredCursor {
    /// Advances the cursor by `bytes` moved across `buf`.
    ///
    /// Caller guarantees `bytes` does not exceed the remaining unread bytes in `buf`.
    pub(crate) fn advance(&mut self, buf: &VectoredBuf, mut bytes: usize) {
        while bytes > 0 && self.slice_idx < buf.len() {
            let slice_len = buf
                .get(self.slice_idx)
                .expect("slice_idx within buf.len()")
                .len();
            let avail = slice_len - self.byte_offset;
            if bytes < avail {
                self.byte_offset += bytes;
                return;
            }
            bytes -= avail;
            self.slice_idx += 1;
            self.byte_offset = 0;
        }
        debug_assert_eq!(bytes, 0, "advanced cursor past end of VectoredBuf");
    }

    /// Visits consecutive `(ptr, len)` segments starting at this cursor whose combined length does
    /// not exceed `window_limit` bytes, invoking `emit(ptr, len)` for each non-empty segment.
    /// Returns the number of segments emitted.
    pub(crate) fn for_each_window_segment(
        &self,
        buf: &VectoredBuf,
        window_limit: usize,
        mut emit: impl FnMut(*const u8, usize),
    ) -> usize {
        let mut remaining = window_limit;
        let mut idx = self.slice_idx;
        let mut offset = self.byte_offset;
        let mut emitted = 0usize;
        while remaining > 0 && idx < buf.len() {
            let slice = buf.get(idx).expect("idx within buf.len()");
            let avail = slice.len() - offset;
            if avail > 0 {
                let take = avail.min(remaining);
                // SAFETY: `offset < slice.len()` and `offset + take <= slice.len()`.
                let ptr = unsafe { slice.as_ptr().add(offset) };
                emit(ptr, take);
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
};

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use bytes::Bytes;

    use super::{INLINE_IO_SLICES, MAX_IO_SLICES, OwnedSlice, VectoredBuf, VectoredCursor};
    use crate::IoMemory;

    struct TrackedMemory {
        data: Vec<u8>,
        drops: Arc<AtomicUsize>,
    }

    impl Drop for TrackedMemory {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
        }
    }

    // SAFETY: `Vec<u8>` owns a stable heap allocation that does not move or retag uniquely when
    // `TrackedMemory` moves; `len()` is constant after construction.
    unsafe impl IoMemory for TrackedMemory {
        fn as_mut_ptr(&mut self) -> *mut u8 {
            self.data.as_mut_ptr()
        }

        fn len(&self) -> usize {
            self.data.len()
        }
    }

    #[test]
    fn owned_slice_from_bytes_round_trips() {
        let original = Bytes::from_static(b"hello world");
        let slice = OwnedSlice::from_bytes(original.clone());
        assert_eq!(slice.as_slice(), b"hello world");
        assert_eq!(slice.len(), 11);
        assert!(!slice.is_empty());
        assert_eq!(slice.into_bytes(), original);
    }

    #[test]
    fn owned_slice_from_io_memory_reads_back_and_drops_on_last_clone() {
        let drops = Arc::new(AtomicUsize::new(0));
        let mem = TrackedMemory {
            data: b"zero-copy region".to_vec(),
            drops: drops.clone(),
        };
        let expected_ptr = mem.data.as_ptr();

        let slice = OwnedSlice::from_io_memory(mem);
        assert_eq!(slice.as_slice(), b"zero-copy region");
        assert_eq!(slice.as_slice().as_ptr(), expected_ptr);
        assert_eq!(drops.load(Ordering::Relaxed), 0);

        let cloned = slice.clone();
        drop(slice);
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        assert_eq!(cloned.as_slice(), b"zero-copy region");

        drop(cloned);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn owned_slice_from_empty_io_memory_retains_owner_until_drop() {
        let drops = Arc::new(AtomicUsize::new(0));
        let mem = TrackedMemory {
            data: Vec::new(),
            drops: drops.clone(),
        };
        let slice = OwnedSlice::from_io_memory(mem);
        assert!(slice.is_empty());
        assert_eq!(slice.len(), 0);
        assert_eq!(slice.as_slice(), b"");
        assert_eq!(drops.load(Ordering::Relaxed), 0);
        drop(slice);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn vectored_buf_inline_capacity_stores_and_iterates_without_overflow() {
        let mut buf = VectoredBuf::new();
        assert!(buf.is_empty());
        assert_eq!(buf.len(), 0);
        assert_eq!(buf.total_bytes(), 0);
        assert_eq!(buf.get(0), None);

        for i in 0..INLINE_IO_SLICES {
            let payload = vec![i as u8; i + 1];
            buf.push(OwnedSlice::from_bytes(Bytes::from(payload)))
                .unwrap();
        }
        assert_eq!(buf.len(), INLINE_IO_SLICES);
        assert!(buf.overflow.is_empty());
        assert_eq!(buf.overflow.capacity(), 0);
        let expected_total: usize = (1..=INLINE_IO_SLICES).sum();
        assert_eq!(buf.total_bytes(), expected_total);

        let collected: Vec<&[u8]> = buf.iter().collect();
        assert_eq!(collected.len(), INLINE_IO_SLICES);
        for (i, slice) in collected.iter().enumerate() {
            assert_eq!(*slice, vec![i as u8; i + 1].as_slice());
            assert_eq!(buf.get(i), Some(*slice));
        }
        assert_eq!(buf.get(INLINE_IO_SLICES), None);
    }

    #[test]
    fn vectored_buf_spills_past_inline_and_refuses_above_max_leaving_slice_untouched() {
        let mut buf = VectoredBuf::new();
        for i in 0..MAX_IO_SLICES {
            let slice = OwnedSlice::from_bytes(Bytes::from(vec![i as u8; 2]));
            assert!(buf.push(slice).is_ok());
        }
        assert_eq!(buf.len(), MAX_IO_SLICES);
        assert_eq!(buf.total_bytes(), MAX_IO_SLICES * 2);
        assert_eq!(buf.overflow.len(), MAX_IO_SLICES - INLINE_IO_SLICES);

        // 65th slice is refused and returned untouched.
        let extra = OwnedSlice::from_bytes(Bytes::from_static(b"overflow-slice"));
        let refused = buf.push(extra).expect_err("65th slice must be refused");
        assert_eq!(refused.as_slice(), b"overflow-slice");
        assert_eq!(buf.len(), MAX_IO_SLICES);
        assert_eq!(buf.total_bytes(), MAX_IO_SLICES * 2);

        // Order is preserved across inline and overflow slices.
        for (i, slice) in buf.iter().enumerate() {
            assert_eq!(slice, [i as u8, i as u8].as_slice());
        }
    }

    #[test]
    fn vectored_buf_skips_empty_slices_without_consuming_capacity() {
        let mut buf = VectoredBuf::new();
        for _ in 0..100 {
            assert!(buf.push(OwnedSlice::from_bytes(Bytes::new())).is_ok());
        }
        assert!(buf.is_empty());
        assert_eq!(buf.len(), 0);
        assert_eq!(buf.total_bytes(), 0);

        for i in 0..MAX_IO_SLICES {
            assert!(buf.push(OwnedSlice::from_bytes(Bytes::new())).is_ok());
            assert!(
                buf.push(OwnedSlice::from_bytes(Bytes::from(vec![i as u8])))
                    .is_ok()
            );
        }
        assert_eq!(buf.len(), MAX_IO_SLICES);
        assert_eq!(buf.total_bytes(), MAX_IO_SLICES);
        // Pushing an empty slice at MAX_IO_SLICES is still a no-op returning Ok(()).
        assert!(buf.push(OwnedSlice::from_bytes(Bytes::new())).is_ok());
    }

    #[test]
    fn vectored_buf_clear_and_drop_release_all_owners() {
        let drops = Arc::new(AtomicUsize::new(0));
        let mut buf = VectoredBuf::new();
        for i in 0..(INLINE_IO_SLICES + 4) {
            let mem = TrackedMemory {
                data: vec![i as u8; 4],
                drops: drops.clone(),
            };
            buf.push(OwnedSlice::from_io_memory(mem)).unwrap();
        }
        assert_eq!(drops.load(Ordering::Relaxed), 0);

        buf.clear();
        assert!(buf.is_empty());
        assert_eq!(buf.total_bytes(), 0);
        assert_eq!(drops.load(Ordering::Relaxed), INLINE_IO_SLICES + 4);

        // Reuse after clear and verify Drop releases the new owners too.
        for i in 0..3 {
            let mem = TrackedMemory {
                data: vec![i as u8; 8],
                drops: drops.clone(),
            };
            buf.push(OwnedSlice::from_io_memory(mem)).unwrap();
        }
        drop(buf);
        assert_eq!(drops.load(Ordering::Relaxed), INLINE_IO_SLICES + 7);
    }

    #[test]
    fn vectored_cursor_advances_across_boundaries_and_clamps_windows() {
        let mut buf = VectoredBuf::new();
        buf.push(OwnedSlice::from_bytes(Bytes::from_static(b"0123456789")))
            .unwrap(); // 10
        buf.push(OwnedSlice::from_bytes(Bytes::from_static(
            b"abcdefghijklmnopqrst",
        )))
        .unwrap(); // 20
        buf.push(OwnedSlice::from_bytes(Bytes::from_static(b"XYZ")))
            .unwrap(); // 3

        let mut cursor = VectoredCursor::default();
        let mut out = Vec::new();
        let collect_window = |cursor: &VectoredCursor, limit: usize| -> Vec<Vec<u8>> {
            let mut segs = Vec::new();
            let n = cursor.for_each_window_segment(&buf, limit, |ptr, len| {
                // SAFETY: pointers come from live `buf` slices for `len` bytes.
                let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
                segs.push(bytes.to_vec());
            });
            assert_eq!(n, segs.len());
            segs
        };

        // Window 1: limit 15 -> 10 from slice 0 + 5 from slice 1.
        let w1 = collect_window(&cursor, 15);
        assert_eq!(w1, vec![b"0123456789".to_vec(), b"abcde".to_vec()]);
        // Short write of 12 bytes (crosses slice 0 into slice 1 offset 2).
        cursor.advance(&buf, 12);
        out.extend_from_slice(b"0123456789ab");
        assert_eq!(cursor.slice_idx, 1);
        assert_eq!(cursor.byte_offset, 2);

        // Window 2: limit 15 -> 15 from slice 1 starting at 'c'.
        let w2 = collect_window(&cursor, 15);
        assert_eq!(w2, vec![b"cdefghijklmnopq".to_vec()]);
        cursor.advance(&buf, 15);
        out.extend_from_slice(&w2[0]);
        assert_eq!(cursor.slice_idx, 1);
        assert_eq!(cursor.byte_offset, 17);

        // Window 3: limit 15 -> remaining 3 from slice 1 + 3 from slice 2.
        let w3 = collect_window(&cursor, 15);
        assert_eq!(w3, vec![b"rst".to_vec(), b"XYZ".to_vec()]);
        cursor.advance(&buf, 6);
        out.extend_from_slice(&w3[0]);
        out.extend_from_slice(&w3[1]);
        assert_eq!(cursor.slice_idx, 3);
        assert_eq!(cursor.byte_offset, 0);
        assert_eq!(out, b"0123456789abcdefghijklmnopqrstXYZ");
    }
}
