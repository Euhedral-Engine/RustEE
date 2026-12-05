//! Non-contiguous byte pieces ([`Piece`], [`PieceChain`]) and a bounded slab [`BufferPool`].
//!
//! `Piece` wraps [`bytes::Bytes`] for O(1) cloning and zero-copy sub-slicing without flattening
//! payloads into contiguous buffers. `PieceChain` stores up to two segments inline before spilling
//! to a `Vec<Piece>` and never stores empty segments. `BufferPool` recycles fixed-size `BytesMut`
//! slab blocks up to a caller-configured bound.

use std::iter::FusedIterator;
use std::mem::take;
use std::num::NonZeroUsize;
use std::ops::RangeBounds;

use bytes::{Bytes, BytesMut};
#[cfg(any(target_os = "linux", target_os = "android", windows))]
use euhedral_io::{IoMemory, MAX_IO_SLICES, OwnedSlice, VectoredBuf};

/// An immutable, O(1)-clonable byte slice backed by [`bytes::Bytes`].
///
/// Cloning and slicing share the underlying reference-counted storage and never copy payload bytes.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Piece(Bytes);

impl Piece {
    /// Wraps an existing [`Bytes`] buffer as a piece.
    #[inline]
    pub fn from_bytes(bytes: Bytes) -> Self {
        Self(bytes)
    }

    /// Wraps a `'static` byte slice with zero allocation.
    #[inline]
    pub const fn from_static(bytes: &'static [u8]) -> Self {
        Self(Bytes::from_static(bytes))
    }

    /// Borrows the piece's bytes as a slice.
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        self.0.as_ref()
    }

    /// Borrows the underlying [`Bytes`].
    #[inline]
    pub fn as_bytes(&self) -> &Bytes {
        &self.0
    }

    /// Returns the number of bytes in this piece.
    #[inline]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns `true` when this piece contains zero bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Returns a zero-copy sub-slice covering `range`.
    ///
    /// # Panics
    ///
    /// Panics if `range` is out of bounds for `0..self.len()`, matching [`Bytes::slice`].
    #[inline]
    pub fn slice(&self, range: impl RangeBounds<usize>) -> Self {
        Self(self.0.slice(range))
    }

    /// Splits the piece at `at`, returning `[0..at]` and leaving `[at..len]` in `self`.
    ///
    /// # Panics
    ///
    /// Panics if `at > self.len()`, matching [`Bytes::split_to`].
    #[inline]
    pub fn split_to(&mut self, at: usize) -> Self {
        Self(self.0.split_to(at))
    }

    /// Unwraps the underlying [`Bytes`].
    #[inline]
    pub fn into_bytes(self) -> Bytes {
        self.0
    }

    /// Wraps a caller-owned [`IoMemory`] region without copying payload bytes.
    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub fn from_owned_memory<M: IoMemory>(mem: M) -> Self {
        Self(OwnedSlice::from_io_memory(mem).into_bytes())
    }

    /// Converts this piece into an [`OwnedSlice`] for vectored `AsyncIo` submission with zero copy.
    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub fn into_owned_slice(self) -> OwnedSlice {
        OwnedSlice::from_bytes(self.0)
    }

    /// Clones a zero-copy [`OwnedSlice`] handle sharing this piece's backing storage.
    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub fn as_owned_slice(&self) -> OwnedSlice {
        OwnedSlice::from_bytes(self.0.clone())
    }
}

impl AsRef<[u8]> for Piece {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl From<Bytes> for Piece {
    #[inline]
    fn from(bytes: Bytes) -> Self {
        Self(bytes)
    }
}

impl From<&'static [u8]> for Piece {
    #[inline]
    fn from(bytes: &'static [u8]) -> Self {
        Self::from_static(bytes)
    }
}

impl From<Vec<u8>> for Piece {
    #[inline]
    fn from(bytes: Vec<u8>) -> Self {
        Self(Bytes::from(bytes))
    }
}

/// A non-contiguous sequence of non-empty [`Piece`] segments.
///
/// Up to two segments live inline with zero heap allocation; additional segments spill into an
/// overflow `Vec`. Empty (0-byte) pieces are ignored on insertion so empty pieces never produce
/// zero-length chunks on the wire.
///
/// Structural invariants maintained by every operation:
/// - `inline_len <= 2`.
/// - Unused inline slots (`inline[inline_len..]`) are empty.
/// - Every stored segment has `len() > 0`.
/// - `overflow.is_empty()` whenever total segment count is `<= 2`.
/// - `total_bytes` equals the exact sum of stored segment lengths.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PieceChain {
    inline: [Piece; 2],
    inline_len: u8,
    overflow: Vec<Piece>,
    total_bytes: usize,
}

impl PieceChain {
    /// Creates an empty chain with zero segments and zero bytes.
    #[inline]
    pub const fn empty() -> Self {
        Self {
            inline: [Piece::from_static(b""), Piece::from_static(b"")],
            inline_len: 0,
            overflow: Vec::new(),
            total_bytes: 0,
        }
    }

    /// Creates a chain containing a single piece, or an empty chain if `piece` is empty.
    #[inline]
    pub fn single(piece: Piece) -> Self {
        if piece.is_empty() {
            return Self::empty();
        }
        let len = piece.len();
        Self {
            inline: [piece, Piece::default()],
            inline_len: 1,
            overflow: Vec::new(),
            total_bytes: len,
        }
    }

    /// Appends `piece` to the back of the chain. Empty pieces are ignored.
    ///
    /// # Panics
    ///
    /// Panics if the total byte length overflows `usize`.
    #[inline]
    pub fn push(&mut self, piece: Piece) {
        if piece.is_empty() {
            return;
        }
        let len = piece.len();
        self.total_bytes = self
            .total_bytes
            .checked_add(len)
            .expect("PieceChain total byte length overflow");
        if self.inline_len < 2 {
            let idx = self.inline_len as usize;
            self.inline[idx] = piece;
            self.inline_len += 1;
        } else {
            self.overflow.push(piece);
        }
    }

    /// Appends all segments of `other` in order, consuming `other`.
    #[inline]
    pub fn push_chain(&mut self, mut other: PieceChain) {
        if other.is_empty() {
            return;
        }
        let other_inline = other.inline_len as usize;
        for slot in &mut other.inline[..other_inline] {
            self.push(take(slot));
        }
        for piece in other.overflow.drain(..) {
            self.push(piece);
        }
        other.inline_len = 0;
        other.total_bytes = 0;
    }

    /// Returns the total number of bytes across all segments.
    #[inline]
    pub const fn len_bytes(&self) -> usize {
        self.total_bytes
    }

    /// Returns `true` when the chain contains zero bytes (and zero segments).
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.total_bytes == 0
    }

    /// Returns the number of non-empty segments in the chain.
    #[inline]
    pub fn segment_count(&self) -> usize {
        self.inline_len as usize + self.overflow.len()
    }

    /// Iterates over all stored segments in order.
    #[inline]
    pub fn iter(&self) -> PieceChainIter<'_> {
        PieceChainIter {
            inline: &self.inline[..self.inline_len as usize],
            overflow: &self.overflow,
            index: 0,
        }
    }

    /// Drops all segments while preserving the overflow `Vec` allocation for reuse.
    #[inline]
    pub fn clear(&mut self) {
        self.inline[0] = Piece::default();
        self.inline[1] = Piece::default();
        self.inline_len = 0;
        self.overflow.clear();
        self.total_bytes = 0;
    }

    /// Consumes up to `consumed_bytes` from the front of the chain in place.
    ///
    /// A `consumed_bytes` of `0` is a no-op. If `consumed_bytes >= self.len_bytes()`, the chain
    /// becomes empty.
    #[inline]
    pub fn advance(&mut self, mut consumed_bytes: usize) {
        if consumed_bytes == 0 || self.total_bytes == 0 {
            return;
        }
        if consumed_bytes >= self.total_bytes {
            self.clear();
            return;
        }
        self.total_bytes -= consumed_bytes;

        let mut inline_consumed = 0usize;
        let inline_len = self.inline_len as usize;
        for slot in &mut self.inline[..inline_len] {
            let seg_len = slot.len();
            if consumed_bytes >= seg_len {
                consumed_bytes -= seg_len;
                *slot = Piece::default();
                inline_consumed += 1;
            } else {
                if consumed_bytes > 0 {
                    let _ = slot.split_to(consumed_bytes);
                    consumed_bytes = 0;
                }
                break;
            }
        }

        if consumed_bytes > 0 {
            let mut ov_consumed = 0usize;
            for slot in &mut self.overflow {
                let seg_len = slot.len();
                if consumed_bytes >= seg_len {
                    consumed_bytes -= seg_len;
                    ov_consumed += 1;
                } else {
                    if consumed_bytes > 0 {
                        let _ = slot.split_to(consumed_bytes);
                    }
                    break;
                }
            }
            self.refill_from_overflow(ov_consumed);
        } else {
            self.compact_after_inline_consume(inline_consumed);
        }
    }

    /// Splits up to `max_bytes` from the front of the chain into a new [`PieceChain`].
    ///
    /// A `max_bytes` of `0` returns an empty chain without modifying `self`. If
    /// `max_bytes >= self.len_bytes()`, moves the entire chain out in O(1).
    #[inline]
    pub fn take_prefix(&mut self, mut max_bytes: usize) -> PieceChain {
        if max_bytes == 0 || self.total_bytes == 0 {
            return PieceChain::empty();
        }
        if max_bytes >= self.total_bytes {
            return take(self);
        }

        let mut out = PieceChain::empty();
        self.total_bytes -= max_bytes;

        let mut inline_consumed = 0usize;
        let inline_len = self.inline_len as usize;
        for slot in &mut self.inline[..inline_len] {
            let seg_len = slot.len();
            if max_bytes >= seg_len {
                max_bytes -= seg_len;
                out.push(take(slot));
                inline_consumed += 1;
            } else {
                if max_bytes > 0 {
                    out.push(slot.split_to(max_bytes));
                    max_bytes = 0;
                }
                break;
            }
        }

        if max_bytes > 0 {
            let mut ov_consumed = 0usize;
            for slot in &mut self.overflow {
                let seg_len = slot.len();
                if max_bytes >= seg_len {
                    max_bytes -= seg_len;
                    out.push(take(slot));
                    ov_consumed += 1;
                } else {
                    if max_bytes > 0 {
                        out.push(slot.split_to(max_bytes));
                    }
                    break;
                }
            }
            self.refill_from_overflow(ov_consumed);
        } else {
            self.compact_after_inline_consume(inline_consumed);
        }

        out
    }

    /// Moves up to `max_bytes` (and at most the remaining [`MAX_IO_SLICES`] slots in `out`) from
    /// the front of this chain into `out` without copying payload bytes, returning the number of
    /// bytes moved.
    ///
    /// A `max_bytes` of `0`, an empty chain, or a full `out` (`out.len() >= MAX_IO_SLICES`) is a
    /// no-op returning `0`. When `max_bytes` ends inside a segment, that segment is split via
    /// [`Piece::split_to`] and its unread suffix remains at the front of `self`.
    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[inline]
    pub fn drain_into_vectored(&mut self, out: &mut VectoredBuf, max_bytes: usize) -> usize {
        let slots_left = MAX_IO_SLICES.saturating_sub(out.len());
        if max_bytes == 0 || self.total_bytes == 0 || slots_left == 0 {
            return 0;
        }
        let mut budget = max_bytes;
        let mut out_total = out.total_bytes();
        let mut drain_bytes = 0usize;
        for piece in self.iter().take(slots_left) {
            let take_len = piece.len().min(budget);
            let Some(next_out_total) = out_total.checked_add(take_len) else {
                break;
            };
            out_total = next_out_total;
            drain_bytes += take_len;
            budget -= take_len;
            if budget == 0 {
                break;
            }
        }
        if drain_bytes == 0 {
            return 0;
        }
        let mut prefix = self.take_prefix(drain_bytes);
        let inline_len = prefix.inline_len as usize;
        for slot in &mut prefix.inline[..inline_len] {
            let piece = take(slot);
            let _ = out.push(piece.into_owned_slice());
        }
        for piece in prefix.overflow.drain(..) {
            let _ = out.push(piece.into_owned_slice());
        }
        prefix.inline_len = 0;
        prefix.total_bytes = 0;
        drain_bytes
    }

    /// Compacts `inline` and shifts from `overflow` after consuming `inline_consumed` inline slots.
    fn compact_after_inline_consume(&mut self, inline_consumed: usize) {
        match inline_consumed {
            0 => {}
            1 => {
                debug_assert!(self.inline_len == 2);
                self.inline[0] = take(&mut self.inline[1]);
                if !self.overflow.is_empty() {
                    self.inline[1] = self.overflow.remove(0);
                    self.inline_len = 2;
                } else {
                    self.inline_len = 1;
                }
            }
            2 => self.refill_from_overflow(0),
            _ => unreachable!("inline_consumed cannot exceed 2"),
        }
    }

    /// Moves up to 2 remaining segments starting at `self.overflow[ov_consumed..]` into `inline`
    /// and drains consumed + promoted entries from `overflow` in a single pass.
    fn refill_from_overflow(&mut self, ov_consumed: usize) {
        let remaining = self.overflow.len() - ov_consumed;
        let move_count = remaining.min(2);
        for k in 0..move_count {
            self.inline[k] = take(&mut self.overflow[ov_consumed + k]);
        }
        for slot in &mut self.inline[move_count..] {
            *slot = Piece::default();
        }
        self.inline_len = move_count as u8;
        self.overflow.drain(0..ov_consumed + move_count);
    }
}

/// Iterator over the non-empty [`Piece`] segments in a [`PieceChain`].
#[derive(Clone, Debug)]
pub struct PieceChainIter<'a> {
    inline: &'a [Piece],
    overflow: &'a [Piece],
    index: usize,
}

impl<'a> Iterator for PieceChainIter<'a> {
    type Item = &'a Piece;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let inline_len = self.inline.len();
        if self.index < inline_len {
            let item = &self.inline[self.index];
            self.index += 1;
            return Some(item);
        }
        let ov_idx = self.index - inline_len;
        if ov_idx < self.overflow.len() {
            let item = &self.overflow[ov_idx];
            self.index += 1;
            return Some(item);
        }
        None
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = (self.inline.len() + self.overflow.len()).saturating_sub(self.index);
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for PieceChainIter<'_> {}

impl FusedIterator for PieceChainIter<'_> {}

/// A bounded, owner-local free-list pool of fixed-size [`BytesMut`] slab blocks.
///
/// Receive loops check out a block, read bytes into its spare capacity, carve immutable [`Piece`]
/// prefixes with [`BufferPool::carve_piece`] while retaining remaining tail capacity, and return
/// depleted or finished blocks via [`BufferPool::recycle`]. When all carved pieces from a block
/// have been dropped, `try_reclaim` recovers the original slab capacity without allocating.
#[derive(Debug)]
pub struct BufferPool {
    chunk_size: NonZeroUsize,
    max_pooled: usize,
    free: Vec<BytesMut>,
}

impl BufferPool {
    /// Creates a bounded buffer pool with caller-configured `chunk_size` and `max_pooled` cap.
    ///
    /// Setting `max_pooled == 0` disables caching so every recycled block is dropped immediately.
    pub fn new(chunk_size: NonZeroUsize, max_pooled: usize) -> Self {
        Self {
            chunk_size,
            max_pooled,
            free: Vec::with_capacity(max_pooled),
        }
    }

    /// Returns the configured slab block size in bytes.
    #[inline]
    pub const fn chunk_size(&self) -> NonZeroUsize {
        self.chunk_size
    }

    /// Returns the maximum number of blocks retained in the pool.
    #[inline]
    pub const fn max_pooled(&self) -> usize {
        self.max_pooled
    }

    /// Returns the number of blocks currently idle in the pool.
    #[inline]
    pub fn pooled_len(&self) -> usize {
        self.free.len()
    }

    /// Checks out an empty [`BytesMut`] with capacity at least `chunk_size`, reusing a pooled
    /// block when available or allocating a new block when the pool is empty.
    #[inline]
    pub fn checkout(&mut self) -> BytesMut {
        while let Some(mut buf) = self.free.pop() {
            buf.clear();
            let _ = buf.try_reclaim(self.chunk_size.get());
            if buf.capacity() >= self.chunk_size.get() {
                return buf;
            }
        }
        BytesMut::with_capacity(self.chunk_size.get())
    }

    /// Clears `buf` and returns it to the pool if under `max_pooled` and its capacity is at least
    /// `chunk_size` (after attempting zero-allocation reclamation). Excess or undersized blocks
    /// are dropped.
    #[inline]
    pub fn recycle(&mut self, mut buf: BytesMut) {
        if self.free.len() >= self.max_pooled {
            return;
        }
        buf.clear();
        let _ = buf.try_reclaim(self.chunk_size.get());
        if buf.capacity() >= self.chunk_size.get() {
            self.free.push(buf);
        }
    }

    /// Freezes the filled prefix `buf[..len]` into an immutable [`Piece`] while leaving `buf[len..]`
    /// and any remaining tail capacity in `buf` for subsequent reads.
    ///
    /// # Panics
    ///
    /// Panics if `len > buf.len()`.
    #[inline]
    pub fn carve_piece(buf: &mut BytesMut, len: usize) -> Piece {
        if len == 0 {
            return Piece::default();
        }
        assert!(
            len <= buf.len(),
            "carve_piece len {len} exceeds buffer length {}",
            buf.len()
        );
        Piece::from_bytes(buf.split_to(len).freeze())
    }
}

#[cfg(test)]
#[path = "../tests/unit/piece.rs"]
mod tests;
