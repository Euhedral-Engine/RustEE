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
mod tests {
    use std::num::NonZeroUsize;

    use bytes::{BufMut, Bytes, BytesMut};

    use super::{BufferPool, Piece, PieceChain};

    fn collect_bytes(chain: &PieceChain) -> Vec<u8> {
        let mut out = Vec::with_capacity(chain.len_bytes());
        for piece in chain.iter() {
            out.extend_from_slice(piece.as_slice());
        }
        out
    }

    fn assert_invariants(chain: &PieceChain) {
        assert!(chain.inline_len <= 2, "inline_len must never exceed 2");
        if chain.segment_count() <= 2 {
            assert!(
                chain.overflow.is_empty(),
                "overflow must be empty whenever segment_count <= 2"
            );
        } else {
            assert_eq!(chain.inline_len, 2, "inline must be full when overflow > 0");
        }
        for slot in &chain.inline[chain.inline_len as usize..] {
            assert!(slot.is_empty(), "unused inline slots must be empty");
        }
        let mut sum = 0usize;
        for piece in chain.iter() {
            assert!(!piece.is_empty(), "stored pieces must never be empty");
            sum += piece.len();
        }
        assert_eq!(sum, chain.len_bytes());
        assert_eq!(chain.iter().len(), chain.segment_count());
    }

    #[test]
    fn piece_zero_copy_slice_and_split_to() {
        let base = Piece::from(Bytes::from_static(b"hello world"));
        let mut copy = base.clone();
        assert_eq!(copy.as_ptr_addr(), base.as_ptr_addr());

        let sub = base.slice(6..11);
        assert_eq!(sub.as_slice(), b"world");

        let head = copy.split_to(5);
        assert_eq!(head.as_slice(), b"hello");
        assert_eq!(copy.as_slice(), b" world");
        assert_eq!(head.into_bytes(), Bytes::from_static(b"hello"));
    }

    impl Piece {
        fn as_ptr_addr(&self) -> usize {
            self.as_slice().as_ptr().addr()
        }
    }

    #[test]
    fn piece_chain_ignores_empty_pieces_and_tracks_inline_vs_overflow() {
        let mut chain = PieceChain::empty();
        assert!(chain.is_empty());
        assert_eq!(chain.segment_count(), 0);
        assert_invariants(&chain);

        chain.push(Piece::default());
        chain.push(Piece::from_static(b""));
        assert!(chain.is_empty());
        assert_eq!(chain.segment_count(), 0);
        assert_invariants(&chain);

        let single_empty = PieceChain::single(Piece::default());
        assert!(single_empty.is_empty());
        assert_invariants(&single_empty);

        chain.push(Piece::from_static(b"aa"));
        chain.push(Piece::from_static(b""));
        chain.push(Piece::from_static(b"bbb"));
        assert_eq!(chain.segment_count(), 2);
        assert_eq!(chain.len_bytes(), 5);
        assert!(chain.overflow.is_empty());
        assert_invariants(&chain);

        chain.push(Piece::from_static(b"cccc"));
        chain.push(Piece::from_static(b"ddddd"));
        assert_eq!(chain.segment_count(), 4);
        assert_eq!(chain.len_bytes(), 14);
        assert_eq!(chain.overflow.len(), 2);
        assert_eq!(collect_bytes(&chain), b"aabbbccccddddd");
        assert_invariants(&chain);
    }

    #[test]
    fn piece_chain_push_chain_preserves_order_and_invariants() {
        let mut a = PieceChain::single(Piece::from_static(b"12"));
        let mut b = PieceChain::empty();
        b.push(Piece::from_static(b"345"));
        b.push(Piece::from_static(b"6"));
        b.push(Piece::from_static(b"789"));

        a.push_chain(b);
        assert_eq!(a.segment_count(), 4);
        assert_eq!(collect_bytes(&a), b"123456789");
        assert_invariants(&a);
    }

    #[test]
    fn piece_chain_advance_across_every_split_preserves_invariants() {
        let segments: &[&'static [u8]] = &[b"ab", b"cde", b"f", b"ghij", b"klm"];
        let full = b"abcdefghijklm";

        for step in 0..=full.len() + 2 {
            let mut chain = PieceChain::empty();
            for &seg in segments {
                chain.push(Piece::from_static(seg));
            }
            chain.advance(step);
            assert_invariants(&chain);
            let expected = if step >= full.len() {
                &b""[..]
            } else {
                &full[step..]
            };
            assert_eq!(collect_bytes(&chain), expected, "step={step}");
        }

        // Incremental 1-byte advances from start to finish.
        let mut chain = PieceChain::empty();
        for &seg in segments {
            chain.push(Piece::from_static(seg));
        }
        for offset in 1..=full.len() {
            chain.advance(1);
            assert_invariants(&chain);
            assert_eq!(collect_bytes(&chain), &full[offset..]);
        }
        assert!(chain.is_empty());
    }

    #[test]
    fn piece_chain_take_prefix_across_every_split_preserves_invariants() {
        let segments: &[&'static [u8]] = &[b"ab", b"cde", b"f", b"ghij", b"klm"];
        let full = b"abcdefghijklm";

        for take_len in 0..=full.len() + 2 {
            let mut chain = PieceChain::empty();
            for &seg in segments {
                chain.push(Piece::from_static(seg));
            }
            let prefix = chain.take_prefix(take_len);
            assert_invariants(&prefix);
            assert_invariants(&chain);
            let cut = take_len.min(full.len());
            assert_eq!(collect_bytes(&prefix), &full[..cut], "take_len={take_len}");
            assert_eq!(collect_bytes(&chain), &full[cut..], "take_len={take_len}");
        }
    }

    #[test]
    fn piece_chain_clear_preserves_overflow_capacity() {
        let mut chain = PieceChain::empty();
        for _ in 0..6 {
            chain.push(Piece::from_static(b"x"));
        }
        let cap_before = chain.overflow.capacity();
        assert!(cap_before >= 4);
        chain.clear();
        assert!(chain.is_empty());
        assert_eq!(chain.overflow.capacity(), cap_before);
        assert_invariants(&chain);
    }

    #[test]
    fn buffer_pool_checkout_carve_reclaim_and_cap() {
        let chunk_size = NonZeroUsize::new(64).expect("non-zero");
        let mut pool = BufferPool::new(chunk_size, 2);
        assert_eq!(pool.chunk_size(), chunk_size);
        assert_eq!(pool.max_pooled(), 2);
        assert_eq!(pool.pooled_len(), 0);

        let mut buf = pool.checkout();
        assert!(buf.capacity() >= 64);
        buf.put_slice(b"hello world");

        let p1 = BufferPool::carve_piece(&mut buf, 5);
        assert_eq!(p1.as_slice(), b"hello");
        assert_eq!(buf.as_ref(), b" world");

        let p2 = BufferPool::carve_piece(&mut buf, 6);
        assert_eq!(p2.as_slice(), b" world");
        assert!(buf.is_empty());

        // Drop carved pieces so the slab refcount returns to 1 and try_reclaim recovers capacity.
        drop(p1);
        drop(p2);
        BufferPool::recycle(&mut pool, buf);
        assert_eq!(pool.pooled_len(), 1);

        // Recycling past max_pooled drops excess blocks.
        BufferPool::recycle(&mut pool, BytesMut::with_capacity(64));
        BufferPool::recycle(&mut pool, BytesMut::with_capacity(64));
        assert_eq!(pool.pooled_len(), 2);

        // Undersized blocks are dropped instead of polluting the pool.
        let _ = pool.checkout();
        assert_eq!(pool.pooled_len(), 1);
        BufferPool::recycle(&mut pool, BytesMut::with_capacity(16));
        assert_eq!(pool.pooled_len(), 1);
    }

    #[test]
    fn buffer_pool_zero_cap_drops_all_recycled_blocks() {
        let mut pool = BufferPool::new(NonZeroUsize::new(32).expect("non-zero"), 0);
        let buf = pool.checkout();
        assert!(buf.capacity() >= 32);
        BufferPool::recycle(&mut pool, buf);
        assert_eq!(pool.pooled_len(), 0);
    }

    #[cfg(any(target_os = "linux", target_os = "android", windows))]
    #[test]
    fn piece_from_owned_memory_and_drain_into_vectored_are_zero_copy() {
        use euhedral_io::{MAX_IO_SLICES, VectoredBuf};

        let raw = b"zero-copy-io-memory-payload".to_vec();
        let raw_addr = raw.as_ptr().addr();
        let piece = Piece::from_owned_memory(raw);
        assert_eq!(piece.as_slice(), b"zero-copy-io-memory-payload");
        assert_eq!(piece.as_slice().as_ptr().addr(), raw_addr);

        let owned = piece.as_owned_slice();
        assert_eq!(owned.as_slice().as_ptr().addr(), raw_addr);

        // Partial drain splitting inside a segment.
        let mut chain = PieceChain::empty();
        chain.push(piece);
        chain.push(Piece::from_static(b"-tail"));

        let mut vbuf = VectoredBuf::new();
        assert_eq!(chain.drain_into_vectored(&mut vbuf, 0), 0);
        assert!(vbuf.is_empty());

        let moved = chain.drain_into_vectored(&mut vbuf, 9);
        assert_eq!(moved, 9);
        assert_eq!(vbuf.len(), 1);
        assert_eq!(vbuf.get(0), Some(&b"zero-copy"[..]));
        assert_eq!(vbuf.get(0).unwrap().as_ptr().addr(), raw_addr);
        assert_eq!(collect_bytes(&chain), b"-io-memory-payload-tail");
        assert_invariants(&chain);

        // Drain the rest into the same VectoredBuf.
        let moved2 = chain.drain_into_vectored(&mut vbuf, 1024);
        assert_eq!(moved2, b"-io-memory-payload-tail".len());
        assert!(chain.is_empty());
        assert_eq!(vbuf.len(), 3);
        assert_eq!(
            vbuf.total_bytes(),
            b"zero-copy-io-memory-payload-tail".len()
        );
        assert_invariants(&chain);

        // Empty chain drain is a no-op.
        assert_eq!(chain.drain_into_vectored(&mut vbuf, 64), 0);

        // MAX_IO_SLICES cap stops cleanly and leaves remaining segments in chain.
        let mut big = PieceChain::empty();
        for _ in 0..(MAX_IO_SLICES + 10) {
            big.push(Piece::from_static(b"ab"));
        }
        let mut capped = VectoredBuf::new();
        let drained = big.drain_into_vectored(&mut capped, usize::MAX);
        assert_eq!(capped.len(), MAX_IO_SLICES);
        assert_eq!(drained, MAX_IO_SLICES * 2);
        assert_eq!(big.segment_count(), 10);
        assert_eq!(big.len_bytes(), 20);
        assert_invariants(&big);
        // Full VectoredBuf drains 0.
        assert_eq!(big.drain_into_vectored(&mut capped, 100), 0);
    }
}
