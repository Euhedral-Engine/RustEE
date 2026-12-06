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
