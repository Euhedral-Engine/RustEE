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
