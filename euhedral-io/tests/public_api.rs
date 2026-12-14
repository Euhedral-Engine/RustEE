//! Public-API integration tests for `euhedral-io` submodules, cursor, zeroizers, path validators,
//! and operation metadata helpers.
#![cfg(all(
    feature = "async-io",
    any(target_os = "linux", target_os = "android", windows)
))]

use std::io;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use bytes::Bytes;
use euhedral_io::ktls::{
    KtlsCipherInfo, TLS_CMSG_BYTES, TLS_CMSG_WORDS, TlsRecordType, zeroize_bytes, zeroize_value,
};
use euhedral_io::udp::{EcnCodepoint, UDP_CMSG_BYTES, UDP_CMSG_WORDS};
use euhedral_io::vectored::{
    INLINE_IO_SLICES, MAX_IO_SLICES, OwnedSlice, VectoredBuf, VectoredCursor,
};
use euhedral_io::{AsyncIo, AsyncIoOptions, OpId, check_path, path_has_nul};

#[test]
fn cmsg_and_vectored_constants_are_accessible() {
    const {
        assert!(TLS_CMSG_WORDS == 8);
        assert!(TLS_CMSG_BYTES == TLS_CMSG_WORDS * size_of::<u64>());
        assert!(UDP_CMSG_WORDS == 32);
        assert!(UDP_CMSG_BYTES == UDP_CMSG_WORDS * size_of::<u64>());
        assert!(INLINE_IO_SLICES == 8);
        assert!(MAX_IO_SLICES == 64);
    }
    assert_eq!(TlsRecordType::APPLICATION_DATA.0, 23);
    assert_eq!(EcnCodepoint::Ce.as_u8(), 0b11);
}

#[test]
fn ktls_zeroizers_scrub_bytes_and_pod_values() {
    let mut secret = [0xA5u8; 24];
    zeroize_bytes(&mut secret);
    assert_eq!(secret, [0u8; 24]);

    #[repr(C)]
    #[derive(Debug, PartialEq, Eq)]
    struct PodKey {
        a: u64,
        b: [u8; 16],
    }

    let mut pod = PodKey {
        a: 0xDEAD_BEEF_CAFE_BABE,
        b: [0x5Au8; 16],
    };
    // SAFETY: `PodKey` is a `#[repr(C)]` plain-old-data struct whose all-zero bit pattern is valid.
    unsafe { zeroize_value(&mut pod) };
    assert_eq!(pod, PodKey { a: 0, b: [0u8; 16] });

    let info = KtlsCipherInfo::tls13_aes128_gcm([1u8; 16], [2u8; 4], [3u8; 8], 4);
    assert_eq!(format!("{info:?}"), "KtlsCipherInfo([REDACTED])");
}

#[test]
fn vectored_cursor_advances_clamps_and_slices_across_boundaries() {
    let mut buf = VectoredBuf::new();
    buf.push(OwnedSlice::from_bytes(Bytes::from_static(b"hello")))
        .unwrap();
    buf.push(OwnedSlice::from_bytes(Bytes::from_static(b"-world-")))
        .unwrap();
    buf.push(OwnedSlice::from_bytes(Bytes::from_static(b"1234")))
        .unwrap();

    let mut cursor = VectoredCursor::new();
    assert_eq!(cursor, VectoredCursor::default());
    assert_eq!(cursor.slice_idx(), 0);
    assert_eq!(cursor.byte_offset(), 0);

    // Zero-limit window emits nothing.
    let mut visited = Vec::new();
    assert_eq!(
        cursor.for_each_window_slice(&buf, 0, |seg| visited.push(seg.to_vec())),
        0
    );
    assert!(visited.is_empty());

    // Multi-slice window across slices 0 and 1.
    let emitted = cursor.for_each_window_slice(&buf, 8, |seg| visited.push(seg.to_vec()));
    assert_eq!(emitted, 2);
    assert_eq!(visited, vec![b"hello".to_vec(), b"-wo".to_vec()]);

    // Advance by 0 is a no-op.
    assert_eq!(cursor.advance(&buf, 0), 0);
    assert_eq!(cursor.slice_idx(), 0);
    assert_eq!(cursor.byte_offset(), 0);

    // Advance into the middle of slice 1.
    assert_eq!(cursor.advance(&buf, 8), 8);
    assert_eq!(cursor.slice_idx(), 1);
    assert_eq!(cursor.byte_offset(), 3);

    // Window spanning remainder of slice 1 and slice 2.
    visited.clear();
    let emitted = cursor.for_each_window_slice(&buf, 100, |seg| visited.push(seg.to_vec()));
    assert_eq!(emitted, 2);
    assert_eq!(visited, vec![b"rld-".to_vec(), b"1234".to_vec()]);

    // Over-advancing clamps cleanly at end of buffer and reports actual bytes moved without panic.
    assert_eq!(cursor.advance(&buf, 999), 8);
    assert_eq!(cursor.slice_idx(), buf.len());
    assert_eq!(cursor.byte_offset(), 0);

    // Further advances and windows at EOF are no-ops.
    assert_eq!(cursor.advance(&buf, 10), 0);
    visited.clear();
    assert_eq!(
        cursor.for_each_window_slice(&buf, 16, |seg| visited.push(seg.to_vec())),
        0
    );
    assert!(visited.is_empty());
}

#[test]
fn vectored_cursor_handles_mismatched_shorter_buffer_without_underflow() {
    let mut long_buf = VectoredBuf::new();
    long_buf
        .push(OwnedSlice::from_bytes(Bytes::from_static(b"0123456789")))
        .unwrap();
    let mut short_buf = VectoredBuf::new();
    short_buf
        .push(OwnedSlice::from_bytes(Bytes::from_static(b"ab")))
        .unwrap();
    short_buf
        .push(OwnedSlice::from_bytes(Bytes::from_static(b"cd")))
        .unwrap();

    let mut cursor = VectoredCursor::new();
    assert_eq!(cursor.advance(&long_buf, 7), 7);
    assert_eq!(cursor.byte_offset(), 7);

    // Using cursor against a shorter slice 0 saturates cleanly without underflowing.
    let mut visited = Vec::new();
    let emitted = cursor.for_each_window_slice(&short_buf, 4, |seg| visited.push(seg.to_vec()));
    assert_eq!(emitted, 1);
    assert_eq!(visited, vec![b"cd".to_vec()]);

    assert_eq!(cursor.advance(&short_buf, 1), 1);
    assert_eq!(cursor.slice_idx(), 1);
    assert_eq!(cursor.byte_offset(), 1);
}

#[test]
fn path_validation_detects_and_refuses_interior_nul() {
    let clean = Path::new("some/valid/path.txt");
    assert!(!path_has_nul(clean));
    assert!(check_path(clean).is_ok());

    let nul = Path::new("bad\0path.txt");
    assert!(path_has_nul(nul));
    let err = check_path(nul).expect_err("path containing NUL must be refused");
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
}

#[test]
fn async_io_unreaped_count_and_op_id_accessors_are_public() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    assert_eq!(io.unreaped_count(), 0);
    io.complete_gracefully();

    // Verify read-only OpId accessors compile and match their public signatures.
    let _engine: fn(OpId) -> u64 = OpId::engine;
    let _lane: fn(OpId) -> u32 = OpId::lane;
    let _token: fn(OpId) -> u64 = OpId::token;
}

#[test]
fn async_io_inherent_completion_hooks_and_kill_all_and_complete_are_public() {
    // 1. Inherent is_complete, on_complete, and kill_all_and_complete work without LatticeSource.
    let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    assert!(!io.is_complete());
    let fired = Arc::new(AtomicUsize::new(0));
    let f = fired.clone();
    assert!(
        io.on_complete(Box::new(move || {
            f.fetch_add(1, Ordering::SeqCst);
        }))
        .is_ok()
    );

    // Duplicate registration returns the callback untouched.
    let dup_ran = Arc::new(AtomicBool::new(false));
    let d = dup_ran.clone();
    let returned = io
        .on_complete(Box::new(move || {
            d.store(true, Ordering::SeqCst);
        }))
        .expect_err("duplicate on_complete must return Err(callback)");
    assert!(!dup_ran.load(Ordering::SeqCst));
    returned();
    assert!(dup_ran.load(Ordering::SeqCst));

    io.kill_all_and_complete();
    assert!(io.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    // Late registration after completion runs immediately on the caller thread.
    let late = Arc::new(AtomicUsize::new(0));
    let l = late.clone();
    assert!(
        io.on_complete(Box::new(move || {
            l.fetch_add(1, Ordering::SeqCst);
        }))
        .is_ok()
    );
    assert_eq!(late.load(Ordering::SeqCst), 1);

    // 2. Forced complete fires on_complete once.
    let forced = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let forced_fired = Arc::new(AtomicUsize::new(0));
    let ff = forced_fired.clone();
    assert!(
        forced
            .on_complete(Box::new(move || {
                ff.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );
    forced.complete();
    assert!(forced.is_complete());
    assert_eq!(forced_fired.load(Ordering::SeqCst), 1);

    // 3. Graceful completion + reap fires on_complete once.
    let graceful = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
    let graceful_fired = Arc::new(AtomicUsize::new(0));
    let gf = graceful_fired.clone();
    assert!(
        graceful
            .on_complete(Box::new(move || {
                gf.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );
    graceful.complete_gracefully();
    assert_eq!(graceful.reap(), 0);
    assert!(graceful.is_complete());
    assert_eq!(graceful_fired.load(Ordering::SeqCst), 1);
}
