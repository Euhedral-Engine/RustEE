//! Deterministic tests for `FakePinnedHost`: size-class rounding, real host memory access,
//! live/held/peak accounting, capacity limits, failure injection, free validation, and
//! `Planner`/`Allocation`/`Reaper` integration.
#![cfg(feature = "fake")]

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use euhedral_memory::fake::{FakePinnedHost, PINNED_MIN_CLASS};
use euhedral_memory::{
    Allocation, Backend, Block, LocationId, LocationKind, LocationSpec, OwnerSpec, Planner,
    Priority, Reaper, Scope,
};

const KIB: u64 = 1 << 10;
const MIB: u64 = 1 << 20;

#[test]
fn size_class_rounding_matches_pinned_host_and_handles_edges() {
    let loc = LocationId(2);
    let backend = FakePinnedHost::new(loc);
    assert_eq!(backend.location(), loc);
    assert!(!backend.free_blocks());

    let cases = [
        (0, 64 * KIB),
        (1, 64 * KIB),
        (64 * KIB - 1, 64 * KIB),
        (64 * KIB, 64 * KIB),
        (64 * KIB + 1, 128 * KIB),
        (128 * KIB, 128 * KIB),
        (128 * KIB + 1, 256 * KIB),
        (MIB, MIB),
    ];
    for (req, expected) in cases {
        assert_eq!(backend.granted(req), expected, "granted({req})");
        assert_eq!(FakePinnedHost::class_of(req), expected, "class_of({req})");
        let block = backend.alloc(req).unwrap();
        assert_eq!(block.bytes, expected, "alloc({req}).bytes");
        assert_ne!(block.addr, 0, "alloc({req}).addr");
        assert_eq!(block.handle, 0);
        // SAFETY: `block` came from `backend.alloc` and is unused.
        unsafe { backend.free(block) };
    }
    assert_eq!(backend.live_allocs(), 0);
    assert_eq!(backend.bytes_held(), 0);

    // Requests above 2^63 cannot round up to a u64 power of two: saturate `granted` and refuse `alloc`.
    let huge = (1u64 << 63) + 1;
    assert_eq!(backend.granted(huge), u64::MAX);
    assert!(backend.alloc(huge).is_err());
    assert_eq!(backend.live_allocs(), 0);
    assert_eq!(backend.bytes_held(), 0);
}

#[test]
fn host_memory_is_zeroed_readable_writable_and_stable_across_allocs() {
    let backend = FakePinnedHost::new(LocationId(0));
    let mut blocks = Vec::new();
    // Allocate enough blocks to force HashMap growth/rehashing while pointers remain live.
    for i in 0u8..20 {
        let block = backend.alloc(PINNED_MIN_CLASS).unwrap();
        let len = usize::try_from(block.bytes).unwrap();
        // SAFETY: `block.addr` points to `len` exclusively owned zeroed bytes.
        let bytes = unsafe { slice::from_raw_parts_mut(block.addr as *mut u8, len) };
        assert!(bytes.iter().all(|&b| b == 0), "block {i} not zeroed");
        bytes[0] = i.wrapping_add(1);
        bytes[len - 1] = i.wrapping_add(101);
        blocks.push((i, block));
    }
    assert_eq!(backend.live_allocs(), 20);
    assert_eq!(backend.bytes_held(), 20 * PINNED_MIN_CLASS);

    for (i, block) in blocks {
        let len = usize::try_from(block.bytes).unwrap();
        // SAFETY: `block` is still live and exclusively owned by this test.
        let bytes = unsafe { slice::from_raw_parts(block.addr as *const u8, len) };
        assert_eq!(bytes[0], i.wrapping_add(1));
        assert_eq!(bytes[len - 1], i.wrapping_add(101));
        // SAFETY: `block` is no longer accessed after this free.
        unsafe { backend.free(block) };
    }
    assert_eq!(backend.live_allocs(), 0);
    assert_eq!(backend.bytes_held(), 0);
}

#[test]
fn accounting_and_capacity_track_live_held_peak_and_free_bytes() {
    let backend = FakePinnedHost::new(LocationId(0));
    assert_eq!(
        (
            backend.live_allocs(),
            backend.bytes_held(),
            backend.peak_bytes(),
            backend.free_bytes(),
        ),
        (0, 0, 0, None)
    );

    backend.set_capacity(Some(256 * KIB));
    assert_eq!(backend.free_bytes(), Some(256 * KIB));

    let a = backend.alloc(1).unwrap(); // 64 KiB
    let b = backend.alloc(64 * KIB + 1).unwrap(); // 128 KiB
    assert_eq!(backend.live_allocs(), 2);
    assert_eq!(backend.bytes_held(), 192 * KIB);
    assert_eq!(backend.peak_bytes(), 192 * KIB);
    assert_eq!(backend.free_bytes(), Some(64 * KIB));

    // A 128 KiB request exceeds the remaining 64 KiB and changes nothing.
    assert!(backend.alloc(64 * KIB + 1).is_err());
    assert_eq!(backend.live_allocs(), 2);
    assert_eq!(backend.bytes_held(), 192 * KIB);
    assert_eq!(backend.peak_bytes(), 192 * KIB);

    // A 64 KiB request fits exactly.
    let c = backend.alloc(64 * KIB).unwrap();
    assert_eq!(backend.live_allocs(), 3);
    assert_eq!(backend.bytes_held(), 256 * KIB);
    assert_eq!(backend.peak_bytes(), 256 * KIB);
    assert_eq!(backend.free_bytes(), Some(0));

    // Lowering capacity below current holdings keeps live blocks and reports 0 free bytes.
    backend.set_capacity(Some(64 * KIB));
    assert_eq!(backend.free_bytes(), Some(0));
    assert!(backend.alloc(1).is_err());

    // Removing the capacity limit allows allocations again.
    backend.set_capacity(None);
    assert_eq!(backend.free_bytes(), None);

    // SAFETY: all three blocks came from `backend` and are unused.
    unsafe {
        backend.free(a);
        backend.free(b);
        backend.free(c);
    }
    assert_eq!(backend.live_allocs(), 0);
    assert_eq!(backend.bytes_held(), 0);
    assert_eq!(backend.peak_bytes(), 256 * KIB);
}

#[test]
fn failure_injection_skips_then_fails_and_capacity_refusal_does_not_consume_skip() {
    let backend = FakePinnedHost::new(LocationId(0));
    backend.set_capacity(Some(128 * KIB));
    backend.fail_allocs(1, 2);

    // Refused by capacity: must not consume the `skip = 1`.
    assert!(backend.alloc(256 * KIB).is_err());
    assert_eq!(backend.live_allocs(), 0);

    // First succeeding allocation consumes `skip = 1`.
    let first = backend.alloc(1).unwrap();
    // Next two allocations fail due to `count = 2`.
    assert!(backend.alloc(1).is_err());
    assert!(backend.alloc(1).is_err());
    // Following allocation succeeds again.
    let second = backend.alloc(1).unwrap();
    assert_eq!(backend.live_allocs(), 2);
    assert_eq!(backend.bytes_held(), 128 * KIB);

    // SAFETY: both blocks came from `backend` and are unused.
    unsafe {
        backend.free(first);
        backend.free(second);
    }
    assert_eq!(backend.live_allocs(), 0);
    assert_eq!(backend.bytes_held(), 0);
}

#[test]
fn free_panics_on_size_mismatch_and_leaves_live_allocation_intact() {
    let backend = FakePinnedHost::new(LocationId(0));
    let block = backend.alloc(64 * KIB).unwrap();
    let wrong = Block {
        addr: block.addr,
        bytes: 128 * KIB,
        handle: 0,
    };

    let unwound = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: testing the contract violation check on a mismatched block size.
        unsafe { backend.free(wrong) };
    }));
    assert!(unwound.is_err(), "expected panic on size mismatch");
    assert_eq!(backend.live_allocs(), 1);
    assert_eq!(backend.bytes_held(), 64 * KIB);

    // The live entry was not corrupted or removed: freeing with the real size still succeeds.
    // SAFETY: `block` is still live and unused.
    unsafe { backend.free(block) };
    assert_eq!(backend.live_allocs(), 0);
    assert_eq!(backend.bytes_held(), 0);
}

#[test]
#[should_panic(expected = "unknown or already-freed")]
fn free_panics_on_unknown_address() {
    let backend = FakePinnedHost::new(LocationId(0));
    let bogus = Block {
        addr: 0xdead_beef,
        bytes: PINNED_MIN_CLASS,
        handle: 0,
    };
    // SAFETY: testing the contract violation check on an unknown address.
    unsafe { backend.free(bogus) };
}

#[test]
#[should_panic(expected = "unknown or already-freed")]
fn free_panics_on_double_free() {
    let backend = FakePinnedHost::new(LocationId(0));
    let block = backend.alloc(1).unwrap();
    // SAFETY: valid first free.
    unsafe { backend.free(block) };
    // SAFETY: testing the contract violation check on a double free.
    unsafe { backend.free(block) };
}

struct OwnedBlock {
    allocation: Option<Allocation>,
    backend: Arc<FakePinnedHost>,
}

impl Drop for OwnedBlock {
    fn drop(&mut self) {
        if let Some(allocation) = self.allocation.take() {
            // SAFETY: `allocation` was created by `self.backend` and retired before drop.
            unsafe { allocation.free_now(self.backend.as_ref()) };
        }
    }
}

#[test]
fn planner_allocation_and_reaper_release_all_live_blocks() {
    let planner = Planner::new([LocationSpec {
        kind: LocationKind::HostPinned,
        capacity: 16 * MIB,
        reserve: 0,
    }]);
    let loc = planner.location(LocationKind::HostPinned).unwrap();
    let owner = planner.open_owner(OwnerSpec::new("staging", Priority(50), Scope::Plan(1)));
    let backend = Arc::new(FakePinnedHost::new(loc));

    let req = 70 * KIB;
    let granted = backend.granted(req);
    assert_eq!(granted, 128 * KIB);
    let claim = planner.claim(owner, loc, granted, "staging-buf").unwrap();
    let block = backend.alloc(req).unwrap();
    assert_eq!(block.bytes, granted);
    let allocation = Allocation::new(block, claim);

    let gate = Arc::new(AtomicBool::new(false));
    let reaper: Reaper<OwnedBlock> = Reaper::new();
    let gate_check = Arc::clone(&gate);
    reaper.push(
        move || gate_check.load(Ordering::Acquire),
        OwnedBlock {
            allocation: Some(allocation),
            backend: Arc::clone(&backend),
        },
    );

    assert_eq!(reaper.reap(), 0);
    assert_eq!(backend.live_allocs(), 1);
    assert_eq!(backend.bytes_held(), granted);

    gate.store(true, Ordering::Release);
    assert_eq!(reaper.reap(), 1);
    assert_eq!(backend.live_allocs(), 0);
    assert_eq!(backend.bytes_held(), 0);
    assert!(planner.end_owner(owner).is_clean());
}
