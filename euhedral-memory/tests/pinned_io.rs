//! End-to-end and contract tests for `HostSlotLease` and `HostAllocation` (`feature = "io"`):
//! direct `AsyncIo::read_into` into pinned host loans, unwrap and release accounting, refusal
//! semantics returning inputs untouched, and broken-ring leak behavior.
#![cfg(all(feature = "fake", feature = "io"))]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "test fixtures lock completion slots and write scratch files outside any lattice"
)]

use std::mem::forget;
use std::sync::Arc;

use euhedral_memory::fake::FakePinnedHost;
use euhedral_memory::{
    Allocation, Backend, Block, HostAllocation, HostSlotLease, IoLoanError, LocationId,
    LocationKind, LocationSpec, OwnerId, OwnerSpec, Planner, Priority, Scope, SlotArena,
};

const KIB: u64 = 1 << 10;
const MIB: u64 = 1 << 20;

fn setup_pinned_planner() -> (Arc<Planner>, LocationId, OwnerId) {
    let planner = Planner::new([LocationSpec {
        kind: LocationKind::HostPinned,
        capacity: 16 * MIB,
        reserve: 0,
    }]);
    let loc = planner.location(LocationKind::HostPinned).unwrap();
    let owner = planner.open_owner(OwnerSpec::new(
        "pinned-io-test",
        Priority(100),
        Scope::Plan(1),
    ));
    (planner, loc, owner)
}

#[test]
fn host_loans_are_send_sync_static_and_stable_across_moves() {
    fn assert_send_sync_static<T: Send + Sync + 'static>() {}
    assert_send_sync_static::<HostSlotLease>();
    assert_send_sync_static::<HostAllocation>();

    let (planner, loc, owner) = setup_pinned_planner();
    let backend = FakePinnedHost::new(loc);

    let block = backend.alloc(64 * KIB).unwrap();
    let claim = planner.claim(owner, loc, block.bytes, "arena").unwrap();
    let arena = SlotArena::new(block.addr, 32 * KIB, 2, claim);
    let lease = arena.lease().unwrap();
    let addr = lease.address();
    // SAFETY: `block` came from `FakePinnedHost` (zeroed, host-accessible) and outlives the loan.
    let loan = unsafe { HostSlotLease::from_slot_lease(lease, 4096) }.unwrap();
    let moved = loan;
    assert_eq!(moved.address(), addr);
    assert_eq!(moved.as_ptr() as u64, addr);
    assert_eq!(moved.len(), 4096);
    assert!(!moved.is_empty());
    drop(moved);
    drop(arena);
    // SAFETY: `arena` and all leases are dropped; no pointer to `block` remains.
    unsafe { backend.free(block) };

    let block2 = backend.alloc(64 * KIB).unwrap();
    let claim2 = planner.claim(owner, loc, block2.bytes, "alloc").unwrap();
    let alloc = Allocation::new(block2, claim2);
    // SAFETY: `block2` came from `FakePinnedHost` (zeroed, host-accessible) and is exclusively owned.
    let mut host_alloc = unsafe { HostAllocation::from_allocation(alloc, 8192) }.unwrap();
    host_alloc.as_mut_slice()[0] = 0x42;
    let moved_alloc = host_alloc;
    assert_eq!(moved_alloc.address(), block2.addr);
    assert_eq!(moved_alloc.as_ptr() as u64, block2.addr);
    assert_eq!(moved_alloc.len(), 8192);
    assert_eq!(moved_alloc.as_slice()[0], 0x42);
    // SAFETY: `backend` allocated `block2` and nothing uses it after `into_inner`.
    unsafe { moved_alloc.into_inner().free_now(&backend) };

    assert_eq!(backend.live_allocs(), 0);
    assert!(planner.end_owner(owner).is_clean());
}

#[test]
fn host_slot_lease_refuses_invalid_inputs_without_dropping_lease() {
    let (planner, loc, owner) = setup_pinned_planner();
    let backend = FakePinnedHost::new(loc);
    let block = backend.alloc(64 * KIB).unwrap();
    let claim = planner.claim(owner, loc, block.bytes, "arena").unwrap();
    let arena = SlotArena::new(block.addr, 32 * KIB, 2, claim);

    let lease = arena.lease().unwrap();
    let index = lease.index();
    assert_eq!(arena.leased(), 1);

    // Empty length refused; lease returned untouched and still leased.
    // SAFETY: validation fails before any memory access; `block` is live host memory.
    let (lease, err) = unsafe { HostSlotLease::from_slot_lease(lease, 0) }.unwrap_err();
    assert_eq!(err, IoLoanError::Empty);
    assert_eq!(lease.index(), index);
    assert_eq!(arena.leased(), 1);

    // Length exceeding slot_bytes refused; lease returned untouched and still leased.
    let too_big = usize::try_from(arena.slot_bytes()).unwrap() + 1;
    // SAFETY: validation fails before any memory access.
    let (lease, err) = unsafe { HostSlotLease::from_slot_lease(lease, too_big) }.unwrap_err();
    assert_eq!(
        err,
        IoLoanError::LengthExceedsCapacity {
            len: too_big,
            capacity: arena.slot_bytes(),
        }
    );
    assert_eq!(lease.index(), index);
    assert_eq!(arena.leased(), 1);

    drop(lease);
    assert_eq!(arena.leased(), 0);
    drop(arena);
    // SAFETY: no leases remain.
    unsafe { backend.free(block) };

    // Null address refused; lease returned untouched.
    let null_claim = planner.claim(owner, loc, 4096, "null-arena").unwrap();
    let null_arena = SlotArena::new(0, 4096, 1, null_claim);
    let null_lease = null_arena.lease().unwrap();
    // SAFETY: validation fails on null address before any dereference.
    let (null_lease, err) = unsafe { HostSlotLease::from_slot_lease(null_lease, 64) }.unwrap_err();
    assert_eq!(err, IoLoanError::NullAddress);
    assert_eq!(null_arena.leased(), 1);
    drop(null_lease);
    assert_eq!(null_arena.leased(), 0);
    drop(null_arena);

    // Address overflow refused; lease returned untouched.
    let ov_claim = planner.claim(owner, loc, 4096, "overflow-arena").unwrap();
    let ov_arena = SlotArena::new(u64::MAX - 7, 4096, 1, ov_claim);
    let ov_lease = ov_arena.lease().unwrap();
    // SAFETY: validation fails on address overflow before any dereference.
    let (ov_lease, err) = unsafe { HostSlotLease::from_slot_lease(ov_lease, 16) }.unwrap_err();
    assert_eq!(
        err,
        IoLoanError::AddressOverflow {
            addr: u64::MAX - 7,
            len: 16,
        }
    );
    assert_eq!(ov_arena.leased(), 1);
    drop(ov_lease);
    drop(ov_arena);

    assert_eq!(backend.live_allocs(), 0);
    assert!(planner.end_owner(owner).is_clean());
}

#[test]
fn host_allocation_refuses_invalid_inputs_without_freeing_allocation() {
    let (planner, loc, owner) = setup_pinned_planner();
    let backend = FakePinnedHost::new(loc);
    let block = backend.alloc(64 * KIB).unwrap();
    let claim = planner.claim(owner, loc, block.bytes, "alloc").unwrap();
    let alloc = Allocation::new(block, claim);

    // Empty length refused; allocation returned untouched and block still live.
    // SAFETY: validation fails before any memory access.
    let (alloc, err) = unsafe { HostAllocation::from_allocation(alloc, 0) }.unwrap_err();
    assert_eq!(err, IoLoanError::Empty);
    assert_eq!(alloc.block, block);
    assert_eq!(backend.live_allocs(), 1);

    // Length exceeding block.bytes refused; allocation returned untouched.
    let too_big = usize::try_from(block.bytes).unwrap() + 1;
    // SAFETY: validation fails before any memory access.
    let (alloc, err) = unsafe { HostAllocation::from_allocation(alloc, too_big) }.unwrap_err();
    assert_eq!(
        err,
        IoLoanError::LengthExceedsCapacity {
            len: too_big,
            capacity: block.bytes,
        }
    );
    assert_eq!(alloc.block, block);
    assert_eq!(backend.live_allocs(), 1);

    // SAFETY: `backend` allocated `block` and nothing uses it.
    unsafe { alloc.free_now(&backend) };
    assert_eq!(backend.live_allocs(), 0);

    // Null address refused; allocation returned untouched.
    let null_claim = planner.claim(owner, loc, 4096, "null-alloc").unwrap();
    let null_alloc = Allocation::new(
        Block {
            addr: 0,
            bytes: 4096,
            handle: 0,
        },
        null_claim,
    );
    // SAFETY: validation fails on null address before any dereference.
    let (null_alloc, err) = unsafe { HostAllocation::from_allocation(null_alloc, 64) }.unwrap_err();
    assert_eq!(err, IoLoanError::NullAddress);
    assert_eq!(null_alloc.block.bytes, 4096);
    drop(null_alloc);

    // Address overflow refused; allocation returned untouched.
    let ov_claim = planner.claim(owner, loc, 4096, "ov-alloc").unwrap();
    let ov_alloc = Allocation::new(
        Block {
            addr: u64::MAX - 7,
            bytes: 4096,
            handle: 0,
        },
        ov_claim,
    );
    // SAFETY: validation fails on address overflow before any dereference.
    let (ov_alloc, err) = unsafe { HostAllocation::from_allocation(ov_alloc, 16) }.unwrap_err();
    assert_eq!(
        err,
        IoLoanError::AddressOverflow {
            addr: u64::MAX - 7,
            len: 16,
        }
    );
    drop(ov_alloc);

    assert!(planner.end_owner(owner).is_clean());
}

#[test]
fn leaking_host_loans_keeps_slot_leased_and_allocation_live() {
    let (planner, loc, owner) = setup_pinned_planner();
    let backend = FakePinnedHost::new(loc);

    // 1. Leaking a `HostSlotLease` (as `AsyncIo` does on a broken ring) never returns the slot.
    let arena_block = backend.alloc(64 * KIB).unwrap();
    let arena_claim = planner
        .claim(owner, loc, arena_block.bytes, "leak-arena")
        .unwrap();
    let arena = SlotArena::new(arena_block.addr, 64 * KIB, 1, arena_claim);
    let lease = arena.lease().unwrap();
    // SAFETY: `arena_block` is zeroed host memory from `FakePinnedHost`.
    let host_lease = unsafe { HostSlotLease::from_slot_lease(lease, 4096) }.unwrap();
    forget(host_lease);
    assert_eq!(arena.leased(), 1);
    assert!(
        arena.lease().is_none(),
        "a leaked HostSlotLease must never return its slot for reuse"
    );

    // 2. Leaking a `HostAllocation` never frees the block or releases its claim.
    let alloc_block = backend.alloc(64 * KIB).unwrap();
    let alloc_claim = planner
        .claim(owner, loc, alloc_block.bytes, "leak-alloc")
        .unwrap();
    let alloc = Allocation::new(alloc_block, alloc_claim);
    // SAFETY: `alloc_block` is zeroed host memory from `FakePinnedHost`.
    let host_alloc = unsafe { HostAllocation::from_allocation(alloc, 4096) }.unwrap();
    forget(host_alloc);
    assert_eq!(backend.live_allocs(), 2);

    // End the owner: both leaked claims remain accounted under `owner` at `loc`.
    let report = planner.end_owner(owner);
    assert!(!report.is_clean());
    assert_eq!(report.leaks.len(), 1);
    assert_eq!(report.leaks[0].bytes, arena_block.bytes + alloc_block.bytes);

    // Reclaim test heap memory directly so the test process itself does not leak RAM.
    // SAFETY: no I/O is running against these blocks in this test.
    unsafe {
        backend.free(arena_block);
        backend.free(alloc_block);
    }
    assert_eq!(backend.live_allocs(), 0);
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
mod async_io_integration {
    use std::path::PathBuf;
    use std::slice;
    use std::sync::{Arc, Mutex};
    use std::time::{Duration, Instant};

    use euhedral_core::frames::{Frame, FrameHeader};
    use euhedral_core::generics::LatticeSource;
    #[cfg(any(target_os = "linux", target_os = "android"))]
    use euhedral_io::AsyncIoOptions;
    use euhedral_io::{AsyncIo, Create, IoDoneOwned, IoMemory, OpenSpec, OwnedFile, RawFile};

    use super::*;

    struct Ended {
        header: FrameHeader,
    }

    impl Ended {
        fn frame(tag: u64) -> Box<dyn Frame> {
            Box::new(Self {
                header: FrameHeader::new(tag),
            })
        }
    }

    impl Frame for Ended {
        fn header(&self) -> &FrameHeader {
            &self.header
        }

        fn header_mut(&mut self) -> &mut FrameHeader {
            &mut self.header
        }
    }

    struct Scratch(PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }

    fn scratch_dir() -> PathBuf {
        let dir = std::env::var_os("TEST_TMPDIR")
            .map_or_else(|| PathBuf::from(env!("CARGO_TARGET_TMPDIR")), PathBuf::from);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn drain(io: &AsyncIo) {
        let deadline = Instant::now() + Duration::from_secs(10);
        while io.pending() > 0 {
            assert!(
                Instant::now() < deadline,
                "AsyncIo operations did not finish"
            );
            io.reap();
            io.pull(&mut drop, &mut |_| false, u64::MAX);
        }
    }

    fn payload(len: usize) -> Vec<u8> {
        let mut state = 0xD1B5_4A32_D192_ED03_u64;
        (0..len)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect()
    }

    fn open_scratch_file(io: &AsyncIo, name: &str, bytes: &[u8]) -> (Scratch, OwnedFile) {
        let path = scratch_dir().join(format!("pinned-io-{name}-{}", std::process::id()));
        std::fs::write(&path, bytes).unwrap();
        let scratch = Scratch(path.clone());
        let slot = Arc::new(Mutex::new(None));
        let landing = slot.clone();
        io.open_path(
            &path,
            OpenSpec {
                create: Create::Never,
                ..OpenSpec::default()
            },
            Box::new(move |file| {
                *landing.lock().unwrap() = Some(file);
                Ended::frame(1)
            }),
        )
        .unwrap();
        drain(io);
        let file = slot.lock().unwrap().take().expect("open_path completed");
        (scratch, file.unwrap())
    }

    #[cfg(unix)]
    fn raw(file: &OwnedFile) -> RawFile {
        std::os::fd::AsRawFd::as_raw_fd(file)
    }

    #[cfg(windows)]
    fn raw(file: &OwnedFile) -> RawFile {
        std::os::windows::io::AsRawHandle::as_raw_handle(file)
    }

    fn read_into_blocking<B: IoMemory>(
        io: &AsyncIo,
        file: &OwnedFile,
        offset: u64,
        buf: B,
    ) -> IoDoneOwned<B> {
        let slot = Arc::new(Mutex::new(None));
        let landing = slot.clone();
        io.read_into(
            raw(file),
            offset,
            buf,
            Box::new(move |done| {
                *landing.lock().unwrap() = Some(done);
                Ended::frame(2)
            }),
        )
        .unwrap();
        drain(io);
        slot.lock().unwrap().take().expect("read_into completed")
    }

    fn open_engines() -> Vec<(&'static str, Arc<AsyncIo>)> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            vec![
                ("default", AsyncIo::open().unwrap()),
                (
                    "positional",
                    AsyncIo::open_with_options(AsyncIoOptions {
                        positional_io: true,
                        ..AsyncIoOptions::default()
                    })
                    .unwrap(),
                ),
            ]
        }
        #[cfg(not(any(target_os = "linux", target_os = "android")))]
        {
            vec![("default", AsyncIo::open().unwrap())]
        }
    }

    #[test]
    fn host_slot_lease_read_into_lands_directly_and_releases_slot() {
        for (engine_name, io) in open_engines() {
            let (planner, loc, owner) = setup_pinned_planner();
            let backend = FakePinnedHost::new(loc);

            let slot_bytes = 64 * KIB;
            let slots_count = 4u32;
            let block = backend.alloc(slot_bytes * u64::from(slots_count)).unwrap();
            let claim = planner
                .claim(owner, loc, block.bytes, "pinned-slots")
                .unwrap();
            let arena = SlotArena::new(block.addr, slot_bytes, slots_count, claim);

            let data = payload(48 * 1024 + 137);
            let (_scratch, file) = open_scratch_file(&io, &format!("slot-{engine_name}"), &data);

            let lease = arena.lease().unwrap();
            assert_eq!(arena.leased(), 1);
            let expected_addr = lease.address();

            // SAFETY: `block` is zeroed host memory from `FakePinnedHost` and outlives all leases.
            let mut loan = unsafe { HostSlotLease::from_slot_lease(lease, data.len()) }.unwrap();
            loan.as_mut_slice().fill(0x5A);
            assert_eq!(loan.address(), expected_addr);

            let done = read_into_blocking(&io, &file, 0, loan);
            assert_eq!(done.result.unwrap(), data.len());
            assert_eq!(done.filled, data.len());
            let returned = done.buf.expect("ring did not break");

            // Bytes landed directly at the slot's pinned host address with no copy.
            assert_eq!(returned.address(), expected_addr);
            assert_eq!(returned.as_ptr() as u64, expected_addr);
            assert_eq!(returned.as_slice(), data.as_slice());

            // Tail bytes beyond `data.len()` in the slot remain untouched (still zeroed).
            let tail_len = usize::try_from(slot_bytes).unwrap() - data.len();
            // SAFETY: `expected_addr + data.len()` is within the leased slot and owned exclusively.
            let tail = unsafe {
                slice::from_raw_parts((expected_addr as usize + data.len()) as *const u8, tail_len)
            };
            assert!(tail.iter().all(|&b| b == 0));

            // Unwrap and drop returns the slot to the arena.
            let inner = returned.into_inner();
            assert_eq!(arena.leased(), 1);
            drop(inner);
            assert_eq!(arena.leased(), 0);

            drop(arena);
            // SAFETY: all leases and the arena are dropped.
            unsafe { backend.free(block) };
            assert_eq!(backend.live_allocs(), 0);
            assert!(planner.end_owner(owner).is_clean());
            assert_eq!(io.pending(), 0);
        }
    }

    #[test]
    fn host_allocation_read_into_lands_directly_and_releases_block() {
        for (engine_name, io) in open_engines() {
            let (planner, loc, owner) = setup_pinned_planner();
            let backend = FakePinnedHost::new(loc);

            let file_data = payload(96 * 1024 + 511);
            let read_offset = 4096usize;
            let read_len = 70 * 1024 + 33;
            let (_scratch, file) =
                open_scratch_file(&io, &format!("alloc-{engine_name}"), &file_data);

            let block = backend.alloc(read_len as u64).unwrap();
            let expected_addr = block.addr;
            let claim = planner
                .claim(owner, loc, block.bytes, "pinned-alloc")
                .unwrap();
            let alloc = Allocation::new(block, claim);

            // SAFETY: `block` is zeroed host memory from `FakePinnedHost` and exclusively owned.
            let mut loan = unsafe { HostAllocation::from_allocation(alloc, read_len) }.unwrap();
            loan.as_mut_slice().fill(0xA5);

            let done = read_into_blocking(&io, &file, read_offset as u64, loan);
            assert_eq!(done.result.unwrap(), read_len);
            assert_eq!(done.filled, read_len);
            let returned = done.buf.expect("ring did not break");

            assert_eq!(returned.address(), expected_addr);
            assert_eq!(returned.as_ptr() as u64, expected_addr);
            assert_eq!(
                returned.as_slice(),
                &file_data[read_offset..read_offset + read_len]
            );

            // Unwrap and free releases the block and its claim cleanly.
            let inner = returned.into_inner();
            assert_eq!(backend.live_allocs(), 1);
            // SAFETY: `backend` allocated `block` and no I/O remains in flight.
            unsafe { inner.free_now(&backend) };
            assert_eq!(backend.live_allocs(), 0);
            assert!(planner.end_owner(owner).is_clean());
            assert_eq!(io.pending(), 0);
        }
    }
}
