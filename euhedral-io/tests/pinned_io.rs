//! End-to-end integration tests for `AsyncIo::read_into` into `euhedral-memory` pinned host loans
//! (`HostSlotLease` and `HostAllocation`): direct reads with no copy, tail isolation, and unwrap
//! and release accounting.
#![cfg(all(
    feature = "async-io",
    any(target_os = "linux", target_os = "android", windows)
))]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "test fixtures lock completion slots and write scratch files outside any lattice"
)]

use std::path::PathBuf;
use std::slice;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameBox, FrameHeader};
use euhedral_core::generics::LatticeSource;
use euhedral_io::{
    AsyncIo, AsyncIoOptions, Create, IoDoneOwned, IoMemory, OpenSpec, OwnedFile, RawFile,
};
use euhedral_memory::fake::FakePinnedHost;
use euhedral_memory::{
    Allocation, Backend, HostAllocation, HostSlotLease, LocationId, LocationKind, LocationSpec,
    OwnerId, OwnerSpec, Planner, Priority, Scope, SlotArena,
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

struct Ended;

impl Ended {
    fn frame(tag: u64) -> FrameBox {
        FrameBox::new(FrameHeader::new(tag), Self)
    }
}

impl Frame for Ended {}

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
            (
                "default",
                AsyncIo::unattached(AsyncIoOptions::default()).unwrap(),
            ),
            (
                "positional",
                AsyncIo::unattached(AsyncIoOptions {
                    positional_io: true,
                    ..AsyncIoOptions::default()
                })
                .unwrap(),
            ),
        ]
    }
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    {
        vec![(
            "default",
            AsyncIo::unattached(AsyncIoOptions::default()).unwrap(),
        )]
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
        io.complete_gracefully();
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
        let (_scratch, file) = open_scratch_file(&io, &format!("alloc-{engine_name}"), &file_data);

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
        io.complete_gracefully();
    }
}
