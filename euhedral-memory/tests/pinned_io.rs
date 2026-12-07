//! Contract tests for `IoMemory`, `HostSlotLease`, and `HostAllocation`:
//! pointer stability across moves, refusal semantics returning inputs untouched,
//! and leak behavior keeping slots leased and allocations live.
#![cfg(feature = "fake")]

use std::mem::forget;
use std::sync::Arc;

use euhedral_memory::fake::FakePinnedHost;
use euhedral_memory::{
    Allocation, Backend, Block, HostAllocation, HostSlotLease, IoLoanError, IoMemory, LocationId,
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
    fn assert_io_memory<T: IoMemory>() {}
    assert_send_sync_static::<HostSlotLease>();
    assert_send_sync_static::<HostAllocation>();
    assert_io_memory::<Vec<u8>>();
    assert_io_memory::<HostSlotLease>();
    assert_io_memory::<HostAllocation>();

    let mut vec = vec![0x11u8; 64];
    let vec_ptr = IoMemory::as_mut_ptr(&mut vec);
    assert_eq!(IoMemory::len(&vec), 64);
    assert!(!IoMemory::is_empty(&vec));
    let mut moved_vec = vec;
    assert_eq!(IoMemory::as_mut_ptr(&mut moved_vec), vec_ptr);
    assert_eq!(IoMemory::len(&moved_vec), 64);
    let empty: Vec<u8> = Vec::new();
    assert!(IoMemory::is_empty(&empty));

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

    // 1. Leaking a `HostSlotLease` (as an I/O engine does on a broken ring) never returns the slot.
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
