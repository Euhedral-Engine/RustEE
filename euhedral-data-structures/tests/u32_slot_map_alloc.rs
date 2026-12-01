//! Steady-state operations on `U32SlotMap` perform zero heap allocations. This binary counts every
//! allocation of the process, so it holds one test and runs alone.
#![cfg(not(loom))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_data_structures::collections::{SlotMapFull, U32SlotMap};

static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; the counter is an atomic.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

#[test]
fn u32_slot_map_steady_state_churn_allocates_nothing() {
    // Prove the counting allocator observes heap allocations.
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(black_box(Box::new(7u64)));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "the counting allocator is live"
    );

    const MAX_ENTRIES: usize = 256;
    const CHURN_ROUNDS: u32 = 200_000;

    let mut map = U32SlotMap::with_max_entries(MAX_ENTRIES).unwrap();

    let before = ALLOCATIONS.load(Ordering::Relaxed);

    // Fill to capacity with sequential odd stream-like keys.
    for i in 0..MAX_ENTRIES as u32 {
        let key = 1 + i * 2;
        assert_eq!(map.insert(key, i as usize), Ok(None));
    }
    assert_eq!(map.len(), MAX_ENTRIES);

    // Update existing keys in place at full capacity and refuse a new key.
    for i in 0..MAX_ENTRIES as u32 {
        let key = 1 + i * 2;
        assert_eq!(map.insert(key, (i as usize) + 1000), Ok(Some(i as usize)));
    }
    assert_eq!(map.insert(u32::MAX, 0), Err(SlotMapFull));
    assert_eq!(map.len(), MAX_ENTRIES);

    // Sliding-window churn across 200,000 distinct keys to prove backward-shift deletion never
    // accumulates tombstones or allocates.
    for step in 0..CHURN_ROUNDS {
        let retire = 1 + step * 2;
        let fresh = 1 + (step + MAX_ENTRIES as u32) * 2;
        assert!(map.remove(retire).is_some());
        assert_eq!(map.get(retire), None);
        assert_eq!(map.insert(fresh, step as usize), Ok(None));
        assert_eq!(map.get(fresh), Some(step as usize));
        assert!(map.contains_key(fresh));
    }

    // Iterate over all live entries without allocating.
    let mut visited = 0usize;
    let mut checksum = 0usize;
    for (k, v) in &map {
        visited += 1;
        checksum = checksum.wrapping_add(k as usize ^ v);
    }
    black_box(checksum);
    assert_eq!(visited, MAX_ENTRIES);

    // Drain by individual removes and verify the map is cleanly reusable.
    for i in 0..MAX_ENTRIES as u32 {
        let key = 1 + (CHURN_ROUNDS + i) * 2;
        assert!(map.remove(key).is_some());
    }
    assert!(map.is_empty());

    // Clear and refill cycles with even keys + boundary keys (0 and u32::MAX).
    for cycle in 0..64u32 {
        assert_eq!(map.insert(0, cycle as usize), Ok(None));
        assert_eq!(map.insert(u32::MAX, usize::MAX - cycle as usize), Ok(None));
        for i in 1..(MAX_ENTRIES as u32 - 1) {
            let key = cycle.wrapping_mul(1024).wrapping_add(i * 2);
            assert_eq!(map.insert(key, i as usize), Ok(None));
        }
        assert_eq!(map.len(), MAX_ENTRIES);
        assert_eq!(map.get(0), Some(cycle as usize));
        assert_eq!(map.get(u32::MAX), Some(usize::MAX - cycle as usize));
        map.clear();
        assert!(map.is_empty());
    }

    assert_eq!(
        ALLOCATIONS.load(Ordering::Relaxed) - before,
        0,
        "steady-state U32SlotMap operations must not allocate"
    );
}
