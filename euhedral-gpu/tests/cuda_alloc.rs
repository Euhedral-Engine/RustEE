//! The retirement path allocates nothing in steady state. This binary counts every allocation of the process, so it
//! holds one test and runs alone: the driver's callbacks (on threads the driver owns) and the arming are inside the
//! counted window; the slots are made before it. Skips, passing, with no device.
#![cfg(feature = "cuda")]
#![allow(
    clippy::disallowed_methods,
    reason = "the test thread is not a lattice worker: it polls for the callbacks"
)]

#[path = "common/skip.rs"]
mod skip;

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use euhedral_gpu::cuda::{CudaGpu, CudaStream};
use euhedral_gpu::{Gpu, Stream, StreamOptions};
use euhedral_graph::{DeviceQueue, RetireSlot};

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

/// Arms a retirement into each of `slots`, and waits (from the device, with a marker after them) until the driver has
/// run every callback.
fn round(stream: &mut CudaStream, queue: &Arc<dyn DeviceQueue>, slots: &[Arc<RetireSlot>]) {
    for slot in slots {
        stream.arm_retirement_into(slot).unwrap();
    }
    let marker = stream.mark().unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    while queue.completed() < marker.value {
        assert!(Instant::now() < deadline, "the callbacks run");
    }
    assert!(slots.iter().all(|slot| slot.status() == Some(0)));
}

#[test]
fn the_retirement_path_allocates_nothing_in_steady_state() {
    let Ok(gpu) = CudaGpu::open(0) else {
        skip::skip(format_args!("no CUDA device: skipped"));
        return;
    };
    // The counter sees allocations at all.
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(std::hint::black_box(Box::new(7u64)));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "the counting allocator is live"
    );
    let (_pool, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    let stream = &mut streams[0];
    let queue = stream.queue();
    // The slots are single-use, so every one the rounds need is made before the counted window.
    let sizes = std::iter::once(100)
        .chain(std::iter::repeat_n(8, 200))
        .chain(std::iter::repeat_n(100, 40));
    let slots: Vec<Vec<Arc<RetireSlot>>> = sizes
        .map(|batch| (0..batch).map(|_| Arc::new(RetireSlot::new())).collect())
        .collect();
    round(stream, &queue, &slots[0]);
    let before = ALLOCATIONS.load(Ordering::Relaxed);
    for batch in &slots[1..] {
        round(stream, &queue, batch);
    }
    let after = ALLOCATIONS.load(Ordering::Relaxed);
    assert_eq!(
        after - before,
        0,
        "5600 retirements armed and run by the driver's callbacks: no allocation"
    );
}
