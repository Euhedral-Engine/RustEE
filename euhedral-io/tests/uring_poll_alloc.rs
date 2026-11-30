//! Polling the io_uring engine across multiple rings allocates nothing. This binary counts every
//! allocation of the process, so it holds one test and runs alone.
#![cfg(all(feature = "async-io", any(target_os = "linux", target_os = "android")))]
#![allow(unsafe_code)]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "integration test spawns submitting threads and uses Unix domain sockets"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixStream;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameHeader};
use euhedral_core::generics::LatticeSource;
use euhedral_io::{AsyncIo, Cancelled, IoBackend, IoBuf, IoThen, OpId, OpOptions};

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

struct TagFrame(FrameHeader);

impl Frame for TagFrame {
    fn header(&self) -> &FrameHeader {
        &self.0
    }

    fn header_mut(&mut self) -> &mut FrameHeader {
        &mut self.0
    }
}

fn tagged(tag: u64) -> IoThen {
    Box::new(move |done| {
        let err = done
            .result
            .expect_err("silent receive ends via cancellation");
        assert!(Cancelled::is(&err), "expected Cancelled, got {err:?}");
        Box::new(TagFrame(FrameHeader::new(tag)))
    })
}

#[test]
fn polling_multiple_rings_allocates_nothing() {
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(std::hint::black_box(Box::new(7u64)));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "the counting allocator is live"
    );

    let io = AsyncIo::open().expect("open AsyncIo");
    if io.backend() != IoBackend::IoUring {
        return;
    }

    const RINGS: usize = 4;
    const POLLS: usize = 1_000;

    let pairs: Vec<_> = (0..RINGS)
        .map(|_| UnixStream::pair().expect("socket pair"))
        .collect();

    let ids: Vec<OpId> = std::thread::scope(|scope| {
        let handles: Vec<_> = pairs
            .iter()
            .enumerate()
            .map(|(idx, (ours, _))| {
                let fd = ours.as_raw_fd();
                let io = &io;
                scope.spawn(move || {
                    io.recv_with(
                        fd,
                        IoBuf {
                            bytes: vec![0; 16],
                            filled: 0,
                        },
                        OpOptions::default(),
                        tagged(idx as u64),
                    )
                    .expect("submit silent recv")
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    // Warm up all four rings before measuring steady-state polls.
    for _ in 0..8 {
        io.reap();
    }
    assert_eq!(io.pending(), RINGS);

    let before = ALLOCATIONS.load(Ordering::Relaxed);
    for _ in 0..POLLS {
        io.reap();
    }
    let allocs = ALLOCATIONS.load(Ordering::Relaxed) - before;
    assert_eq!(
        allocs, 0,
        "polling {RINGS} rings {POLLS} times allocated {allocs} times"
    );

    for id in ids {
        io.cancel(id);
    }
    let mut completed = 0;
    let deadline = Instant::now() + Duration::from_secs(10);
    while completed < RINGS {
        assert!(
            Instant::now() < deadline,
            "cancelled operations did not complete"
        );
        io.reap();
        io.pull(&mut |_| completed += 1, &mut |_| false, u64::MAX);
    }
    assert_eq!(io.pending(), 0);
}
