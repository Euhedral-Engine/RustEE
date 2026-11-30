//! Polling the io_uring engine across multiple rings allocates nothing. This binary counts every
//! allocation of the process, so it holds one test and runs alone.
#![cfg(all(feature = "async-io", any(target_os = "linux", target_os = "android")))]
#![allow(unsafe_code)]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "integration test spawns and parks submitting threads and uses Unix domain sockets"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::HashSet;
use std::mem::forget;
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixStream;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread::{self, Thread};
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

    struct AbortOnDrop<'a>(&'a AtomicBool);
    impl Drop for AbortOnDrop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    struct UnparkOnDrop<'a> {
        release: &'a AtomicBool,
        threads: Vec<Thread>,
    }
    impl Drop for UnparkOnDrop<'_> {
        fn drop(&mut self) {
            self.release.store(true, Ordering::Release);
            for thread in &self.threads {
                thread.unpark();
            }
        }
    }

    let ids: Vec<OnceLock<OpId>> = (0..RINGS).map(|_| OnceLock::new()).collect();
    let submitted = AtomicUsize::new(0);
    let release = AtomicBool::new(false);
    let abort = AtomicBool::new(false);
    let deadline = Instant::now() + Duration::from_secs(10);

    // Keep all submitting threads alive and parked until after measurement, cancellation, and
    // reaping: io_uring cancels in-flight operations when their submitting thread exits.
    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(RINGS);
        let mut unpark = UnparkOnDrop {
            release: &release,
            threads: Vec::with_capacity(RINGS),
        };
        for (idx, (ours, _)) in pairs.iter().enumerate() {
            let fd = ours.as_raw_fd();
            let io = &io;
            let slot = &ids[idx];
            let submitted = &submitted;
            let release = &release;
            let abort = &abort;
            let handle = scope.spawn(move || {
                let mut abort_guard = Some(AbortOnDrop(abort));
                let id = io
                    .recv_with(
                        fd,
                        IoBuf {
                            bytes: vec![0; 16],
                            filled: 0,
                        },
                        OpOptions::default(),
                        tagged(idx as u64),
                    )
                    .expect("submit silent recv");
                slot.set(id).expect("unique op slot");
                submitted.fetch_add(1, Ordering::Release);
                if let Some(guard) = abort_guard.take() {
                    forget(guard);
                }
                while !release.load(Ordering::Acquire) {
                    thread::park();
                }
            });
            unpark.threads.push(handle.thread().clone());
            handles.push(handle);
        }

        while submitted.load(Ordering::Acquire) < RINGS {
            assert!(
                !abort.load(Ordering::Acquire),
                "a submitting thread panicked"
            );
            assert!(
                Instant::now() < deadline,
                "submitting threads did not finish submitting"
            );
            thread::yield_now();
        }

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

        for slot in &ids {
            io.cancel(*slot.get().expect("submitted op id"));
        }
        let mut seen = HashSet::with_capacity(RINGS);
        while seen.len() < RINGS {
            assert!(
                Instant::now() < deadline,
                "cancelled operations did not complete"
            );
            io.reap();
            io.pull(
                &mut |frame| {
                    let tag = frame.header().id_hash();
                    assert!(seen.insert(tag), "duplicate completion for ring {tag}");
                },
                &mut |_| false,
                u64::MAX,
            );
        }
        assert_eq!(io.pending(), 0);

        drop(unpark);
        for handle in handles {
            handle.join().unwrap();
        }
    });
}
