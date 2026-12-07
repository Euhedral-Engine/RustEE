//! `AsyncIo` readiness polling, hand-driven reaping, demand bounds, and drop cleanup.
//!
//! `pull` drains only already-reaped frames without polling the engine. `request` polls through
//! `WorkSource::readiness` within the requested demand and emits ready continuation frames
//! directly downstream in one hop.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its records"
)]
#![cfg(all(feature = "async-io", any(target_os = "linux", target_os = "android")))]
// Fixtures write files synchronously, outside any lattice.
#![allow(clippy::disallowed_methods)]

mod common;

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::LatticeSource;
use euhedral_io::{AsyncIo, IoBuf};

use common::Keep;

/// The continuation's frame: it has no work, it only shows the continuation ran.
struct Ended;

impl Frame for Ended {}

struct TempFile(PathBuf);

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// A file of `content` in a scratch directory under the target directory.
fn temp_file(name: &str, content: &[u8]) -> (TempFile, std::fs::File) {
    // Without `TEST_TMPDIR`, scratch goes beside the test binary (`target/<profile>/deps/<name>`),
    // never /tmp or $HOME.
    let dir = common::scratch::test_scratch_dir(|| {
        std::env::current_exe()
            .expect("the test binary's path")
            .parent()
            .and_then(std::path::Path::parent)
            .expect("a target directory")
            .join("euhedral-io-scratch")
    });
    let path = dir.join(format!("{name}-{}", std::process::id()));
    std::fs::write(&path, content).unwrap();
    let file = std::fs::File::open(&path).unwrap();
    (TempFile(path), file)
}

fn pull_never_polls_engine_and_request_emits_directly_on(open: fn() -> Arc<AsyncIo>) {
    use std::io::Write;
    use std::os::fd::AsRawFd;
    use std::os::unix::net::UnixStream;
    let (ours, mut theirs) = UnixStream::pair().unwrap();
    theirs.write_all(&[7; 64]).unwrap();
    let io = open();
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());

    let continued = Arc::new(AtomicUsize::new(0));
    let c = continued.clone();
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 64],
            filled: 0,
        },
        Box::new(move |done| {
            assert_eq!(done.result.unwrap(), 64);
            c.fetch_add(1, Ordering::AcqRel);
            FrameBox::new(FrameHeader::new(42), Ended)
        }),
    )
    .unwrap();
    assert_eq!(io.pending(), 1);

    // `pull` never polls the engine or pushes downstream.
    for demand in [1, 8, u64::MAX] {
        assert_eq!(
            io.pull(
                &mut |_| panic!("pull must not poll the engine"),
                &mut |_| false,
                demand
            ),
            0
        );
    }
    assert_eq!(continued.load(Ordering::Acquire), 0);
    assert_eq!(keep.kept(), 0);

    // `request` polls through `WorkSource::readiness` and emits the user frame directly in 1 hop.
    let deadline = Instant::now() + Duration::from_secs(10);
    while keep.kept() == 0 {
        assert!(Instant::now() < deadline, "the recv did not complete");
        io.request(8);
    }
    let frames = keep.take();
    assert_eq!(frames.len(), 1);
    assert_eq!(frames[0].header().id_hash(), 42);
    assert_eq!(continued.load(Ordering::Acquire), 1);
    assert_eq!(io.pending(), 0);
}

#[test]
fn pull_never_polls_engine_and_request_emits_directly() {
    for open in common::engines() {
        pull_never_polls_engine_and_request_emits_directly_on(open);
    }
}

fn no_frame_is_pushed_while_nothing_is_in_flight_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());
    for _ in 0..4 {
        io.request(8);
    }
    assert_eq!(keep.kept(), 0, "the absence of work is the signal");
}

#[test]
fn no_frame_is_pushed_while_nothing_is_in_flight() {
    for open in common::engines() {
        no_frame_is_pushed_while_nothing_is_in_flight_on(open);
    }
}

fn a_continuation_that_panics_loses_its_operation_and_not_the_others_on(
    open: fn() -> Arc<AsyncIo>,
) {
    use std::os::fd::AsRawFd;
    let (_guard, file) = temp_file("panic", &[7; 4096]);
    let io = open();
    let buf = || IoBuf {
        bytes: vec![0; 64],
        filled: 0,
    };
    let ran = Arc::new(AtomicUsize::new(0));
    io.read(
        file.as_raw_fd(),
        0,
        buf(),
        Box::new(|_| panic!("a continuation failed")),
    )
    .unwrap();
    let r = ran.clone();
    io.read(
        file.as_raw_fd(),
        0,
        buf(),
        Box::new(move |_| {
            r.fetch_add(1, Ordering::AcqRel);
            FrameBox::new(FrameHeader::new(2), Ended)
        }),
    )
    .unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut handed = 0;
    while io.pending() > 0 {
        assert!(Instant::now() < deadline, "the operations did not drain");
        // The reap does not unwind: the panicking operation is counted and dropped, and no consumer sees a frame
        // for it (only the second operation's reaches the consumer).
        io.reap();
        io.pull(&mut |_| handed += 1, &mut |_| false, 8);
    }
    assert_eq!(
        handed, 1,
        "the consumer sees the second operation's frame only"
    );
    assert_eq!(ran.load(Ordering::Acquire), 1);
    assert_eq!(io.panicked(), 1);
}

#[test]
fn a_continuation_that_panics_loses_its_operation_and_not_the_others() {
    for open in common::engines() {
        a_continuation_that_panics_loses_its_operation_and_not_the_others_on(open);
    }
}

fn request_respects_demand_limit_directly_on(open: fn() -> Arc<AsyncIo>) {
    use std::io::Write;
    use std::os::fd::AsRawFd;
    use std::os::unix::net::UnixStream;
    let io = open();
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());

    let mut pairs = Vec::new();
    for id in [1_u64, 2, 3] {
        let (ours, mut theirs) = UnixStream::pair().unwrap();
        theirs.write_all(&[5; 64]).unwrap();
        io.recv(
            ours.as_raw_fd(),
            IoBuf {
                bytes: vec![0; 64],
                filled: 0,
            },
            Box::new(move |_| FrameBox::new(FrameHeader::new(id), Ended)),
        )
        .unwrap();
        pairs.push((ours, theirs));
    }

    // Request 1 frame at a time: each request emits at most 1 user frame directly.
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut received = Vec::new();
    while received.len() < 3 {
        assert!(Instant::now() < deadline, "recvs did not complete");
        io.request(1);
        let batch = keep.take();
        assert!(
            batch.len() <= 1,
            "request(1) must emit at most 1 frame, got {}",
            batch.len()
        );
        for frame in batch {
            received.push(frame.header().id_hash());
        }
    }
    received.sort();
    assert_eq!(received, vec![1, 2, 3]);
    assert_eq!(io.pending(), 0);
    drop(pairs);
}

#[test]
fn request_respects_demand_limit_directly() {
    for open in common::engines() {
        request_respects_demand_limit_directly_on(open);
    }
}

fn reap_during_pull_leaves_pushing_to_request_on(open: fn() -> Arc<AsyncIo>) {
    use std::os::fd::AsRawFd;
    let (_guard, file) = temp_file("held", &[7; 4096]);
    let io = open();
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());
    let read = |id: u64| {
        io.read(
            file.as_raw_fd(),
            0,
            IoBuf {
                bytes: vec![0; 64],
                filled: 0,
            },
            Box::new(move |_| FrameBox::new(FrameHeader::new(id), Ended)),
        )
        .unwrap();
    };
    let reap = |n: usize| {
        let deadline = Instant::now() + Duration::from_secs(10);
        let mut reaped = 0;
        while reaped < n {
            assert!(Instant::now() < deadline, "the reads did not complete");
            reaped += io.reap();
        }
    };
    for id in [1, 2, 3] {
        read(id);
    }
    reap(3);
    let mut handed = 0;
    io.pull(
        &mut |_| {
            handed += 1;
            if handed > 1 {
                return;
            }
            // Reaping while pull holds the completed consumer still queues into `completed` without
            // pushing downstream; a pull never pushes.
            read(4);
            reap(1);
        },
        &mut |_| false,
        1,
    );
    assert_eq!(handed, 1);
    assert_eq!(
        keep.kept(),
        0,
        "the pull's release pushed nothing: a pull never pushes"
    );
    // The next request drains the 3 remaining frames from `completed` directly downstream.
    io.request(8);
    assert_eq!(keep.kept(), 3);
    assert_eq!(io.pending(), 0);
}

#[test]
fn reap_during_pull_leaves_pushing_to_request() {
    for open in common::engines() {
        reap_during_pull_leaves_pushing_to_request_on(open);
    }
}

#[derive(Default)]
struct FinalizerRecord {
    executed: Mutex<Vec<u64>>,
    finished: Mutex<Vec<u64>>,
    failed: Mutex<Vec<u64>>,
    dropped: Mutex<Vec<u64>>,
}

struct TrackedEnded {
    id: u64,
    record: Arc<FinalizerRecord>,
}

impl Drop for TrackedEnded {
    fn drop(&mut self) {
        self.record.dropped.lock().unwrap().push(self.id);
    }
}

impl Frame for TrackedEnded {
    fn execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError> {
        self.record.executed.lock().unwrap().push(header.id_hash());
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame
            .record
            .finished
            .lock()
            .unwrap()
            .push(frame.header().id_hash());
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame
            .record
            .failed
            .lock()
            .unwrap()
            .push(frame.header().id_hash());
    }
}

fn dropping_async_io_drops_reaped_held_and_ready_frames_plainly_on(open: fn() -> Arc<AsyncIo>) {
    use std::os::fd::AsRawFd;
    let (_guard, file) = temp_file("drop-front", &[7; 4096]);
    let io = open();
    let record = Arc::new(FinalizerRecord::default());
    let reaped_order = Arc::new(Mutex::new(Vec::new()));

    for id in [1_u64, 2, 3, 4] {
        let record = record.clone();
        let reaped_order = reaped_order.clone();
        io.read(
            file.as_raw_fd(),
            0,
            IoBuf {
                bytes: vec![0; 64],
                filled: 0,
            },
            Box::new(move |done| {
                assert_eq!(done.result.unwrap(), 64);
                reaped_order.lock().unwrap().push(id);
                FrameBox::new(FrameHeader::new(id), TrackedEnded { id, record })
            }),
        )
        .unwrap();
    }

    let deadline = Instant::now() + Duration::from_secs(10);
    let mut reaped = 0;
    while reaped < 4 {
        assert!(Instant::now() < deadline, "the reads did not complete");
        reaped += io.reap();
    }
    let order = reaped_order.lock().unwrap().clone();
    assert_eq!(order.len(), 4);

    // Pull the first reaped frame and stop on the second: `drain_while` leaves `order[1..]` queued.
    let stop_id = order[1];
    let mut handed = Vec::new();
    let pulled = io.pull(
        &mut |frame| handed.push(frame),
        &mut |frame| frame.header().id_hash() == stop_id,
        8,
    );
    assert_eq!(pulled, 1);
    assert_eq!(handed[0].header().id_hash(), order[0]);
    assert!(record.finished.lock().unwrap().is_empty());

    // Dropping the last `Arc<AsyncIo>` drops every queued frame plainly, in hand-out order,
    // without calling any lifecycle method.
    drop(io);

    assert_eq!(
        *record.dropped.lock().unwrap(),
        order[1..],
        "dropping AsyncIo must drop remaining queued frames in hand-out order"
    );
    assert!(record.finished.lock().unwrap().is_empty());
    assert!(record.executed.lock().unwrap().is_empty());
    assert!(record.failed.lock().unwrap().is_empty());
}

#[test]
fn dropping_async_io_drops_reaped_held_and_ready_frames_plainly() {
    for open in common::engines() {
        dropping_async_io_drops_reaped_held_and_ready_frames_plainly_on(open);
    }
}

fn reap_drains_completed_operations_with_zero_demand_while_request_caps_delivery_on(
    open: fn() -> Arc<AsyncIo>,
) {
    use std::os::fd::AsRawFd;
    let (_guard, file) = temp_file("reap-demand", &[9; 4096]);
    let io = open();
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());
    let record = Arc::new(FinalizerRecord::default());
    let reaped_order = Arc::new(Mutex::new(Vec::new()));

    for id in [11_u64, 12, 13, 14] {
        let record = record.clone();
        let reaped_order = reaped_order.clone();
        io.read(
            file.as_raw_fd(),
            0,
            IoBuf {
                bytes: vec![0; 64],
                filled: 0,
            },
            Box::new(move |done| {
                assert_eq!(done.result.unwrap(), 64);
                reaped_order.lock().unwrap().push(id);
                FrameBox::new(FrameHeader::new(id), TrackedEnded { id, record })
            }),
        )
        .unwrap();
    }

    // With zero demand, reaping still drains all completed operations from the engine and pushes
    // nothing downstream.
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut reaped = 0;
    while reaped < 4 {
        assert!(Instant::now() < deadline, "the reads did not complete");
        reaped += io.reap();
    }
    let order = reaped_order.lock().unwrap().clone();
    assert_eq!(order.len(), 4);
    assert_eq!(keep.kept(), 0);
    assert_eq!(io.pending(), 4);

    // `request(2)` pushes exactly 2 frames downstream, leaving the other 2 queued.
    io.request(2);
    assert_eq!(keep.kept(), 2);
    assert_eq!(io.pending(), 2);

    // Dropping `io` drops the 2 un-handed-out frames plainly.
    drop(io);
    assert_eq!(*record.dropped.lock().unwrap(), order[2..]);
    assert!(record.finished.lock().unwrap().is_empty());
    assert!(record.executed.lock().unwrap().is_empty());
    assert!(record.failed.lock().unwrap().is_empty());
}

#[test]
fn reap_drains_completed_operations_with_zero_demand_while_request_caps_delivery() {
    for open in common::engines() {
        reap_drains_completed_operations_with_zero_demand_while_request_caps_delivery_on(open);
    }
}
