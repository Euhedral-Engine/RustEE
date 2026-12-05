//! `AsyncIo` hands out in `request` and `pull`; reaping is a frame's work.
//!
//! `request` and `pull` do no heavy or high-frequency work: a worker that executes a frame can be measured, and
//! the workers learn the shape of the workload from the frames they execute. Reaping asks the kernel (a system call
//! and a lock) at every visit, so `request` and `pull` only pass on what was already reaped, and push one key frame whose `execute` reaps
//! (looks at the kernel's completions and calls each operation's continuation). The tests play the
//! worker: they keep what the source pushes and run it.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its records"
)]
#![cfg(all(feature = "async-io", any(target_os = "linux", target_os = "android")))]
// Fixtures write files synchronously, outside any lattice.
#![allow(clippy::disallowed_methods)]

mod common;

use std::cell::Cell;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_io::{AsyncIo, IoBuf};

thread_local! {
    /// This thread is executing a frame: what a lattice worker is doing when it runs one.
    static IN_FRAME: Cell<bool> = const { Cell::new(false) };
}

/// A receiver that keeps what the source pushes, to be run by the test as a worker would.
#[derive(Default)]
struct Keep {
    frames: Mutex<Vec<FrameBox>>,
}

impl Keep {
    /// Runs every frame kept, as a worker's executor does, and returns how many.
    fn run(&self) -> usize {
        self.run_noting().len()
    }

    /// Runs every frame kept, and returns each one's id hash, routing hash and whether it is ordered, as it was pushed.
    fn run_noting(&self) -> Vec<(u64, u64, bool)> {
        let frames = std::mem::take(&mut *self.frames.lock().unwrap());
        let mut pushed = Vec::with_capacity(frames.len());
        for frame in frames {
            pushed.push((
                frame.header().id_hash(),
                frame.header().routing_hash(),
                frame.header().is_ordered(),
            ));
            IN_FRAME.set(true);
            common::strict::run_strictly(frame);
            IN_FRAME.set(false);
        }
        pushed
    }

    fn kept(&self) -> usize {
        self.frames.lock().unwrap().len()
    }
}

impl LatticeTerminal for Keep {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Keep {
    fn push(&self, frame: FrameBox) {
        self.frames.lock().unwrap().push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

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

fn a_request_and_a_pull_reap_nothing_and_the_key_frame_does_on(open: fn() -> Arc<AsyncIo>) {
    use std::os::fd::AsRawFd;
    let (_guard, file) = temp_file("key", &[7; 4096]);
    let io = open();
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());

    // The continuation is called by whoever reaps: it must be a frame's execution, never a request or a pull.
    let continued = Arc::new(AtomicUsize::new(0));
    let c = continued.clone();
    io.read(
        file.as_raw_fd(),
        0,
        IoBuf {
            bytes: vec![0; 64],
            filled: 0,
        },
        Box::new(move |done| {
            assert!(
                IN_FRAME.get(),
                "a continuation was called outside a frame's execution (in a request or a pull)"
            );
            assert_eq!(done.result.unwrap(), 64);
            c.fetch_add(1, Ordering::AcqRel);
            FrameBox::new(FrameHeader::new(1), Ended)
        }),
    )
    .unwrap();
    assert_eq!(io.pending(), 1);

    let deadline = Instant::now() + Duration::from_secs(10);
    let mut delivered = 0;
    while delivered == 0 {
        assert!(Instant::now() < deadline, "the read did not complete");
        // Neither call reaps: whatever the kernel has finished stays in its queue.
        io.request(8);
        let mut pulled = 0;
        io.pull(&mut |_| pulled += 1, &mut |_| false, 8);
        assert_eq!(
            continued.load(Ordering::Acquire) - delivered,
            0,
            "a request or a pull reaped"
        );
        // The frames the request pushed are run by the "worker": the key reaps, and what it reaped is
        // handed out by the requests that follow.
        if keep.run() > 0 {
            io.request(8);
            delivered += keep.run();
        }
        delivered += pulled;
    }
    assert_eq!(continued.load(Ordering::Acquire), 1);
    assert_eq!(io.pending(), 0);
}

#[test]
fn a_request_and_a_pull_reap_nothing_and_the_key_frame_does() {
    for open in common::engines() {
        a_request_and_a_pull_reap_nothing_and_the_key_frame_does_on(open);
    }
}

/// The key frames a source pushes for `PUSHES` submissions, each submission followed by one request and a run of what
/// the request pushed.
fn key_frames_pushed_by_requests<const PUSHES: usize>(
    io: &Arc<AsyncIo>,
    streams: &mut Vec<std::os::unix::net::UnixStream>,
) -> Vec<(u64, u64, bool)> {
    use std::os::fd::AsRawFd;
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());
    let mut pushed = Vec::with_capacity(PUSHES);
    for _ in 0..PUSHES {
        // A receive nobody feeds stays in flight, and a new submission is something new for the key to look at.
        let (ours, theirs) = std::os::unix::net::UnixStream::pair().unwrap();
        io.recv(
            ours.as_raw_fd(),
            IoBuf {
                bytes: vec![0; 16],
                filled: 0,
            },
            Box::new(|_| FrameBox::new(FrameHeader::new(3), Ended)),
        )
        .unwrap();
        streams.extend([ours, theirs]);
        io.request(1);
        let frames = keep.run_noting();
        assert_eq!(frames.len(), 1, "a request pushes the key and nothing else");
        pushed.extend(frames);
    }
    pushed
}

fn two_sources_spread_their_key_frames_on(open: fn() -> Arc<AsyncIo>) {
    const PUSHES: usize = 8;
    let (a, b) = (open(), open());
    // The streams outlive the receives in flight.
    let mut streams = Vec::new();
    let from_a = key_frames_pushed_by_requests::<PUSHES>(&a, &mut streams);
    let from_b = key_frames_pushed_by_requests::<PUSHES>(&b, &mut streams);

    assert_ne!(
        from_a[0].0, from_b[0].0,
        "distinct sources must not share a key frame id hash"
    );
    for (source, pushed) in [("A", &from_a), ("B", &from_b)] {
        assert!(
            pushed.iter().all(|(id, ..)| *id == pushed[0].0),
            "source {source} pushes one key frame"
        );
        assert!(
            pushed.iter().all(|(_, _, ordered)| !ordered),
            "source {source}'s key frame is unordered"
        );
        for k in 1..PUSHES {
            assert_ne!(
                pushed[k - 1].1,
                pushed[k].1,
                "source {source} must advance its routing hash"
            );
        }
    }
    for k in 0..PUSHES {
        assert_ne!(from_a[k].1, from_b[k].1, "two sources collided on push {k}");
    }
    let first_xor = from_a[0].1 ^ from_b[0].1;
    assert!(
        (1..PUSHES).any(|k| (from_a[k].1 ^ from_b[k].1) != first_xor),
        "routing hashes across sources must not differ only by a constant XOR"
    );
}

#[test]
fn two_sources_spread_their_key_frames_across_workers() {
    for open in common::engines() {
        two_sources_spread_their_key_frames_on(open);
    }
}

fn no_key_frame_is_pushed_while_nothing_is_in_flight_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());
    for _ in 0..4 {
        io.request(8);
    }
    assert_eq!(keep.kept(), 0, "the absence of work is the signal");
}

#[test]
fn no_key_frame_is_pushed_while_nothing_is_in_flight() {
    for open in common::engines() {
        no_key_frame_is_pushed_while_nothing_is_in_flight_on(open);
    }
}

fn an_operation_that_never_ends_is_reaped_ever_less_often_on(open: fn() -> Arc<AsyncIo>) {
    use std::io::Write;
    use std::os::fd::AsRawFd;
    let (ours, theirs) = std::os::unix::net::UnixStream::pair().unwrap();
    let io = open();
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 16],
            filled: 0,
        },
        Box::new(|done| {
            assert_eq!(done.result.unwrap(), 4);
            FrameBox::new(FrameHeader::new(3), Ended)
        }),
    )
    .unwrap();
    // A worker that finds nothing parks only if the handle it visits reads unproductive: a visit that pushes a
    // frame does not. Between reaps a visit pushes nothing.
    let started = Instant::now();
    let mut visits = 0_u32;
    let mut pushes = 0;
    while started.elapsed() < Duration::from_millis(30) {
        if visits.is_multiple_of(2) {
            io.pull(&mut |_| panic!("nothing ended"), &mut |_| false, 8);
        } else {
            io.request(8);
        }
        visits += 1;
        pushes += keep.run();
    }
    let elapsed = started.elapsed().as_micros() as usize;
    assert!(pushes >= 4, "it is still reaped ({pushes})");
    // The window between reaps grows from 16 us to 100 us, whatever the visit rate: after the first four, one per
    // 100 us of the run at most.
    assert!(
        pushes <= 6 + elapsed / 100,
        "{pushes} reaps in {elapsed} us and {visits} visits: the back-off did not grow"
    );
    // The peer sends: a new operation resets the back-off, and the data is found within the window.
    (&theirs).write_all(b"ping").unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    while io.pending() > 0 {
        assert!(Instant::now() < deadline, "the receive did not complete");
        io.pull(&mut |_| {}, &mut |_| false, 8);
        io.request(8);
        keep.run();
    }
}

#[test]
fn an_operation_that_never_ends_is_reaped_ever_less_often() {
    for open in common::engines() {
        an_operation_that_never_ends_is_reaped_ever_less_often_on(open);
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

fn a_pull_pushes_and_hands_out_no_key_a_request_pushes_it_and_a_key_out_is_never_out_twice_on(
    open: fn() -> Arc<AsyncIo>,
) {
    use std::os::fd::AsRawFd;
    let (ours, _theirs) = std::os::unix::net::UnixStream::pair().unwrap();
    let io = open();
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 16],
            filled: 0,
        },
        Box::new(|_| FrameBox::new(FrameHeader::new(3), Ended)),
    )
    .unwrap();
    // The reap is wanted (a submission) and the frame is home: a pull, whatever it is asked, hands out and pushes
    // nothing. The reap is long (a system call, a lock, the application's continuations), so only a request sends it.
    for demand in [1, 8, u64::MAX] {
        for stop in [false, true] {
            assert_eq!(
                io.pull(
                    &mut |_| panic!("a key is not handed out by a pull"),
                    &mut |_| stop,
                    demand
                ),
                0
            );
        }
    }
    assert_eq!(keep.kept(), 0, "no pull pushed it");
    io.request(1);
    assert_eq!(keep.kept(), 1, "a request pushes it");
    // It is out: neither another request nor a pull sends a second.
    io.request(1);
    io.pull(
        &mut |_| panic!("a key is not handed out by a pull"),
        &mut |_| false,
        8,
    );
    assert_eq!(keep.kept(), 1);
}

#[test]
fn a_pull_pushes_and_hands_out_no_key_a_request_pushes_it_and_a_key_out_is_never_out_twice() {
    for open in common::engines() {
        a_pull_pushes_and_hands_out_no_key_a_request_pushes_it_and_a_key_out_is_never_out_twice_on(
            open,
        );
    }
}

fn a_reap_that_runs_while_a_pull_holds_the_hand_out_leaves_the_pushing_to_a_request_on(
    open: fn() -> Arc<AsyncIo>,
) {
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
    // Reaps until `n` more operations have been reaped, as the key frame's worker would.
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
            // The worker that ran the reap frame while this pull holds the hand-out: a request banks demand, and a
            // reap finds one more. Neither can enter the hand-out, so what they leave is the next call's.
            io.request(8);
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
    // The next request serves what waited, within the demand it banked.
    io.request(1);
    assert_eq!(keep.kept(), 3);
}

#[test]
fn a_reap_that_runs_while_a_pull_holds_the_hand_out_leaves_the_pushing_to_a_request() {
    for open in common::engines() {
        a_reap_that_runs_while_a_pull_holds_the_hand_out_leaves_the_pushing_to_a_request_on(open);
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

    // Pull the first reaped frame and stop on the second: the second stays in `out.held`, while
    // the third and fourth stay in `out.ready`.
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

    // Dropping the last `Arc<AsyncIo>` drops every reaped frame still in `out.held` and
    // `out.ready` plainly, in hand-out order, and runs no lifecycle method on any.
    drop(io);

    assert_eq!(
        *record.dropped.lock().unwrap(),
        order[1..],
        "dropping AsyncIo must drop held and ready frames in hand-out order"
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

    // With zero banked demand, reaping still drains all completed operations from the engine and
    // pushes nothing downstream.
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

    // `request(2)` pushes exactly 2 frames downstream, leaving the other 2 queued in `ready`.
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
