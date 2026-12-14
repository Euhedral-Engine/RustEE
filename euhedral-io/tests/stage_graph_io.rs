//! Public-API lifecycle tests for `AsyncIo::{attached, unattached, source, complete_gracefully, complete}`
//! and `DeadLetterHandle` stranding.
#![cfg(all(feature = "async-io", any(target_os = "linux", target_os = "android")))]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "integration tests use local loopback Unix sockets, temp files, and mutexes for test recording"
)]

use std::io::Write;
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixStream;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use euhedral_io::{AsyncIo, AsyncIoOptions, IoBuf};

struct SignalFrame {
    done: Arc<AtomicUsize>,
}

impl Frame for SignalFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.done.fetch_add(1, Ordering::AcqRel);
        Ok(())
    }
}

struct TrackedFrame {
    executed: Arc<AtomicBool>,
    finalized: Arc<AtomicBool>,
    failed: Arc<AtomicBool>,
}

impl Frame for TrackedFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.executed.store(true, Ordering::Release);
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.finalized.store(true, Ordering::Release);
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame.failed.store(true, Ordering::Release);
    }
}

#[derive(Default)]
struct RecordingReceiver {
    ids: Mutex<Vec<u64>>,
    errors: Mutex<Vec<String>>,
    completed: AtomicBool,
    on_complete_calls: AtomicUsize,
}

impl RecordingReceiver {
    fn ids(&self) -> Vec<u64> {
        self.ids.lock().unwrap().clone()
    }

    fn errors(&self) -> Vec<String> {
        self.errors.lock().unwrap().clone()
    }

    fn is_completed(&self) -> bool {
        self.completed.load(Ordering::Acquire)
    }

    fn on_complete_calls(&self) -> usize {
        self.on_complete_calls.load(Ordering::Acquire)
    }
}

impl LatticeTerminal for RecordingReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for RecordingReceiver {
    fn push(&self, frame: FrameBox) {
        self.ids.lock().unwrap().push(frame.header().id_hash());
    }

    fn on_complete(&self) {
        self.completed.store(true, Ordering::Release);
        self.on_complete_calls.fetch_add(1, Ordering::AcqRel);
    }

    fn on_error(&self, error: Failure) {
        self.errors.lock().unwrap().push(error.to_string());
    }
}

struct InlineExec;

impl LatticeTerminal for InlineExec {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for InlineExec {
    fn push(&self, frame: FrameBox) {
        DefaultExecutor::new().run(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn attached_runs_io_on_lattice_and_returns_none_from_source() {
    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut cfg = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    cfg.name = "io-stage-graph-test".into();
    cfg.shard_name = "io-stage-graph-test".into();
    cfg.shutdown_timeout = Duration::from_secs(5);
    cfg.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(cfg).expect("create lattice");
    lattice.start().expect("start lattice");

    let options = AsyncIoOptions {
        partitions: Some(2),
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let io = AsyncIo::attached(&lattice, options).expect("open attached AsyncIo");
    assert!(
        io.source().is_none(),
        "attached AsyncIo returns None from source()"
    );
    // LatticeSource methods are safe no-ops on attached instances.
    assert_eq!(
        io.pull(
            &mut |_| panic!("attached pull is a no-op"),
            &mut |_| false,
            8
        ),
        0
    );
    io.request(8);

    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    let completed = Arc::new(AtomicUsize::new(0));
    let done_counter = completed.clone();
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 16],
            filled: 0,
        },
        Box::new(move |done| {
            let n = done.result.expect("recv ok");
            assert_eq!(&done.buf.bytes[..n], b"hello");
            FrameBox::new(FrameHeader::new(1), SignalFrame { done: done_counter })
        }),
    )
    .expect("submit recv");
    assert_eq!(io.pending(), 1);

    // Initiate graceful shutdown while the recv is still in flight: new work is refused,
    // WorkSources remain open so the lattice still polls the in-flight recv.
    io.complete_gracefully();
    let refused = io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 8],
            filled: 0,
        },
        Box::new(|_| unreachable!("refused submission must not run")),
    );
    assert!(refused.is_err());
    assert!(!io.is_complete(), "must stay open while pending > 0");

    // Unblock the recv; lattice workers poll readiness, execute the completion frame, and close.
    theirs.write_all(b"hello").expect("write hello");
    let deadline = Instant::now() + Duration::from_secs(10);
    while completed.load(Ordering::Acquire) < 1 || !io.is_complete() {
        assert!(
            Instant::now() < deadline,
            "attached AsyncIo did not finish graceful drain (completed={}, pending={}, complete={})",
            completed.load(Ordering::Acquire),
            io.pending(),
            io.is_complete()
        );
        std::thread::yield_now();
    }
    assert_eq!(io.pending(), 0);
    assert!(io.is_complete());

    lattice.close().wait();
}

#[test]
fn unattached_complete_gracefully_keeps_source_open_until_pending_is_zero() {
    let options = AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let io = AsyncIo::unattached(options).expect("open unattached AsyncIo");
    let source = io
        .source()
        .expect("unattached AsyncIo exposes its WorkSource");
    let rx = Arc::new(RecordingReceiver::default());
    source.clone().add_downstream(rx.clone());

    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 16],
            filled: 0,
        },
        Box::new(|done| {
            assert_eq!(done.result.expect("recv ok"), 4);
            FrameBox::new(
                FrameHeader::new(77),
                SignalFrame {
                    done: Arc::new(AtomicUsize::new(0)),
                },
            )
        }),
    )
    .expect("submit recv");
    assert_eq!(io.pending(), 1);

    // Calling complete_gracefully refuses new work immediately but keeps WorkSource open.
    io.complete_gracefully();
    assert!(!io.is_complete());
    assert!(!rx.is_completed());
    let refused = io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 8],
            filled: 0,
        },
        Box::new(|_| unreachable!("refused submission must not run")),
    );
    assert!(refused.is_err());

    // Deliver bytes and drive readiness through `source.request(1)`.
    theirs.write_all(b"done").expect("write done");
    let deadline = Instant::now() + Duration::from_secs(10);
    while rx.ids().is_empty() {
        assert!(Instant::now() < deadline, "recv did not complete");
        source.request(1);
    }
    assert_eq!(rx.ids(), vec![77]);
    assert_eq!(io.pending(), 0);
    // The visit that delivered frame 77 leaves the gracefully closing source to end on the next empty visit.
    source.request(1);
    assert!(io.is_complete());
    assert!(rx.is_completed());
    assert_eq!(rx.on_complete_calls(), 1);

    // Idempotent second call does not double-notify downstream.
    io.complete_gracefully();
    assert_eq!(rx.on_complete_calls(), 1);
}

#[test]
fn complete_gracefully_with_zero_pending_completes_on_first_empty_visit() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open unattached");
    let source = io.source().expect("unattached source");
    let rx = Arc::new(RecordingReceiver::default());
    source.clone().add_downstream(rx.clone());

    assert_eq!(io.pending(), 0);
    assert!(!io.is_complete());
    io.complete_gracefully();
    assert!(!io.is_complete());
    assert!(!rx.is_completed());
    source.request(1);
    assert!(io.is_complete());
    assert!(rx.is_completed());
    assert_eq!(rx.on_complete_calls(), 1);
}

#[test]
fn forced_complete_sends_unhanded_alive_frames_to_dead_letters_without_running_lifecycle() {
    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_clone = seen.clone();
    let dl_queue = Arc::new(QueueIngestSink::new());
    let handle = DeadLetterHandle::new(dl_queue.clone(), move |frame, reason| {
        seen_clone
            .lock()
            .unwrap()
            .push((frame.header().id_hash(), reason));
    });
    dl_queue.delegate().add_downstream(Arc::new(InlineExec));

    let options = AsyncIoOptions {
        dead_letters: Some(handle),
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let io = AsyncIo::unattached(options).expect("open unattached");

    let executed = Arc::new(AtomicBool::new(false));
    let finalized = Arc::new(AtomicBool::new(false));
    let failed = Arc::new(AtomicBool::new(false));

    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    theirs.write_all(b"abcd").expect("write abcd");
    let (e, f, fl) = (executed.clone(), finalized.clone(), failed.clone());
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 16],
            filled: 0,
        },
        Box::new(move |done| {
            assert_eq!(done.result.expect("recv ok"), 4);
            FrameBox::new(
                FrameHeader::new(909),
                TrackedFrame {
                    executed: e,
                    finalized: f,
                    failed: fl,
                },
            )
        }),
    )
    .expect("submit recv");

    // Reap the completion into the completed queue without pulling it out.
    let deadline = Instant::now() + Duration::from_secs(10);
    while io.reap() == 0 {
        assert!(Instant::now() < deadline, "recv did not reap");
    }
    assert_eq!(io.pending(), 1);

    // Forced complete drains the stranded alive frame to DeadLetterHandle without calling lifecycle methods.
    io.complete();
    assert!(io.is_complete());
    assert!(!executed.load(Ordering::Acquire));
    assert!(!finalized.load(Ordering::Acquire));
    assert!(!failed.load(Ordering::Acquire));

    dl_queue.delegate().request(u64::MAX);
    assert_eq!(
        *seen.lock().unwrap(),
        vec![(909, DeadLetterReason::SourceDropped)]
    );
    assert!(!executed.load(Ordering::Acquire));
    assert!(!finalized.load(Ordering::Acquire));
    assert!(!failed.load(Ordering::Acquire));
}

#[test]
fn attached_add_downstream_delivers_already_attached_error() {
    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut cfg = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    cfg.name = "io-attached-err-test".into();
    cfg.shard_name = "io-attached-err-test".into();
    cfg.shutdown_timeout = Duration::from_secs(5);
    cfg.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(cfg).expect("create lattice");
    lattice.start().expect("start lattice");

    let io = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open attached");
    let rx = Arc::new(RecordingReceiver::default());
    io.clone().add_downstream(rx.clone());
    assert_eq!(
        rx.errors().len(),
        1,
        "add_downstream on attached AsyncIo must notify on_error with AlreadyAttached"
    );

    io.complete_gracefully();
    lattice.close().wait();
}

#[test]
fn unattached_add_upstream_on_lattice_runs_io_without_completing_on_attach() {
    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut cfg = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    cfg.name = "io-compat-upstream-test".into();
    cfg.shard_name = "io-compat-upstream-test".into();
    cfg.shutdown_timeout = Duration::from_secs(5);
    cfg.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(cfg).expect("create lattice");
    lattice.start().expect("start lattice");

    let options = AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let io = AsyncIo::unattached(options).expect("open unattached");
    lattice
        .add_upstream(io.clone())
        .expect("add unattached AsyncIo upstream");
    assert!(
        !io.is_complete(),
        "lattice.add_upstream(io) must not complete AsyncIo on attach"
    );

    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    let completed = Arc::new(AtomicUsize::new(0));
    let done_counter = completed.clone();
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 16],
            filled: 0,
        },
        Box::new(move |done| {
            let n = done.result.expect("recv ok");
            assert_eq!(&done.buf.bytes[..n], b"compat");
            FrameBox::new(FrameHeader::new(55), SignalFrame { done: done_counter })
        }),
    )
    .expect("submit recv after add_upstream");

    theirs.write_all(b"compat").expect("write compat");
    let deadline = Instant::now() + Duration::from_secs(10);
    while completed.load(Ordering::Acquire) < 1 {
        assert!(Instant::now() < deadline, "compat upstream recv timed out");
        std::thread::yield_now();
    }
    assert_eq!(io.pending(), 0);

    io.complete_gracefully();
    while !io.is_complete() {
        assert!(
            Instant::now() < deadline,
            "compat upstream did not complete"
        );
        std::thread::yield_now();
    }
    assert!(io.is_complete());
    lattice.close().wait();
}

#[test]
fn pull_decrements_pending_before_invoking_consumer() {
    let options = AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let io = AsyncIo::unattached(options).expect("open unattached");
    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    theirs.write_all(b"xy").expect("write xy");
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 8],
            filled: 0,
        },
        Box::new(|done| {
            assert_eq!(done.result.expect("recv ok"), 2);
            FrameBox::new(
                FrameHeader::new(808),
                SignalFrame {
                    done: Arc::new(AtomicUsize::new(0)),
                },
            )
        }),
    )
    .expect("submit recv");

    let deadline = Instant::now() + Duration::from_secs(10);
    while io.reap() == 0 {
        assert!(Instant::now() < deadline, "recv did not reap");
    }
    assert_eq!(io.pending(), 1);

    let mut pending_inside_consumer = usize::MAX;
    let pulled = io.pull(
        &mut |_frame| {
            pending_inside_consumer = io.pending();
        },
        &mut |_| false,
        1,
    );
    assert_eq!(pulled, 1);
    assert_eq!(
        pending_inside_consumer, 0,
        "pull must decrement pending before invoking consumer"
    );
}

/// A callback that counts its runs, after checking that no operation of `io` is still pending.
fn counting(io: &Arc<AsyncIo>, count: &Arc<AtomicUsize>) -> Box<dyn FnOnce() + Send> {
    let (io, count) = (Arc::downgrade(io), count.clone());
    Box::new(move || {
        if let Some(io) = io.upgrade() {
            assert_eq!(
                io.pending(),
                0,
                "the callback ran with an operation pending"
            );
        }
        count.fetch_add(1, Ordering::SeqCst);
    })
}

#[test]
fn on_complete_waits_for_the_pending_operation_of_a_graceful_completion() {
    let options = AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let io = AsyncIo::unattached(options).expect("open unattached AsyncIo");
    let source = io.source().expect("unattached AsyncIo exposes its source");
    source
        .clone()
        .add_downstream(Arc::new(RecordingReceiver::default()));
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(io.on_complete(counting(&io, &fired)).is_ok());

    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 16],
            filled: 0,
        },
        Box::new(|_| {
            FrameBox::new(
                FrameHeader::new(78),
                SignalFrame {
                    done: Arc::new(AtomicUsize::new(0)),
                },
            )
        }),
    )
    .expect("submit recv");
    io.complete_gracefully();
    assert_eq!(io.pending(), 1);
    assert_eq!(fired.load(Ordering::SeqCst), 0, "the recv is still pending");

    theirs.write_all(b"done").expect("write done");
    let deadline = Instant::now() + Duration::from_secs(10);
    while fired.load(Ordering::SeqCst) == 0 {
        assert!(Instant::now() < deadline, "the callback never ran");
        source.request(1);
    }
    assert_eq!(io.pending(), 0);
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    io.complete_gracefully();
    io.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "never twice");
}

#[test]
fn on_complete_fires_once_after_a_forced_completion_and_at_once_when_registered_late() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open unattached");
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(io.on_complete(counting(&io, &fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 0);
    io.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    io.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "never twice");
    assert!(io.on_complete(counting(&io, &fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 2, "registered after: at once");
}

#[test]
fn on_complete_fires_on_first_empty_visit_when_a_graceful_completion_has_nothing_pending() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open unattached");
    let source = io.source().expect("unattached source");
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(io.on_complete(counting(&io, &fired)).is_ok());
    io.complete_gracefully();
    assert_eq!(fired.load(Ordering::SeqCst), 0);
    source.pull(&mut |_| {}, &mut |_| false, 1);
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}

#[test]
fn hand_driven_reap_and_pull_complete_gracefully_when_idle_and_after_in_flight_op() {
    // 1. Idle hand-driven AsyncIo (no source() or add_downstream): reap() finishes graceful close.
    let idle = AsyncIo::unattached(AsyncIoOptions::default()).expect("open unattached");
    let idle_fired = Arc::new(AtomicUsize::new(0));
    assert!(idle.on_complete(counting(&idle, &idle_fired)).is_ok());
    idle.complete_gracefully();
    assert!(!idle.is_complete());
    assert_eq!(idle_fired.load(Ordering::SeqCst), 0);
    assert_eq!(idle.reap(), 0);
    assert!(idle.is_complete());
    assert_eq!(idle_fired.load(Ordering::SeqCst), 1);

    // 2. Hand-driven AsyncIo with an in-flight op: reap() + pull() drains op, next reap() completes.
    let options = AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let io = AsyncIo::unattached(options).expect("open unattached");
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(io.on_complete(counting(&io, &fired)).is_ok());

    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 16],
            filled: 0,
        },
        Box::new(|done| {
            assert_eq!(done.result.expect("recv ok"), 4);
            FrameBox::new(
                FrameHeader::new(88),
                SignalFrame {
                    done: Arc::new(AtomicUsize::new(0)),
                },
            )
        }),
    )
    .expect("submit recv");

    io.complete_gracefully();
    assert!(!io.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 0);

    theirs.write_all(b"done").expect("write done");
    let deadline = Instant::now() + Duration::from_secs(10);
    while io.reap() == 0 {
        assert!(Instant::now() < deadline, "reap never observed recv");
        std::thread::yield_now();
    }
    let mut pulled_ids = Vec::new();
    let pulled = io.pull(
        &mut |frame| pulled_ids.push(frame.header().id_hash()),
        &mut |_| false,
        8,
    );
    assert_eq!(pulled, 1);
    assert_eq!(pulled_ids, vec![88]);
    assert_eq!(io.pending(), 0);

    assert_eq!(io.reap(), 0);
    assert!(io.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}
