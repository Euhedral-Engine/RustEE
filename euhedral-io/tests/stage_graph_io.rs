//! Public-API lifecycle tests for `AsyncIo::{attached, unattached, source, complete_gracefully, complete}`
//! and `DeadLetterHandle` stranding.
#![cfg(all(feature = "async-io", any(target_os = "linux", target_os = "android")))]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "integration tests use local loopback Unix sockets, temp files, and mutexes for test recording"
)]

use std::io::Write;
use std::net::SocketAddr;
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
use euhedral_io::{AsyncIo, AsyncIoOptions, Cancelled, IoBuf, OpOptions, UdpSocketOptions};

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

struct PendingCheckReceiver {
    io: Arc<AsyncIo>,
    pushed: AtomicUsize,
    complete_gracefully_on_push: bool,
}

impl LatticeTerminal for PendingCheckReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for PendingCheckReceiver {
    fn push(&self, _frame: FrameBox) {
        assert_eq!(
            self.io.pending(),
            0,
            "pending must be decremented before pushing completion downstream"
        );
        self.pushed.fetch_add(1, Ordering::SeqCst);
        if self.complete_gracefully_on_push {
            self.io.complete_gracefully();
        }
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn request_direct_readiness_decrements_pending_before_pushing_to_downstream() {
    let options = AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let io = AsyncIo::unattached(options).expect("open unattached");
    let receiver = Arc::new(PendingCheckReceiver {
        io: io.clone(),
        pushed: AtomicUsize::new(0),
        complete_gracefully_on_push: false,
    });
    io.clone().add_downstream(receiver.clone());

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
                FrameHeader::new(809),
                SignalFrame {
                    done: Arc::new(AtomicUsize::new(0)),
                },
            )
        }),
    )
    .expect("submit recv");

    let deadline = Instant::now() + Duration::from_secs(10);
    while receiver.pushed.load(Ordering::SeqCst) == 0 {
        assert!(Instant::now() < deadline, "direct recv did not deliver");
        io.request(1);
    }
    assert_eq!(receiver.pushed.load(Ordering::SeqCst), 1);
    assert_eq!(io.pending(), 0);
}

#[test]
fn request_completed_queue_decrements_pending_before_pushing_to_downstream() {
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
                FrameHeader::new(810),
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

    let receiver = Arc::new(PendingCheckReceiver {
        io: io.clone(),
        pushed: AtomicUsize::new(0),
        complete_gracefully_on_push: false,
    });
    io.clone().add_downstream(receiver.clone());

    io.request(1);
    assert_eq!(receiver.pushed.load(Ordering::SeqCst), 1);
    assert_eq!(io.pending(), 0);
}

#[test]
fn request_complete_gracefully_from_downstream_push_completes_cleanly() {
    let options = AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };

    // 1. Direct readiness path: trigger complete_gracefully() from inside LatticeReceiver::push.
    let io = AsyncIo::unattached(options.clone()).expect("open unattached");
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(io.on_complete(counting(&io, &fired)).is_ok());
    let receiver = Arc::new(PendingCheckReceiver {
        io: io.clone(),
        pushed: AtomicUsize::new(0),
        complete_gracefully_on_push: true,
    });
    io.clone().add_downstream(receiver.clone());

    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    theirs.write_all(b"ab").expect("write ab");
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 8],
            filled: 0,
        },
        Box::new(|done| {
            assert_eq!(done.result.expect("recv ok"), 2);
            FrameBox::new(
                FrameHeader::new(811),
                SignalFrame {
                    done: Arc::new(AtomicUsize::new(0)),
                },
            )
        }),
    )
    .expect("submit recv");

    let deadline = Instant::now() + Duration::from_secs(10);
    while fired.load(Ordering::SeqCst) == 0 {
        assert!(
            Instant::now() < deadline,
            "direct graceful close from push did not complete"
        );
        io.request(1);
    }
    assert_eq!(receiver.pushed.load(Ordering::SeqCst), 1);
    assert_eq!(io.pending(), 0);
    assert!(io.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    // 2. Direct readiness path: arm complete_gracefully() before request() polls the op.
    let io = AsyncIo::unattached(options.clone()).expect("open unattached");
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(io.on_complete(counting(&io, &fired)).is_ok());
    let receiver = Arc::new(PendingCheckReceiver {
        io: io.clone(),
        pushed: AtomicUsize::new(0),
        complete_gracefully_on_push: false,
    });
    io.clone().add_downstream(receiver.clone());

    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    theirs.write_all(b"ef").expect("write ef");
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 8],
            filled: 0,
        },
        Box::new(|done| {
            assert_eq!(done.result.expect("recv ok"), 2);
            FrameBox::new(
                FrameHeader::new(813),
                SignalFrame {
                    done: Arc::new(AtomicUsize::new(0)),
                },
            )
        }),
    )
    .expect("submit recv");
    io.complete_gracefully();
    assert_eq!(fired.load(Ordering::SeqCst), 0);

    let deadline = Instant::now() + Duration::from_secs(10);
    while fired.load(Ordering::SeqCst) == 0 {
        assert!(
            Instant::now() < deadline,
            "direct pre-armed graceful close did not complete"
        );
        io.request(1);
    }
    assert_eq!(receiver.pushed.load(Ordering::SeqCst), 1);
    assert_eq!(io.pending(), 0);
    assert!(io.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    // 3. Completed-queue path: trigger complete_gracefully() from inside LatticeReceiver::push.
    let io = AsyncIo::unattached(options.clone()).expect("open unattached");
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(io.on_complete(counting(&io, &fired)).is_ok());
    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    theirs.write_all(b"gh").expect("write gh");
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 8],
            filled: 0,
        },
        Box::new(|done| {
            assert_eq!(done.result.expect("recv ok"), 2);
            FrameBox::new(
                FrameHeader::new(814),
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

    let receiver = Arc::new(PendingCheckReceiver {
        io: io.clone(),
        pushed: AtomicUsize::new(0),
        complete_gracefully_on_push: true,
    });
    io.clone().add_downstream(receiver.clone());

    let deadline = Instant::now() + Duration::from_secs(10);
    while fired.load(Ordering::SeqCst) == 0 {
        assert!(
            Instant::now() < deadline,
            "completed-queue graceful close from push did not complete"
        );
        io.request(1);
    }
    assert_eq!(receiver.pushed.load(Ordering::SeqCst), 1);
    assert_eq!(io.pending(), 0);
    assert!(io.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    // 4. Completed-queue path: arm complete_gracefully() before request() drains the queue.
    let io = AsyncIo::unattached(options).expect("open unattached");
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(io.on_complete(counting(&io, &fired)).is_ok());
    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    theirs.write_all(b"cd").expect("write cd");
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 8],
            filled: 0,
        },
        Box::new(|done| {
            assert_eq!(done.result.expect("recv ok"), 2);
            FrameBox::new(
                FrameHeader::new(812),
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
    io.complete_gracefully();
    assert_eq!(fired.load(Ordering::SeqCst), 0);

    let receiver = Arc::new(PendingCheckReceiver {
        io: io.clone(),
        pushed: AtomicUsize::new(0),
        complete_gracefully_on_push: false,
    });
    io.clone().add_downstream(receiver.clone());

    let deadline = Instant::now() + Duration::from_secs(10);
    while fired.load(Ordering::SeqCst) == 0 {
        assert!(
            Instant::now() < deadline,
            "completed-queue pre-armed graceful close did not complete"
        );
        io.request(1);
    }
    assert_eq!(receiver.pushed.load(Ordering::SeqCst), 1);
    assert_eq!(io.pending(), 0);
    assert!(io.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}

struct DropPendingCheckFrame {
    io: Arc<AsyncIo>,
    pending_on_drop: Arc<AtomicUsize>,
    dropped: Arc<AtomicUsize>,
}

impl Frame for DropPendingCheckFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        Ok(())
    }
}

impl Drop for DropPendingCheckFrame {
    fn drop(&mut self) {
        self.pending_on_drop
            .store(self.io.pending(), Ordering::SeqCst);
        self.dropped.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn forced_complete_decrements_pending_before_giving_up_frames() {
    let options = AsyncIoOptions {
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };

    // 1. push_completed forced_closed fast path: io.complete() runs before ReapSink::emit calls
    //    push_completed, which immediately gives up the frame.
    let io = AsyncIo::unattached(options.clone()).expect("open unattached");
    let pending_on_drop = Arc::new(AtomicUsize::new(usize::MAX));
    let dropped = Arc::new(AtomicUsize::new(0));
    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    theirs.write_all(b"xy").expect("write xy");
    let (io_cb, pending_cb, dropped_cb) = (io.clone(), pending_on_drop.clone(), dropped.clone());
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 8],
            filled: 0,
        },
        Box::new(move |done| {
            assert_eq!(done.result.expect("recv ok"), 2);
            io_cb.complete();
            FrameBox::new(
                FrameHeader::new(815),
                DropPendingCheckFrame {
                    io: io_cb,
                    pending_on_drop: pending_cb,
                    dropped: dropped_cb,
                },
            )
        }),
    )
    .expect("submit recv");

    let deadline = Instant::now() + Duration::from_secs(10);
    while io.reap() == 0 {
        assert!(Instant::now() < deadline, "recv did not reap");
    }
    assert_eq!(dropped.load(Ordering::SeqCst), 1);
    assert_eq!(
        pending_on_drop.load(Ordering::SeqCst),
        0,
        "push_completed must decrement pending before giving up frame on forced close"
    );
    assert_eq!(io.pending(), 0);
    assert!(io.is_complete());

    // 2. drain_completed_give_up path: frame is reaped into completed_consumer, then io.complete()
    //    gives it up.
    let io = AsyncIo::unattached(options).expect("open unattached");
    let pending_on_drop = Arc::new(AtomicUsize::new(usize::MAX));
    let dropped = Arc::new(AtomicUsize::new(0));
    let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
    theirs.write_all(b"zw").expect("write zw");
    let (io_cb, pending_cb, dropped_cb) = (io.clone(), pending_on_drop.clone(), dropped.clone());
    io.recv(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![0; 8],
            filled: 0,
        },
        Box::new(move |done| {
            assert_eq!(done.result.expect("recv ok"), 2);
            FrameBox::new(
                FrameHeader::new(816),
                DropPendingCheckFrame {
                    io: io_cb,
                    pending_on_drop: pending_cb,
                    dropped: dropped_cb,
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
    assert_eq!(dropped.load(Ordering::SeqCst), 0);

    io.complete();
    assert_eq!(dropped.load(Ordering::SeqCst), 1);
    assert_eq!(
        pending_on_drop.load(Ordering::SeqCst),
        0,
        "drain_completed_give_up must decrement pending before giving up frame"
    );
    assert_eq!(io.pending(), 0);
    assert!(io.is_complete());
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

struct DropFlag(Arc<AtomicBool>);

impl Drop for DropFlag {
    fn drop(&mut self) {
        self.0.store(true, Ordering::SeqCst);
    }
}

fn start_lattice(name: &str) -> Arc<ControlPlaneLattice> {
    let park = Duration::from_micros(100);
    let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
        .unwrap()
        .with_unproductive_park(park);
    let fragment = FragmentConfig::default().with_idle_policy(idle);
    let mut cfg = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
        fragment,
        DefaultExecutor::new(),
    )));
    cfg.name = name.into();
    cfg.shard_name = name.into();
    cfg.shutdown_timeout = Duration::from_secs(5);
    cfg.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(cfg).expect("create lattice");
    lattice.start().expect("start lattice");
    lattice
}

#[test]
fn kill_all_and_complete_when_idle_completes_and_fires_on_complete_immediately() {
    // 1. Unattached idle AsyncIo completes and fires on_complete synchronously.
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open unattached");
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(AsyncIo::on_complete(&io, counting(&io, &fired)).is_ok());
    assert!(!AsyncIo::is_complete(&io));

    io.kill_all_and_complete();
    assert!(AsyncIo::is_complete(&io));
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    // Idempotent second call never fires again.
    io.kill_all_and_complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);

    // Late registration runs immediately on the caller's thread.
    let late = Arc::new(AtomicUsize::new(0));
    assert!(AsyncIo::on_complete(&io, counting(&io, &late)).is_ok());
    assert_eq!(late.load(Ordering::SeqCst), 1);

    // 2. Attached idle AsyncIo marks is_complete synchronously and fires on_complete once every
    //    worker visit leaves its partition.
    let lattice = start_lattice("io-kill-idle");
    let attached = AsyncIo::attached(&lattice, AsyncIoOptions::default()).expect("open attached");
    let attached_fired = Arc::new(AtomicUsize::new(0));
    assert!(AsyncIo::on_complete(&attached, counting(&attached, &attached_fired)).is_ok());
    assert!(!AsyncIo::is_complete(&attached));

    attached.kill_all_and_complete();
    assert!(AsyncIo::is_complete(&attached));
    let deadline = Instant::now() + Duration::from_secs(10);
    while attached_fired.load(Ordering::SeqCst) == 0 {
        assert!(
            Instant::now() < deadline,
            "attached idle kill_all_and_complete never fired on_complete"
        );
        std::thread::yield_now();
    }
    assert_eq!(attached_fired.load(Ordering::SeqCst), 1);
    lattice.close().wait();
}

#[test]
fn kill_all_and_complete_cancels_pending_udp_recv_and_runs_continuation_once_on_both_backends() {
    let loopback: SocketAddr = "127.0.0.1:0".parse().unwrap();

    for positional_io in [false, true] {
        // 1. Unattached source-driven path.
        let options = AsyncIoOptions {
            positional_io,
            poll_pacing_base: Duration::ZERO,
            poll_pacing_max: Duration::ZERO,
            ..AsyncIoOptions::default()
        };
        let io = AsyncIo::unattached(options).expect("open unattached AsyncIo");
        let source = io.source().expect("unattached source");
        source.clone().add_downstream(Arc::new(InlineExec));

        let (sock, _) = io
            .udp_socket_bind(loopback, UdpSocketOptions::default())
            .expect("bind loopback UDP socket");
        let continuation_runs = Arc::new(AtomicUsize::new(0));
        let frame_runs = Arc::new(AtomicUsize::new(0));
        let guard_dropped = Arc::new(AtomicBool::new(false));
        let guard = DropFlag(guard_dropped.clone());

        let cont_count = continuation_runs.clone();
        let frame_count = frame_runs.clone();
        io.recv_udp_with(
            sock.as_raw_fd(),
            IoBuf {
                bytes: vec![0; 128],
                filled: 0,
            },
            OpOptions::default(),
            Box::new(move |done| {
                let _keep = guard;
                cont_count.fetch_add(1, Ordering::SeqCst);
                let err = done
                    .result
                    .expect_err("pending UDP recv must complete with Cancelled");
                assert!(
                    Cancelled::is(&err),
                    "expected Cancelled error on positional_io={positional_io}, got {err:?}"
                );
                assert_eq!(done.buf.bytes.len(), 128);
                FrameBox::new(FrameHeader::new(301), SignalFrame { done: frame_count })
            }),
        )
        .expect("submit recv_udp");

        let on_complete_runs = Arc::new(AtomicUsize::new(0));
        let guard_seen_at_complete = Arc::new(AtomicBool::new(false));
        let io_weak = Arc::downgrade(&io);
        let oc_runs = on_complete_runs.clone();
        let gd_check = guard_dropped.clone();
        let gd_seen = guard_seen_at_complete.clone();
        assert!(
            AsyncIo::on_complete(
                &io,
                Box::new(move || {
                    if let Some(io) = io_weak.upgrade() {
                        assert_eq!(io.pending(), 0);
                    }
                    gd_seen.store(gd_check.load(Ordering::SeqCst), Ordering::SeqCst);
                    oc_runs.fetch_add(1, Ordering::SeqCst);
                }),
            )
            .is_ok()
        );

        io.kill_all_and_complete();
        assert_eq!(
            io.pending(),
            1,
            "pending op must stay counted until reaped (positional_io={positional_io})"
        );

        // Submissions after kill_all_and_complete are refused with buffer and continuation intact.
        let refused_cont_ran = Arc::new(AtomicBool::new(false));
        let rc = refused_cont_ran.clone();
        let refused = io
            .recv_udp_with(
                sock.as_raw_fd(),
                IoBuf {
                    bytes: vec![7; 32],
                    filled: 0,
                },
                OpOptions::default(),
                Box::new(move |_| {
                    rc.store(true, Ordering::SeqCst);
                    FrameBox::new(
                        FrameHeader::new(302),
                        SignalFrame {
                            done: Arc::new(AtomicUsize::new(0)),
                        },
                    )
                }),
            )
            .expect_err("submission after kill_all_and_complete must be refused");
        assert_eq!(refused.buf.bytes.len(), 32);
        assert!(!refused_cont_ran.load(Ordering::SeqCst));
        drop(refused);

        let deadline = Instant::now() + Duration::from_secs(10);
        while on_complete_runs.load(Ordering::SeqCst) == 0 {
            assert!(
                Instant::now() < deadline,
                "on_complete never fired after kill_all_and_complete (positional_io={positional_io})"
            );
            source.request(4);
            std::thread::yield_now();
        }

        assert_eq!(continuation_runs.load(Ordering::SeqCst), 1);
        assert_eq!(frame_runs.load(Ordering::SeqCst), 1);
        assert!(guard_dropped.load(Ordering::SeqCst));
        assert!(guard_seen_at_complete.load(Ordering::SeqCst));
        assert_eq!(io.pending(), 0);
        assert!(AsyncIo::is_complete(&io));
        assert_eq!(on_complete_runs.load(Ordering::SeqCst), 1);

        io.kill_all_and_complete();
        io.complete();
        assert_eq!(on_complete_runs.load(Ordering::SeqCst), 1);
        drop(sock);

        // 2. Attached lattice-driven path.
        let lattice = start_lattice("io-kill-udp");
        let attached_options = AsyncIoOptions {
            positional_io,
            poll_pacing_base: Duration::ZERO,
            poll_pacing_max: Duration::ZERO,
            ..AsyncIoOptions::default()
        };
        let attached =
            AsyncIo::attached(&lattice, attached_options).expect("open attached AsyncIo");
        let (attached_sock, _) = attached
            .udp_socket_bind(loopback, UdpSocketOptions::default())
            .expect("bind loopback UDP socket for attached");
        let attached_cont = Arc::new(AtomicUsize::new(0));
        let attached_frame = Arc::new(AtomicUsize::new(0));
        let attached_dropped = Arc::new(AtomicBool::new(false));
        let attached_guard = DropFlag(attached_dropped.clone());

        let ac = attached_cont.clone();
        let af = attached_frame.clone();
        attached
            .recv_udp_with(
                attached_sock.as_raw_fd(),
                IoBuf {
                    bytes: vec![0; 64],
                    filled: 0,
                },
                OpOptions::default(),
                Box::new(move |done| {
                    let _keep = attached_guard;
                    ac.fetch_add(1, Ordering::SeqCst);
                    let err = done
                        .result
                        .expect_err("attached UDP recv must complete with Cancelled");
                    assert!(Cancelled::is(&err));
                    FrameBox::new(FrameHeader::new(303), SignalFrame { done: af })
                }),
            )
            .expect("submit attached recv_udp");

        let attached_complete = Arc::new(AtomicUsize::new(0));
        assert!(AsyncIo::on_complete(&attached, counting(&attached, &attached_complete)).is_ok());

        attached.kill_all_and_complete();

        let deadline = Instant::now() + Duration::from_secs(10);
        while attached_complete.load(Ordering::SeqCst) == 0
            || attached_frame.load(Ordering::SeqCst) == 0
        {
            assert!(
                Instant::now() < deadline,
                "attached kill_all_and_complete never drained (positional_io={positional_io})"
            );
            std::thread::yield_now();
        }
        assert_eq!(attached_cont.load(Ordering::SeqCst), 1);
        assert_eq!(attached_frame.load(Ordering::SeqCst), 1);
        assert!(attached_dropped.load(Ordering::SeqCst));
        assert_eq!(attached.pending(), 0);
        assert!(AsyncIo::is_complete(&attached));
        assert_eq!(attached_complete.load(Ordering::SeqCst), 1);

        drop(attached_sock);
        lattice.close().wait();
    }
}

#[test]
fn kill_all_and_complete_escalates_from_complete_gracefully_on_both_backends() {
    let loopback: SocketAddr = "127.0.0.1:0".parse().unwrap();

    for positional_io in [false, true] {
        let options = AsyncIoOptions {
            positional_io,
            poll_pacing_base: Duration::ZERO,
            poll_pacing_max: Duration::ZERO,
            ..AsyncIoOptions::default()
        };
        let io = AsyncIo::unattached(options).expect("open unattached");
        let (sock, _) = io
            .udp_socket_bind(loopback, UdpSocketOptions::default())
            .expect("bind loopback UDP socket");

        let cont_runs = Arc::new(AtomicUsize::new(0));
        let frame_runs = Arc::new(AtomicUsize::new(0));
        let dropped = Arc::new(AtomicBool::new(false));
        let guard = DropFlag(dropped.clone());

        let cc = cont_runs.clone();
        let fc = frame_runs.clone();
        io.recv_udp_with(
            sock.as_raw_fd(),
            IoBuf {
                bytes: vec![0; 64],
                filled: 0,
            },
            OpOptions::default(),
            Box::new(move |done| {
                let _keep = guard;
                cc.fetch_add(1, Ordering::SeqCst);
                let err = done
                    .result
                    .expect_err("escalated UDP recv must complete with Cancelled");
                assert!(Cancelled::is(&err));
                FrameBox::new(FrameHeader::new(401), SignalFrame { done: fc })
            }),
        )
        .expect("submit recv_udp");

        let fired = Arc::new(AtomicUsize::new(0));
        assert!(AsyncIo::on_complete(&io, counting(&io, &fired)).is_ok());

        // Start with graceful drain: nothing sends to the socket, so the op stays pending.
        io.complete_gracefully();
        assert_eq!(io.reap(), 0);
        assert_eq!(io.pending(), 1);
        assert!(!AsyncIo::is_complete(&io));
        assert_eq!(fired.load(Ordering::SeqCst), 0);

        // Escalate to kill_all_and_complete: cancels the pending op and drains it cleanly.
        io.kill_all_and_complete();
        let deadline = Instant::now() + Duration::from_secs(10);
        while fired.load(Ordering::SeqCst) == 0 {
            assert!(
                Instant::now() < deadline,
                "escalated kill_all_and_complete never fired on_complete (positional_io={positional_io})"
            );
            let _ = io.reap();
            io.pull(
                &mut |frame| DefaultExecutor::new().run(frame),
                &mut |_| false,
                8,
            );
            std::thread::yield_now();
        }

        assert_eq!(cont_runs.load(Ordering::SeqCst), 1);
        assert_eq!(frame_runs.load(Ordering::SeqCst), 1);
        assert!(dropped.load(Ordering::SeqCst));
        assert_eq!(io.pending(), 0);
        assert!(AsyncIo::is_complete(&io));
        assert_eq!(fired.load(Ordering::SeqCst), 1);
        drop(sock);
    }
}

#[test]
fn complete_fires_on_complete_once_and_duplicate_registration_returns_callback_untouched() {
    let io = AsyncIo::unattached(AsyncIoOptions::default()).expect("open unattached");
    let first_fired = Arc::new(AtomicUsize::new(0));
    assert!(AsyncIo::on_complete(&io, counting(&io, &first_fired)).is_ok());

    let duplicate_ran = Arc::new(AtomicBool::new(false));
    let dup = duplicate_ran.clone();
    let refused = AsyncIo::on_complete(
        &io,
        Box::new(move || {
            dup.store(true, Ordering::SeqCst);
        }),
    )
    .expect_err("second on_complete registration must be refused");
    assert!(
        !duplicate_ran.load(Ordering::SeqCst),
        "refused callback must not have run"
    );
    // The caller still owns the refused callback untouched.
    refused();
    assert!(duplicate_ran.load(Ordering::SeqCst));

    AsyncIo::complete(&io);
    assert!(AsyncIo::is_complete(&io));
    assert_eq!(first_fired.load(Ordering::SeqCst), 1);

    AsyncIo::complete(&io);
    assert_eq!(first_fired.load(Ordering::SeqCst), 1);

    let late_fired = Arc::new(AtomicUsize::new(0));
    assert!(AsyncIo::on_complete(&io, counting(&io, &late_fired)).is_ok());
    assert_eq!(late_fired.load(Ordering::SeqCst), 1);
}
