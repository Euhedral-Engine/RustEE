use std::alloc::{GlobalAlloc, Layout, System};
use std::array::from_fn;
use std::cell::Cell;
use std::ffi::OsString;
use std::fs::File;
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixStream;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use euhedral_core::frames::{Frame, FrameBox, FrameHeader, RunnableFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeSource};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::Clock;
use euhedral_graph::testing::StepClock;

use super::*;
use crate::stages::{BlockingOpKind, DirectSubmitResult, IoQuantum, IoStageEngine};
use crate::transport::{DirectCompletion, DirectKind, PollEmit};
use crate::{
    AsyncIo, AsyncIoOptions, Create, DEFAULT_EPOLL_EVENTS, DirEntry, DirEntryKind, IoBuf, IoDone,
    IoDoneOwned, OpenSpec, Region, Then,
};

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

struct Counting;

// SAFETY: all operations forward to System. The thread-local counter does not allocate.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
        // SAFETY: forwarded caller contract.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: forwarded caller contract.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
        // SAFETY: forwarded caller contract.
        unsafe { System.realloc(ptr, layout, size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

impl Restore {
    pub(crate) fn new(fd: RawFd, flags: Option<i32>) -> Self {
        Self { fd, flags }
    }
}

impl EpollTransport {
    pub(crate) fn with_piece(max_piece: usize) -> Self {
        Self::with_piece_and_options(max_piece, &AsyncIoOptions::default())
            .expect("epoll_create1 succeeded in test")
    }
}

struct DoneFrame<T: Send + 'static>(T);
impl<T: Send + 'static> Frame for DoneFrame<T> {}

fn scratch_path(name: &str) -> PathBuf {
    let dir = crate::test_scratch::test_scratch_dir(|| {
        std::env::current_exe()
            .expect("test binary path")
            .parent()
            .and_then(std::path::Path::parent)
            .expect("target directory")
            .join("euhedral-io-positional-scratch")
    });
    std::fs::create_dir_all(&dir).expect("create scratch dir");
    dir.join(format!(
        "{name}_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    ))
}

fn drive_engine_until_idle<T: Transport>(engine: &IoStageEngine<T>) -> Vec<FrameBox> {
    let mut out = Vec::new();
    for _ in 0..512 {
        engine.reap();
        engine.pull(&mut |f| out.push(f), &mut |_| false, u64::MAX);
        if engine.pending() == 0 {
            break;
        }
    }
    assert_eq!(engine.pending(), 0, "engine did not drain to idle");
    out
}

fn drive_engine_once<T: Transport>(engine: &IoStageEngine<T>) -> Vec<FrameBox> {
    let mut out = Vec::new();
    engine.reap();
    engine.pull(&mut |f| out.push(f), &mut |_| false, u64::MAX);
    out
}

struct NoopSink {
    emitted: Vec<FrameBox>,
    promoted: usize,
}

impl NoopSink {
    fn new() -> Self {
        Self {
            emitted: Vec::new(),
            promoted: 0,
        }
    }
}

impl PollEmit for NoopSink {
    fn emit(&mut self, frame: FrameBox) {
        self.emitted.push(frame);
    }

    fn promote_short(&mut self, _short: crate::transport::ShortTransfer) {
        self.promoted += 1;
    }

    fn note_lost(&mut self) {}
}

/// `Epoll` opens with `EPOLL_CLOEXEC` and closes its descriptor on drop.
#[test]
fn epoll_sets_cloexec_and_closes_on_drop() {
    let epoll = Epoll::new(DEFAULT_EPOLL_EVENTS).unwrap();
    let raw = epoll.fd.as_raw_fd();
    // SAFETY: plain `fcntl` on our live epoll descriptor.
    let flags = unsafe { libc::fcntl(raw, libc::F_GETFD) };
    assert!(flags >= 0, "F_GETFD failed on live epoll fd");
    assert_ne!(flags & libc::FD_CLOEXEC, 0, "EPOLL_CLOEXEC must be set");
    drop(epoll);
    assert_eq!(
        Epoll::new(DEFAULT_EPOLL_EVENTS).unwrap().events.len(),
        DEFAULT_EPOLL_EVENTS
    );
}

#[test]
fn full_epoll_waiter_storage_returns_input_until_a_waiter_completes() {
    let limit = crate::MIN_OPS_PER_SLAB;
    let options = AsyncIoOptions {
        max_ops_per_slab: limit,
        slab_max_chunk: limit,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = EpollTransport::new(&options).unwrap();
    let (ours, mut theirs) = UnixStream::pair().unwrap();
    let sock = ours.as_raw_fd() as usize;
    let target = || {
        CompletionTarget::Direct(DirectCompletion {
            kind: DirectKind::SingleFills,
            then: Then::Io(Box::new(|done| {
                FrameBox::new(FrameHeader::new(1), DoneFrame(done))
            })),
            deadline: None,
            hash: None,
            cancel: None,
        })
    };
    for _ in 0..limit {
        assert!(
            transport
                .try_submit_primitive(
                    PrimitiveOp::Recv { sock },
                    IoBuf {
                        bytes: vec![0],
                        filled: 0
                    }
                    .into(),
                    None,
                    None,
                    target(),
                )
                .is_ok()
        );
    }

    let bytes = vec![0xAB];
    let address = bytes.as_ptr();
    let Err(SubmitPrimitiveError::Busy { op, buf, target }) = transport.try_submit_primitive(
        PrimitiveOp::Recv { sock },
        IoBuf { bytes, filled: 0 }.into(),
        None,
        None,
        target(),
    ) else {
        panic!("a full waiter slab must refuse the receive");
    };
    assert!(matches!(op, PrimitiveOp::Recv { sock: returned } if returned == sock));
    assert!(
        matches!(&buf, Buf::Vec(buf) if buf.bytes.as_ptr() == address && buf.bytes == [0xAB] && buf.filled == 0)
    );
    assert_eq!(transport.state.enter().waiters.len(), limit as usize);

    theirs.write_all(b"a").unwrap();
    let mut sink = NoopSink::new();
    assert_eq!(transport.poll_partition(0, 1, &mut sink), 1);
    assert!(
        transport
            .try_submit_primitive(op, buf, None, None, target)
            .is_ok()
    );
    assert_eq!(transport.state.enter().waiters.len(), limit as usize);
}

#[test]
fn epoll_reregistration_reuses_list_heads_and_rejects_old_events() {
    let (ours, _theirs) = UnixStream::pair().unwrap();
    let fd = ours.as_raw_fd();
    let mut state = EpollState::new(Epoll::new(DEFAULT_EPOLL_EVENTS).unwrap(), 1).unwrap();
    let slot = state
        .waiters
        .insert(Waiter {
            slot: 0,
            token: 2,
            kind: WaiterKind::Recv { fd },
            buf: Buf::Vec(IoBuf::default()),
            target: WaiterTarget::Direct(DirectCompletion {
                then: Then::Io(Box::new(|_| unreachable!())),
                kind: DirectKind::SingleFills,
                deadline: None,
                hash: None,
                cancel: None,
            }),
            deadline: None,
            fd,
            dir: Dir::Read,
            in_epoll: false,
            link: ListLink::new(),
        })
        .ok()
        .unwrap();
    state.attach_epoll(slot, fd, Dir::Read);
    let mut generation = state.fd_table[&fd].generation;
    let mut waiter = state.remove_waiter(slot).unwrap();

    let before = ALLOCATIONS.with(Cell::get);
    for _ in 0..16 {
        assert!(state.fd_table.is_empty());
        let slot = state.waiters.insert(waiter).ok().unwrap();
        state.attach_epoll(slot, fd, Dir::Read);
        let current = state.fd_table[&fd].generation;
        assert_ne!(current, generation);

        state.epoll.events[0] = libc::epoll_event {
            events: MASK_IN,
            u64: pack_epoll_data(fd, generation),
        };
        state.epoll.events[1] = libc::epoll_event {
            events: MASK_IN,
            u64: pack_epoll_data(fd, current),
        };
        state.epoll.events_len = 2;
        state.epoll.events_cursor = 0;
        state.epoll.cursor_dirs = DIR_READ;
        assert_eq!(state.peek_buffered_ready(), Some((fd, current, Dir::Read)));
        assert_eq!(state.epoll.events_cursor, 1);
        state.clear_buffered_dir(Dir::Read);
        assert_eq!(state.epoll.events_cursor, 2);
        assert_eq!(state.peek_buffered_ready(), None);

        generation = current;
        waiter = state.remove_waiter(slot).unwrap();
    }
    assert_eq!(ALLOCATIONS.with(Cell::get), before);
}

/// `poll_partition` skips `epoll_wait` completely when zero sockets are registered, even while
/// blocking file operations execute on `IoStageEngine<EpollTransport>`.
#[test]
fn poll_partition_skips_epoll_wait_when_zero_sockets_registered() {
    let path = scratch_path("zero-epoll-wait");
    std::fs::write(&path, b"hello world!").unwrap();
    let file = File::open(&path).unwrap();

    let options = AsyncIoOptions {
        positional_io: true,
        read_piece: 4,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();

    let mut sink = NoopSink::new();
    assert_eq!(transport.poll_partition(0, 64, &mut sink), 0);
    assert_eq!(transport.readiness_calls.load(Ordering::Relaxed), 0);

    let quantum = IoQuantum::blocking(
        BlockingOpKind::Read {
            file: file.as_raw_fd() as usize,
            offset: 0,
            piece_size: 4,
            total: 12,
            moved: 0,
            deadline: None,
        },
        Some(
            IoBuf {
                bytes: vec![0; 12],
                filled: 0,
            }
            .into(),
        ),
        Then::Io(Box::new(|done| {
            FrameBox::new(FrameHeader::new(1), DoneFrame(done))
        })),
    );
    engine.start_quantum(quantum, None).unwrap();

    let mut frames = drive_engine_until_idle(&engine);
    assert_eq!(frames.len(), 1);
    let done = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0;
    assert_eq!(done.result.unwrap(), 12);
    assert_eq!(&done.buf.bytes[..12], b"hello world!");
    assert_eq!(
        transport.blocking_steps.load(Ordering::Relaxed),
        3,
        "12 bytes at 4-byte piece takes 3 pread blocking steps"
    );
    assert_eq!(
        transport.readiness_calls.load(Ordering::Relaxed),
        0,
        "epoll_wait must never be called when zero sockets are registered"
    );

    drop(file);
    let _ = std::fs::remove_file(&path);
}

/// Contention on `SourceCell<EpollState>` returns `Busy` with inputs untouched, parks promoted
/// `DirectRetry` ops on `StageError::Retry`, keeps `has_aux_pending() == true`, and wakes them
/// without advancing a stepped clock. Also verifies unsupported ops still return `Io(Unsupported)`
/// even while `EpollState` is contended.
#[test]
fn busy_contention_returns_inputs_untouched_and_promotes_in_stage_engine() {
    let handle = StepClock::new();
    let options = AsyncIoOptions {
        positional_io: true,
        clock: Clock::stepped(handle),
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let source = engine.source().expect("unattached source");
    let (ours, mut theirs) = UnixStream::pair().unwrap();
    theirs.write_all(b"busy-ok").unwrap();

    // Hold `EpollState` across both initial submission and the first `DirectRetry` stage run so
    // the operation genuinely parks on `StageError::Retry` (`Wait::Timeline`).
    let guard = transport.state.try_enter().expect("state free");

    // Unsupported primitives must still return `Io(Unsupported)` even under contention.
    let bad = transport.try_submit_primitive(
        PrimitiveOp::FileLen { file: 0 },
        IoBuf::default().into(),
        None,
        None,
        CompletionTarget::Direct(DirectCompletion {
            kind: DirectKind::SingleFills,
            then: Then::Unit(Box::new(|_| {
                FrameBox::new(FrameHeader::new(99), DoneFrame(()))
            })),
            deadline: None,
            hash: None,
            cancel: None,
        }),
    );
    match bad {
        Err(SubmitPrimitiveError::Io { error, .. }) => {
            assert_eq!(error.kind(), io::ErrorKind::Unsupported);
        }
        _ => panic!("unsupported primitive must return Io(Unsupported) even while contended"),
    }

    let res = engine
        .submit_direct(
            PrimitiveOp::Recv {
                sock: ours.as_raw_fd() as usize,
            },
            IoBuf {
                bytes: vec![0; 16],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| {
                FrameBox::new(FrameHeader::new(7), DoneFrame(done))
            })),
            None,
            None,
        )
        .expect("busy submit promotes into StageGraph");
    assert!(
        matches!(res, DirectSubmitResult::Promoted(_)),
        "contended EpollState must promote cleanly without blocking or failing"
    );

    // Step the promoted `DirectRetry` stage while `guard` is still held so it parks on Retry.
    let mut step = Vec::new();
    source.pull(&mut |f| step.push(f), &mut |_| false, 1);
    assert_eq!(step.len(), 1);
    DefaultExecutor::new().run(step.pop().unwrap());
    assert_eq!(engine.unreaped_count(), 0);
    drop(guard);

    assert!(
        transport.has_aux_pending(),
        "busy contention must keep has_aux_pending true so poll_partition runs when unreaped == 0"
    );

    // Without advancing the stepped clock, `poll_partition` sees `busy_seen`, advances timeline,
    // wakes the parked `DirectRetry`, and finishes cleanly.
    let mut frames = drive_engine_until_idle(&engine);
    assert_eq!(frames.len(), 1);
    let done = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0;
    assert_eq!(done.result.unwrap(), 7);
    assert_eq!(&done.buf.bytes[..7], b"busy-ok");
    assert!(!transport.has_aux_pending());
}

/// Cancellation while waiting in `epoll` works both uncontended (O(1) removal) and while
/// `SourceCell<EpollState>` is contended (atomic cancel word + `has_aux_pending() -> true`).
#[test]
fn cancel_while_waiting_in_epoll_uncontended_and_contended() {
    let options = AsyncIoOptions {
        positional_io: true,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();

    // 1. Uncontended cancel removes fd from epoll immediately and delivers Cancelled.
    let (ours1, _theirs1) = UnixStream::pair().unwrap();
    let id1 = engine
        .submit_direct(
            PrimitiveOp::Recv {
                sock: ours1.as_raw_fd() as usize,
            },
            IoBuf {
                bytes: vec![0; 16],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| {
                FrameBox::new(FrameHeader::new(1), DoneFrame(done))
            })),
            None,
            None,
        )
        .unwrap()
        .op_id();
    assert_eq!(transport.registered_sockets.load(Ordering::Acquire), 1);
    engine.cancel(id1);
    assert_eq!(transport.registered_sockets.load(Ordering::Acquire), 0);
    let mut frames = drive_engine_until_idle(&engine);
    assert_eq!(frames.len(), 1);
    let err = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .result
        .unwrap_err();
    assert!(Cancelled::is(&err));

    // 2. Contended cancel sets `cancel_pending` + `has_aux_pending() == true`, drained on poll.
    let (ours2, _theirs2) = UnixStream::pair().unwrap();
    let id2 = engine
        .submit_direct(
            PrimitiveOp::Recv {
                sock: ours2.as_raw_fd() as usize,
            },
            IoBuf {
                bytes: vec![0; 16],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| {
                FrameBox::new(FrameHeader::new(2), DoneFrame(done))
            })),
            None,
            None,
        )
        .unwrap()
        .op_id();
    assert_eq!(transport.registered_sockets.load(Ordering::Acquire), 1);

    let guard = transport.state.try_enter().expect("state free");
    engine.cancel(id2);
    assert!(
        transport.has_aux_pending(),
        "contended cancel must arm has_aux_pending"
    );
    drop(guard);

    let mut frames = drive_engine_until_idle(&engine);
    assert_eq!(frames.len(), 1);
    let err = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .result
        .unwrap_err();
    assert!(Cancelled::is(&err));
    assert_eq!(transport.registered_sockets.load(Ordering::Acquire), 0);
    assert!(!transport.has_aux_pending());
}

/// Bounded-deadline socket operations expire deterministically with `LimitPassed` using a stepped
/// clock even when `epoll_wait` reports 0 events, and never examine idle entries beforehand.
#[test]
fn bounded_deadline_expires_silent_socket_with_stepped_clock() {
    let handle = StepClock::new();
    let options = AsyncIoOptions {
        positional_io: true,
        clock: Clock::stepped(handle.clone()),
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let (ours, _theirs) = UnixStream::pair().unwrap();

    engine
        .submit_direct(
            PrimitiveOp::Recv {
                sock: ours.as_raw_fd() as usize,
            },
            IoBuf {
                bytes: vec![0; 16],
                filled: 0,
            }
            .into(),
            DirectKind::SingleFills,
            Then::Io(Box::new(|done| {
                FrameBox::new(FrameHeader::new(9), DoneFrame(done))
            })),
            Some(Duration::from_secs(5)),
            None,
        )
        .unwrap();

    assert!(drive_engine_once(&engine).is_empty());
    handle.advance_by(Duration::from_secs(4));
    assert!(drive_engine_once(&engine).is_empty());
    assert_eq!(
        transport.readiness_entries_examined.load(Ordering::Relaxed),
        0
    );

    handle.advance_by(Duration::from_secs(1));
    let mut frames = drive_engine_until_idle(&engine);
    assert_eq!(frames.len(), 1);
    let err = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .result
        .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::TimedOut);
    assert!(LimitPassed::is(&err));
    assert_eq!(LimitPassed::moved_of(&err), Some(0));
    assert_eq!(transport.registered_sockets.load(Ordering::Acquire), 0);
}

/// Non-epollable fds (`/dev/null` returns `EPERM` from `epoll_ctl`) fall back cleanly without
/// panicking and delete any stale kernel registration.
#[test]
fn non_epollable_fd_eperm_falls_back_cleanly_without_panicking() {
    let options = AsyncIoOptions {
        positional_io: true,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();

    // `WritePiece` registers in epoll before calling `write(2)`. Passing `/dev/null` triggers
    // `EPERM` from `epoll_ctl(ADD)` and falls back to `non_epollable`, where `write(2)` succeeds.
    let dev_null = std::fs::OpenOptions::new()
        .write(true)
        .open("/dev/null")
        .unwrap();
    engine
        .submit_direct(
            PrimitiveOp::WritePiece {
                file: dev_null.as_raw_fd() as usize,
                offset: 0,
                buf_offset: 0,
                len: 5,
            },
            IoBuf {
                bytes: b"hello".to_vec(),
                filled: 5,
            }
            .into(),
            DirectKind::Single,
            Then::Io(Box::new(|done| {
                FrameBox::new(FrameHeader::new(3), DoneFrame(done))
            })),
            None,
            None,
        )
        .unwrap();
    assert_eq!(
        transport.registered_sockets.load(Ordering::Acquire),
        0,
        "/dev/null rejected by epoll_ctl must not remain in fd_table"
    );

    let mut frames = drive_engine_until_idle(&engine);
    assert_eq!(frames.len(), 1);
    let done = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0;
    assert_eq!(done.result.unwrap(), 5);
}

/// `BlockingOp::Write` moves `Buf::Region` in pieces of `write_piece` via `pwrite`, yields
/// between pieces, preserves offsets, and returns the caller's memory intact.
#[test]
fn write_from_region_moves_multiple_write_pieces_and_returns_memory() {
    let path = scratch_path("pos-write-from-pieces");
    std::fs::write(&path, [0xAAu8; 32]).unwrap();
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&path)
        .unwrap();

    let options = AsyncIoOptions {
        positional_io: true,
        write_piece: 1024,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();

    let payload: Vec<u8> = (0..3500usize).map(|i| (i * 13 + 7) as u8).collect();
    let mut memory = payload.clone();
    let region = Region::of(&mut memory);
    let seen: Arc<Mutex<Option<IoDoneOwned<Vec<u8>>>>> = Arc::default();
    let landing = seen.clone();
    let then = Then::owned(
        memory,
        Box::new(move |done| {
            *landing.lock().unwrap() = Some(done);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    );
    let quantum = IoQuantum::blocking(
        BlockingOpKind::Write {
            file: file.as_raw_fd() as usize,
            offset: 32,
            piece_size: 1024,
            total: payload.len(),
            moved: 0,
            deadline: None,
        },
        Some(Buf::Region(region)),
        then,
    );
    engine.start_quantum(quantum, None).unwrap();

    let frames = drive_engine_until_idle(&engine);
    assert_eq!(frames.len(), 1);
    assert_eq!(
        transport.blocking_steps.load(Ordering::Relaxed),
        4,
        "3500 bytes in 1024-byte write_piece takes 4 pwrite steps"
    );
    let done = seen.lock().unwrap().take().expect("continuation ran");
    assert_eq!(done.result.unwrap(), payload.len());
    assert_eq!(done.filled, payload.len());
    assert_eq!(done.buf.unwrap(), payload);

    drop(file);
    let on_disk = std::fs::read(&path).unwrap();
    let _ = std::fs::remove_file(&path);
    assert_eq!(&on_disk[..32], &[0xAAu8; 32]);
    assert_eq!(&on_disk[32..], &payload[..]);
}

/// `BlockingOp::Write` on a pipe detects `ESPIPE`, promotes to stream `epoll`, and moves all
/// `Buf::Region` bytes cleanly.
#[test]
fn write_from_region_on_pipe_switches_to_stream_and_moves_all_bytes() {
    let mut fds = [0; 2];
    // SAFETY: `fds` is a valid 2-element array for `pipe2`.
    let rc = unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) };
    assert_eq!(rc, 0);
    // SAFETY: `pipe2` returned two fresh owned descriptors.
    let (read_end, write_end) =
        unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) };

    let io = AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        write_piece: 512,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    let payload: Vec<u8> = (0..1200usize).map(|i| (i * 5 + 3) as u8).collect();
    let seen: Arc<Mutex<Option<IoDoneOwned<Vec<u8>>>>> = Arc::default();
    let landing = seen.clone();
    io.write_from(
        write_end.as_raw_fd(),
        999,
        payload.clone(),
        Box::new(move |done| {
            *landing.lock().unwrap() = Some(done);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    )
    .unwrap();

    for _ in 0..64 {
        io.reap();
        io.pull(&mut drop, &mut |_| false, u64::MAX);
        if io.pending() == 0 {
            break;
        }
    }
    assert_eq!(io.pending(), 0);
    let done = seen.lock().unwrap().take().expect("continuation ran");
    assert_eq!(done.result.unwrap(), payload.len());
    assert_eq!(done.filled, payload.len());
    assert_eq!(done.buf.unwrap(), payload);

    drop(write_end);
    let mut reader = File::from(read_end);
    let mut received = Vec::new();
    reader.read_to_end(&mut received).unwrap();
    assert_eq!(received, payload);
}

/// Contended FIFO open backs off exponentially via `StageError::RetryAt` clamped to
/// `[open_backoff_base, open_backoff_max]` on a stepped clock and finishes once a reader opens.
#[test]
fn fifo_open_backs_off_with_retry_at_and_clamps_to_backoff_bounds() {
    let path = scratch_path("pos-fifo-retry-at");
    let _ = std::fs::remove_file(&path);
    let cstr = c_path(&path).unwrap();
    // SAFETY: `cstr` is a valid NUL-terminated path.
    assert_eq!(unsafe { libc::mkfifo(cstr.as_ptr(), 0o600) }, 0);

    let handle = StepClock::new();
    let options = AsyncIoOptions {
        positional_io: true,
        clock: Clock::stepped(handle.clone()),
        open_backoff_base: Duration::from_micros(10),
        open_backoff_max: Duration::from_micros(25),
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let source = engine.source().expect("unattached source");

    let quantum = IoQuantum::blocking(
        BlockingOpKind::Open {
            path: path.clone(),
            spec: OpenSpec {
                read: false,
                write: true,
                create: Create::Never,
                unix_mode: 0o644,
            },
            attempt: 0,
            deadline: None,
        },
        None,
        Then::Raw(Box::new(|res| {
            FrameBox::new(FrameHeader::new(5), DoneFrame(res))
        })),
    );
    engine.start_quantum(quantum, None).unwrap();

    let step_all = || {
        let mut step_frames = Vec::new();
        source.pull(&mut |f| step_frames.push(f), &mut |_| false, 64);
        for frame in step_frames {
            DefaultExecutor::new().run(frame);
        }
    };

    // Attempt 0 -> ENXIO -> RetryAt(+10 us).
    step_all();
    assert_eq!(transport.blocking_steps.load(Ordering::Relaxed), 1);

    // At +9 us, not yet due.
    handle.advance_by(Duration::from_micros(9));
    step_all();
    assert_eq!(transport.blocking_steps.load(Ordering::Relaxed), 1);

    // At +10 us, attempt 1 -> ENXIO -> RetryAt(+20 us).
    handle.advance_by(Duration::from_micros(1));
    step_all();
    assert_eq!(transport.blocking_steps.load(Ordering::Relaxed), 2);

    // At +19 us, still parked.
    handle.advance_by(Duration::from_micros(19));
    step_all();
    assert_eq!(transport.blocking_steps.load(Ordering::Relaxed), 2);

    // At +20 us, attempt 2 -> ENXIO -> RetryAt(+25 us clamped from 40 us).
    handle.advance_by(Duration::from_micros(1));
    step_all();
    assert_eq!(transport.blocking_steps.load(Ordering::Relaxed), 3);

    // Open a non-blocking reader, then advance to +25 us (clamped max): attempt 3 succeeds!
    let _reader = {
        use std::os::unix::fs::OpenOptionsExt;
        std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(&path)
            .unwrap()
    };
    handle.advance_by(Duration::from_micros(24));
    step_all();
    assert_eq!(transport.blocking_steps.load(Ordering::Relaxed), 3);

    handle.advance_by(Duration::from_micros(1));
    let mut frames = drive_engine_until_idle(&engine);
    assert_eq!(transport.blocking_steps.load(Ordering::Relaxed), 4);
    assert_eq!(frames.len(), 1);
    let raw_fd = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<io::Result<usize>>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap() as RawFd;
    assert_eq!(
        flags_of(raw_fd).unwrap() & libc::O_NONBLOCK,
        0,
        "opened FIFO fd must have O_NONBLOCK cleared unless requested"
    );
    // SAFETY: `raw_fd` was opened by our open step and belongs exclusively to this test.
    unsafe { libc::close(raw_fd) };
    let _ = std::fs::remove_file(&path);
}

/// `BlockingOp::Read` expires cleanly with `LimitPassed::error(moved)` when its deadline passes
/// between pieces on a stepped clock.
#[test]
fn blocking_read_deadline_expires_with_moved_count() {
    let path = scratch_path("pos-blocking-read-deadline");
    std::fs::write(&path, b"abcdefgh").unwrap();
    let file = File::open(&path).unwrap();

    let handle = StepClock::new();
    let clock = Clock::stepped(handle.clone());
    let options = AsyncIoOptions {
        positional_io: true,
        clock: clock.clone(),
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport, &options).unwrap();
    let source = engine.source().expect("unattached source");

    let quantum = IoQuantum::blocking(
        BlockingOpKind::Read {
            file: file.as_raw_fd() as usize,
            offset: 0,
            piece_size: 4,
            total: 8,
            moved: 0,
            deadline: Some(clock.now() + Duration::from_secs(1)),
        },
        Some(
            IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            }
            .into(),
        ),
        Then::Io(Box::new(|done| {
            FrameBox::new(FrameHeader::new(11), DoneFrame(done))
        })),
    );
    engine.start_quantum(quantum, None).unwrap();

    // Run piece 1 (4 bytes moved) -> yields.
    let mut step_frames = Vec::new();
    source.pull(&mut |f| step_frames.push(f), &mut |_| false, 1);
    assert_eq!(step_frames.len(), 1);
    DefaultExecutor::new().run(step_frames.pop().unwrap());

    // Advance past deadline before piece 2 -> ends with LimitPassed { moved: 4 }.
    handle.advance_by(Duration::from_secs(2));
    let mut frames = drive_engine_until_idle(&engine);
    assert_eq!(frames.len(), 1);
    let err = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .result
        .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::TimedOut);
    assert_eq!(LimitPassed::moved_of(&err), Some(4));

    drop(file);
    let _ = std::fs::remove_file(&path);
}

/// `RenameDurable`, `CreateDirAll`, and `ListDir` (with `DT_UNKNOWN` `fstatat` resolution) run
/// through `IoStageEngine<EpollTransport>` with zero `epoll_wait` syscalls and clean fd teardown.
#[test]
fn rename_durable_create_dir_all_and_list_dir_run_on_epoll_transport_without_epoll_wait() {
    let root = scratch_path("pos-fs-workflows");
    let _ = std::fs::remove_dir_all(&root);

    let options = AsyncIoOptions {
        positional_io: true,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();

    // 1. CreateDirAll creates nested directories.
    let nested = root.join("a").join("b").join("c");
    engine
        .start_quantum(
            IoQuantum::create_dir_all(
                nested.clone(),
                Then::Unit(Box::new(|res| {
                    FrameBox::new(FrameHeader::new(1), DoneFrame(res))
                })),
            ),
            None,
        )
        .unwrap();
    let mut frames = drive_engine_until_idle(&engine);
    frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<io::Result<()>>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert!(nested.is_dir());

    // 2. RenameDurable moves file and fsyncs parent directory.
    let from = nested.join("from.tmp");
    let to = nested.join("to.bin");
    std::fs::write(&from, b"durable").unwrap();
    engine
        .start_quantum(
            IoQuantum::rename_durable(
                from.clone(),
                to.clone(),
                Then::Unit(Box::new(|res| {
                    FrameBox::new(FrameHeader::new(2), DoneFrame(res))
                })),
            ),
            None,
        )
        .unwrap();
    let mut frames = drive_engine_until_idle(&engine);
    frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<io::Result<()>>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    assert!(!from.exists());
    assert_eq!(std::fs::read(&to).unwrap(), b"durable");

    // 3. ListDir enumerates entries cleanly.
    std::fs::create_dir(nested.join("sub")).unwrap();
    std::os::unix::fs::symlink(&to, nested.join("link")).unwrap();
    engine
        .start_quantum(
            IoQuantum::list_dir(
                nested.clone(),
                Then::DirList(Box::new(|res| {
                    FrameBox::new(FrameHeader::new(3), DoneFrame(res))
                })),
            ),
            None,
        )
        .unwrap();
    let mut frames = drive_engine_until_idle(&engine);
    let entries = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<io::Result<Vec<DirEntry>>>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap();
    let by_name: HashMap<OsString, DirEntryKind> =
        entries.into_iter().map(|e| (e.name, e.kind)).collect();
    assert_eq!(
        by_name.get(&OsString::from("to.bin")),
        Some(&DirEntryKind::File)
    );
    assert_eq!(
        by_name.get(&OsString::from("sub")),
        Some(&DirEntryKind::Dir)
    );
    assert_eq!(
        by_name.get(&OsString::from("link")),
        Some(&DirEntryKind::Symlink)
    );
    assert_eq!(
        transport.readiness_calls.load(Ordering::Relaxed),
        0,
        "blocking fs workflows never invoke epoll_wait"
    );

    let _ = std::fs::remove_dir_all(&root);
}

/// A silent socket receive registers once in `epoll`, wakes on `epoll_wait` when the peer writes,
/// delivers the bytes, and unregisters the fd cleanly.
#[test]
fn epoll_wait_readiness_wakes_parked_socket_recv_and_unregisters() {
    let options = AsyncIoOptions {
        positional_io: true,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = EpollTransport::new(&options).unwrap();
    let (ours, mut theirs) = UnixStream::pair().unwrap();

    let direct = DirectCompletion {
        kind: DirectKind::SingleFills,
        then: Then::Io(Box::new(|done| {
            FrameBox::new(FrameHeader::new(1), DoneFrame(done))
        })),
        deadline: None,
        hash: None,
        cancel: None,
    };
    assert!(
        transport
            .try_submit_primitive(
                PrimitiveOp::Recv {
                    sock: ours.as_raw_fd() as usize,
                },
                IoBuf {
                    bytes: vec![0; 16],
                    filled: 0,
                }
                .into(),
                None,
                None,
                CompletionTarget::Direct(direct),
            )
            .is_ok()
    );
    assert_eq!(transport.registered_fds.load(Ordering::Relaxed), 1);

    let mut sink = NoopSink::new();
    assert_eq!(transport.poll_partition(0, 8, &mut sink), 0);
    assert_eq!(transport.readiness_calls.load(Ordering::Relaxed), 1);
    assert_eq!(
        transport.readiness_entries_examined.load(Ordering::Relaxed),
        0
    );

    theirs.write_all(b"epoll-ok").unwrap();
    assert_eq!(transport.poll_partition(0, 8, &mut sink), 1);
    assert_eq!(transport.readiness_calls.load(Ordering::Relaxed), 2);
    assert_eq!(
        transport.readiness_entries_examined.load(Ordering::Relaxed),
        1
    );
    assert_eq!(transport.registered_fds.load(Ordering::Relaxed), 0);

    let done = sink
        .emitted
        .pop()
        .unwrap()
        .downcast::<DoneFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0;
    assert_eq!(done.result.unwrap(), 8);
    assert_eq!(&done.buf.bytes[..done.buf.filled], b"epoll-ok");
}

/// If a cancellation already occurred before `CancelBinder::bind`, `try_submit_primitive`
/// completes the op immediately as `Cancelled` without registering the socket in `epoll`.
#[test]
fn cancel_binder_raced_before_publish_completes_without_epoll_registration() {
    let options = AsyncIoOptions {
        positional_io: true,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = EpollTransport::new(&options).unwrap();
    let (ours, _theirs) = UnixStream::pair().unwrap();

    let table = crate::transport::CancelTable::new(64);
    let (op_id, mut handle) = table.alloc().expect("cancel slot");
    table.cancel(op_id, &transport);
    let binder = handle.begin_bind();

    let direct = DirectCompletion {
        kind: DirectKind::SingleFills,
        then: Then::Io(Box::new(|done| {
            FrameBox::new(FrameHeader::new(2), DoneFrame(done))
        })),
        deadline: None,
        hash: None,
        cancel: Some(handle),
    };
    assert!(
        transport
            .try_submit_primitive(
                PrimitiveOp::Recv {
                    sock: ours.as_raw_fd() as usize,
                },
                IoBuf {
                    bytes: vec![0; 16],
                    filled: 0,
                }
                .into(),
                None,
                Some(binder),
                CompletionTarget::Direct(direct),
            )
            .is_ok()
    );
    assert_eq!(
        transport.registered_fds.load(Ordering::Relaxed),
        0,
        "pre-cancelled submit must never register in epoll"
    );

    let mut sink = NoopSink::new();
    assert_eq!(transport.poll_partition(0, 8, &mut sink), 1);
    assert_eq!(transport.readiness_calls.load(Ordering::Relaxed), 0);
    let err = sink
        .emitted
        .pop()
        .unwrap()
        .downcast::<DoneFrame<IoDone>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .result
        .unwrap_err();
    assert!(Cancelled::is(&err), "expected Cancelled, got {err}");
}

/// `open_backoff_max == 0` yields without sleeping on a contended FIFO, and a bounded open
/// deadline ends with `LimitPassed::error(0)` once the stepped clock expires.
#[test]
fn fifo_open_zero_backoff_yields_and_deadline_expires_with_limit_passed() {
    let path = scratch_path("pos-fifo-zero-deadline");
    let _ = std::fs::remove_file(&path);
    let c_fifo = c_path(&path).unwrap();
    // SAFETY: `c_fifo` is a valid NUL-terminated path.
    assert_eq!(unsafe { libc::mkfifo(c_fifo.as_ptr(), 0o600) }, 0);

    let handle = StepClock::new();
    let clock = Clock::stepped(handle.clone());
    let options = AsyncIoOptions {
        positional_io: true,
        clock: clock.clone(),
        open_backoff_base: Duration::ZERO,
        open_backoff_max: Duration::ZERO,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(EpollTransport::new(&options).unwrap());
    let engine = IoStageEngine::unattached(transport.clone(), &options).unwrap();
    let source = engine.source().expect("unattached source");

    let spec = OpenSpec {
        read: false,
        write: true,
        create: Create::Never,
        unix_mode: 0o600,
    };
    engine
        .start_quantum(
            IoQuantum::blocking(
                BlockingOpKind::Open {
                    path: path.clone(),
                    spec,
                    attempt: 0,
                    deadline: Some(clock.now() + Duration::from_millis(5)),
                },
                None,
                Then::Raw(Box::new(|res| {
                    FrameBox::new(FrameHeader::new(3), DoneFrame(res))
                })),
            ),
            None,
        )
        .unwrap();

    // Without advancing the clock, `open_backoff_max == 0` yields immediately and retries.
    for expected in 1..=3 {
        let mut step = Vec::new();
        source.pull(&mut |f| step.push(f), &mut |_| false, 1);
        assert_eq!(step.len(), 1);
        DefaultExecutor::new().run(step.pop().unwrap());
        assert_eq!(transport.blocking_steps.load(Ordering::Relaxed), expected);
    }

    // Advance past the deadline -> open completes with `LimitPassed::error(0)` without invoking
    // another `libc::open` step.
    handle.advance_by(Duration::from_millis(6));
    let mut frames = drive_engine_until_idle(&engine);
    assert_eq!(
        transport.blocking_steps.load(Ordering::Relaxed),
        3,
        "expired open deadline must not invoke execute_blocking_step again"
    );
    assert_eq!(frames.len(), 1);
    let err = frames
        .pop()
        .unwrap()
        .downcast::<DoneFrame<io::Result<usize>>>()
        .unwrap()
        .into_inner()
        .1
        .0
        .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::TimedOut);
    assert_eq!(LimitPassed::moved_of(&err), Some(0));

    let _ = std::fs::remove_file(&path);
}

/// `abandon_all()` drains parked `Stepped` waiters, drops caller buffers and `Gate`s cleanly
/// without running user continuations, and closes the Dekker race when a `SourceCell` holder
/// exits after `abandon_all()` ran under contention.
#[test]
fn abandon_all_drains_waiters_and_breaks_gate_cycle_uncontended_and_contended() {
    struct DropCounter(Arc<AtomicUsize>);
    impl Drop for DropCounter {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::AcqRel);
        }
    }

    // 1. Uncontended forced shutdown via `engine.complete()` drops a parked Stepped waiter's
    //    buffer and `Gate` without calling its continuation.
    let options = AsyncIoOptions {
        positional_io: true,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    };
    let transport1 = Arc::new(EpollTransport::new(&options).unwrap());
    let engine1 = IoStageEngine::unattached(transport1.clone(), &options).unwrap();
    let (ours1, _theirs1) = UnixStream::pair().unwrap();
    let drops1 = Arc::new(AtomicUsize::new(0));
    let called1 = Arc::new(AtomicBool::new(false));
    let called1_c = called1.clone();
    let token1 = DropCounter(drops1.clone());
    engine1
        .start_quantum(
            IoQuantum::multi_piece(
                crate::transport::MultiPieceKind::Read {
                    file: ours1.as_raw_fd() as usize,
                    offset: 0,
                },
                IoBuf {
                    bytes: vec![0; 16],
                    filled: 0,
                }
                .into(),
                0,
                16,
                16,
                None,
                Then::Io(Box::new(move |_| {
                    let _keep = &token1;
                    called1_c.store(true, Ordering::Release);
                    FrameBox::new(FrameHeader::new(1), DoneFrame(()))
                })),
            ),
            None,
        )
        .unwrap();
    assert_eq!(engine1.reap(), 0);
    assert_eq!(transport1.registered_sockets.load(Ordering::Acquire), 1);

    drop(engine1);
    assert_eq!(transport1.registered_sockets.load(Ordering::Acquire), 0);
    assert_eq!(drops1.load(Ordering::Acquire), 1);
    assert!(!called1.load(Ordering::Acquire));
    assert_eq!(
        Arc::strong_count(&transport1),
        1,
        "Gate -> StageGraph -> EpollTransport cycle must be broken on drop"
    );

    // 2. Contended Dekker race: `abandon_all()` runs while another holder owns `SourceCell`, then
    //    that holder releases via `exit_state`, draining all parked waiters and rejecting further
    //    submits untouched.
    let transport2 = Arc::new(EpollTransport::new(&options).unwrap());
    let engine2 = IoStageEngine::unattached(transport2.clone(), &options).unwrap();
    let (ours2, _theirs2) = UnixStream::pair().unwrap();
    let drops2 = Arc::new(AtomicUsize::new(0));
    let called2 = Arc::new(AtomicBool::new(false));
    let called2_c = called2.clone();
    let token2 = DropCounter(drops2.clone());
    engine2
        .start_quantum(
            IoQuantum::multi_piece(
                crate::transport::MultiPieceKind::Read {
                    file: ours2.as_raw_fd() as usize,
                    offset: 0,
                },
                IoBuf {
                    bytes: vec![0; 16],
                    filled: 0,
                }
                .into(),
                0,
                16,
                16,
                None,
                Then::Io(Box::new(move |_| {
                    let _keep = &token2;
                    called2_c.store(true, Ordering::Release);
                    FrameBox::new(FrameHeader::new(2), DoneFrame(()))
                })),
            ),
            None,
        )
        .unwrap();
    assert_eq!(engine2.reap(), 0);
    assert_eq!(transport2.registered_sockets.load(Ordering::Acquire), 1);

    let guard = transport2.state.try_enter().expect("state free");
    transport2.abandon_all();
    assert_eq!(
        transport2.registered_sockets.load(Ordering::Acquire),
        1,
        "contended abandon_all defers state drain to the exiting holder"
    );
    assert!(
        transport2.exit_state(guard, true),
        "exiting holder must observe abandoned and drain EpollState"
    );
    assert_eq!(transport2.registered_sockets.load(Ordering::Acquire), 0);

    // Subsequent submissions return BrokenPipe with inputs untouched.
    let refused = transport2.try_submit_primitive(
        PrimitiveOp::Recv {
            sock: ours2.as_raw_fd() as usize,
        },
        IoBuf {
            bytes: vec![0xAB; 8],
            filled: 0,
        }
        .into(),
        None,
        None,
        CompletionTarget::Direct(DirectCompletion {
            kind: DirectKind::SingleFills,
            then: Then::Io(Box::new(|_| {
                FrameBox::new(FrameHeader::new(3), DoneFrame(()))
            })),
            deadline: None,
            hash: None,
            cancel: None,
        }),
    );
    match refused {
        Err(SubmitPrimitiveError::Io { error, buf, .. }) => {
            assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
            assert_eq!(buf.len(), 8);
        }
        _ => panic!("submit after abandon_all must return BrokenPipe with inputs untouched"),
    }

    drop(engine2);
    assert_eq!(drops2.load(Ordering::Acquire), 1);
    assert!(!called2.load(Ordering::Acquire));
    assert_eq!(Arc::strong_count(&transport2), 1);
}

fn receive_epoll_batch(
    transport: &EpollTransport,
    ours: &UnixStream,
    theirs: &mut UnixStream,
    sink: &mut NoopSink,
    bytes: &[u8],
) -> usize {
    for (index, &byte) in bytes.iter().enumerate() {
        let frame = FrameBox::new(FrameHeader::new(1), DoneFrame((index, byte)));
        let buf = IoBuf {
            bytes: vec![0],
            filled: 0,
        };
        let address = buf.bytes.as_ptr() as usize;
        let direct = DirectCompletion {
            kind: DirectKind::SingleFills,
            then: Then::Io(Box::new(move |done| {
                assert_eq!(done.result.unwrap(), 1);
                assert_eq!(done.buf.bytes.as_ptr() as usize, address);
                assert_eq!(&done.buf.bytes[..done.buf.filled], &[byte]);
                frame
            })),
            deadline: None,
            hash: None,
            cancel: None,
        };
        assert!(
            transport
                .try_submit_primitive(
                    PrimitiveOp::Recv {
                        sock: ours.as_raw_fd() as usize,
                    },
                    buf.into(),
                    None,
                    None,
                    CompletionTarget::Direct(direct),
                )
                .is_ok()
        );
    }

    assert_eq!(transport.registered_fds.load(Ordering::Relaxed), 1);
    theirs.write_all(bytes).unwrap();
    let limit = bytes.len() as u64;
    let before = ALLOCATIONS.with(Cell::get);
    assert_eq!(transport.poll_partition(0, limit, sink), bytes.len());
    let allocations = ALLOCATIONS.with(Cell::get) - before;
    assert_eq!(sink.emitted.len(), bytes.len());
    for (index, (frame, &expected)) in sink.emitted.drain(..).zip(bytes).enumerate() {
        let (_, DoneFrame(tag)) = frame
            .downcast::<DoneFrame<(usize, u8)>>()
            .unwrap()
            .into_inner();
        assert_eq!(tag, (index, expected));
    }
    assert_eq!(transport.poll_partition(0, limit, sink), 0);
    assert!(sink.emitted.is_empty());
    allocations
}

#[test]
fn productive_epoll_polls_reuse_completion_storage() {
    let narrow = EpollTransport::new(&AsyncIoOptions {
        epoll_events: 1,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    let (narrow_ours, mut narrow_theirs) = UnixStream::pair().unwrap();
    let mut sink = NoopSink::new();
    let mut batch = [0u8; 16];
    sink.emitted.reserve_exact(batch.len());
    receive_epoll_batch(&narrow, &narrow_ours, &mut narrow_theirs, &mut sink, &batch);
    let narrow_only_allocations: usize = (0..16)
        .map(|_| receive_epoll_batch(&narrow, &narrow_ours, &mut narrow_theirs, &mut sink, &batch))
        .sum();
    assert_eq!(
        narrow_only_allocations, 0,
        "one descriptor can complete a whole batch"
    );

    let oversized: [u8; MAX_RETAINED_COMPLETIONS + 1] = from_fn(|index| index as u8);
    sink.emitted.reserve_exact(oversized.len());
    for _ in 0..2 {
        receive_epoll_batch(
            &narrow,
            &narrow_ours,
            &mut narrow_theirs,
            &mut sink,
            &oversized,
        );
        assert_eq!(
            receive_epoll_batch(&narrow, &narrow_ours, &mut narrow_theirs, &mut sink, &batch),
            0,
            "an oversized batch must leave the warmed allocation available"
        );
    }

    let wide = EpollTransport::new(&AsyncIoOptions::default()).unwrap();
    let (wide_ours, mut wide_theirs) = UnixStream::pair().unwrap();
    let mut measured_allocations = [0; 2];

    for round in 0..=16u8 {
        for (offset, byte) in batch.iter_mut().enumerate() {
            *byte = round.wrapping_mul(16).wrapping_add(offset as u8);
        }
        let wide_allocations =
            receive_epoll_batch(&wide, &wide_ours, &mut wide_theirs, &mut sink, &batch);
        let narrow_allocations = receive_epoll_batch(
            &narrow,
            &narrow_ours,
            &mut narrow_theirs,
            &mut sink,
            &batch[..1],
        );
        if round != 0 {
            measured_allocations[0] += narrow_allocations;
            measured_allocations[1] += wide_allocations;
        }
    }

    assert_eq!(
        measured_allocations,
        [0, 0],
        "allocations across 16 warmed polls per transport (one and 16 completions)"
    );
}
