#![allow(clippy::disallowed_methods)] // Test fixtures write files and open sockets synchronously, outside any lattice.
use std::io::{Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::path::PathBuf;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_core::frames::{Frame, FrameBox, FrameHeader, RunnableFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource};
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::queues::MpscQueue;
use euhedral_graph::Clock;
use euhedral_graph::testing::StepClock;

use super::super::{
    AsyncIo, AsyncIoOptions, Continuation, DEFAULT_CANCEL_RESERVE_DIVISOR, DEFAULT_MAX_RINGS,
    DEFAULT_PIECE, DEFAULT_RING_ENTRIES, DEFAULT_SLAB_MAX_CHUNK, DEFAULT_SLAB_MIN_CHUNK, DirEntry,
    DirEntryKind, IoBuf, IoDone, IoDoneOwned, IoMemory, IoThen, OpOptions, Platform, ReadOptions,
    Then,
};
use super::*;

const RING_ENTRIES: u32 = DEFAULT_RING_ENTRIES;
const MAX_RINGS: usize = DEFAULT_MAX_RINGS;

impl Ring {
    fn new(index: u32, entries: u32) -> io::Result<Self> {
        let uring = IoUring::builder().setup_clamp().build(entries)?;
        Ok(Self::from_uring(
            uring,
            index,
            Arc::new(IoTimeline::new(format!("io-uring-test-{index}"))),
            DEFAULT_CANCEL_RESERVE_DIVISOR,
            ops::MAX_OPS,
            DEFAULT_SLAB_MIN_CHUNK,
            DEFAULT_SLAB_MAX_CHUNK,
        ))
    }

    fn push_raw_entry_for_test(&self, entry: squeue::Entry, enter: &Enter) {
        let mut guard = self.sq.try_claim().expect("test ring sq is free");
        {
            // SAFETY: `guard` holds exclusive access to `self.sq`; test passes a `Nop` entry.
            let mut sq = unsafe { self.uring.submission_shared() };
            // SAFETY: test passes a `Nop` entry referencing no user-space memory.
            let ok = unsafe { sq.push(&entry) }.is_ok();
            assert!(ok, "test SQ had no room for raw entry");
            sq.sync();
            self.in_kernel.fetch_add(1, Ordering::AcqRel);
        }
        self.submit_sq(&mut guard, enter);
        guard.release_seq_cst();
    }
}

impl UringTransport {
    /// As [`with_options`](Self::with_options), after probing that the kernel accepts an
    /// `io_uring_enter` submission.
    #[cfg(target_os = "linux")]
    pub(crate) fn probed(enter: Box<Enter>, max_piece: usize) -> io::Result<Self> {
        Self::probed_with_options(enter, max_piece, &AsyncIoOptions::default(), 1)
    }

    fn with(enter: Box<Enter>, max_piece: usize) -> io::Result<Self> {
        Self::with_options(enter, max_piece, &AsyncIoOptions::default(), 1)
    }

    fn sized(enter: Box<Enter>, max_piece: usize, ring_entries: u32) -> io::Result<Self> {
        Self::with_options(
            enter,
            max_piece,
            &AsyncIoOptions {
                ring_entries,
                ..AsyncIoOptions::default()
            },
            1,
        )
    }

    pub(crate) fn disable_ftruncate(&mut self) {
        self.supports_ftruncate = false;
    }
}

impl AsyncIo {
    /// An `AsyncIo` on `io_uring` with `enter` in place of `io_uring_enter` and pieces of at most
    /// `max_piece` bytes (tests).
    fn open_with(enter: Box<Enter>, max_piece: usize) -> io::Result<Arc<Self>> {
        Ok(Self::from_engine(Platform::Uring(UringTransport::with(
            enter, max_piece,
        )?)))
    }

    /// As [`open_with`](Self::open_with), with `options` (tests).
    fn open_with_pieces(
        enter: Box<Enter>,
        options: crate::AsyncIoOptions,
    ) -> io::Result<Arc<Self>> {
        Ok(Self::from_engine_with(
            Platform::Uring(UringTransport::with_options(enter, MAX_PIECE, &options, 1)?),
            options,
        ))
    }

    /// As [`open_with`](Self::open_with), with rings of `ring_entries` SQ entries (tests).
    fn open_sized(enter: Box<Enter>, max_piece: usize, ring_entries: u32) -> io::Result<Arc<Self>> {
        Ok(Self::from_engine(Platform::Uring(UringTransport::sized(
            enter,
            max_piece,
            ring_entries,
        )?)))
    }

    /// Native `io_uring` engine with `supports_ftruncate` forced off (tests).
    fn open_uring_without_ftruncate() -> io::Result<Arc<Self>> {
        let mut transport = UringTransport::native(&AsyncIoOptions::default(), 1)?;
        transport.disable_ftruncate();
        Ok(Self::from_engine(Platform::Uring(transport)))
    }
}

fn lock_test<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The io_uring transport of an `AsyncIo` opened on it.
fn uring_of(io: &AsyncIo) -> &UringTransport {
    match &io.inner {
        crate::AsyncIoInner::Uring(engine) => engine.transport(),
        crate::AsyncIoInner::Positional(_) => unreachable!("opened on io_uring"),
    }
}

/// A completion frame: carries what the operation ended with.
struct Done {
    done: Option<IoDone>,
    accepted: Option<io::Result<OwnedFd>>,
}

impl Done {
    fn boxed(tag: u64, done: Option<IoDone>, accepted: Option<io::Result<OwnedFd>>) -> FrameBox {
        FrameBox::new(FrameHeader::new(tag), Self { done, accepted })
    }
}

impl Frame for Done {}

fn then(tag: u64) -> IoThen {
    Box::new(move |done| Done::boxed(tag, Some(done), None))
}

/// Polls as a worker does until `count` completions came out (10 s at most).
fn poll(io: &AsyncIo, count: usize) -> Vec<(u64, Box<Done>)> {
    let mut out = Vec::new();
    let deadline = Instant::now() + Duration::from_secs(10);
    while out.len() < count {
        assert!(Instant::now() < deadline, "the operations did not complete");
        io.reap();
        io.pull(
            &mut |frame| {
                let tag = frame.header().id_hash();
                let done = Box::new(
                    frame
                        .downcast::<Done>()
                        .expect("a Done frame")
                        .into_inner()
                        .1,
                );
                out.push((tag, done));
            },
            &mut |_| false,
            u64::MAX,
        );
    }
    out
}

struct TempFile(PathBuf);

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// A file of `content` in the crate's scratch directory under the target directory.
fn temp_file(name: &str, content: &[u8]) -> (TempFile, std::fs::File) {
    // Without `TEST_TMPDIR`, scratch goes beside the test binary (`target/<profile>/deps/<name>`),
    // never /tmp or $HOME.
    let dir = crate::test_scratch::test_scratch_dir(|| {
        std::env::current_exe()
            .expect("the test binary's path")
            .parent()
            .and_then(std::path::Path::parent)
            .expect("a target directory")
            .join("euhedral-graph-scratch")
    });
    let path = dir.join(format!(
        "{name}-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::write(&path, content).unwrap();
    let file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&path)
        .unwrap();
    (TempFile(path), file)
}

fn content(len: usize, seed: u64) -> Vec<u8> {
    let mut state = seed | 1;
    (0..len)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        })
        .collect()
}

fn buf(len: usize) -> IoBuf {
    IoBuf {
        bytes: vec![0; len],
        filled: 0,
    }
}

/// A read's completion is a frame emitted when the sink is polled and its bytes have arrived.
fn a_reads_completion_is_a_frame_emitted_when_polled_after_its_bytes_arrived(io: Arc<AsyncIo>) {
    let data = content(3 * 4096 + 123, 3);
    let (_guard, file) = temp_file("data", &data);
    io.read(file.as_raw_fd(), 0, buf(4096), then(1)).unwrap();
    io.read(file.as_raw_fd(), 4096, buf(data.len() - 4096), then(2))
        .unwrap();
    let mut out = poll(&io, 2);
    out.sort_by_key(|(tag, _)| *tag);
    let a = out[0].1.done.as_ref().unwrap();
    let b = out[1].1.done.as_ref().unwrap();
    assert_eq!(a.result.as_ref().unwrap(), &4096);
    assert_eq!(b.result.as_ref().unwrap(), &(data.len() - 4096));
    assert_eq!(a.buf.bytes, data[..4096]);
    assert_eq!(&b.buf.bytes[..b.buf.filled], &data[4096..]);
    assert_eq!(io.pending(), 0);
}

/// One shared allocation, as a pinned host arena is: parts of it go to readers, each reaching its
/// bytes through the raw base pointer (never through a reference to the whole).
struct Arena {
    base: *mut u8,
    len: usize,
    capacity: usize,
}

// SAFETY: the base pointer is only read; the bytes are reached through parts that are disjoint
// while their reads run, and through `bytes` after all parts came back.
unsafe impl Send for Arena {}
// SAFETY: as for `Send`.
unsafe impl Sync for Arena {}

impl Arena {
    fn new(bytes: Vec<u8>) -> Self {
        let mut bytes = std::mem::ManuallyDrop::new(bytes);
        Self {
            base: bytes.as_mut_ptr(),
            len: bytes.len(),
            capacity: bytes.capacity(),
        }
    }

    /// All of it; only when no part is out.
    fn bytes(&self) -> &[u8] {
        // SAFETY: `len` initialized bytes of the block; the caller has every part back.
        unsafe { std::slice::from_raw_parts(self.base, self.len) }
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        // SAFETY: the parts of `new`'s vector, not used since.
        drop(unsafe { Vec::from_raw_parts(self.base, self.len, self.capacity) });
    }
}

struct ArenaPart {
    arena: Arc<Arena>,
    offset: usize,
    len: usize,
}

// SAFETY: the part addresses `len` initialized bytes of the arena's block, which does not move
// or go away while an `Arc` of it exists; it holds no reference to them, only a pointer derived
// from the arena's base; the parts of this test are disjoint, and nothing else touches the arena
// until they all came back.
unsafe impl IoMemory for ArenaPart {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        // SAFETY: `offset` is inside the block.
        unsafe { self.arena.base.add(self.offset) }
    }

    fn len(&self) -> usize {
        self.len
    }
}

/// Two reads into disjoint parts of one arena, each cut into short pieces, land at their own
/// offsets of the arena, without a copy.
#[test]
fn reads_into_parts_of_one_arena_land_in_place() {
    let data = content(3 * 4096, 11);
    let (_guard, file) = temp_file("arena", &data);
    let io = AsyncIo::open_with(Box::new(|s: &Submitter<'_>| s.submit()), 1000).unwrap();
    let arena = Arc::new(Arena::new(vec![0xEE; 2 * 4096 + 100]));
    let returned = Arc::new(Mutex::new(Vec::new()));
    // The first part reads the file's last page and the second its first, in the arena's
    // reverse order; the part in between stays untouched.
    for (offset, len, from) in [(0, 4096, 2 * 4096), (4096 + 100, 4096, 0)] {
        let part = ArenaPart {
            arena: arena.clone(),
            offset,
            len,
        };
        let returned = returned.clone();
        io.read_into(
            file.as_raw_fd(),
            from,
            part,
            Box::new(move |done: IoDoneOwned<ArenaPart>| {
                lock_test(&returned).push((done.buf.expect("memory back"), done.result.unwrap()));
                RunnableFrame::new(1, Arc::new(|| {})).into_box()
            }),
        )
        .unwrap();
    }
    let deadline = Instant::now() + Duration::from_secs(10);
    while io.pending() > 0 {
        assert!(Instant::now() < deadline, "the reads did not complete");
        io.reap();
        io.pull(&mut |frame| drop(frame), &mut |_| false, u64::MAX);
    }
    let returned = std::mem::take(&mut *lock_test(&returned));
    assert_eq!(returned.len(), 2);
    assert!(returned.iter().all(|(_, n)| *n == 4096));
    drop(returned);
    let arena = arena.bytes();
    assert_eq!(arena[..4096], data[2 * 4096..]);
    assert!(arena[4096..4096 + 100].iter().all(|&b| b == 0xEE));
    assert_eq!(arena[4096 + 100..], data[..4096]);
}

/// Two writes from disjoint parts of one arena, each cut into short pieces, land at their own
/// offsets on disk without a copy and return their memory intact.
#[test]
fn writes_from_parts_of_one_arena_land_in_place_across_short_pieces() {
    let initial = vec![0xCC; 3 * 4096];
    let (guard, file) = temp_file("arena-write", &initial);
    let io = AsyncIo::open_with(Box::new(|s: &Submitter<'_>| s.submit()), 1000).unwrap();
    let src = content(2 * 4096 + 100, 17);
    let arena = Arc::new(Arena::new(src.clone()));
    let returned = Arc::new(Mutex::new(Vec::new()));
    for (arena_offset, len, file_offset) in [(0, 4096, 2 * 4096), (4096 + 100, 4096, 0)] {
        let part = ArenaPart {
            arena: arena.clone(),
            offset: arena_offset,
            len,
        };
        let returned = returned.clone();
        io.write_from(
            file.as_raw_fd(),
            file_offset,
            part,
            Box::new(move |done: IoDoneOwned<ArenaPart>| {
                lock_test(&returned).push((
                    done.buf.expect("memory back"),
                    done.result.unwrap(),
                    done.filled,
                ));
                RunnableFrame::new(1, Arc::new(|| {})).into_box()
            }),
        )
        .unwrap();
    }
    let deadline = Instant::now() + Duration::from_secs(10);
    while io.pending() > 0 {
        assert!(Instant::now() < deadline, "the writes did not complete");
        io.reap();
        io.pull(&mut drop, &mut |_| false, u64::MAX);
    }
    let returned = std::mem::take(&mut *lock_test(&returned));
    assert_eq!(returned.len(), 2);
    assert!(
        returned
            .iter()
            .all(|(_, n, filled)| *n == 4096 && *filled == 4096)
    );
    drop(returned);
    let on_disk = std::fs::read(&guard.0).unwrap();
    assert_eq!(on_disk[..4096], src[4096 + 100..]);
    assert!(on_disk[4096..2 * 4096].iter().all(|&b| b == 0xCC));
    assert_eq!(on_disk[2 * 4096..], src[..4096]);
}

/// `try_submit_primitive` returns `Busy` untouched on SQ contention or full CQ without calling
/// `GateFactory::take` or leaking `OpSlab` slots, and `Ring::timeline` advances on CQE reap.
#[test]
fn transport_busy_returns_inputs_untouched_and_timeline_advances_on_cqe_reap() {
    use crate::transport::{
        CancelTable, DirectKind, GateFactory, PollEmit, ShortTransfer, StepResultCell,
    };

    struct CountingSink {
        emitted: Vec<FrameBox>,
    }
    impl PollEmit for CountingSink {
        fn emit(&mut self, frame: FrameBox) {
            self.emitted.push(frame);
        }
        fn promote_short(&mut self, _short: ShortTransfer) {
            panic!("unexpected short promotion");
        }
        fn note_lost(&mut self) {}
    }

    let transport = UringTransport::sized(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        MAX_PIECE,
        4,
    )
    .unwrap();
    let timelines = transport.timelines();
    assert_eq!(timelines.len(), 1);
    assert_eq!(timelines[0].completed(), 0);

    let ring = transport.ring().unwrap();
    let data = content(64, 23);
    let (_guard, file) = temp_file("busy-untouched", &data);

    // 1. Contended `sq` returns `Busy` with `buf` intact and never invokes `GateFactory`.
    let sq_guard = ring.sq.try_claim().expect("sq free");
    let gate_called = AtomicBool::new(false);
    let mut make_gate = || {
        gate_called.store(true, Ordering::Release);
        unreachable!("GateFactory must not be called on Busy");
    };
    let res = transport.try_submit_primitive(
        PrimitiveOp::ReadPiece {
            file: file.as_raw_fd() as usize,
            offset: 0,
            buf_offset: 0,
            len: 32,
        },
        IoBuf {
            bytes: vec![0xAA; 32],
            filled: 0,
        }
        .into(),
        None,
        None,
        CompletionTarget::Stepped {
            slot: StepResultCell::new(),
            gate: GateFactory::new(&mut make_gate),
        },
    );
    assert!(!gate_called.load(Ordering::Acquire));
    match res {
        Err(SubmitPrimitiveError::Busy {
            buf: Buf::Vec(b), ..
        }) => {
            assert_eq!(b.bytes.len(), 32);
            assert!(b.bytes.iter().all(|&x| x == 0xAA));
        }
        _ => panic!("expected Busy with untouched buffer"),
    }
    drop(sq_guard);

    // 2. Pre-cancelled `CancelBinder` replaces the real SQE with a `Nop` and completes as Cancelled.
    let cancel_table = CancelTable::new(16);
    let (op_id, mut handle) = cancel_table.alloc().unwrap();
    cancel_table.cancel(op_id, &transport);
    let binder = handle.begin_bind();
    transport
        .try_submit_primitive(
            PrimitiveOp::ReadPiece {
                file: file.as_raw_fd() as usize,
                offset: 0,
                buf_offset: 0,
                len: 16,
            },
            buf(16).into(),
            None,
            Some(binder),
            CompletionTarget::Direct(DirectCompletion {
                then: crate::Then::Io(then(77)),
                kind: DirectKind::Transfer {
                    kind: crate::transport::MultiPieceKind::Read {
                        file: file.as_raw_fd() as usize,
                        offset: 0,
                    },
                    total: 16,
                    piece_size: 16,
                },
                deadline: None,
                hash: None,
                cancel: Some(handle),
            }),
        )
        .unwrap_or_else(|_| panic!("expected raced-cancel submission to succeed"));

    let mut sink = CountingSink {
        emitted: Vec::new(),
    };
    let deadline = Instant::now() + Duration::from_secs(10);
    while sink.emitted.is_empty() {
        assert!(Instant::now() < deadline, "aborted op did not reap");
        transport.poll_partition(0, u64::MAX, &mut sink);
    }
    let done = sink
        .emitted
        .pop()
        .unwrap()
        .downcast::<Done>()
        .unwrap()
        .into_inner()
        .1
        .done
        .unwrap();
    assert!(Cancelled::is(&done.result.unwrap_err()));
    assert!(
        timelines[0].completed() >= 1,
        "reaping a CQE must advance the ring's IoTimeline"
    );
    assert_eq!(ring.in_kernel.load(Ordering::Acquire), 0);
}

/// Memory implementing `IoMemory` that counts drops to verify leak vs cleanup contracts.
struct DropCountedMemory {
    bytes: Vec<u8>,
    drops: Arc<AtomicUsize>,
}

impl Drop for DropCountedMemory {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::AcqRel);
    }
}

// SAFETY: delegates to `Vec<u8>`, whose heap block stays in place on move.
unsafe impl IoMemory for DropCountedMemory {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        self.bytes.as_mut_ptr()
    }

    fn len(&self) -> usize {
        self.bytes.len()
    }
}

/// Dropping an io_uring `AsyncIo` with an in-flight `write_from` leaks the `IoMemory` (the
/// kernel may still read it) and never calls its continuation.
#[test]
fn dropping_uring_with_in_flight_write_from_leaks_memory_without_calling_then() {
    let (_guard, file) = temp_file("drop-uring-write-from", &[0; 64]);
    let io = AsyncIo::open_with(
        Box::new(|_: &Submitter<'_>| Err(io::Error::from_raw_os_error(libc::EBUSY))),
        MAX_PIECE,
    )
    .unwrap();
    let drops = Arc::new(AtomicUsize::new(0));
    let called = Arc::new(AtomicBool::new(false));
    let called_in = called.clone();
    io.write_from(
        file.as_raw_fd(),
        0,
        DropCountedMemory {
            bytes: vec![0x5A; 64],
            drops: drops.clone(),
        },
        Box::new(move |_| {
            called_in.store(true, Ordering::Release);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    )
    .unwrap();
    assert_eq!(io.pending(), 1);
    drop(io);
    assert_eq!(
        drops.load(Ordering::Acquire),
        0,
        "in-flight io_uring write_from memory must be leaked on drop"
    );
    assert!(!called.load(Ordering::Acquire), "continuation must not run");
}

/// Dropping a positional `AsyncIo` with in-flight `write_from` operations drops their
/// `IoMemory` cleanly (nothing is in a kernel) without calling their continuations.
#[test]
fn dropping_positional_with_in_flight_write_from_drops_memory_without_calling_then() {
    let io = positional();
    let (_guard, file) = temp_file("drop-pos-write-from", &[0; 64]);
    // Create a pipe filled to capacity so a positional stream write sits waiting in epoll.
    let mut fds = [0; 2];
    // SAFETY: `fds` is a valid 2-element array for `pipe2`.
    let rc = unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC | libc::O_NONBLOCK) };
    assert_eq!(rc, 0);
    // SAFETY: `pipe2` returned two fresh owned descriptors.
    let (_read_end, write_end) =
        unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) };
    let fill = [0xFFu8; 4096];
    loop {
        // SAFETY: `write_end` is a live non-blocking pipe write end.
        let n = unsafe { libc::write(write_end.as_raw_fd(), fill.as_ptr().cast(), fill.len()) };
        if n <= 0 {
            break;
        }
    }

    let drops = Arc::new(AtomicUsize::new(0));
    let called = Arc::new(AtomicBool::new(false));
    let called_a = called.clone();
    // 1. Submitted and stepped once so it waits in `fd_table` (stream mode after ESPIPE).
    io.write_from(
        write_end.as_raw_fd(),
        0,
        DropCountedMemory {
            bytes: vec![0x33; 128],
            drops: drops.clone(),
        },
        Box::new(move |_| {
            called_a.store(true, Ordering::Release);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    )
    .unwrap();
    assert_eq!(io.reap(), 0);

    // 2. Submitted and still queued in `incoming` (not yet polled).
    let called_b = called.clone();
    io.write_from(
        file.as_raw_fd(),
        0,
        DropCountedMemory {
            bytes: vec![0x44; 64],
            drops: drops.clone(),
        },
        Box::new(move |_| {
            called_b.store(true, Ordering::Release);
            RunnableFrame::new(2, Arc::new(|| {})).into_box()
        }),
    )
    .unwrap();

    assert_eq!(drops.load(Ordering::Acquire), 0);
    drop(io);
    assert_eq!(
        drops.load(Ordering::Acquire),
        2,
        "positional engine drops in-flight write_from memory cleanly"
    );
    assert!(
        !called.load(Ordering::Acquire),
        "continuations must not run"
    );
}

/// Reads from many threads each complete once: 8 threads submit on rings of their own;
/// each stays alive (polling, one poller at a time) until every read completed, since io_uring
/// cancels an exited thread's operations.
#[test]
fn reads_from_many_threads_each_complete_once() {
    let data = Arc::new(content(64 * 4096, 5));
    let (_guard, file) = temp_file("many", &data);
    let io = AsyncIo::open().unwrap();
    let fd = file.as_raw_fd();
    let results = Arc::new(Mutex::new(Vec::new()));
    let poller = Arc::new(Mutex::new(()));
    let threads: Vec<_> = (0..8u64)
        .map(|t| {
            let (io, results, poller) = (io.clone(), results.clone(), poller.clone());
            std::thread::spawn(move || {
                for i in t * 8..t * 8 + 8 {
                    io.read(fd, 4096 * i, buf(4096), then(i)).unwrap();
                }
                let deadline = Instant::now() + Duration::from_secs(10);
                while lock_test(&results).len() < 64 {
                    assert!(Instant::now() < deadline, "the reads did not complete");
                    let _one_poller = lock_test(&poller);
                    io.reap();
                    io.pull(
                        &mut |frame| lock_test(&results).push(frame),
                        &mut |_| false,
                        u64::MAX,
                    );
                }
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
    let mut results: Vec<(u64, Box<Done>)> = std::mem::take(&mut *lock_test(&results))
        .into_iter()
        .map(|f| {
            (
                f.header().id_hash(),
                Box::new(f.downcast::<Done>().unwrap().into_inner().1),
            )
        })
        .collect();
    results.sort_by_key(|(tag, _)| *tag);
    assert_eq!(
        results.iter().map(|(tag, _)| *tag).collect::<Vec<_>>(),
        (0..64).collect::<Vec<_>>()
    );
    for (i, done) in results {
        let done = done.done.unwrap();
        assert_eq!(done.result.unwrap(), 4096);
        assert_eq!(
            done.buf.bytes,
            data[4096 * i as usize..4096 * (i as usize + 1)]
        );
    }
    assert_eq!(
        uring_of(&io).ring_count.load(Ordering::Acquire),
        8,
        "a ring per submitting thread"
    );
    assert_eq!(io.pending(), 0);
}

/// A read past the end of the file fails.
fn a_read_past_the_end_of_the_file_fails(io: Arc<AsyncIo>) {
    let (_guard, file) = temp_file("short", &[0; 100]);
    io.read(file.as_raw_fd(), 8192, buf(4096), then(9)).unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(
        done.result.unwrap_err().kind(),
        io::ErrorKind::UnexpectedEof
    );
}

/// The file ends inside the read: it completes with the bytes there were (a read of "up to" its
/// buffer).
fn a_read_the_file_ends_inside_completes_with_the_bytes_there_were(io: Arc<AsyncIo>) {
    let data = content(4096 + 100, 13);
    let (_guard, file) = temp_file("tail", &data);
    io.read(file.as_raw_fd(), 0, buf(2 * 4096), then(1))
        .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(done.result.unwrap(), data.len());
    assert_eq!(&done.buf.bytes[..done.buf.filled], &data[..]);
}

/// A refused submission leaves no entry that reads or completes later: a refused enter leaves the operation queued (the caller has handed its buffer over), and
/// a later poll hands it to the kernel; it completes once, with its bytes, and nothing else
/// completes.
#[test]
fn a_refused_enter_is_handed_over_by_a_later_poll_and_completes_once() {
    let data = content(2 * 4096, 7);
    let (_guard, file) = temp_file("refused", &data);
    let calls = Arc::new(AtomicUsize::new(0));
    let counted = calls.clone();
    let io = AsyncIo::open_with(
        Box::new(move |submitter: &Submitter<'_>| {
            if counted.fetch_add(1, Ordering::AcqRel) == 0 {
                Err(io::Error::from_raw_os_error(libc::EBUSY))
            } else {
                submitter.submit()
            }
        }),
        MAX_PIECE,
    )
    .unwrap();
    io.read(file.as_raw_fd(), 4096, buf(4096), then(1)).unwrap();
    assert_eq!(io.pending(), 1);
    let mut out = poll(&io, 1);
    for _ in 0..100 {
        io.reap();
        io.pull(
            &mut |_| panic!("nothing else completes"),
            &mut |_| false,
            u64::MAX,
        );
    }
    let done = out.pop().unwrap().1.done.unwrap();
    assert_eq!(done.result.unwrap(), 4096);
    assert_eq!(done.buf.bytes, data[4096..]);
    assert!(calls.load(Ordering::Acquire) >= 2, "the poll entered again");
    assert_eq!(io.pending(), 0);
}

#[test]
fn polling_submits_only_the_remaining_read_after_a_short_enter() {
    let (_guard, file) = temp_file("short-enter", b"abcd");
    let calls = Arc::new(AtomicUsize::new(0));
    let counted = calls.clone();
    let io = AsyncIo::open_with(
        Box::new(
            move |submitter| match counted.fetch_add(1, Ordering::Relaxed) {
                0 => Err(io::Error::from_raw_os_error(libc::EBUSY)),
                // SAFETY: submit just the first of two independent pinned reads, without waiting.
                1 => unsafe { submitter.enter::<libc::sigset_t>(1, 0, 0, None) },
                2 => {
                    let submitted = submitter.submit()?;
                    assert_eq!(submitted, 1, "only the second read remains");
                    Ok(submitted)
                }
                _ => panic!("both reads were already submitted"),
            },
        ),
        MAX_PIECE,
    )
    .unwrap();
    io.read(file.as_raw_fd(), 0, buf(2), then(1)).unwrap();
    io.read(file.as_raw_fd(), 2, buf(2), then(2)).unwrap();
    assert_eq!(calls.load(Ordering::Relaxed), 2);
    io.reap();
    assert_eq!(
        calls.load(Ordering::Relaxed),
        3,
        "the poll must submit the second read"
    );

    let mut frames = poll(&io, 2);
    frames.sort_unstable_by_key(|(tag, _)| *tag);
    assert_eq!(frames.len(), 2);
    for ((tag, frame), (id, bytes)) in frames.into_iter().zip([(1, b"ab"), (2, b"cd")]) {
        assert_eq!(tag, id);
        let done = frame.done.unwrap();
        assert_eq!(done.result.unwrap(), 2);
        assert_eq!(done.buf.bytes, bytes);
    }
    assert_eq!(io.pending(), 0);
    assert!(!uring_of(&io).has_aux_pending());
}

#[test]
fn polling_retries_a_queued_cancel_after_a_zero_progress_enter() {
    let (ours, _silent) = socket_pair(4096);
    let calls = Arc::new(AtomicUsize::new(0));
    let counted = calls.clone();
    let io = AsyncIo::open_sized(
        Box::new(
            move |submitter| match counted.fetch_add(1, Ordering::Relaxed) {
                0 => Err(io::Error::from_raw_os_error(libc::EBUSY)),
                // SAFETY: submit the pinned receive and its linked timeout together, leaving the cancel.
                1 => unsafe { submitter.enter::<libc::sigset_t>(2, 0, 0, None) },
                2 => Ok(0),
                3 => submitter.submit(),
                _ => panic!("the cancel was already submitted"),
            },
        ),
        MAX_PIECE,
        4,
    )
    .unwrap();
    let id = io
        .recv_with(
            ours.as_raw_fd(),
            buf(1),
            OpOptions {
                limit: Some(Duration::from_secs(3600)),
            },
            then(7),
        )
        .unwrap();
    io.cancel(id);
    let transport = uring_of(&io);
    let ring = transport.rings[0].get().unwrap();
    assert_eq!(io.reap(), 0);
    assert_eq!(
        calls.load(Ordering::Relaxed),
        3,
        "yield after one retry without progress"
    );
    assert_eq!(ring.in_kernel.load(Ordering::Acquire), 3);
    assert_eq!(transport.aux_in_kernel.load(Ordering::Acquire), 2);
    io.reap();
    assert_eq!(
        calls.load(Ordering::Relaxed),
        4,
        "the next poll must submit the cancel"
    );

    let deadline = Instant::now() + Duration::from_secs(10);
    while ring.in_kernel.load(Ordering::Acquire) > 0 {
        assert!(
            Instant::now() < deadline,
            "receive, timeout and cancel did not all complete"
        );
        io.reap();
    }
    assert_eq!(ring.timeline.completed(), 3);
    assert!(!transport.has_aux_pending());
    let mut frames = pull_all(&io);
    assert_eq!(frames.len(), 1);
    let (tag, frame) = frames.pop().unwrap();
    assert_eq!(tag, 7);
    assert!(Cancelled::is(&frame.done.unwrap().result.unwrap_err()));
    assert_eq!(io.pending(), 0);
}

#[test]
fn a_completed_receive_keeps_its_timeout_alive_through_slot_reuse() {
    let (ours, mut peer) = socket_pair(4096);
    peer.write_all(&[9]).unwrap();
    let first = AtomicBool::new(true);
    let release = Arc::new(AtomicBool::new(false));
    let released = release.clone();
    let io = AsyncIo::open_with(
        Box::new(move |submitter| {
            if first.swap(false, Ordering::Relaxed) {
                // SAFETY: the pinned receive is first. Keep the timeout queued after it.
                return unsafe { submitter.enter::<libc::sigset_t>(1, 0, 0, None) };
            }
            if !released.load(Ordering::Acquire) {
                return Err(io::Error::from_raw_os_error(libc::EBUSY));
            }
            submitter.submit()
        }),
        MAX_PIECE,
    )
    .unwrap();
    let fd = ours.as_raw_fd();
    io.recv_with(
        fd,
        buf(1),
        OpOptions {
            limit: Some(Duration::from_secs(3600)),
        },
        then(1),
    )
    .unwrap();
    let mut first = poll(&io, 1);
    let (tag, frame) = first.pop().unwrap();
    assert_eq!(tag, 1);
    let done = frame.done.unwrap();
    assert_eq!(done.result.unwrap(), 1);
    assert_eq!(done.buf.bytes, [9]);
    let transport = uring_of(&io);
    let ring = transport.ring().unwrap();
    let weak = {
        let reaper = ring.cq.try_enter().unwrap();
        let limit = reaper
            .trailing_limits
            .values()
            .next()
            .expect("the queued timeout must stay pinned");
        Arc::downgrade(limit)
    };
    assert_eq!(ring.in_kernel.load(Ordering::Acquire), 1);
    io.recv(fd, buf(1), then(2)).unwrap();
    assert_eq!(ring.in_kernel.load(Ordering::Acquire), 2);
    assert!(weak.upgrade().is_some());
    release.store(true, Ordering::Release);
    let deadline = Instant::now() + Duration::from_secs(10);
    while transport.has_aux_pending() {
        assert!(Instant::now() < deadline, "the old timeout never retired");
        io.reap();
    }
    assert!(weak.upgrade().is_none());
    assert_eq!(ring.in_kernel.load(Ordering::Acquire), 1);
    peer.write_all(&[8]).unwrap();
    let mut second = poll(&io, 1);
    let (tag, frame) = second.pop().unwrap();
    assert_eq!(tag, 2);
    let done = frame.done.unwrap();
    assert_eq!(done.result.unwrap(), 1);
    assert_eq!(done.buf.bytes, [8]);
    assert_eq!(ring.in_kernel.load(Ordering::Acquire), 0);
    assert_eq!(io.pending(), 0);
}

/// Submit the receive and timeout separately. Let the test decide when a cancel can enter.
fn split_receive(fd: RawFd, limit: Duration) -> (Arc<AsyncIo>, OpId, Arc<AtomicBool>) {
    let calls = AtomicUsize::new(0);
    let release = Arc::new(AtomicBool::new(false));
    let released = release.clone();
    let io = AsyncIo::open_with(
        Box::new(move |submitter| {
            match calls.fetch_add(1, Ordering::Relaxed) {
                // SAFETY: the first entry is a pinned receive, submitted without waiting.
                0 => unsafe { submitter.enter::<libc::sigset_t>(1, 0, 0, None) },
                1 => submitter.submit(),
                _ if !released.load(Ordering::Acquire) => {
                    Err(io::Error::from_raw_os_error(libc::EBUSY))
                }
                _ => submitter.submit(),
            }
        }),
        MAX_PIECE,
    )
    .unwrap();
    let id = io
        .recv_with(fd, buf(1), OpOptions { limit: Some(limit) }, then(3))
        .unwrap();
    let ring = uring_of(&io).ring().unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    while ring.timeline.completed() == 0 {
        assert!(
            Instant::now() < deadline,
            "the detached timeout never completed"
        );
        io.reap();
    }
    assert_eq!(ring.timeline.completed(), 1);
    (io, id, release)
}

fn finish_split_receive(io: &AsyncIo, release: &AtomicBool) -> IoDone {
    let transport = uring_of(io);
    let ring = transport.ring().unwrap();
    assert_eq!(
        transport.aux_in_kernel.load(Ordering::Acquire),
        1,
        "one queued cancel"
    );
    release.store(true, Ordering::Release);
    let mut frames = poll(io, 1);
    let (tag, frame) = frames.pop().unwrap();
    assert_eq!(tag, 3);
    let deadline = Instant::now() + Duration::from_secs(10);
    while transport.has_aux_pending() {
        assert!(
            Instant::now() < deadline,
            "the cancel acknowledgment never arrived"
        );
        io.reap();
    }
    assert_eq!(ring.timeline.completed(), 3);
    assert_eq!(ring.in_kernel.load(Ordering::Acquire), 0);
    assert!(ring.cq.try_enter().unwrap().detached.is_empty());
    assert_eq!(io.pending(), 0);
    frame.done.unwrap()
}

#[test]
fn a_silent_receive_observes_its_deadline_after_a_split_timeout() {
    let (ours, _silent) = socket_pair(4096);
    let (io, _, release) = split_receive(ours.as_raw_fd(), Duration::ZERO);
    assert_eq!(io.reap(), 0);
    let error = finish_split_receive(&io, &release).result.unwrap_err();
    assert!(LimitPassed::is(&error), "{error:?}");
}

#[test]
fn data_that_beats_a_detached_timeout_cancel_is_delivered() {
    let (ours, mut peer) = socket_pair(4096);
    let (io, _, release) = split_receive(ours.as_raw_fd(), Duration::ZERO);
    peer.write_all(&[42]).unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    while io.unreaped_count() > 0 {
        assert!(
            Instant::now() < deadline,
            "the ready receive did not complete before cancellation"
        );
        io.reap();
    }
    let done = finish_split_receive(&io, &release);
    assert_eq!(done.result.unwrap(), 1);
    assert_eq!(done.buf.bytes, [42]);
}

#[test]
fn a_user_cancel_before_a_detached_deadline_stays_cancelled() {
    let (ours, _silent) = socket_pair(4096);
    let (io, id, release) = split_receive(ours.as_raw_fd(), Duration::from_secs(3600));
    assert_eq!(io.reap(), 0);
    let transport = uring_of(&io);
    assert_eq!(transport.aux_in_kernel.load(Ordering::Acquire), 0);
    assert_eq!(
        transport
            .ring()
            .unwrap()
            .cq
            .try_enter()
            .unwrap()
            .detached
            .len(),
        1
    );
    io.cancel(id);
    let error = finish_split_receive(&io, &release).result.unwrap_err();
    assert!(Cancelled::is(&error), "{error:?}");
}

/// The stand-in backend with pieces of at most `max_piece` bytes: every read, write and send
/// longer than that completes short and is resubmitted for the rest.
fn short_pieces(max_piece: usize) -> Arc<AsyncIo> {
    AsyncIo::open_with(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        max_piece,
    )
    .unwrap()
}

/// A short read: the rest is resubmitted by the poll that reaped the short part,
/// and the read completes once, with all its bytes.
fn short_reads_and_writes_are_resubmitted_until_every_byte_moved(short: fn(usize) -> Arc<AsyncIo>) {
    let data = content(10 * 4096 + 7, 31);
    let (guard, file) = temp_file("pieces", &data);
    let io = short(4096);
    io.read(file.as_raw_fd(), 0, buf(data.len()), then(1))
        .unwrap();
    let read = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(read.result.unwrap(), data.len());
    assert_eq!(read.buf.bytes, data);
    let more = content(5 * 4096 + 1, 37);
    io.write(
        file.as_raw_fd(),
        0,
        IoBuf {
            filled: more.len(),
            bytes: more.clone(),
        },
        then(2),
    )
    .unwrap();
    assert_eq!(
        poll(&io, 1).pop().unwrap().1.done.unwrap().result.unwrap(),
        more.len()
    );
    assert_eq!(&std::fs::read(&guard.0).unwrap()[..more.len()], &more[..]);
    assert_eq!(io.pending(), 0);
}

/// An `AsyncIo` on the positional engine whose pieces are at most `max_piece` bytes.
fn short_positional(max_piece: usize) -> Arc<AsyncIo> {
    AsyncIo::from_engine(Platform::Positional(
        crate::positional::EpollTransport::with_piece(max_piece),
    ))
}

fn socket_pair(sndbuf: i32) -> (OwnedFd, std::os::unix::net::UnixStream) {
    let (ours, theirs) = std::os::unix::net::UnixStream::pair().unwrap();
    // SAFETY: setsockopt on a socket we own, with a pointer to an int that outlives the call.
    let set = unsafe {
        libc::setsockopt(
            ours.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_SNDBUF,
            std::ptr::from_ref(&sndbuf).cast(),
            size_of::<i32>() as libc::socklen_t,
        )
    };
    assert_eq!(set, 0);
    (OwnedFd::from(ours), theirs)
}

/// A send larger than the socket's buffer and the stand-in's pieces completes only when every
/// byte is in the kernel, in order, after many short sends (the peer reads as it goes).
fn a_short_send_is_resubmitted_until_every_byte_is_in_the_kernel(short: fn(usize) -> Arc<AsyncIo>) {
    let io = short(3000);
    let (ours, mut theirs) = socket_pair(4096);
    let data = content(1 << 20, 41);
    let expected = data.clone();
    let reader = std::thread::spawn(move || {
        let mut got = vec![0; expected.len()];
        theirs.read_exact(&mut got).unwrap();
        assert!(got == expected, "the bytes arrive whole and in order");
    });
    io.send(
        ours.as_raw_fd(),
        IoBuf {
            filled: data.len(),
            bytes: data,
        },
        then(1),
    )
    .unwrap();
    let sent = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(
        sent.result.unwrap(),
        1 << 20,
        "one completion, for all of it"
    );
    reader.join().unwrap();
    assert_eq!(io.pending(), 0);
}

/// The peer goes away part-way through a send: the error that stopped it reaches the caller's
/// continuation.
fn a_send_stopped_part_way_carries_its_error(short: fn(usize) -> Arc<AsyncIo>) {
    let io = short(3000);
    let (ours, mut theirs) = socket_pair(4096);
    let reader = std::thread::spawn(move || {
        let mut some = vec![0; 20_000];
        theirs.read_exact(&mut some).unwrap();
    });
    io.send(
        ours.as_raw_fd(),
        IoBuf {
            filled: 1 << 20,
            bytes: vec![9; 1 << 20],
        },
        then(1),
    )
    .unwrap();
    let sent = poll(&io, 1).pop().unwrap().1.done.unwrap();
    reader.join().unwrap();
    let error = sent.result.unwrap_err();
    assert!(
        matches!(error.raw_os_error(), Some(libc::EPIPE | libc::ECONNRESET)),
        "the closed peer's error: {error}"
    );
    assert_eq!(io.pending(), 0);
}

/// More operations than the completion queue holds wait in the backlog and all complete, each
/// once.
fn operations_beyond_the_queues_room_wait_and_all_complete(io: Arc<AsyncIo>) {
    let data = content(4096, 17);
    let (_guard, file) = temp_file("backlog", &data);
    let count = 3 * RING_ENTRIES as u64;
    for i in 0..count {
        io.read(file.as_raw_fd(), i % 4096, buf(1), then(i))
            .unwrap();
    }
    let mut out = poll(&io, count as usize);
    out.sort_by_key(|(tag, _)| *tag);
    for (i, done) in out {
        let done = done.done.unwrap();
        assert_eq!(done.result.unwrap(), 1);
        assert_eq!(done.buf.bytes[0], data[(i % 4096) as usize]);
    }
    assert_eq!(io.pending(), 0);
}

fn a_poll_hands_on_no_more_than_its_demand(io: Arc<AsyncIo>) {
    let (_guard, file) = temp_file("demand", &content(4096, 19));
    for i in 0..4 {
        io.read(file.as_raw_fd(), 0, buf(16), then(i)).unwrap();
    }
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut seen = 0;
    while seen < 4 {
        assert!(Instant::now() < deadline);
        let mut batch = 0;
        io.reap();
        io.pull(&mut |_| batch += 1, &mut |_| false, 1);
        assert!(batch <= 1);
        seen += batch;
    }
    assert_eq!(io.pending(), 0);
}

/// The lattice's direct pulls stop before ordered frames: a held-back completion goes out first
/// on a later poll.
fn a_pull_stops_before_the_completion_its_stop_matches_and_hands_it_on_later_in_order(
    io: Arc<AsyncIo>,
) {
    let (_guard, file) = temp_file("stop", &content(64, 43));
    io.read(file.as_raw_fd(), 0, buf(8), then(1)).unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut reaped = 0;
    while reaped == 0 {
        assert!(Instant::now() < deadline, "the read did not complete");
        reaped = io.reap();
        let pulled = io.pull(&mut |_| panic!("held back"), &mut |_| true, u64::MAX);
        assert_eq!(pulled, 0);
    }
    assert_eq!(io.pending(), 1, "a held-back completion is still pending");
    io.read(file.as_raw_fd(), 8, buf(8), then(2)).unwrap();
    let tags: Vec<u64> = poll(&io, 2).into_iter().map(|(tag, _)| tag).collect();
    assert_eq!(tags, [1, 2], "the held-back completion goes first");
    assert_eq!(io.pending(), 0);
}

fn a_write_completes_when_all_its_bytes_are_in_the_file(io: Arc<AsyncIo>) {
    let (guard, file) = temp_file("write", &[]);
    let data = content(3 * 4096 + 5, 23);
    io.write(
        file.as_raw_fd(),
        10,
        IoBuf {
            filled: data.len(),
            bytes: data.clone(),
        },
        then(1),
    )
    .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(done.result.unwrap(), data.len());
    let written = std::fs::read(&guard.0).unwrap();
    assert_eq!(&written[10..], &data[..]);
    assert_eq!(&written[..10], &[0; 10]);
}

fn empty_reads_and_writes_and_submissions_after_complete_are_refused_at_once(io: Arc<AsyncIo>) {
    let (_guard, file) = temp_file("refuse", &[1; 16]);
    assert!(
        io.read(file.as_raw_fd(), 0, IoBuf::default(), then(1))
            .is_err()
    );
    assert!(
        io.write(
            file.as_raw_fd(),
            0,
            IoBuf {
                bytes: vec![1],
                filled: 2
            },
            then(2)
        )
        .is_err()
    );
    io.complete();
    assert!(io.read(file.as_raw_fd(), 0, buf(4), then(3)).is_err());
    assert_eq!(io.pending(), 0);
}

fn accept_send_and_receive_on_a_loopback_connection(io: Arc<AsyncIo>) {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    io.accept(
        listener.as_raw_fd(),
        Box::new(|accepted| {
            FrameBox::new(
                FrameHeader::new(1),
                Done {
                    done: None,
                    accepted: Some(accepted),
                },
            )
        }),
    )
    .unwrap();
    #[allow(clippy::disallowed_types)] // the test's peer
    let mut peer = std::net::TcpStream::connect(addr).unwrap();
    let accepted = poll(&io, 1).pop().unwrap().1.accepted.unwrap().unwrap();

    let message = b"hello, world".to_vec();
    io.send(
        accepted.as_raw_fd(),
        IoBuf {
            filled: message.len(),
            bytes: message.clone(),
        },
        then(2),
    )
    .unwrap();
    let sent = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(sent.result.unwrap(), message.len());
    let mut got = vec![0; message.len()];
    peer.read_exact(&mut got).unwrap();
    assert_eq!(got, message);

    io.recv(accepted.as_raw_fd(), buf(64), then(3)).unwrap();
    peer.write_all(b"credit").unwrap();
    let received = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(received.result.unwrap(), 6);
    assert_eq!(&received.buf.bytes[..received.buf.filled], b"credit");

    io.recv(accepted.as_raw_fd(), buf(64), then(4)).unwrap();
    drop(peer);
    let end = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(end.result.unwrap(), 0, "the peer's end of stream");
}

/// A new TCP socket for a connect (the caller makes it; `connect` only connects it).
fn tcp_socket() -> OwnedFd {
    // SAFETY: plain socket(2); the result is checked and owned at once.
    let fd = unsafe { libc::socket(libc::AF_INET, libc::SOCK_STREAM | libc::SOCK_CLOEXEC, 0) };
    assert!(fd >= 0, "socket: {}", io::Error::last_os_error());
    // SAFETY: a new descriptor no one else owns.
    unsafe { OwnedFd::from_raw_fd(fd) }
}

fn connected(tag: u64) -> Continuation<io::Result<()>> {
    Box::new(move |result| {
        let done = IoDone {
            buf: IoBuf::default(),
            result: result.map(|()| 0),
        };
        FrameBox::new(
            FrameHeader::new(tag),
            Done {
                done: Some(done),
                accepted: None,
            },
        )
    })
}

fn a_connect_completes_once_connected_or_refused(io: Arc<AsyncIo>) {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let socket = tcp_socket();
    io.connect(
        socket.as_raw_fd(),
        listener.local_addr().unwrap(),
        connected(1),
    )
    .unwrap();
    assert!(poll(&io, 1).pop().unwrap().1.done.unwrap().result.is_ok());
    let (mut theirs, _) = listener.accept().unwrap();
    io.send(
        socket.as_raw_fd(),
        IoBuf {
            filled: 4,
            bytes: b"OKAY".to_vec(),
        },
        then(2),
    )
    .unwrap();
    assert_eq!(
        poll(&io, 1).pop().unwrap().1.done.unwrap().result.unwrap(),
        4
    );
    let mut got = [0; 4];
    theirs.read_exact(&mut got).unwrap();
    assert_eq!(&got, b"OKAY");

    // Nothing listens there any more: refused (no server running).
    let closed = listener.local_addr().unwrap();
    drop((listener, theirs));
    let socket = tcp_socket();
    io.connect(socket.as_raw_fd(), closed, connected(3))
        .unwrap();
    let refused = poll(&io, 1)
        .pop()
        .unwrap()
        .1
        .done
        .unwrap()
        .result
        .unwrap_err();
    assert_eq!(refused.kind(), io::ErrorKind::ConnectionRefused);
    assert_eq!(io.pending(), 0);
}

fn a_send_to_a_closed_peer_fails_without_a_signal(io: Arc<AsyncIo>) {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    #[allow(clippy::disallowed_types)] // the test's peer
    let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (theirs, _) = listener.accept().unwrap();
    drop(theirs);
    let mut failed = false;
    for i in 0..20 {
        io.send(
            ours.as_raw_fd(),
            IoBuf {
                bytes: vec![7; 65536],
                filled: 65536,
            },
            then(i),
        )
        .unwrap();
        if poll(&io, 1).pop().unwrap().1.done.unwrap().result.is_err() {
            failed = true;
            break;
        }
    }
    assert!(
        failed,
        "a closed peer fails the send (EPIPE or ECONNRESET), and the process is still here"
    );
}

fn a_datagram_goes_to_its_address(io: Arc<AsyncIo>) {
    let receiver = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
    receiver
        .set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    let sender = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
    let datagram = b"datagram payload".to_vec();
    io.send_to(
        sender.as_raw_fd(),
        receiver.local_addr().unwrap(),
        IoBuf {
            filled: datagram.len(),
            bytes: datagram.clone(),
        },
        then(1),
    )
    .unwrap();
    assert_eq!(
        poll(&io, 1).pop().unwrap().1.done.unwrap().result.unwrap(),
        datagram.len()
    );
    let mut got = [0; 64];
    let (n, from) = receiver.recv_from(&mut got).unwrap();
    assert_eq!(&got[..n], &datagram[..]);
    assert_eq!(from, sender.local_addr().unwrap());
}

fn an_atomic_save_opens_a_temporary_file_writes_it_and_renames_it_over_the_old_one(
    io: Arc<AsyncIo>,
) {
    let (target, _old) = temp_file("config", b"old settings");
    let temp = TempFile(target.0.with_extension("tmp"));
    type Opened = Arc<Mutex<Option<io::Result<OwnedFd>>>>;
    let opened: Opened = Arc::new(Mutex::new(None));
    let slot = opened.clone();
    io.open_file(
        &temp.0,
        libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
        0o644,
        Box::new(move |fd| {
            *lock_test(&slot) = Some(fd);
            FrameBox::new(
                FrameHeader::new(1),
                Done {
                    done: None,
                    accepted: None,
                },
            )
        }),
    )
    .unwrap();
    poll(&io, 1);
    let fd = lock_test(&opened).take().unwrap().unwrap();
    let settings = b"new settings, longer than the old".to_vec();
    io.write(
        fd.as_raw_fd(),
        0,
        IoBuf {
            filled: settings.len(),
            bytes: settings.clone(),
        },
        then(2),
    )
    .unwrap();
    assert_eq!(
        poll(&io, 1).pop().unwrap().1.done.unwrap().result.unwrap(),
        settings.len()
    );
    drop(fd);
    let renamed = Arc::new(Mutex::new(None));
    let slot = renamed.clone();
    io.rename(
        &temp.0,
        &target.0,
        Box::new(move |result| {
            *lock_test(&slot) = Some(result);
            FrameBox::new(
                FrameHeader::new(3),
                Done {
                    done: None,
                    accepted: None,
                },
            )
        }),
    )
    .unwrap();
    poll(&io, 1);
    lock_test(&renamed).take().unwrap().unwrap();
    assert_eq!(std::fs::read(&target.0).unwrap(), settings);
    assert!(!temp.0.exists(), "the temporary file was renamed");
    use std::os::unix::fs::PermissionsExt;
    assert_eq!(
        std::fs::metadata(&target.0).unwrap().permissions().mode() & 0o777,
        0o644 & !umask()
    );
}

/// What `file_len` of `fd` ended with, polled to the end.
fn file_len_of(io: &AsyncIo, fd: RawFd) -> io::Result<u64> {
    let slot = Arc::new(Mutex::new(None));
    let put = slot.clone();
    io.file_len(
        fd,
        Box::new(move |result| {
            *lock_test(&put) = Some(result);
            FrameBox::new(
                FrameHeader::new(1),
                Done {
                    done: None,
                    accepted: None,
                },
            )
        }),
    )
    .unwrap();
    poll(io, 1);
    lock_test(&slot).take().unwrap()
}

fn file_len_gives_the_size_of_an_open_file_and_the_kernels_error_for_a_bad_descriptor(
    io: Arc<AsyncIo>,
) {
    let (_path, file) = temp_file("sized", &[7u8; 12345]);
    assert_eq!(file_len_of(&io, file.as_raw_fd()).unwrap(), 12345);
    // It follows the file as it grows.
    file.set_len(70_000).unwrap();
    assert_eq!(file_len_of(&io, file.as_raw_fd()).unwrap(), 70_000);
    let (_empty_path, empty) = temp_file("empty", b"");
    assert_eq!(file_len_of(&io, empty.as_raw_fd()).unwrap(), 0);
    let error = file_len_of(&io, -1).unwrap_err();
    assert_eq!(error.raw_os_error(), Some(libc::EBADF));
}

/// Runs a unit-returning `AsyncIo` submission and polls to its completion result.
fn unit_op_of(
    io: &AsyncIo,
    submit: impl FnOnce(
        Continuation<io::Result<()>>,
    ) -> Result<(), crate::Refused<Continuation<io::Result<()>>>>,
) -> io::Result<()> {
    let slot = Arc::new(Mutex::new(None));
    let put = slot.clone();
    submit(Box::new(move |result| {
        *lock_test(&put) = Some(result);
        FrameBox::new(
            FrameHeader::new(1),
            Done {
                done: None,
                accepted: None,
            },
        )
    }))
    .unwrap();
    poll(io, 1);
    lock_test(&slot).take().unwrap()
}

fn sync_data_and_sync_all_flush_an_open_file_and_fail_in_completion_for_a_bad_descriptor(
    io: Arc<AsyncIo>,
) {
    let (_path, file) = temp_file("sync", b"initial");
    let payload = b"durable payload".to_vec();
    io.write(
        file.as_raw_fd(),
        0,
        IoBuf {
            filled: payload.len(),
            bytes: payload.clone(),
        },
        then(1),
    )
    .unwrap();
    assert_eq!(
        poll(&io, 1).pop().unwrap().1.done.unwrap().result.unwrap(),
        payload.len()
    );
    unit_op_of(&io, |c| io.sync_data(file.as_raw_fd(), c)).unwrap();
    unit_op_of(&io, |c| io.sync_all(file.as_raw_fd(), c)).unwrap();
    assert_eq!(io.pending(), 0);

    // Bad descriptors are never refused at submit; they end in completion with `EBADF`.
    let err = unit_op_of(&io, |c| io.sync_data(-1, c)).unwrap_err();
    assert_eq!(err.raw_os_error(), Some(libc::EBADF));
    let err = unit_op_of(&io, |c| io.sync_all(-1, c)).unwrap_err();
    assert_eq!(err.raw_os_error(), Some(libc::EBADF));
    assert_eq!(io.pending(), 0);
}

fn truncate_shrinks_grows_zeroes_and_fails_in_completion_for_bad_or_readonly_fd(io: Arc<AsyncIo>) {
    let (path, file) = temp_file("trunc", b"0123456789abcdef");

    // Shrink: tail bytes are discarded.
    unit_op_of(&io, |c| io.truncate(file.as_raw_fd(), 5, c)).unwrap();
    assert_eq!(std::fs::read(&path.0).unwrap(), b"01234");
    assert_eq!(file_len_of(&io, file.as_raw_fd()).unwrap(), 5);

    // Grow: extended region is zero-filled.
    unit_op_of(&io, |c| io.truncate(file.as_raw_fd(), 12, c)).unwrap();
    let mut expected = b"01234".to_vec();
    expected.resize(12, 0);
    assert_eq!(std::fs::read(&path.0).unwrap(), expected);
    assert_eq!(file_len_of(&io, file.as_raw_fd()).unwrap(), 12);

    // Truncate to zero.
    unit_op_of(&io, |c| io.truncate(file.as_raw_fd(), 0, c)).unwrap();
    assert!(std::fs::read(&path.0).unwrap().is_empty());
    assert_eq!(file_len_of(&io, file.as_raw_fd()).unwrap(), 0);

    // Bad descriptor fails in completion with `EBADF`.
    let err = unit_op_of(&io, |c| io.truncate(-1, 0, c)).unwrap_err();
    assert_eq!(err.raw_os_error(), Some(libc::EBADF));

    // Read-only descriptor fails in completion with `EINVAL` or `EACCES`.
    let readonly = std::fs::File::open(&path.0).unwrap();
    let err = unit_op_of(&io, |c| io.truncate(readonly.as_raw_fd(), 4, c)).unwrap_err();
    assert!(
        matches!(err.raw_os_error(), Some(libc::EINVAL | libc::EACCES)),
        "expected EINVAL or EACCES on read-only fd, got: {err:?}"
    );
    assert_eq!(io.pending(), 0);
}

fn unlink_removes_file_and_fails_in_completion_for_missing_path_or_directory(io: Arc<AsyncIo>) {
    let (path, file) = temp_file("unlink", b"remove me");
    drop(file);
    unit_op_of(&io, |c| io.unlink(&path.0, c)).unwrap();
    assert_eq!(
        std::fs::metadata(&path.0).unwrap_err().kind(),
        io::ErrorKind::NotFound
    );

    // Unlinking a missing path completes with `NotFound`.
    let err = unit_op_of(&io, |c| io.unlink(&path.0, c)).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::NotFound);

    // Unlinking a directory fails in completion and leaves the directory intact.
    let dir = path.0.with_extension("dir");
    std::fs::create_dir(&dir).unwrap();
    let err = unit_op_of(&io, |c| io.unlink(&dir, c)).unwrap_err();
    assert!(
        matches!(err.raw_os_error(), Some(libc::EISDIR | libc::EPERM)),
        "expected EISDIR or EPERM when unlinking a directory, got: {err:?}"
    );
    assert!(dir.is_dir(), "directory must remain intact after unlink");
    std::fs::remove_dir(&dir).unwrap();
    assert_eq!(io.pending(), 0);
}

fn umask() -> u32 {
    // SAFETY: umask only swaps the process's mask; it is set straight back.
    let mask = unsafe { libc::umask(0o022) };
    // SAFETY: as above.
    unsafe { libc::umask(mask) };
    mask as u32
}

fn opening_or_renaming_what_is_not_there_fails_with_the_kernels_error(io: Arc<AsyncIo>) {
    let missing = std::path::Path::new("/nonexistent-euhedral-dir/file");
    let errors = Arc::new(Mutex::new(Vec::new()));
    let (a, b) = (errors.clone(), errors.clone());
    io.open_file(
        missing,
        libc::O_RDONLY,
        0,
        Box::new(move |r| {
            lock_test(&a).push(r.unwrap_err().raw_os_error());
            FrameBox::new(
                FrameHeader::new(1),
                Done {
                    done: None,
                    accepted: None,
                },
            )
        }),
    )
    .unwrap();
    io.rename(
        missing,
        &missing.with_extension("x"),
        Box::new(move |r| {
            lock_test(&b).push(r.unwrap_err().raw_os_error());
            FrameBox::new(
                FrameHeader::new(2),
                Done {
                    done: None,
                    accepted: None,
                },
            )
        }),
    )
    .unwrap();
    poll(&io, 2);
    assert_eq!(
        *lock_test(&errors),
        [Some(libc::ENOENT), Some(libc::ENOENT)]
    );
    assert!(
        io.open_file(
            std::path::Path::new("nul\0byte"),
            0,
            0,
            Box::new(|_| unreachable!())
        )
        .is_err(),
        "a path with a NUL byte is refused at once"
    );
}

/// The lattice's other path: a request pushes completions to the downstream, up to the
/// accumulated demand.
fn requests_push_completions_downstream(io: Arc<AsyncIo>) {
    #[derive(Default)]
    struct Recorder(Mutex<Vec<u64>>, AtomicBool);
    impl euhedral_core::generics::LatticeTerminal for Recorder {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }
    impl LatticeReceiver for Recorder {
        fn push(&self, frame: FrameBox) {
            lock_test(&self.0).push(frame.header().id_hash());
            // As a worker does: the reap frame reaps, and what it reaped is pushed within the demand.
            DefaultExecutor::new().run(frame);
        }
        fn on_complete(&self) {
            self.1.store(true, Ordering::Release);
        }
        fn on_error(&self, _: euhedral_core::frames::Failure) {}
    }
    let (ours, mut theirs) = socket_pair(4096);
    theirs.write_all(b"12345678").unwrap();
    let recorder = Arc::new(Recorder::default());
    io.clone().add_downstream(recorder.clone());
    io.recv(ours.as_raw_fd(), buf(8), then(5)).unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    while !lock_test(&recorder.0).contains(&5) {
        assert!(Instant::now() < deadline);
        io.request(1);
    }
    let pushed = lock_test(&recorder.0).clone();
    assert_eq!(
        pushed,
        vec![5],
        "request pushes the direct completion frame in one hop with no intermediate reap frame"
    );
    // File read also delivers downstream through request (1 hop on io_uring, staged worker step on positional).
    let (_guard, file) = temp_file("request", &content(64, 29));
    lock_test(&recorder.0).clear();
    io.read(file.as_raw_fd(), 0, buf(8), then(6)).unwrap();
    while !lock_test(&recorder.0).contains(&6) {
        assert!(Instant::now() < deadline);
        io.request(1);
    }
    let file_pushed = lock_test(&recorder.0).clone();
    if io.backend() == IoBackend::IoUring {
        assert_eq!(file_pushed, vec![6]);
    } else {
        assert_eq!(file_pushed.last().copied(), Some(6));
    }
    io.complete();
    assert!(recorder.1.load(Ordering::Acquire));
}

/// A cancel of a multi-piece send after the first piece has moved into the socket ends the send
/// as `Cancelled` and reports the moved prefix.
#[test]
fn a_cancel_between_two_pieces_ends_the_send_with_moved_prefix() {
    let io = AsyncIo::open_with(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        4096,
    )
    .unwrap();
    let (ours, _theirs) = socket_pair(4096);
    let total = 256 * 1024;
    let id = io
        .send_with(
            ours.as_raw_fd(),
            IoBuf {
                bytes: vec![7; total],
                filled: total,
            },
            OpOptions::default(),
            then(1),
        )
        .unwrap();
    // Drive at least one piece into the socket until the next piece blocks on the full peer buffer.
    let deadline = Instant::now() + Duration::from_secs(10);
    let ring = uring_of(&io).rings[0].get().expect("first ring");
    while uring_of(&io).timelines()[0].completed() == 0 {
        assert!(Instant::now() < deadline, "first piece did not complete");
        io.reap();
    }
    io.cancel(id);
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    let error = done.result.unwrap_err();
    let moved = Cancelled::moved_of(&error).expect("send ended with Cancelled");
    assert!(
        moved > 0 && moved < total,
        "expected partial prefix, got {moved}"
    );
    assert_eq!(done.buf.bytes.len(), total);
    assert_eq!(io.pending(), 0);
    while ring.in_kernel.load(Ordering::Acquire) > 0 {
        assert!(
            Instant::now() < deadline,
            "trailing kernel cancel did not reap"
        );
        io.reap();
    }
}

#[cfg(target_os = "linux")]
#[test]
fn tiny_rings_deliver_every_frame_and_cancel_silent_peers_with_zero_extra_reserve() {
    const COUNT: usize = 64;
    for ring_entries in [2, 4] {
        let io = AsyncIo::open_with_options(AsyncIoOptions {
            ring_entries,
            cq_multiplier: 1,
            cancel_reserve_divisor: 0,
            ioring_flush_entries: 2,
            work_pool_chunk_size: 4,
            ..AsyncIoOptions::default()
        })
        .unwrap();
        assert_eq!(io.backend(), IoBackend::IoUring);
        let (ours, mut peer) = socket_pair(4096);
        let deadline = Instant::now() + Duration::from_secs(10);
        for silent in [false, true] {
            for i in 0..COUNT {
                let limit = (i % 2 == 0).then_some(Duration::from_secs(3600));
                io.recv_with(
                    ours.as_raw_fd(),
                    buf(1),
                    OpOptions { limit },
                    then(i as u64),
                )
                .unwrap();
            }
            let ring = uring_of(&io).rings[0].get().unwrap();
            if silent {
                let before = ring.in_kernel.load(Ordering::Acquire);
                io.kill_all_and_complete();
                assert!(
                    ring.in_kernel.load(Ordering::Acquire) > before,
                    "cancellation must reach the kernel without peer activity"
                );
            } else {
                peer.write_all(&[1; COUNT]).unwrap();
            }

            // Reap the entire batch before accepting any delivery.
            let mut reaped = 0;
            while reaped < COUNT || ring.in_kernel.load(Ordering::Acquire) > 0 {
                assert!(Instant::now() < deadline, "the ring did not drain");
                reaped += io.reap();
            }
            assert_eq!(io.pending(), COUNT);
            let mut frames = pull_all(&io);
            assert_eq!(frames.len(), COUNT);
            frames.sort_unstable_by_key(|(tag, _)| *tag);
            for (i, (tag, frame)) in frames.into_iter().enumerate() {
                assert_eq!(tag, i as u64);
                let done = frame.done.unwrap();
                if silent {
                    assert!(Cancelled::is(&done.result.unwrap_err()));
                } else {
                    assert_eq!(done.result.unwrap(), 1);
                    assert_eq!(done.buf.bytes[0], 1);
                }
            }
            assert_eq!(io.pending(), 0);
        }
        assert!(io.is_complete());
    }
}

/// Cancels have a reserve in the completion queue: with every completion entry an operation may
/// use taken by operations that wait on silent peers, a cancel still goes in, and ends its
/// operation without any peer speaking.
#[test]
fn a_cancel_does_not_wait_for_room_in_a_full_completion_queue() {
    let io = AsyncIo::open_sized(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        MAX_PIECE,
        4,
    )
    .unwrap();
    // The ring's completion queue has 8 entries: more silent receives than it holds.
    let pairs: Vec<_> = (0..10)
        .map(|_| std::os::unix::net::UnixStream::pair().unwrap())
        .collect();
    let ids: Vec<_> = pairs
        .iter()
        .enumerate()
        .map(|(i, (ours, _))| {
            io.recv_with(
                ours.as_raw_fd(),
                buf(16),
                crate::OpOptions::default(),
                then(i as u64),
            )
            .unwrap()
        })
        .collect();
    for _ in 0..200 {
        io.reap();
    }
    assert_eq!(io.pending(), 10);
    // Seven operations are in the kernel (the eighth entry is the reserve): this one is among
    // them, and its cancel goes in at once.
    io.cancel(ids[0]);
    let done = poll(&io, 1);
    for (_, frame) in done {
        let error = frame.done.unwrap().result.unwrap_err();
        assert!(Cancelled::is(&error));
    }
    // The rest still waits for its peers, and the cancelled operation's room went to an
    // operation that had waited for it: cancel them all and every one ends once.
    for id in &ids[1..] {
        io.cancel(*id);
    }
    let rest = poll(&io, 9);
    assert!(rest.iter().all(|(_, frame)| {
        frame
            .done
            .as_ref()
            .unwrap()
            .result
            .as_ref()
            .is_err_and(Cancelled::is)
    }));
    assert_eq!(io.pending(), 0);
}

/// A ring with every completion entry an operation may use taken by silent receives, and
/// `waiting` more behind them in the backlog (the small ring takes seven in the kernel).
fn full_ring(
    waiting: usize,
    last_limit: Option<Duration>,
) -> (
    std::sync::Arc<AsyncIo>,
    Vec<OpId>,
    Vec<(
        std::os::unix::net::UnixStream,
        std::os::unix::net::UnixStream,
    )>,
) {
    let io = AsyncIo::open_sized(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        MAX_PIECE,
        4,
    )
    .unwrap();
    let total = 7 + waiting;
    let pairs: Vec<_> = (0..total)
        .map(|_| std::os::unix::net::UnixStream::pair().unwrap())
        .collect();
    let ids: Vec<_> = pairs
        .iter()
        .enumerate()
        .map(|(i, (ours, _))| {
            let options = crate::OpOptions {
                limit: if i + 1 == total { last_limit } else { None },
            };
            io.recv_with(ours.as_raw_fd(), buf(16), options, then(i as u64))
                .unwrap()
        })
        .collect();
    for _ in 0..50 {
        io.reap();
    }
    assert_eq!(io.pending(), total);
    (io, ids, pairs)
}

/// An operation still waiting for room in the kernel's queues ends on its cancel, with no other
/// operation completing and no peer speaking.
#[test]
fn a_cancel_ends_an_operation_that_waits_in_the_backlog() {
    let (io, ids, _pairs) = full_ring(3, None);
    io.cancel(ids[9]);
    let done = poll(&io, 1);
    assert_eq!(done[0].0, 9);
    let error = done[0]
        .1
        .done
        .as_ref()
        .unwrap()
        .result
        .as_ref()
        .unwrap_err();
    assert!(Cancelled::is(error));
    assert_eq!(Cancelled::moved_of(error), Some(0));
    assert_eq!(io.pending(), 9);
    for id in &ids[..9] {
        io.cancel(*id);
    }
    assert_eq!(poll(&io, 9).len(), 9);
    assert_eq!(io.pending(), 0);
}

/// The limit of an operation that waits in the backlog runs from its submission: at the limit
/// it ends with [`LimitPassed`], whatever else is (not) completing.
#[test]
fn a_limit_ends_an_operation_that_waits_in_the_backlog() {
    let started = Instant::now();
    let (io, ids, _pairs) = full_ring(1, Some(Duration::from_millis(50)));
    let done = poll(&io, 1);
    assert!(started.elapsed() >= Duration::from_millis(50));
    assert_eq!(done[0].0, 7);
    let error = done[0]
        .1
        .done
        .as_ref()
        .unwrap()
        .result
        .as_ref()
        .unwrap_err();
    assert!(crate::LimitPassed::is(error));
    assert_eq!(io.pending(), 7);
    for id in &ids[..7] {
        io.cancel(*id);
    }
    assert_eq!(poll(&io, 7).len(), 7);
    assert_eq!(io.pending(), 0);
}

/// An operation cancelled and past its limit while it waits ends as cancelled, as one in the
/// kernel does.
#[test]
fn a_cancelled_operation_past_its_limit_in_the_backlog_ends_as_cancelled() {
    let started = Instant::now();
    let (io, ids, _pairs) = full_ring(1, Some(Duration::from_millis(50)));
    // The limit passes before the cancel is flushed (the clock, not a poll, is waited for).
    while started.elapsed() < Duration::from_millis(60) {
        std::hint::spin_loop();
    }
    io.cancel(ids[7]);
    let done = poll(&io, 1);
    assert_eq!(done[0].0, 7);
    let error = done[0]
        .1
        .done
        .as_ref()
        .unwrap()
        .result
        .as_ref()
        .unwrap_err();
    assert!(Cancelled::is(error));
    for id in &ids[..7] {
        io.cancel(*id);
    }
    assert_eq!(poll(&io, 7).len(), 7);
}

/// A limited send is bound as a whole: a piece that finishes after the limit is the last.
#[test]
fn no_piece_of_a_send_starts_after_its_limit() {
    let io = short_pieces(1024);
    let (ours, mut theirs) = socket_pair(1 << 20);
    let total = 64 * 1024;
    io.send_with(
        ours.as_raw_fd(),
        IoBuf {
            bytes: vec![1; total],
            filled: total,
        },
        crate::OpOptions {
            limit: Some(Duration::ZERO),
        },
        then(1),
    )
    .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    let error = done.result.unwrap_err();
    let moved = crate::LimitPassed::moved_of(&error).expect("the limit's error");
    assert!(
        moved < total,
        "the send stopped at its limit, not at its end"
    );
    // Every byte that went out is in the peer's buffer already.
    theirs.set_nonblocking(true).unwrap();
    let mut sink = vec![0; total];
    let mut got = 0;
    while let Ok(n) = theirs.read(&mut sink[got..]) {
        if n == 0 {
            break;
        }
        got += n;
    }
    assert_eq!(
        got, moved,
        "the bytes that arrived are those the error counts"
    );
}

/// Tests of what only the positional engine does: how it ends operations early, and what it owns.
fn positional() -> Arc<AsyncIo> {
    open_on(crate::IoBackend::Positional)
}

fn only_result(io: &AsyncIo) -> io::Error {
    poll(io, 1)
        .pop()
        .unwrap()
        .1
        .done
        .unwrap()
        .result
        .unwrap_err()
}

/// A read of a descriptor that is not open ends with the system's error, once, and the engine goes on.
#[test]
fn a_refused_positional_read_carries_the_systems_error_and_the_next_operation_runs() {
    let io = positional();
    let data = content(100, 5);
    let (_guard, file) = temp_file("refused", &data);
    io.read(-1, 0, buf(10), then(1)).unwrap();
    io.read(file.as_raw_fd(), 0, buf(100), then(2)).unwrap();
    let mut done = poll(&io, 2);
    done.sort_by_key(|(tag, _)| *tag);
    let first = done.remove(0).1.done.unwrap();
    assert_eq!(first.result.unwrap_err().raw_os_error(), Some(libc::EBADF));
    let second = done.remove(0).1.done.unwrap();
    assert_eq!(second.result.unwrap(), 100);
    assert_eq!(second.buf.bytes, data);
    assert_eq!(io.pending(), 0);
}

/// A cancel that arrives before the operation's first step ends it as cancelled, with nothing moved.
#[test]
fn a_cancel_ends_a_positional_receive_that_has_nothing_to_read() {
    let io = positional();
    let (ours, theirs) = socket_pair(4096);
    let id = io
        .recv_with(ours.as_raw_fd(), buf(64), OpOptions::default(), then(1))
        .unwrap();
    // A visit that finds the socket empty leaves the operation in flight.
    assert_eq!(io.reap(), 0);
    assert_eq!(io.pending(), 1);
    io.cancel(id);
    let error = only_result(&io);
    assert!(Cancelled::is(&error), "{error}");
    assert_eq!(Cancelled::moved_of(&error), Some(0));
    // A cancel of an operation that ended does nothing.
    io.cancel(id);
    assert_eq!(io.reap(), 0);
    drop(theirs);
}

/// A limit that passes ends an idle receive; the socket stays usable for the next one.
#[test]
fn a_limit_ends_a_positional_receive_and_the_socket_stays_usable() {
    let io = positional();
    let (ours, mut theirs) = socket_pair(4096);
    let limit = OpOptions {
        limit: Some(Duration::ZERO),
    };
    io.recv_with(ours.as_raw_fd(), buf(64), limit, then(1))
        .unwrap();
    let error = only_result(&io);
    assert!(LimitPassed::is(&error), "{error}");
    theirs.write_all(b"hello").unwrap();
    io.recv(ours.as_raw_fd(), buf(64), then(2)).unwrap();
    let got = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(got.result.unwrap(), 5);
    assert_eq!(&got.buf.bytes[..5], b"hello");
    assert_eq!(io.pending(), 0);
}

/// Dropping an `AsyncIo` with operations in flight frees what they hold and runs no continuation.
#[test]
fn dropping_a_positional_engine_with_operations_in_flight_frees_them_without_running_them() {
    let token = Arc::new(());
    let io = positional();
    let (ours, _theirs) = socket_pair(4096);
    // One the engine has seen (a visit left it waiting) and one it has not.
    let seen = token.clone();
    io.recv(
        ours.as_raw_fd(),
        buf(64),
        Box::new(move |_| {
            let _ = &seen;
            panic!("a continuation ran after the drop");
        }),
    )
    .unwrap();
    assert_eq!(io.reap(), 0);
    let unseen = token.clone();
    io.recv(
        ours.as_raw_fd(),
        buf(64),
        Box::new(move |_| {
            let _ = &unseen;
            panic!("a continuation ran after the drop");
        }),
    )
    .unwrap();
    assert_eq!(Arc::strong_count(&token), 3);
    drop(io);
    assert_eq!(Arc::strong_count(&token), 1);
}

/// A connect makes a blocking socket non-blocking for its handshake and gives it back as it was.
#[test]
fn a_positional_connect_leaves_a_blocking_socket_blocking() {
    let io = positional();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let socket = io.socket_for(listener.local_addr().unwrap()).unwrap();
    let before = fd_flags(socket.as_raw_fd());
    assert_eq!(before & libc::O_NONBLOCK, 0);
    io.connect(
        socket.as_raw_fd(),
        listener.local_addr().unwrap(),
        connected(1),
    )
    .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert!(done.result.is_ok());
    assert_eq!(fd_flags(socket.as_raw_fd()), before);
    // The handshake ran non-blocking, restored the socket's blocking flags, and left no epoll entry.
    assert_eq!(
        positional_of(&io).registered_fds.load(Ordering::Relaxed),
        0,
        "completed connect must not leave the socket registered in epoll"
    );
}

fn fd_flags(fd: RawFd) -> i32 {
    // SAFETY: a plain `fcntl` of a descriptor the test owns.
    unsafe { libc::fcntl(fd, libc::F_GETFL) }
}

/// The positional transport of an `AsyncIo` opened on it.
fn positional_of(io: &AsyncIo) -> &crate::positional::EpollTransport {
    match &io.inner {
        crate::AsyncIoInner::Positional(engine) => engine.transport(),
        crate::AsyncIoInner::Uring(_) => unreachable!("opened on the positional engine"),
    }
}

/// Operations that wait for a descriptor cost one readiness call between them, and no examined
/// waiters while idle.
#[test]
fn idle_receives_cost_one_readiness_call_per_reap_and_no_attempts() {
    let io = positional();
    let engine = positional_of(&io);
    let pairs: Vec<_> = (0..50).map(|_| socket_pair(4096)).collect();
    for (n, (ours, _theirs)) in pairs.iter().enumerate() {
        io.recv(ours.as_raw_fd(), buf(64), then(n as u64)).unwrap();
    }
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.readiness_calls.load(Ordering::Relaxed), 1);
    assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 0);
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.readiness_calls.load(Ordering::Relaxed), 2);
    assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 0);
    // A file read beside them runs as a blocking step and the idle sockets are still not examined.
    let data = content(100, 9);
    let (_guard, file) = temp_file("beside", &data);
    io.read(file.as_raw_fd(), 0, buf(100), then(1000)).unwrap();
    assert_eq!(io.reap(), 1);
    assert_eq!(engine.readiness_calls.load(Ordering::Relaxed), 3);
    assert_eq!(engine.blocking_steps.load(Ordering::Relaxed), 1);
    assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 0);
    // One socket becomes ready: only it is examined and completed.
    let (_, theirs) = &pairs[7];
    (&*theirs).write_all(b"x").unwrap();
    assert_eq!(io.reap(), 1);
    assert_eq!(engine.readiness_calls.load(Ordering::Relaxed), 4);
    assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 1);
}

/// Two waiting operations on one descriptor share one epoll registration, and both complete.
#[test]
fn a_receive_and_a_send_on_one_descriptor_share_one_readiness_entry() {
    let io = positional();
    let (ours, mut theirs) = socket_pair(4096);
    fill_socket_nonblocking(ours.as_raw_fd());
    io.recv(ours.as_raw_fd(), buf(8), then(1)).unwrap();
    io.send(
        ours.as_raw_fd(),
        IoBuf {
            filled: 3,
            bytes: vec![7; 3],
        },
        then(2),
    )
    .unwrap();
    assert_eq!(io.reap(), 0);
    let engine = positional_of(&io);
    assert_eq!(
        engine.entries.load(Ordering::Relaxed),
        1,
        "one epoll registration for the two waiting operations"
    );
    drain_socket_nonblocking(theirs.as_raw_fd());
    theirs.write_all(b"hi").unwrap();
    let done = poll(&io, 2);
    assert_eq!(done.len(), 2);
    assert!(
        done.iter()
            .all(|(_, d)| d.done.as_ref().unwrap().result.is_ok())
    );
}

fn pull_all(io: &AsyncIo) -> Vec<(u64, Box<Done>)> {
    let mut out = Vec::new();
    io.pull(
        &mut |frame| {
            let tag = frame.header().id_hash();
            let done = Box::new(
                frame
                    .downcast::<Done>()
                    .expect("a Done frame")
                    .into_inner()
                    .1,
            );
            out.push((tag, done));
        },
        &mut |_| false,
        u64::MAX,
    );
    out
}

fn fill_socket_nonblocking(fd: RawFd) {
    let chunk = [0x5Au8; 4096];
    loop {
        // SAFETY: `chunk` is a valid readable slice of 4096 bytes.
        let n = unsafe {
            libc::send(
                fd,
                chunk.as_ptr().cast(),
                chunk.len(),
                libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL,
            )
        };
        if n < 0 {
            let code = io::Error::last_os_error().raw_os_error();
            assert!(
                code == Some(libc::EAGAIN) || code == Some(libc::EWOULDBLOCK),
                "unexpected error filling socket: {code:?}"
            );
            break;
        }
    }
}

fn drain_socket_nonblocking(fd: RawFd) {
    let mut scratch = [0u8; 4096];
    loop {
        // SAFETY: `scratch` is a valid writable slice of 4096 bytes.
        let n = unsafe {
            libc::recv(
                fd,
                scratch.as_mut_ptr().cast(),
                scratch.len(),
                libc::MSG_DONTWAIT,
            )
        };
        if n <= 0 {
            break;
        }
    }
}

/// Idle reaps with many waiting operations make one epoll_wait call and examine zero waiting
/// entries (`O(ready)`), and when a subset becomes ready only those ready operations are examined.
#[test]
fn idle_reaps_with_many_waiting_operations_examine_zero_entries() {
    let io = positional();
    let engine = positional_of(&io);
    let pairs: Vec<_> = (0..100).map(|_| socket_pair(4096)).collect();
    for (n, (ours, _theirs)) in pairs.iter().enumerate() {
        let options = OpOptions {
            limit: (n % 2 == 0).then_some(Duration::from_secs(600)),
        };
        io.recv_with(ours.as_raw_fd(), buf(64), options, then(n as u64))
            .unwrap();
    }
    // First reap registers all 100 fds and observes zero ready events.
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.readiness_calls.load(Ordering::Relaxed), 1);
    assert_eq!(engine.entries.load(Ordering::Relaxed), 100);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 100);
    assert_eq!(
        engine.readiness_entries_examined.load(Ordering::Relaxed),
        0,
        "idle reap must examine zero waiting entries"
    );

    // Repeated idle reaps examine zero entries regardless of N.
    for call in 2..=4 {
        assert_eq!(io.reap(), 0);
        assert_eq!(engine.readiness_calls.load(Ordering::Relaxed), call);
        assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 0);
    }

    // Wake a subset of 3 sockets: only those 3 entries are examined and completed.
    (&pairs[7].1).write_all(b"a").unwrap();
    (&pairs[42].1).write_all(b"bb").unwrap();
    (&pairs[99].1).write_all(b"ccc").unwrap();
    assert_eq!(io.reap(), 3);
    assert_eq!(
        engine.readiness_entries_examined.load(Ordering::Relaxed),
        3,
        "only the 3 ready operations are examined"
    );
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 97);

    let mut done = pull_all(&io);
    done.sort_by_key(|(tag, _)| *tag);
    let tags: Vec<u64> = done.iter().map(|(tag, _)| *tag).collect();
    assert_eq!(tags, vec![7, 42, 99]);
    assert_eq!(&done[0].1.done.as_ref().unwrap().buf.bytes[..1], b"a");
    assert_eq!(&done[1].1.done.as_ref().unwrap().buf.bytes[..2], b"bb");
    assert_eq!(&done[2].1.done.as_ref().unwrap().buf.bytes[..3], b"ccc");

    // Subsequent idle reap on the 97 remaining operations examines zero entries.
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 3);
}

/// Completing, canceling, or timing out one operation on a shared descriptor keeps the other
/// operation on that descriptor armed in epoll until it completes.
#[test]
fn completing_canceling_or_expiring_one_operation_on_a_shared_fd_keeps_the_other_armed() {
    let handle = StepClock::new();
    let io = positional_with(AsyncIoOptions {
        clock: Clock::stepped(handle.clone()),
        ..AsyncIoOptions::default()
    });
    let engine = positional_of(&io);
    let (ours, mut theirs) = socket_pair(4096);

    // 1. Completing write keeps read armed and drops EPOLLOUT interest.
    fill_socket_nonblocking(ours.as_raw_fd());
    io.recv(ours.as_raw_fd(), buf(8), then(1)).unwrap();
    io.send(
        ours.as_raw_fd(),
        IoBuf {
            filled: 4,
            bytes: b"ping".to_vec(),
        },
        then(2),
    )
    .unwrap();
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    drain_socket_nonblocking(theirs.as_raw_fd());
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(done.len(), 1);
    assert_eq!(done[0].0, 2);
    assert_eq!(
        done[0].1.done.as_ref().unwrap().result.as_ref().unwrap(),
        &4
    );
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    assert_eq!(
        engine.readiness_entries_examined.load(Ordering::Relaxed),
        1,
        "idle reader on the same fd was not examined on EPOLLOUT"
    );
    // Idle reap: EPOLLOUT was removed via EPOLL_CTL_MOD so epoll_wait returns 0.
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 1);
    theirs.write_all(b"ok").unwrap();
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(done[0].0, 1);
    assert_eq!(&done[0].1.done.as_ref().unwrap().buf.bytes[..2], b"ok");
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);
    drain_socket_nonblocking(theirs.as_raw_fd());

    // 2. Canceling read keeps write armed while the socket send buffer is full.
    fill_socket_nonblocking(ours.as_raw_fd());
    let recv_id = io
        .recv_with(ours.as_raw_fd(), buf(8), OpOptions::default(), then(3))
        .unwrap();
    io.send_with(
        ours.as_raw_fd(),
        IoBuf {
            filled: 4,
            bytes: b"send".to_vec(),
        },
        OpOptions::default(),
        then(4),
    )
    .unwrap();
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    assert_eq!(io.pending(), 2);
    io.cancel(recv_id);
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(done[0].0, 3);
    assert!(Cancelled::is(
        done[0]
            .1
            .done
            .as_ref()
            .unwrap()
            .result
            .as_ref()
            .unwrap_err()
    ));
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    assert_eq!(io.pending(), 1);
    drain_socket_nonblocking(theirs.as_raw_fd());
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(done[0].0, 4);
    assert_eq!(
        done[0].1.done.as_ref().unwrap().result.as_ref().unwrap(),
        &4
    );
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);
    drain_socket_nonblocking(theirs.as_raw_fd());

    // 3. Expiring read's limit keeps write armed while the socket send buffer is full.
    fill_socket_nonblocking(ours.as_raw_fd());
    io.recv_with(
        ours.as_raw_fd(),
        buf(8),
        OpOptions {
            limit: Some(Duration::from_secs(10)),
        },
        then(5),
    )
    .unwrap();
    io.send_with(
        ours.as_raw_fd(),
        IoBuf {
            filled: 4,
            bytes: b"tail".to_vec(),
        },
        OpOptions {
            limit: Some(Duration::from_secs(60)),
        },
        then(6),
    )
    .unwrap();
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    handle.advance_by(Duration::from_secs(15));
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(done[0].0, 5);
    assert!(LimitPassed::is(
        done[0]
            .1
            .done
            .as_ref()
            .unwrap()
            .result
            .as_ref()
            .unwrap_err()
    ));
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    drain_socket_nonblocking(theirs.as_raw_fd());
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(done[0].0, 6);
    assert_eq!(
        done[0].1.done.as_ref().unwrap().result.as_ref().unwrap(),
        &4
    );
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);
}

/// Deadline expiry and cancellation clean up epoll registrations without scanning unrelated
/// waiting operations.
#[test]
fn deadline_expiry_and_cancel_wake_only_affected_operations_and_clean_up_epoll() {
    let handle = StepClock::new();
    let io = positional_with(AsyncIoOptions {
        clock: Clock::stepped(handle.clone()),
        ..AsyncIoOptions::default()
    });
    let engine = positional_of(&io);
    let pairs: Vec<_> = (0..52).map(|_| socket_pair(4096)).collect();
    let mut ids = Vec::new();
    for (n, (ours, _theirs)) in pairs.iter().enumerate() {
        let limit = if n == 11 || n == 37 {
            Duration::from_secs(10)
        } else {
            Duration::from_secs(600)
        };
        let id = io
            .recv_with(
                ours.as_raw_fd(),
                buf(16),
                OpOptions { limit: Some(limit) },
                then(n as u64),
            )
            .unwrap();
        ids.push(id);
    }
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 52);
    assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 0);

    // Advance clock past the 10s deadline: only the 2 expired operations end.
    handle.advance_by(Duration::from_secs(15));
    assert_eq!(io.reap(), 2);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 50);
    assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 0);
    let mut expired = pull_all(&io);
    expired.sort_by_key(|(tag, _)| *tag);
    let tags: Vec<u64> = expired.iter().map(|(tag, _)| *tag).collect();
    assert_eq!(tags, vec![11, 37]);
    assert!(
        expired
            .iter()
            .all(|(_, d)| LimitPassed::is(d.done.as_ref().unwrap().result.as_ref().unwrap_err()))
    );

    // Cancel 10 of the remaining operations: their epoll registrations are removed cleanly.
    for &id in &ids[..10] {
        io.cancel(id);
    }
    assert_eq!(io.reap(), 10);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 40);
    assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 0);
    let canceled = pull_all(&io);
    assert_eq!(canceled.len(), 10);
    assert!(
        canceled
            .iter()
            .all(|(_, d)| Cancelled::is(d.done.as_ref().unwrap().result.as_ref().unwrap_err()))
    );
}

/// Peer close (`EPOLLRDHUP` / `EPOLLHUP` / `EPOLLERR`) wakes waiting reads, pipe reads, and
/// blocked sends and removes their epoll registrations.
#[test]
fn peer_close_hup_rdhup_and_error_wake_waiting_operations_and_clean_up_epoll() {
    let io = positional();
    let engine = positional_of(&io);

    // 1. Socket peer close wakes recv with EOF (0 bytes).
    let (ours, theirs) = socket_pair(4096);
    io.recv(ours.as_raw_fd(), buf(16), then(1)).unwrap();
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    drop(theirs);
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(
        done[0].1.done.as_ref().unwrap().result.as_ref().unwrap(),
        &0
    );
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);

    // 2. Pipe write-end close delivers EPOLLHUP (without EPOLLIN) and ends stream read with EOF.
    let mut ends = [0; 2];
    // SAFETY: `pipe2` fills the two descriptors of the array.
    let made = unsafe { libc::pipe2(ends.as_mut_ptr(), libc::O_CLOEXEC) };
    assert_eq!(made, 0);
    // SAFETY: fresh pipe descriptors owned here alone.
    let (read_end, write_end) =
        unsafe { (OwnedFd::from_raw_fd(ends[0]), OwnedFd::from_raw_fd(ends[1])) };
    io.read(read_end.as_raw_fd(), 0, buf(16), then(2)).unwrap();
    // First reap discovers ESPIPE and queues epoll registration; second reap registers and polls.
    assert_eq!(io.reap(), 0);
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    drop(write_end);
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(
        done[0]
            .1
            .done
            .as_ref()
            .unwrap()
            .result
            .as_ref()
            .unwrap_err()
            .kind(),
        io::ErrorKind::UnexpectedEof
    );
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);

    // 3. Peer close while send waits on a full buffer wakes with EPOLLERR|EPOLLHUP (EPIPE/ECONNRESET).
    let (ours, theirs) = socket_pair(4096);
    fill_socket_nonblocking(ours.as_raw_fd());
    io.send(
        ours.as_raw_fd(),
        IoBuf {
            filled: 8,
            bytes: vec![1; 8],
        },
        then(3),
    )
    .unwrap();
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    drop(theirs);
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    let err = done[0]
        .1
        .done
        .as_ref()
        .unwrap()
        .result
        .as_ref()
        .unwrap_err();
    assert!(
        matches!(err.raw_os_error(), Some(libc::EPIPE | libc::ECONNRESET)),
        "expected EPIPE or ECONNRESET after peer close, got {err}"
    );
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);
}

/// Descriptor reuse, regular files rejected by `epoll_ctl` (`EPERM`), and invalid descriptors
/// (`EBADF`) all settle cleanly without stale epoll state or leaks.
#[test]
fn fd_reuse_regular_file_eperm_and_bad_fd_settle_cleanly() {
    let io = positional();
    let engine = positional_of(&io);

    // 1. Cancel removes the fd from epoll cleanly even when the exact numeric fd is reused
    //    and a duplicate of the old open file description remains open.
    let (ours_a, mut theirs_a) = socket_pair(4096);
    let dup_keepalive = ours_a.try_clone().unwrap();
    let reused_raw = ours_a.as_raw_fd();
    let id = io
        .recv_with(reused_raw, buf(16), OpOptions::default(), then(1))
        .unwrap();
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    io.cancel(id);
    assert_eq!(io.reap(), 1);
    let _ = pull_all(&io);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);

    // Atomically replace `reused_raw` with a brand-new socket while `ours_a` still owns that
    // numeric descriptor (thread-safe under parallel tests) and `dup_keepalive` keeps the old
    // open file description alive.
    let (ours_b, mut theirs_b) = socket_pair(4096);
    // SAFETY: both descriptors are live and owned by this test; `ours_a` continues owning `reused_raw`.
    let duped = unsafe { libc::dup2(ours_b.as_raw_fd(), reused_raw) };
    assert_eq!(duped, reused_raw);
    drop(ours_b);

    // Activity on the old open file description must not trigger ghost events on `reused_raw`.
    theirs_a.write_all(b"old").unwrap();
    io.recv(ours_a.as_raw_fd(), buf(16), then(2)).unwrap();
    assert_eq!(io.reap(), 0);
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 1);
    theirs_b.write_all(b"reused").unwrap();
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(done[0].0, 2);
    assert_eq!(&done[0].1.done.as_ref().unwrap().buf.bytes[..6], b"reused");
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);
    drop(dup_keepalive);
    drop(ours_a);

    // 2. Regular file passed to `recv`: `epoll_ctl` returns `EPERM`, fallback steps `recv` -> `ENOTSOCK`.
    let (_guard, file) = temp_file("epoll-eperm", b"hello");
    io.recv(file.as_raw_fd(), buf(8), then(3)).unwrap();
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(
        done[0]
            .1
            .done
            .as_ref()
            .unwrap()
            .result
            .as_ref()
            .unwrap_err()
            .raw_os_error(),
        Some(libc::ENOTSOCK)
    );
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);

    // 3. Invalid descriptor (`-1`): `epoll_ctl` returns `EBADF`, fallback steps `recv` -> `EBADF`.
    io.recv(-1, buf(8), then(4)).unwrap();
    assert_eq!(io.reap(), 1);
    let done = pull_all(&io);
    assert_eq!(
        done[0]
            .1
            .done
            .as_ref()
            .unwrap()
            .result
            .as_ref()
            .unwrap_err()
            .raw_os_error(),
        Some(libc::EBADF)
    );
    assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 0);
}

/// A write to a blocking pipe moves at most `PIPE_BUF` per attempt, never toggles the flag, and the reap
/// returns however full the pipe is.
#[test]
fn a_stream_write_to_a_blocking_pipe_moves_at_most_pipe_buf_an_attempt() {
    let io = positional();
    let mut ends = [0; 2];
    // SAFETY: `pipe2` fills the two descriptors of the array.
    let made = unsafe { libc::pipe2(ends.as_mut_ptr(), libc::O_CLOEXEC) };
    assert_eq!(made, 0);
    // SAFETY: both descriptors were just made and nothing else owns them.
    let (read_end, write_end) =
        unsafe { (OwnedFd::from_raw_fd(ends[0]), OwnedFd::from_raw_fd(ends[1])) };
    let flags = fd_flags(write_end.as_raw_fd());
    assert_eq!(flags & libc::O_NONBLOCK, 0);
    let total = 1 << 20;
    io.write(
        write_end.as_raw_fd(),
        0,
        IoBuf {
            filled: total,
            bytes: vec![5; total],
        },
        then(1),
    )
    .unwrap();
    for _ in 0..200 {
        io.reap();
    }
    let mut queued: libc::c_int = 0;
    // SAFETY: FIONREAD writes one int.
    let asked = unsafe { libc::ioctl(read_end.as_raw_fd(), libc::FIONREAD, &raw mut queued) };
    assert_eq!(asked, 0);
    assert!(queued > 0 && (queued as usize) < total);
    assert_eq!(queued as usize % libc::PIPE_BUF, 0);
    assert_eq!(fd_flags(write_end.as_raw_fd()), flags);
    assert_eq!(io.pending(), 1);
}

/// A pipe is not seekable: a read and a write on it go on as a stream, on either engine.
fn a_pipe_carries_a_write_and_a_read(io: Arc<AsyncIo>) {
    let mut ends = [0; 2];
    // SAFETY: `pipe2` fills the two descriptors of the array.
    let made = unsafe { libc::pipe2(ends.as_mut_ptr(), libc::O_CLOEXEC) };
    assert_eq!(made, 0);
    // SAFETY: both descriptors were just made and nothing else owns them.
    let (read_end, write_end) =
        unsafe { (OwnedFd::from_raw_fd(ends[0]), OwnedFd::from_raw_fd(ends[1])) };
    let data = content(100, 21);
    // The read waits for the write.
    io.read(read_end.as_raw_fd(), 0, buf(100), then(1)).unwrap();
    io.write(
        write_end.as_raw_fd(),
        0,
        IoBuf {
            filled: data.len(),
            bytes: data.clone(),
        },
        then(2),
    )
    .unwrap();
    let mut done = poll(&io, 2);
    done.sort_by_key(|(tag, _)| *tag);
    let read = done.remove(0).1.done.unwrap();
    assert_eq!(read.result.unwrap(), 100);
    assert_eq!(read.buf.bytes, data);
    assert_eq!(done.remove(0).1.done.unwrap().result.unwrap(), 100);
    assert_eq!(io.pending(), 0);
}

fn fifo_path(name: &str) -> (TempFile, std::ffi::CString) {
    let (guard, file) = temp_file(name, b"");
    drop(file);
    std::fs::remove_file(&guard.0).unwrap();
    let path = {
        use std::os::unix::ffi::OsStrExt;
        std::ffi::CString::new(guard.0.as_os_str().as_bytes()).unwrap()
    };
    // SAFETY: `path` is a NUL-terminated string.
    assert_eq!(unsafe { libc::mkfifo(path.as_ptr(), 0o600) }, 0);
    (guard, path)
}

fn nonblocking_fifo_writer_without_a_reader_completes_with_enxio(io: Arc<AsyncIo>) {
    let (fifo, _) = fifo_path("fifo-nonblocking");
    for extra in [0, libc::O_CREAT | libc::O_NOFOLLOW] {
        io.open_file(
            &fifo.0,
            libc::O_WRONLY | libc::O_NONBLOCK | extra,
            0o644,
            Box::new(|result| Done::boxed(1, None, Some(result))),
        )
        .unwrap();
        let mut completions = if io.backend() == crate::IoBackend::Positional {
            assert_eq!(io.reap(), 1, "the first open attempt must complete");
            pull_all(&io)
        } else {
            poll(&io, 1)
        };
        assert_eq!(completions.len(), 1);
        let result = completions[0].1.accepted.take().expect("open result");
        assert_eq!(result.unwrap_err().raw_os_error(), Some(libc::ENXIO));
        assert_eq!(io.pending(), 0);
    }
}

fn open_spec(write: bool) -> crate::OpenSpec {
    crate::OpenSpec {
        read: !write,
        write,
        create: Create::Never,
        unix_mode: 0o644,
    }
}

fn open_then(tag: u64) -> Then {
    Then::Raw(Box::new(move |result| {
        FrameBox::new(
            FrameHeader::new(tag),
            Done {
                done: Some(IoDone {
                    buf: IoBuf::default(),
                    result,
                }),
                accepted: None,
            },
        )
    }))
}

fn blocking_steps_of(io: &AsyncIo) -> usize {
    positional_of(io).blocking_steps.load(Ordering::Relaxed)
}

/// Opening a FIFO never holds the reaping worker; a write open with no reader waits via `RetryAt`
/// and a cancel ends it. The descriptor comes back blocking, as from io_uring.
#[test]
fn a_fifo_open_never_holds_the_reap_and_a_cancel_ends_the_open_that_has_no_reader() {
    let (guard, _path) = fifo_path("fifo");
    let handle = StepClock::new();
    let options = AsyncIoOptions {
        positional_io: true,
        clock: Clock::stepped(handle.clone()),
        open_backoff_base: Duration::from_micros(16),
        open_backoff_max: Duration::from_millis(1),
        ..AsyncIoOptions::default()
    };
    let transport = Arc::new(crate::positional::EpollTransport::new(&options).unwrap());
    let engine = crate::stages::IoStageEngine::unattached(transport, &options).unwrap();
    engine
        .start_quantum(
            crate::stages::IoQuantum::blocking(
                crate::stages::BlockingOpKind::Open {
                    path: guard.0.clone(),
                    spec: open_spec(false),
                    attempt: 0,
                    deadline: None,
                },
                None,
                open_then(1),
            ),
            None,
        )
        .unwrap();
    assert_eq!(engine.reap(), 1);
    let mut found = Vec::new();
    engine.pull(
        &mut |frame| {
            found.push(Box::new(
                frame
                    .downcast::<Done>()
                    .expect("a Done frame")
                    .into_inner()
                    .1,
            ));
        },
        &mut |_| false,
        u64::MAX,
    );
    let read_end = found
        .pop()
        .expect("the read open ended at once")
        .done
        .unwrap()
        .result
        .unwrap();
    assert_eq!(
        fd_flags(read_end as RawFd) & libc::O_NONBLOCK,
        0,
        "blocking, as io_uring's"
    );
    // SAFETY: the engine opened this descriptor for us.
    unsafe { libc::close(read_end as RawFd) };
    let id = engine
        .start_quantum(
            crate::stages::IoQuantum::blocking(
                crate::stages::BlockingOpKind::Open {
                    path: guard.0.clone(),
                    spec: open_spec(true),
                    attempt: 0,
                    deadline: None,
                },
                None,
                open_then(2),
            ),
            None,
        )
        .unwrap();
    assert_eq!(engine.reap(), 0);
    assert_eq!(engine.reap(), 0);
    engine.cancel(id);
    handle.advance_by(Duration::from_millis(2));
    assert_eq!(engine.reap(), 1);
    let mut found = Vec::new();
    engine.pull(
        &mut |frame| {
            found.push(Box::new(
                frame
                    .downcast::<Done>()
                    .expect("a Done frame")
                    .into_inner()
                    .1,
            ));
        },
        &mut |_| false,
        u64::MAX,
    );
    let error = found.pop().unwrap().done.unwrap().result.unwrap_err();
    assert!(Cancelled::is(&error), "{error}");
}

/// A write open of a FIFO with no reader backs off via `RetryAt`, and still opens once a reader is
/// there.
#[test]
fn a_fifo_open_with_no_reader_backs_off() {
    let (guard, _path) = fifo_path("fifo-backoff");
    let handle = StepClock::new();
    let io = positional_with(AsyncIoOptions {
        clock: Clock::stepped(handle.clone()),
        open_backoff_base: Duration::from_micros(100),
        open_backoff_max: Duration::from_millis(1),
        ..AsyncIoOptions::default()
    });
    let opened: Arc<Mutex<Option<io::Result<OwnedFd>>>> = Arc::default();
    let slot = opened.clone();
    io.open_path(
        &guard.0,
        open_spec(true),
        Box::new(move |res| {
            *lock_test(&slot) = Some(res);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    )
    .unwrap();
    for _ in 0..20 {
        assert_eq!(io.reap(), 0);
    }
    assert_eq!(
        blocking_steps_of(&io),
        1,
        "without advancing the clock, RetryAt must not re-attempt open"
    );
    let reader = {
        use std::os::unix::fs::OpenOptionsExt;
        std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(&guard.0)
            .unwrap()
    };
    handle.advance_by(Duration::from_millis(1));
    assert_eq!(io.reap(), 1);
    io.pull(&mut drop, &mut |_| false, u64::MAX);
    let write_end = lock_test(&opened).take().expect("the open ended").unwrap();
    drop(write_end);
    drop(reader);
}

/// A file leased to another process: the open the engine makes non-blocking is refused with EWOULDBLOCK, and
/// the caller, who asked for a blocking open, gets the file once the lease is gone.
#[test]
fn an_open_of_a_leased_file_waits_for_the_lease_like_a_blocking_open() {
    let (guard, file) = temp_file("leased", b"x");
    drop(file);
    // The lease holder is told of a break with SIGIO, which ends a process that does not handle it.
    // SAFETY: setting a signal's disposition to ignore; nothing else here uses SIGIO.
    unsafe { libc::signal(libc::SIGIO, libc::SIG_IGN) };
    let holder = std::fs::File::open(&guard.0).unwrap();
    // SAFETY: a plain `fcntl` of a descriptor the test owns.
    let leased = unsafe { libc::fcntl(holder.as_raw_fd(), libc::F_SETLEASE, libc::F_RDLCK) };
    if leased != 0 {
        let error = io::Error::last_os_error();
        // Only a file system without leases is a reason to skip; anything else (a stray writer, say) is a
        // test that is broken.
        assert_eq!(error.raw_os_error(), Some(libc::EINVAL), "{error}");
        eprintln!("no lease on this file system: the test is skipped");
        return;
    }
    let handle = StepClock::new();
    let io = positional_with(AsyncIoOptions {
        clock: Clock::stepped(handle.clone()),
        open_backoff_base: Duration::from_micros(100),
        open_backoff_max: Duration::from_millis(1),
        ..AsyncIoOptions::default()
    });
    let opened: Arc<Mutex<Option<io::Result<OwnedFd>>>> = Arc::default();
    let slot = opened.clone();
    io.open_path(
        &guard.0,
        open_spec(true),
        Box::new(move |res| {
            *lock_test(&slot) = Some(res);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    )
    .unwrap();
    for _ in 0..5 {
        assert_eq!(io.reap(), 0, "the open waits while the lease is held");
        handle.advance_by(Duration::from_millis(1));
    }
    assert!(blocking_steps_of(&io) >= 1);
    // SAFETY: as above.
    let released = unsafe { libc::fcntl(holder.as_raw_fd(), libc::F_SETLEASE, libc::F_UNLCK) };
    assert_eq!(released, 0);
    handle.advance_by(Duration::from_millis(2));
    assert_eq!(io.reap(), 1);
    io.pull(&mut drop, &mut |_| false, u64::MAX);
    let opened_fd = lock_test(&opened).take().expect("the open ended").unwrap();
    drop(opened_fd);
}

/// The read's own piece size sets what each step moves: 4 pieces of 64 KiB, not the default's one of 256 KiB.
#[test]
fn a_read_with_a_piece_issues_pieces_of_that_size() {
    let data = content(DEFAULT_PIECE, 7);
    let (_guard, file) = temp_file("piece-small", &data);
    let io = positional();
    let options = ReadOptions {
        piece: Some(DEFAULT_PIECE / 4),
    };
    io.read_with(file.as_raw_fd(), 0, buf(data.len()), options, then(1))
        .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(done.result.unwrap(), data.len());
    assert!(done.buf.bytes == data, "every piece landed at its offset");
    assert_eq!(blocking_steps_of(&io), 4, "four pieces of a quarter each");
}

/// A piece up to the limit takes a read of several default pieces whole, and every byte lands.
#[test]
fn a_read_with_the_largest_piece_goes_whole() {
    let data = content(12 * DEFAULT_PIECE + 5, 8);
    let (_guard, file) = temp_file("piece-whole", &data);
    let io = positional();
    let options = ReadOptions {
        piece: Some(MAX_PIECE),
    };
    io.read_with(file.as_raw_fd(), 0, buf(data.len()), options, then(1))
        .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(done.result.unwrap(), data.len());
    assert!(done.buf.bytes == data, "every byte landed");
    assert_eq!(blocking_steps_of(&io), 1, "one piece for all of it");
}

/// The `AsyncIo`'s own piece size is the default of a read that names none.
#[test]
fn the_options_of_the_io_set_the_piece_of_a_plain_read() {
    let data = content(DEFAULT_PIECE, 9);
    let (_guard, file) = temp_file("piece-io", &data);
    let io = AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        read_piece: DEFAULT_PIECE / 2,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    io.read(file.as_raw_fd(), 0, buf(data.len()), then(1))
        .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert!(done.buf.bytes == data);
    assert_eq!(blocking_steps_of(&io), 2, "two pieces of a half each");
}

/// A piece of 0 or past the limit is refused where it is given, naming the value and the limit.
#[test]
fn a_bad_piece_is_refused_naming_the_value() {
    let io = positional();
    let (ours, _theirs) = socket_pair(4096);
    for bad in [0, MAX_PIECE + 1] {
        let options = ReadOptions { piece: Some(bad) };
        let refused = io
            .read_with(ours.as_raw_fd(), 0, buf(8), options, then(1))
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.buf.bytes.len(), 8);
        let said = refused.to_string();
        assert!(
            said.contains(&format!("is {bad}:")) && said.contains(&MAX_PIECE.to_string()),
            "the refusal names the value and the limit: {said}"
        );
        assert_eq!(io.pending(), 0, "nothing started");
    }
    for (name, options) in [
        (
            "read_piece",
            AsyncIoOptions {
                read_piece: 0,
                ..AsyncIoOptions::default()
            },
        ),
        (
            "send_piece",
            AsyncIoOptions {
                send_piece: MAX_PIECE + 1,
                ..AsyncIoOptions::default()
            },
        ),
    ] {
        let error = AsyncIo::open_with_options(options).err().unwrap();
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
        assert!(error.to_string().contains(name), "{error}");
    }
}

fn positional_with(options: AsyncIoOptions) -> Arc<AsyncIo> {
    AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        ..options
    })
    .unwrap()
}

/// The send piece of the options sets what each attempt of a send moves.
#[test]
fn a_positional_send_goes_in_pieces_of_the_send_piece() {
    let io = positional_with(AsyncIoOptions {
        send_piece: 1000,
        ..AsyncIoOptions::default()
    });
    let (ours, mut theirs) = socket_pair(1 << 20);
    let data = content(4000, 12);
    io.send(
        ours.as_raw_fd(),
        IoBuf {
            filled: data.len(),
            bytes: data.clone(),
        },
        then(1),
    )
    .unwrap();
    let sent = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(sent.result.unwrap(), data.len());
    let mut got = vec![0; data.len()];
    theirs.read_exact(&mut got).unwrap();
    assert!(got == data, "the bytes arrive whole and in order");
}

/// The write piece of the options sets what each attempt of a write moves.
#[test]
fn a_positional_write_goes_in_pieces_of_the_write_piece() {
    let io = positional_with(AsyncIoOptions {
        write_piece: 4096,
        ..AsyncIoOptions::default()
    });
    let (guard, file) = temp_file("write-piece", &[]);
    let data = content(5 * 4096, 13);
    io.write(
        file.as_raw_fd(),
        0,
        IoBuf {
            filled: data.len(),
            bytes: data.clone(),
        },
        then(1),
    )
    .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert_eq!(done.result.unwrap(), data.len());
    assert_eq!(blocking_steps_of(&io), 5, "five pieces of 4096 bytes");
    assert_eq!(std::fs::read(&guard.0).unwrap(), data);
}

/// A count of 0 is refused where it is given, naming the value.
#[test]
fn a_count_of_zero_is_refused_naming_the_value() {
    for (name, options) in [
        (
            "attempts_per_poll",
            AsyncIoOptions {
                attempts_per_poll: 0,
                ..AsyncIoOptions::default()
            },
        ),
        (
            "pieces_per_turn",
            AsyncIoOptions {
                pieces_per_turn: 0,
                ..AsyncIoOptions::default()
            },
        ),
        (
            "write_piece",
            AsyncIoOptions {
                write_piece: MAX_PIECE + 1,
                ..AsyncIoOptions::default()
            },
        ),
    ] {
        let error = AsyncIo::open_with_options(options).err().unwrap();
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
        let said = error.to_string();
        assert!(said.contains(name) && said.contains(" is "), "{said}");
    }
}

/// The stand-in for `io_uring_enter` that counts its calls: one per piece of a lone operation.
fn counting_io() -> (Arc<AsyncIo>, Arc<std::sync::atomic::AtomicUsize>) {
    let enters = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let seen = enters.clone();
    let io = AsyncIo::open_with(
        Box::new(move |submitter: &Submitter<'_>| {
            seen.fetch_add(1, Ordering::Relaxed);
            submitter.submit()
        }),
        MAX_PIECE,
    )
    .unwrap();
    (io, enters)
}

/// On io_uring a read goes in pieces of the size it names: one enter per piece.
#[test]
fn an_io_uring_read_goes_in_pieces_of_the_size_it_names() {
    let data = content(DEFAULT_PIECE, 16);
    let (_guard, file) = temp_file("ring-piece", &data);
    let (io, enters) = counting_io();
    let options = ReadOptions {
        piece: Some(DEFAULT_PIECE / 4),
    };
    io.read_with(file.as_raw_fd(), 0, buf(data.len()), options, then(1))
        .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert!(done.buf.bytes == data);
    let small = enters.load(Ordering::Relaxed);

    let (io, enters) = counting_io();
    io.read_with(
        file.as_raw_fd(),
        0,
        buf(data.len()),
        ReadOptions::default(),
        then(1),
    )
    .unwrap();
    let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
    assert!(done.buf.bytes == data);
    assert!(
        small >= enters.load(Ordering::Relaxed) + 3,
        "a quarter piece needs three more submissions than a whole one"
    );
}

/// On io_uring a send goes in pieces of the `AsyncIo`'s send piece.
#[test]
fn an_io_uring_send_goes_in_pieces_of_the_send_piece() {
    let data = content(4000, 17);
    let mut counts = Vec::new();
    for send_piece in [1000, MAX_PIECE] {
        let enters = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let seen = enters.clone();
        let io = AsyncIo::open_with_pieces(
            Box::new(move |submitter: &Submitter<'_>| {
                seen.fetch_add(1, Ordering::Relaxed);
                submitter.submit()
            }),
            AsyncIoOptions {
                send_piece,
                ..AsyncIoOptions::default()
            },
        )
        .unwrap();
        let (ours, mut theirs) = socket_pair(1 << 20);
        io.send(
            ours.as_raw_fd(),
            IoBuf {
                filled: data.len(),
                bytes: data.clone(),
            },
            then(1),
        )
        .unwrap();
        let sent = poll(&io, 1).pop().unwrap().1.done.unwrap();
        assert_eq!(sent.result.unwrap(), data.len());
        let mut got = vec![0; data.len()];
        theirs.read_exact(&mut got).unwrap();
        assert!(got == data);
        counts.push(enters.load(Ordering::Relaxed));
    }
    assert!(
        counts[0] >= counts[1] + 3,
        "pieces of a thousand need three more submissions than a whole send: {counts:?}"
    );
}

/// A cancelled socket receive completes alongside a multi-piece blocking file read without
/// starving or losing either completion.
#[test]
fn a_cancelled_operation_in_the_visit_is_a_rival_for_the_budget() {
    let data = content(12 * crate::DEFAULT_PIECE, 6);
    let (_guard, file) = temp_file("long-read-rival", &data);
    let io = positional();
    io.read(file.as_raw_fd(), 0, buf(data.len()), then(1))
        .unwrap();
    let (ours, _theirs) = socket_pair(4096);
    let doomed = io
        .recv_with(ours.as_raw_fd(), buf(64), OpOptions::default(), then(2))
        .unwrap();
    io.cancel(doomed);
    let ended = poll(&io, 2);
    assert_eq!(blocking_steps_of(&io), 12, "all 12 read pieces completed");
    let read_done = ended
        .iter()
        .find(|(tag, _)| *tag == 1)
        .unwrap()
        .1
        .done
        .as_ref()
        .unwrap();
    assert_eq!(read_done.result.as_ref().unwrap(), &data.len());
    let cancelled = ended.iter().find(|(tag, _)| *tag == 2).unwrap();
    assert!(Cancelled::is(
        cancelled
            .1
            .done
            .as_ref()
            .unwrap()
            .result
            .as_ref()
            .unwrap_err()
    ));
}

/// An accept on a blocking listener cannot block the reap, and leaves the listener as it was.
#[test]
fn a_positional_accept_leaves_a_blocking_listener_blocking() {
    let io = positional();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let before = fd_flags(listener.as_raw_fd());
    assert_eq!(before & libc::O_NONBLOCK, 0);
    io.accept(
        listener.as_raw_fd(),
        Box::new(|accepted| {
            FrameBox::new(
                FrameHeader::new(1),
                Done {
                    done: None,
                    accepted: Some(accepted),
                },
            )
        }),
    )
    .unwrap();
    assert_eq!(io.reap(), 0, "nothing to accept: the reap returns");
    assert_eq!(fd_flags(listener.as_raw_fd()), before);
    #[allow(clippy::disallowed_types)] // the test's peer
    let _peer = std::net::TcpStream::connect(addr).unwrap();
    assert!(poll(&io, 1).pop().unwrap().1.accepted.unwrap().is_ok());
    assert_eq!(fd_flags(listener.as_raw_fd()), before);
}

/// A connect (or its guard) dropped with the handshake under way puts the socket's flags back.
#[test]
fn dropping_a_connect_under_way_restores_the_sockets_flags() {
    let (ours, _theirs) = socket_pair(4096);
    let before = fd_flags(ours.as_raw_fd());
    // SAFETY: a plain `fcntl` of a socket the test owns.
    unsafe { libc::fcntl(ours.as_raw_fd(), libc::F_SETFL, before | libc::O_NONBLOCK) };
    let guard = crate::positional::Restore::new(ours.as_raw_fd(), Some(before));
    drop(guard);
    assert_eq!(fd_flags(ours.as_raw_fd()), before);
}

/// An `AsyncIo` on io_uring, or on the positional engine.
fn open_on(backend: crate::IoBackend) -> Arc<AsyncIo> {
    let io = AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: backend == crate::IoBackend::Positional,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    if backend == crate::IoBackend::IoUring && io.backend() != backend {
        // The system refuses io_uring: the io_uring engine's own tests cannot run here.
        panic!("this machine does not allow io_uring");
    }
    io
}

/// Runs each of the listed tests once on io_uring and once on the positional engine, so that both meet
/// the same contract.
macro_rules! on_both_engines {
    ($($name:ident),* $(,)?) => {
        mod on_io_uring {
            $(#[test] fn $name() { super::$name(super::open_on(crate::IoBackend::IoUring)); })*
        }
        mod on_positional {
            $(#[test] fn $name() { super::$name(super::open_on(crate::IoBackend::Positional)); })*
        }
    };
}

#[test]
fn short_reads_and_writes_are_resubmitted_until_every_byte_moved_on_either_engine() {
    short_reads_and_writes_are_resubmitted_until_every_byte_moved(short_pieces);
    short_reads_and_writes_are_resubmitted_until_every_byte_moved(short_positional);
}

#[test]
fn a_short_send_is_resubmitted_until_every_byte_is_in_the_kernel_on_either_engine() {
    a_short_send_is_resubmitted_until_every_byte_is_in_the_kernel(short_pieces);
    a_short_send_is_resubmitted_until_every_byte_is_in_the_kernel(short_positional);
}

#[test]
fn a_send_stopped_part_way_carries_its_error_on_either_engine() {
    a_send_stopped_part_way_carries_its_error(short_pieces);
    a_send_stopped_part_way_carries_its_error(short_positional);
}

on_both_engines!(
    a_pipe_carries_a_write_and_a_read,
    a_reads_completion_is_a_frame_emitted_when_polled_after_its_bytes_arrived,
    a_read_past_the_end_of_the_file_fails,
    a_read_the_file_ends_inside_completes_with_the_bytes_there_were,
    operations_beyond_the_queues_room_wait_and_all_complete,
    a_poll_hands_on_no_more_than_its_demand,
    a_pull_stops_before_the_completion_its_stop_matches_and_hands_it_on_later_in_order,
    a_write_completes_when_all_its_bytes_are_in_the_file,
    empty_reads_and_writes_and_submissions_after_complete_are_refused_at_once,
    accept_send_and_receive_on_a_loopback_connection,
    a_connect_completes_once_connected_or_refused,
    a_send_to_a_closed_peer_fails_without_a_signal,
    a_datagram_goes_to_its_address,
    an_atomic_save_opens_a_temporary_file_writes_it_and_renames_it_over_the_old_one,
    rename_durable_moves_new_file_and_atomically_replaces_existing_file,
    rename_durable_missing_source_or_parent_fails_with_not_found_without_touching_destination,
    file_len_gives_the_size_of_an_open_file_and_the_kernels_error_for_a_bad_descriptor,
    sync_data_and_sync_all_flush_an_open_file_and_fail_in_completion_for_a_bad_descriptor,
    truncate_shrinks_grows_zeroes_and_fails_in_completion_for_bad_or_readonly_fd,
    unlink_removes_file_and_fails_in_completion_for_missing_path_or_directory,
    opening_or_renaming_what_is_not_there_fails_with_the_kernels_error,
    nonblocking_fifo_writer_without_a_reader_completes_with_enxio,
    requests_push_completions_downstream,
);

/// Exercises the `Uring` truncate fallback path (`supports_ftruncate = false`) used on
/// kernels older than Linux 6.9 that do not advertise `IORING_OP_FTRUNCATE`.
#[test]
fn uring_ftruncate_fallback_truncates_and_reports_errors_without_ftruncate_opcode() {
    let io = AsyncIo::open_uring_without_ftruncate().unwrap();
    truncate_shrinks_grows_zeroes_and_fails_in_completion_for_bad_or_readonly_fd(io);
}

/// A completion that belongs to no operation (the `debug_assert!` of the poll fails in a debug build) does not
/// stop the ring's reaping for good: the next poll reaps it, and an operation submitted after it completes.
#[test]
fn a_stray_completion_does_not_stop_the_ring_from_being_reaped() {
    let data = content(4096, 3);
    let (_guard, file) = temp_file("stray", &data);
    let io = AsyncIo::open_with(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        MAX_PIECE,
    )
    .unwrap();
    // The first operation makes the thread's ring; the stray completion is queued behind it.
    io.read(file.as_raw_fd(), 0, buf(16), then(1)).unwrap();
    let uring = uring_of(&io);
    let ring = uring.rings[0].get().expect("first ring").clone();
    ring.push_raw_entry_for_test(opcode::Nop::new().build().user_data(0x5757), &*uring.enter);
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut seen: Vec<u64> = Vec::new();
    let collect = |io: &AsyncIo, seen: &mut Vec<u64>| {
        io.pull(
            &mut |frame| seen.push(frame.header().id_hash()),
            &mut |_| false,
            u64::MAX,
        );
    };
    // Reaps until the stray completion is met: it fails the check of the poll (in a debug build).
    loop {
        assert!(
            Instant::now() < deadline,
            "the stray completion was not reaped"
        );
        let reaped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| io.reap()));
        collect(&io, &mut seen);
        if reaped.is_err()
            || (!cfg!(debug_assertions) && ring.in_kernel.load(Ordering::Acquire) == 0)
        {
            break;
        }
    }
    // An operation submitted after it completes, and so does the first if the stray was ahead of it.
    io.read(file.as_raw_fd(), 0, buf(16), then(2)).unwrap();
    while !(seen.contains(&1) && seen.contains(&2)) {
        assert!(
            Instant::now() < deadline,
            "the ring was never reaped again after the stray completion"
        );
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| io.reap()));
        collect(&io, &mut seen);
    }
    // The panic of a debug build skipped no count: nothing is left for a key to look at.
    assert_eq!(io.pending(), 0);
    assert_eq!(io.unreaped_count(), 0);
}

/// An engine that refuses an operation returns its continuation uncalled; `pending` and `unreaped`
/// are back where they were before the caller drops the returned continuation (even if that drop
/// panics).
#[test]
fn a_refused_operation_whose_continuation_panics_on_drop_leaves_the_counts() {
    struct Bomb;
    impl Drop for Bomb {
        fn drop(&mut self) {
            if !std::thread::panicking() {
                panic!("the continuation's state failed to drop");
            }
        }
    }
    let io = AsyncIo::open_with(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        MAX_PIECE,
    )
    .unwrap();
    let bomb = Bomb;
    // A path with a NUL byte is refused by the engine, returning the continuation without dropping it.
    let refused = io
        .open_path(
            std::path::Path::new("a\0b"),
            OpenSpec::default(),
            Box::new(move |_| {
                let _bomb = &bomb;
                FrameBox::new(
                    FrameHeader::new(1),
                    Done {
                        done: None,
                        accepted: None,
                    },
                )
            }),
        )
        .unwrap_err();
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert_eq!(io.pending(), 0);
    assert_eq!(io.unreaped_count(), 0);
    // Dropping the returned continuation runs `Bomb`'s destructor outside the engine.
    let dropped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        drop(refused);
    }));
    assert!(dropped.is_err(), "the drop of the continuation panicked");
    assert_eq!(io.pending(), 0);
    assert_eq!(io.unreaped_count(), 0);
}

/// A panic under the submission-queue lock (here the enter hook's, once) does not leave the ring's entries
/// unsubmitted: the operation was accepted, so its counts stay, and a later poll hands it over and reaps it.
#[test]
fn a_panic_under_the_submission_lock_does_not_stop_the_ring_from_submitting() {
    let data = content(4096, 5);
    let (_guard, file) = temp_file("sqpanic", &data);
    let calls = Arc::new(AtomicUsize::new(0));
    let counted = calls.clone();
    let io = AsyncIo::open_with(
        Box::new(move |submitter: &Submitter<'_>| {
            if counted.fetch_add(1, Ordering::AcqRel) == 0 {
                panic!("the enter hook failed");
            }
            submitter.submit()
        }),
        MAX_PIECE,
    )
    .unwrap();
    let first = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        io.read(file.as_raw_fd(), 0, buf(16), then(1))
    }));
    assert!(first.is_err(), "the hook's panic reaches the submitter");
    // The operation was accepted before the panic: counted, and handed over by a later poll, with no
    // other submission to do it.
    assert_eq!(io.pending(), 1);
    let out = poll(&io, 1);
    assert_eq!(out[0].0, 1);
    assert_eq!(io.pending(), 0);
    assert_eq!(io.unreaped_count(), 0);
}

/// A panic under the completion-queue lock (a consumer's, in the test-only direct reap) does not stop the ring
/// from being reaped: the next reap takes the completion queue cleanly.
#[test]
fn a_panic_under_the_completion_lock_does_not_stop_the_ring_from_being_reaped() {
    struct PanickingSink;
    impl PollEmit for PanickingSink {
        fn emit(&mut self, _frame: FrameBox) {
            panic!("the consumer failed");
        }
        fn promote_short(&mut self, _short: crate::transport::ShortTransfer) {
            panic!("the consumer failed");
        }
        fn note_lost(&mut self) {}
    }

    let data = content(4096, 9);
    let (_guard, file) = temp_file("cqpanic", &data);
    let io = AsyncIo::open_with(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        MAX_PIECE,
    )
    .unwrap();
    io.read(file.as_raw_fd(), 0, buf(16), then(1)).unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    loop {
        assert!(Instant::now() < deadline, "the read did not complete");
        let reaped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut sink = PanickingSink;
            uring_of(&io).poll_partition(0, u64::MAX, &mut sink)
        }));
        if reaped.is_err() {
            break;
        }
    }
    io.read(file.as_raw_fd(), 0, buf(16), then(2)).unwrap();
    let out = poll(&io, 1);
    assert_eq!(out[0].0, 2);
}

/// A refused operation's continuation that submits another operation as it drops: the refusal still takes its
/// own counts back, and the inner operation keeps its own.
#[test]
fn a_refused_operation_whose_continuation_submits_as_it_drops_leaves_the_right_counts() {
    struct Submits {
        io: Arc<AsyncIo>,
        fd: i32,
    }
    impl Drop for Submits {
        fn drop(&mut self) {
            self.io.read(self.fd, 0, buf(16), then(1)).unwrap();
        }
    }
    let data = content(4096, 11);
    let (_guard, file) = temp_file("nested", &data);
    let io = AsyncIo::open_with(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        MAX_PIECE,
    )
    .unwrap();
    let held = Submits {
        io: io.clone(),
        fd: file.as_raw_fd(),
    };
    let refused = io
        .open_path(
            std::path::Path::new("a\0b"),
            OpenSpec::default(),
            Box::new(move |_| {
                let _held = &held;
                FrameBox::new(
                    FrameHeader::new(9),
                    Done {
                        done: None,
                        accepted: None,
                    },
                )
            }),
        )
        .unwrap_err();
    // The continuation has not dropped yet, so neither operation is pending.
    assert_eq!(io.pending(), 0);
    assert_eq!(io.unreaped_count(), 0);
    // Dropping the returned continuation submits the inner read with clean counts.
    drop(refused);
    assert_eq!(io.pending(), 1);
    assert_eq!(io.unreaped_count(), 1);
    let out = poll(&io, 1);
    assert_eq!(out[0].0, 1);
    assert_eq!(io.pending(), 0);
    assert_eq!(io.unreaped_count(), 0);
}

/// A reap that a continuation runs (here on another `AsyncIo`) does not clear the stray completion the
/// enclosing reap met: the enclosing reap still fails its check (a debug build).
#[cfg(debug_assertions)]
#[test]
fn a_reap_inside_a_continuation_leaves_the_enclosing_reaps_stray_check() {
    let data = content(4096, 13);
    let (_guard, file) = temp_file("enclosing", &data);
    let open = || {
        AsyncIo::open_with(
            Box::new(|submitter: &Submitter<'_>| submitter.submit()),
            MAX_PIECE,
        )
        .unwrap()
    };
    let (io, other) = (open(), open());
    io.read(file.as_raw_fd(), 0, buf(16), then(1)).unwrap();
    poll(&io, 1);
    let uring = uring_of(&io);
    let ring = uring.rings[0].get().expect("first ring").clone();
    // The stray completion first, then an operation whose continuation reaps `other`.
    ring.push_raw_entry_for_test(opcode::Nop::new().build().user_data(0x5757), &*uring.enter);
    let ran = Arc::new(AtomicUsize::new(0));
    let (seen, inner) = (ran.clone(), then(2));
    io.read(
        file.as_raw_fd(),
        0,
        buf(16),
        Box::new(move |done| {
            other.reap();
            seen.fetch_add(1, Ordering::AcqRel);
            inner(done)
        }),
    )
    .unwrap();
    // Both completions are in the ring's queue before the reap: the stray one first (it was posted before the
    // read was submitted), so the reap meets it, then the continuation that reaps.
    let deadline = Instant::now() + Duration::from_secs(10);
    loop {
        let queued = {
            let _reaping = ring.cq.try_enter().expect("no reap is inside");
            // SAFETY: `ring.cq` is entered via `SourceCell`, so this is the only reader of the
            // ring's completion queue; it takes nothing off.
            unsafe { ring.uring.completion_shared() }.len()
        };
        if queued >= 2 {
            break;
        }
        assert!(Instant::now() < deadline, "the completions were not posted");
    }
    let reaped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| io.reap()));
    assert_eq!(ran.load(Ordering::Acquire), 1, "the nested reap ran");
    assert!(reaped.is_err(), "the stray completion failed the check");
}

#[cfg(target_os = "linux")]
mod submitter_exit {
    use super::*;
    use std::net::{TcpListener, TcpStream, UdpSocket};
    use std::os::unix::net::UnixStream;

    fn single_ring() -> Arc<AsyncIo> {
        let io = AsyncIo::unattached(AsyncIoOptions {
            max_rings: 1,
            ..AsyncIoOptions::default()
        })
        .unwrap();
        assert_eq!(io.backend(), IoBackend::IoUring);
        io.preserve_socket_operations_on_thread_exit();
        io
    }

    #[test]
    fn releases_the_ring_for_successive_threads() {
        let io = single_ring();
        let transport = uring_of(&io);
        let mut first = None;
        for _ in 0..16 {
            let ring = thread::scope(|s| s.spawn(|| transport.ring().unwrap()).join().unwrap());
            assert!(Arc::ptr_eq(
                first.get_or_insert_with(|| ring.clone()),
                &ring
            ));
        }
        assert_eq!(transport.ring_count.load(Ordering::Acquire), 1);
    }

    #[test]
    fn preserves_a_receive_and_its_buffer() {
        let io = AsyncIo::open().unwrap();
        assert_eq!(io.backend(), IoBackend::IoUring);
        let (ours, mut peer) = socket_pair(4096);
        let buffer = buf(32);
        let bytes = buffer.bytes.as_ptr();
        thread::scope(|s| {
            s.spawn(|| io.recv(ours.as_raw_fd(), buffer, then(1)).unwrap())
                .join()
                .unwrap();
        });
        io.preserve_socket_operations_on_thread_exit();
        peer.write_all(b"hello").unwrap();
        let mut frames = poll(&io, 1);
        assert_eq!(frames.len(), 1);
        let done = frames.pop().unwrap().1.done.unwrap();
        assert_eq!(done.result.unwrap(), 5);
        assert_eq!(done.buf.bytes.as_ptr(), bytes);
        assert_eq!(&done.buf.bytes[..done.buf.filled], b"hello");
        assert_eq!(io.pending(), 0);
    }

    #[test]
    fn preserves_a_pending_accept() {
        let io = single_ring();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        thread::scope(|s| {
            s.spawn(|| {
                io.accept(
                    listener.as_raw_fd(),
                    Box::new(|fd| Done::boxed(2, None, Some(fd))),
                )
                .unwrap()
            })
            .join()
            .unwrap();
        });
        let peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let mut frames = poll(&io, 1);
        assert_eq!(frames.len(), 1);
        let accepted = frames.pop().unwrap().1.accepted.unwrap().unwrap();
        assert_eq!(
            TcpStream::from(accepted).peer_addr().unwrap(),
            peer.local_addr().unwrap()
        );
        assert_eq!(io.pending(), 0);
    }

    fn receive_before_exit(io: &AsyncIo, fd: RawFd, limit: Option<Duration>) -> OpId {
        thread::scope(|s| {
            s.spawn(|| {
                io.recv_with(fd, buf(32), OpOptions { limit }, then(1))
                    .unwrap()
            })
            .join()
            .unwrap()
        })
    }

    fn reap_to(io: &AsyncIo, target: u64) {
        let timeline = &uring_of(io).timelines[0];
        let deadline = Instant::now() + Duration::from_secs(10);
        while timeline.completed() < target {
            assert!(
                Instant::now() < deadline,
                "submitter exit CQEs did not arrive"
            );
            io.reap();
        }
    }

    fn interrupted_split_receive(
        timeout_first: bool,
    ) -> (Arc<AsyncIo>, OpId, UnixStream, UnixStream) {
        let calls = AtomicUsize::new(0);
        let release = Arc::new(AtomicBool::new(false));
        let released = release.clone();
        let io = AsyncIo::open_with(
            Box::new(
                move |submitter| match calls.fetch_add(1, Ordering::Relaxed) {
                    0 => Err(io::Error::from_raw_os_error(libc::EBUSY)),
                    // SAFETY: submit one pinned receive with no wait or signal mask.
                    1 => unsafe { submitter.enter::<libc::sigset_t>(1, 0, 0, None) },
                    2 => submitter.submit(),
                    _ if !released.load(Ordering::Acquire) => {
                        Err(io::Error::from_raw_os_error(libc::EBUSY))
                    }
                    _ => submitter.submit(),
                },
            ),
            MAX_PIECE,
        )
        .unwrap();
        io.preserve_socket_operations_on_thread_exit();
        let (mut ours, mut peer) = UnixStream::pair().unwrap();
        let (id, original) = thread::scope(|s| {
            s.spawn(|| {
                let id = io
                    .recv_with(
                        ours.as_raw_fd(),
                        buf(1),
                        OpOptions {
                            limit: Some(Duration::from_secs(3600)),
                        },
                        then(1),
                    )
                    .unwrap();
                let ring = uring_of(&io).ring().unwrap();
                let original = Arc::downgrade(&ring.sq.try_claim().unwrap()[0].limit);
                io.reap();
                if timeout_first {
                    reap_to(&io, 1);
                    assert_eq!(ring.cq.try_enter().unwrap().detached.len(), 1);
                }
                (id, original)
            })
            .join()
            .unwrap()
        });
        let ring = uring_of(&io).rings[0].get().unwrap();
        // Wake the old driver without letting a replacement consume the wake byte.
        let guard = ring.sq.try_claim().unwrap();
        peer.write_all(&[7]).unwrap();
        reap_to(&io, if timeout_first { 2 } else { 1 });
        if timeout_first {
            let reaper = ring.cq.try_enter().unwrap();
            assert!(reaper.interrupted.is_some());
            assert!(
                reaper.detached.is_empty(),
                "a parked receive has no kernel operation to cancel"
            );
        }
        assert_eq!(io.unreaped_count(), 1);
        ours.set_nonblocking(true).unwrap();
        ours.read_exact(&mut [0]).unwrap();
        ours.set_nonblocking(false).unwrap();
        drop(guard);
        reap_to(&io, 2);
        io.reap();
        assert_eq!(
            io.unreaped_count(),
            1,
            "the successor must own the interrupted receive"
        );
        assert!(ring.cq.try_enter().unwrap().detached.is_empty());
        {
            let links = ring.sq.try_claim().unwrap();
            assert_eq!(links.len(), 1);
            assert!(Arc::ptr_eq(&links[0].limit, &original.upgrade().unwrap()));
            assert!(!links[0].limit.split.load(Ordering::Acquire));
        }
        release.store(true, Ordering::Release);
        io.reap();
        (io, id, ours, peer)
    }

    #[test]
    fn a_same_batch_link_rejection_ends_the_interrupted_receive() {
        use crate::transport::DirectKind;
        let io = single_ring();
        let transport = uring_of(&io);
        let ring = transport.ring().unwrap();
        let (ours, _silent) = socket_pair(4096);
        let op = Op {
            kind: OpKind::Recv {
                fd: ours.as_raw_fd(),
            },
            buf: buf(1).into(),
            target: OpTarget::Direct(DirectCompletion {
                then: Then::Io(then(1)),
                kind: DirectKind::Single,
                deadline: None,
                hash: None,
                cancel: None,
            }),
            limit: Some(Limit::after(Duration::from_secs(3600))),
        };
        // Model a failed linked pair without sending an invalid SQE to the kernel.
        let slot = ring.ops.alloc().unwrap();
        let (token, generation, piece, ()) = ring.ops.open(slot, op, |_, _| ());
        assert!(!ring.ops.finish_issue(slot, generation, piece));
        let (_, _, cell) = ring.ops.take_busy(token).unwrap();
        assert!(matches!(
            ring.ops.reap_link(token, false),
            LinkState::Interrupted
        ));
        let _reaper = ring.cq.try_enter().unwrap();
        assert!(matches!(transport.rearm(&ring, token), Rearm::Ended(2)));
        drop(ring.ops.complete(slot, cell));
    }

    #[test]
    fn split_receives_survive_submitter_exit_in_both_completion_orders() {
        for timeout_first in [false, true] {
            let (io, _, _ours, mut peer) = interrupted_split_receive(timeout_first);
            peer.write_all(&[42]).unwrap();
            let mut frames = poll(&io, 1);
            let (tag, frame) = frames.pop().unwrap();
            assert_eq!(tag, 1);
            let done = frame.done.unwrap();
            assert_eq!(done.result.unwrap(), 1);
            assert_eq!(done.buf.bytes, [42]);
            reap_to(&io, 4);
            assert_eq!(io.pending(), 0);
        }
    }

    #[test]
    fn a_rearmed_split_receive_keeps_its_original_cancel_id() {
        let (io, id, _ours, _silent) = interrupted_split_receive(true);
        io.cancel(id);
        assert!(Cancelled::is(&only_result(&io)));
        reap_to(&io, 5);
        assert_eq!(io.pending(), 0);
    }

    #[test]
    fn keeps_the_original_cancel_id_across_multiple_linked_receives() {
        let io = single_ring();
        let (ours, mut peer) = socket_pair(4096);
        let mut ours = UnixStream::from(ours);
        let id = receive_before_exit(&io, ours.as_raw_fd(), Some(Duration::from_secs(3600)));
        let ring = uring_of(&io).rings[0].get().unwrap();
        for target in [2, 4, 6, 8] {
            // Linux can post the cancellation only when the socket becomes readable.
            // Hold the SQ while consuming the wake byte so the next receive stays pending.
            let guard = ring.sq.try_claim().unwrap();
            peer.write_all(&[1]).unwrap();
            reap_to(&io, target);
            assert_eq!(io.unreaped_count(), 1);
            ours.set_nonblocking(true).unwrap();
            ours.read_exact(&mut [0]).unwrap();
            ours.set_nonblocking(false).unwrap();
            drop(guard);
            thread::scope(|s| s.spawn(|| io.reap()).join().unwrap());
        }
        io.cancel(id);
        assert!(Cancelled::is(&only_result(&io)));
        assert_eq!(io.pending(), 0);
        let transport = uring_of(&io);
        let deadline = Instant::now() + Duration::from_secs(10);
        while transport.has_aux_pending() {
            assert!(
                Instant::now() < deadline,
                "linked cancellation did not drain"
            );
            io.reap();
        }
        assert_eq!(
            transport.rings[0]
                .get()
                .unwrap()
                .in_kernel
                .load(Ordering::Acquire),
            0
        );
    }

    #[test]
    fn allows_shutdown_to_cancel_a_receive_waiting_for_the_sq() {
        let io = single_ring();
        let (ours, mut peer) = socket_pair(4096);
        receive_before_exit(&io, ours.as_raw_fd(), None);
        peer.write_all(&[1]).unwrap();
        let ring = uring_of(&io).rings[0].get().unwrap();
        let _guard = ring.sq.try_claim().unwrap();
        reap_to(&io, 1);
        assert_eq!(io.unreaped_count(), 1);
        io.kill_all_and_complete();
        assert!(Cancelled::is(&only_result(&io)));
        assert!(io.is_complete());
        assert_eq!(ring.in_kernel.load(Ordering::Acquire), 0);
    }

    #[test]
    fn preserves_a_passed_limit() {
        let io = single_ring();
        let (ours, _peer) = socket_pair(4096);
        receive_before_exit(&io, ours.as_raw_fd(), Some(Duration::ZERO));
        assert!(LimitPassed::is(&only_result(&io)));
        assert_eq!(io.pending(), 0);
    }

    #[test]
    fn preserves_an_explicit_cancel_before_reap() {
        let io = single_ring();
        let (ours, _peer) = socket_pair(4096);
        let id = receive_before_exit(&io, ours.as_raw_fd(), None);
        io.cancel(id);
        assert!(Cancelled::is(&only_result(&io)));
        assert_eq!(io.pending(), 0);
    }

    #[test]
    fn reports_the_kernel_error_without_recovery() {
        let io = AsyncIo::open().unwrap();
        let (ours, mut peer) = socket_pair(4096);
        receive_before_exit(&io, ours.as_raw_fd(), None);
        peer.write_all(&[1]).unwrap();
        assert!(matches!(
            only_result(&io).raw_os_error(),
            Some(libc::ECANCELED | libc::EINTR)
        ));
    }

    #[test]
    fn preserves_udp_data_and_the_sender() {
        let io = single_ring();
        let ours = UdpSocket::bind("127.0.0.1:0").unwrap();
        let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
        let result = Arc::new(OnceLock::new());
        let out = result.clone();
        thread::scope(|s| {
            s.spawn(|| {
                io.recv_udp_with(
                    ours.as_raw_fd(),
                    buf(64),
                    OpOptions::default(),
                    Box::new(move |done| {
                        out.set(done).unwrap();
                        Done::boxed(4, None, None)
                    }),
                )
                .unwrap()
            })
            .join()
            .unwrap();
        });
        peer.send_to(b"datagram", ours.local_addr().unwrap())
            .unwrap();
        assert_eq!(poll(&io, 1).len(), 1);
        let done = result.get().unwrap();
        let meta = done.result.as_ref().unwrap();
        assert_eq!(meta.peer, peer.local_addr().unwrap());
        assert_eq!(&done.buf.bytes[..meta.bytes_received], b"datagram");
        assert_eq!(io.pending(), 0);
    }

    #[test]
    fn delivers_a_blocked_send_once() {
        let io = single_ring();
        let (ours, mut peer) = socket_pair(4096);
        let mut ours = UnixStream::from(ours);
        ours.set_nonblocking(true).unwrap();
        let mut prefix = 0;
        loop {
            match ours.write(&[0; 4096]) {
                Ok(n) if n > 0 => prefix += n,
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => break,
                other => panic!("unexpected socket write {other:?}"),
            }
        }
        ours.set_nonblocking(false).unwrap();
        thread::scope(|s| {
            s.spawn(|| {
                io.send(
                    ours.as_raw_fd(),
                    IoBuf {
                        bytes: b"end".to_vec(),
                        filled: 3,
                    },
                    then(3),
                )
                .unwrap()
            })
            .join()
            .unwrap();
        });
        peer.set_nonblocking(true).unwrap();
        peer.read_exact(&mut vec![0; prefix]).unwrap();
        let completed = poll(&io, 1).pop().unwrap().1.done.unwrap();
        assert_eq!(completed.result.unwrap(), 3);
        let mut bytes = [0; 4];
        assert_eq!(peer.read(&mut bytes).unwrap(), 3);
        assert_eq!(&bytes[..3], b"end");
        assert_eq!(io.pending(), 0);
    }

    #[test]
    fn forced_close_releases_all_parked_receives_even_if_a_capture_panics_on_drop() {
        struct Capture(Arc<AtomicUsize>);

        impl Drop for Capture {
            fn drop(&mut self) {
                if self.0.fetch_add(1, Ordering::AcqRel) == 0 {
                    panic!("first continuation's capture panicked on drop");
                }
            }
        }

        let io = AsyncIo::open().unwrap();
        io.preserve_socket_operations_on_thread_exit();
        let (first, mut peer) = socket_pair(4096);
        let (second, mut other) = socket_pair(4096);
        let dropped = Arc::new(AtomicUsize::new(0));
        let called = Arc::new(AtomicBool::new(false));
        let submit = |fd| {
            let observed = called.clone();
            let capture = Capture(dropped.clone());
            io.recv(
                fd,
                buf(32),
                Box::new(move |_| {
                    observed.store(true, Ordering::Release);
                    drop(capture);
                    Done::boxed(1, None, None)
                }),
            )
            .unwrap();
        };
        // Keep the first lease until the second submitter has its own ring.
        thread::scope(|s| {
            s.spawn(|| {
                submit(first.as_raw_fd());
                s.spawn(|| submit(second.as_raw_fd())).join().unwrap();
            })
            .join()
            .unwrap();
        });
        let rings = &uring_of(&io).rings;
        let first_ring = rings[0].get().unwrap();
        let second_ring = rings[1].get().unwrap();
        let _first = first_ring.sq.try_claim().unwrap();
        let _second = second_ring.sq.try_claim().unwrap();
        peer.write_all(&[1]).unwrap();
        other.write_all(&[1]).unwrap();
        reap_to(&io, 2);
        assert_eq!(io.unreaped_count(), 2);
        assert_eq!(dropped.load(Ordering::Acquire), 0);
        let completed = Arc::new(AtomicBool::new(false));
        let observed = completed.clone();
        assert!(
            io.on_complete(Box::new(move || observed.store(true, Ordering::Release)))
                .is_ok()
        );
        io.complete();
        assert!(completed.load(Ordering::Acquire));
        assert!(!called.load(Ordering::Acquire));
        assert_eq!(dropped.load(Ordering::Acquire), 2);
        assert_eq!(first_ring.in_kernel.load(Ordering::Acquire), 0);
        assert_eq!(second_ring.in_kernel.load(Ordering::Acquire), 0);
    }
}

/// Ring-table slot reservation never overshoots `MAX_RINGS`, never wastes a slot when
/// `io_uring_setup` fails, and `poll_partition` cleanly skips any slot reserved but not yet
/// initialized.
#[test]
fn ring_table_never_overshoots_max_rings_and_skips_uninitialized_slots() {
    struct NoopSink;
    impl PollEmit for NoopSink {
        fn emit(&mut self, _frame: FrameBox) {}
        fn promote_short(&mut self, _short: crate::transport::ShortTransfer) {}
        fn note_lost(&mut self) {}
    }

    // 1. A failed `io_uring_setup` (entries = 0 -> EINVAL) must not increment `ring_count`.
    let failing_uring = UringTransport {
        id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
        socket_recovery: AtomicU8::new(SocketRecovery::Disabled as u8),
        rings: (0..MAX_RINGS).map(|_| OnceLock::new()).collect(),
        ring_count: AtomicUsize::new(0),
        timelines: vec![Arc::new(IoTimeline::new("test-fail"))].into_boxed_slice(),
        aux_in_kernel: AtomicUsize::new(0),
        enter: Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        ring_entries: 0,
        cq_multiplier: DEFAULT_CQ_MULTIPLIER,
        cancel_reserve_divisor: DEFAULT_CANCEL_RESERVE_DIVISOR,
        max_ops_per_slab: ops::MAX_OPS,
        slab_min_chunk: DEFAULT_SLAB_MIN_CHUNK,
        slab_max_chunk: DEFAULT_SLAB_MAX_CHUNK,
        max_piece: MAX_PIECE,
        supports_ftruncate: false,
    };
    assert!(
        failing_uring.ring().is_err(),
        "zero-entry io_uring_setup must fail"
    );
    assert_eq!(
        failing_uring.ring_count.load(Ordering::Acquire),
        0,
        "failed ring setup must not consume a ring slot"
    );

    // 2. `poll_partition` skips reserved slots whose `OnceLock` is not yet published.
    let engine = UringTransport::with(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        MAX_PIECE,
    )
    .unwrap();
    engine.ring_count.store(MAX_RINGS - 1, Ordering::Release);
    let mut noop = NoopSink;
    let _ = engine.poll_partition(0, u64::MAX, &mut noop);

    // 3. Eight threads racing for the single remaining slot at `MAX_RINGS - 1`:
    // exactly one wins, the other seven are refused, and `ring_count` stays at `MAX_RINGS`.
    const RACERS: usize = 8;
    let ready = AtomicUsize::new(0);
    let attempted = AtomicUsize::new(0);
    let abort = AtomicBool::new(false);
    let deadline = Instant::now() + Duration::from_secs(10);
    struct AbortOnDrop<'a>(&'a AtomicBool);
    impl Drop for AbortOnDrop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    let results: Vec<bool> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..RACERS)
            .map(|_| {
                scope.spawn(|| {
                    let mut guard = Some(AbortOnDrop(&abort));
                    ready.fetch_add(1, Ordering::AcqRel);
                    while ready.load(Ordering::Acquire) < RACERS {
                        assert!(!abort.load(Ordering::Acquire), "racer aborted");
                        assert!(Instant::now() < deadline, "racers did not reach start gate");
                        std::thread::yield_now();
                    }
                    let ok = engine.ring().is_ok();
                    attempted.fetch_add(1, Ordering::AcqRel);
                    while attempted.load(Ordering::Acquire) < RACERS {
                        assert!(!abort.load(Ordering::Acquire), "racer aborted");
                        assert!(Instant::now() < deadline, "racers did not try to register");
                        thread::yield_now();
                    }
                    if let Some(g) = guard.take() {
                        std::mem::forget(g);
                    }
                    ok
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let winners = results.iter().filter(|&&ok| ok).count();
    assert_eq!(winners, 1, "exactly one thread wins the last ring slot");
    assert_eq!(
        engine.ring_count.load(Ordering::Acquire),
        MAX_RINGS,
        "ring_count never overshoots MAX_RINGS"
    );
    assert!(
        engine.rings[MAX_RINGS - 1].get().is_some(),
        "winning ring installed at MAX_RINGS - 1"
    );
}

/// Canceling and expiring hundreds of backlogged operations completes every one once without
/// touching the kernel for unsubmitted entries, while in-kernel operations stay undisturbed.
#[test]
fn large_backlog_cancels_and_limit_expiries_complete_once_each() {
    let io = AsyncIo::open_sized(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        MAX_PIECE,
        4,
    )
    .unwrap();
    // `ring_entries = 4` gives CQ capacity 8 with reserve 1, so 7 operations fill the kernel
    // and all subsequent operations sit in `Backlog`.
    const IN_KERNEL: usize = 7;
    const BACKLOG_CANCELS: usize = 500;
    const BACKLOG_LIMITS: usize = 500;

    let kernel_pairs: Vec<_> = (0..IN_KERNEL)
        .map(|_| std::os::unix::net::UnixStream::pair().unwrap())
        .collect();
    let (wait_ours, _wait_theirs) = std::os::unix::net::UnixStream::pair().unwrap();

    let kernel_ids: Vec<OpId> = kernel_pairs
        .iter()
        .enumerate()
        .map(|(i, (ours, _))| {
            io.recv_with(
                ours.as_raw_fd(),
                buf(16),
                OpOptions::default(),
                then(i as u64),
            )
            .unwrap()
        })
        .collect();

    // Interleave backlogged silent receives (to cancel) and expired limited receives.
    let mut cancel_ids = Vec::with_capacity(BACKLOG_CANCELS);
    for i in 0..BACKLOG_CANCELS {
        let cancel_tag = (IN_KERNEL + i) as u64;
        let limit_tag = (IN_KERNEL + BACKLOG_CANCELS + i) as u64;
        cancel_ids.push(
            io.recv_with(
                wait_ours.as_raw_fd(),
                buf(16),
                OpOptions::default(),
                then(cancel_tag),
            )
            .unwrap(),
        );
        io.recv_with(
            wait_ours.as_raw_fd(),
            buf(16),
            OpOptions {
                limit: Some(Duration::ZERO),
            },
            then(limit_tag),
        )
        .unwrap();
    }

    // Cancel every non-limited backlogged operation: resolved directly in `Backlog`.
    for id in cancel_ids {
        io.cancel(id);
    }

    let backlog_done = poll(&io, BACKLOG_CANCELS + BACKLOG_LIMITS);
    let mut seen = std::collections::HashSet::with_capacity(backlog_done.len());
    for (tag, frame) in backlog_done {
        assert!(seen.insert(tag), "duplicate completion for tag {tag}");
        let err = frame.done.unwrap().result.unwrap_err();
        if (tag as usize) < IN_KERNEL + BACKLOG_CANCELS {
            assert!(
                Cancelled::is(&err),
                "tag {tag}: expected Cancelled, got {err:?}"
            );
        } else {
            assert!(
                LimitPassed::is(&err),
                "tag {tag}: expected LimitPassed, got {err:?}"
            );
        }
    }
    assert_eq!(seen.len(), BACKLOG_CANCELS + BACKLOG_LIMITS);
    assert_eq!(
        io.pending(),
        IN_KERNEL,
        "the 7 in-kernel operations remain pending"
    );

    for id in kernel_ids {
        io.cancel(id);
    }
    let kernel_done = poll(&io, IN_KERNEL);
    for (tag, frame) in kernel_done {
        assert!(seen.insert(tag), "duplicate completion for tag {tag}");
        assert!(Cancelled::is(&frame.done.unwrap().result.unwrap_err()));
    }
    assert_eq!(io.pending(), 0);
}

/// Multi-threaded submissions (multi-piece reads, silent receives, multi-piece sends, and
/// zero-limit receives), concurrent cancellations (including duplicate cancels), and a
/// concurrent reaper race on small rings so backlog, short-piece resubmission, cancel handoff,
/// and limit expiry all overlap. Every operation completes exactly once with a valid outcome.
#[test]
fn concurrent_multi_thread_submit_cancel_short_piece_and_limits_race_reap() {
    struct StopOnDrop<'a>(&'a AtomicBool);
    impl Drop for StopOnDrop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    const PIECE: usize = 512;
    const READ_LEN: usize = 4 * PIECE;
    const SEND_LEN: usize = 4 * PIECE;
    const READ_THREADS: usize = 2;
    const READS_PER_THREAD: usize = 32;
    const SOCK_THREADS: usize = 2;
    const CANCELS_PER_THREAD: usize = 16;
    const SENDS_PER_THREAD: usize = 16;
    const LIMITS_PER_THREAD: usize = 16;

    const TOTAL_READS: usize = READ_THREADS * READS_PER_THREAD;
    const TOTAL_CANCELS: usize = SOCK_THREADS * CANCELS_PER_THREAD;
    const TOTAL_SENDS: usize = SOCK_THREADS * SENDS_PER_THREAD;
    const TOTAL_LIMITS: usize = SOCK_THREADS * LIMITS_PER_THREAD;
    const TOTAL_OPS: usize = TOTAL_READS + TOTAL_CANCELS + TOTAL_SENDS + TOTAL_LIMITS;

    // Tag ranges identify each operation's exact class and expected outcome.
    const CANCEL_TAG_BASE: u64 = TOTAL_READS as u64;
    const SEND_TAG_BASE: u64 = CANCEL_TAG_BASE + TOTAL_CANCELS as u64;
    const LIMIT_TAG_BASE: u64 = SEND_TAG_BASE + TOTAL_SENDS as u64;

    let file_data = content(TOTAL_READS * READ_LEN, 42);
    let (_guard, file) = temp_file("concurrent-race", &file_data);
    let file_fd = file.as_raw_fd();

    // Small rings (`ring_entries = 8` -> CQ capacity 16) with `max_piece = 512` force
    // backlogging, short-piece resubmissions, cancels, and limit expiries to overlap.
    let io = AsyncIo::open_sized(
        Box::new(|submitter: &Submitter<'_>| submitter.submit()),
        PIECE,
        8,
    )
    .unwrap();

    let silent_pairs: Vec<_> = (0..SOCK_THREADS)
        .map(|_| std::os::unix::net::UnixStream::pair().unwrap())
        .collect();
    // Dedicated socket pairs for multi-piece sends whose peers stay silent after filling.
    let send_pairs: Vec<_> = (0..TOTAL_SENDS)
        .map(|_| socket_pair(PIECE as i32))
        .collect();

    let cancel_q: MpscQueue<OpId> = MpscQueue::with_pool(64, 2);
    let cancel_tx = cancel_q.producer();
    let Some(mut cancel_rx) = cancel_q.try_consumer() else {
        panic!("expected the test consumer to be available");
    };

    const WORKERS: usize = READ_THREADS + SOCK_THREADS + 2; // +1 canceller, +1 reaper
    let ready = AtomicUsize::new(0);
    let done_reaping = AtomicBool::new(false);
    let abort = AtomicBool::new(false);
    let deadline = Instant::now() + Duration::from_secs(30);

    let wait_start = || {
        ready.fetch_add(1, Ordering::AcqRel);
        while ready.load(Ordering::Acquire) < WORKERS {
            assert!(!abort.load(Ordering::Acquire), "a peer thread aborted");
            assert!(
                Instant::now() < deadline,
                "threads did not reach start gate"
            );
            std::thread::yield_now();
        }
    };

    let completed: Vec<(u64, Box<Done>)> = std::thread::scope(|scope| {
        // Two threads submitting multi-piece file reads on their own rings.
        let read_handles: Vec<_> = (0..READ_THREADS)
            .map(|t| {
                let io = &io;
                let wait_start = &wait_start;
                let done_reaping = &done_reaping;
                let abort = &abort;
                scope.spawn(move || {
                    let mut abort_guard = Some(StopOnDrop(abort));
                    wait_start();
                    for i in 0..READS_PER_THREAD {
                        let idx = t * READS_PER_THREAD + i;
                        io.read(
                            file_fd,
                            (idx * READ_LEN) as u64,
                            buf(READ_LEN),
                            then(idx as u64),
                        )
                        .unwrap();
                    }
                    // Stay alive until all operations are reaped (io_uring cancels on exit).
                    while !done_reaping.load(Ordering::Acquire) {
                        assert!(!abort.load(Ordering::Acquire), "peer aborted while waiting");
                        assert!(Instant::now() < deadline, "reaper did not finish in time");
                        std::thread::yield_now();
                    }
                    if let Some(g) = abort_guard.take() {
                        std::mem::forget(g);
                    }
                })
            })
            .collect();

        // Two threads submitting silent receives, multi-piece sends, and expired-limit recvs.
        let sock_handles: Vec<_> = (0..SOCK_THREADS)
            .map(|t| {
                let io = &io;
                let wait_start = &wait_start;
                let done_reaping = &done_reaping;
                let abort = &abort;
                let cancel_tx = cancel_tx.clone();
                let silent_fd = silent_pairs[t].0.as_raw_fd();
                let send_slice = &send_pairs[t * SENDS_PER_THREAD..(t + 1) * SENDS_PER_THREAD];
                scope.spawn(move || {
                    let mut abort_guard = Some(StopOnDrop(abort));
                    wait_start();
                    for (i, (send_sock, _)) in
                        send_slice.iter().enumerate().take(CANCELS_PER_THREAD)
                    {
                        let cancel_tag = CANCEL_TAG_BASE + (t * CANCELS_PER_THREAD + i) as u64;
                        let id = io
                            .recv_with(silent_fd, buf(32), OpOptions::default(), then(cancel_tag))
                            .unwrap();
                        let _ = cancel_tx.offer(id);

                        let send_tag = SEND_TAG_BASE + (t * SENDS_PER_THREAD + i) as u64;
                        let send_fd = send_sock.as_raw_fd();
                        let send_id = io
                            .send_with(
                                send_fd,
                                IoBuf {
                                    bytes: vec![0xA5; SEND_LEN],
                                    filled: SEND_LEN,
                                },
                                OpOptions::default(),
                                then(send_tag),
                            )
                            .unwrap();
                        let _ = cancel_tx.offer(send_id);

                        let limit_tag = LIMIT_TAG_BASE + (t * LIMITS_PER_THREAD + i) as u64;
                        io.recv_with(
                            silent_fd,
                            buf(32),
                            OpOptions {
                                limit: Some(Duration::ZERO),
                            },
                            then(limit_tag),
                        )
                        .unwrap();
                    }
                    while !done_reaping.load(Ordering::Acquire) {
                        assert!(!abort.load(Ordering::Acquire), "peer aborted while waiting");
                        assert!(Instant::now() < deadline, "reaper did not finish in time");
                        std::thread::yield_now();
                    }
                    if let Some(g) = abort_guard.take() {
                        std::mem::forget(g);
                    }
                })
            })
            .collect();

        // Dedicated canceller thread racing submitters and the reaper.
        let canceller = {
            let io = &io;
            let wait_start = &wait_start;
            let done_reaping = &done_reaping;
            let abort = &abort;
            scope.spawn(move || {
                let mut abort_guard = Some(StopOnDrop(abort));
                let mut seen_cancels = 0usize;
                wait_start();
                while !done_reaping.load(Ordering::Acquire) {
                    assert!(!abort.load(Ordering::Acquire), "peer aborted");
                    assert!(Instant::now() < deadline, "canceller timed out");
                    if let Some(id) = cancel_rx.poll() {
                        io.cancel(id);
                        if seen_cancels.is_multiple_of(3) {
                            // Exercise idempotent duplicate cancellation racing completion.
                            io.cancel(id);
                        }
                        seen_cancels += 1;
                    } else {
                        std::thread::yield_now();
                    }
                }
                if let Some(g) = abort_guard.take() {
                    std::mem::forget(g);
                }
            })
        };

        // Dedicated reaper thread running concurrently with all submitters and the canceller.
        let reaper = {
            let io = &io;
            let wait_start = &wait_start;
            let done_reaping = &done_reaping;
            let abort = &abort;
            scope.spawn(move || {
                let _done = StopOnDrop(done_reaping);
                let mut abort_guard = Some(StopOnDrop(abort));
                let mut out = Vec::with_capacity(TOTAL_OPS);
                wait_start();
                while out.len() < TOTAL_OPS {
                    assert!(!abort.load(Ordering::Acquire), "peer aborted during reap");
                    assert!(
                        Instant::now() < deadline,
                        "reaped only {} of {TOTAL_OPS} operations before deadline",
                        out.len()
                    );
                    io.reap();
                    io.pull(
                        &mut |frame| {
                            let tag = frame.header().id_hash();
                            let done = Box::new(
                                frame
                                    .downcast::<Done>()
                                    .expect("a Done frame")
                                    .into_inner()
                                    .1,
                            );
                            out.push((tag, done));
                        },
                        &mut |_| false,
                        u64::MAX,
                    );
                }
                if let Some(g) = abort_guard.take() {
                    std::mem::forget(g);
                }
                out
            })
        };

        let out = reaper.join().unwrap();
        for h in read_handles {
            h.join().unwrap();
        }
        for h in sock_handles {
            h.join().unwrap();
        }
        canceller.join().unwrap();
        out
    });

    assert_eq!(completed.len(), TOTAL_OPS);
    let mut seen = std::collections::HashSet::with_capacity(TOTAL_OPS);
    for (tag, frame) in completed {
        assert!(seen.insert(tag), "duplicate completion for tag {tag}");
        let done = frame.done.unwrap();
        if tag < CANCEL_TAG_BASE {
            let idx = tag as usize;
            assert_eq!(done.result.unwrap(), READ_LEN);
            assert_eq!(
                done.buf.bytes,
                file_data[idx * READ_LEN..(idx + 1) * READ_LEN],
                "read {idx} bytes corrupted"
            );
        } else if tag < SEND_TAG_BASE {
            let err = done.result.unwrap_err();
            assert!(
                Cancelled::is(&err),
                "silent recv {tag} expected Cancelled, got {err:?}"
            );
        } else if tag < LIMIT_TAG_BASE {
            assert_eq!(done.buf.bytes.len(), SEND_LEN);
            match done.result {
                Ok(n) => assert_eq!(n, SEND_LEN),
                Err(err) => assert!(
                    Cancelled::is(&err),
                    "send {tag} expected Ok or Cancelled, got {err:?}"
                ),
            }
        } else {
            let err = done.result.unwrap_err();
            assert!(
                LimitPassed::is(&err),
                "limited recv {tag} expected LimitPassed, got {err:?}"
            );
        }
    }
    assert_eq!(seen.len(), TOTAL_OPS);
    assert_eq!(io.pending(), 0);
    let uring = uring_of(&io);
    let ring_count = uring.ring_count.load(Ordering::Acquire);
    // The submitter threads each create a ring; the reaper thread may also create one when
    // driving promoted multi-piece or retried steps in unattached mode.
    assert!(
        (READ_THREADS + SOCK_THREADS..=READ_THREADS + SOCK_THREADS + 1).contains(&ring_count),
        "expected {} or {} rings, got {ring_count}",
        READ_THREADS + SOCK_THREADS,
        READ_THREADS + SOCK_THREADS + 1,
    );
    // Trailing cancel and linked timeout CQEs must not emit more frames.
    struct PanicOnEmitSink;
    impl PollEmit for PanicOnEmitSink {
        fn emit(&mut self, _frame: FrameBox) {
            panic!("unexpected extra frame while draining auxiliary completions");
        }
        fn promote_short(&mut self, _short: crate::transport::ShortTransfer) {
            panic!("unexpected short promotion while draining auxiliary completions");
        }
        fn note_lost(&mut self) {
            panic!("unexpected lost frame while draining auxiliary completions");
        }
    }
    let mut panic_sink = PanicOnEmitSink;
    for slot in &uring.rings[..ring_count] {
        let ring = slot.get().expect("initialized ring");
        while ring.in_kernel.load(Ordering::Acquire) > 0 {
            assert!(
                Instant::now() < deadline,
                "trailing kernel entry never completed: in_kernel={}",
                ring.in_kernel.load(Ordering::Acquire)
            );
            let _ = uring.poll_partition(0, u64::MAX, &mut panic_sink);
        }
    }
}

/// Deterministically proves the Dekker cancel handoff between `UringTransport::cancel` and a
/// concurrent `sq` holder: calling `cancel` while another thread holds `ring.sq` returns
/// immediately without blocking or queuing into a `VecDeque`, and the `sq` holder drains the
/// `CANCEL_NEEDED` bit from `OpSlab` into `IORING_OP_ASYNC_CANCEL` on its post-release re-check.
#[test]
fn cancel_racing_held_sq_hands_off_to_sq_holder_without_queue() {
    struct Gate {
        in_enter: AtomicBool,
        release_enter: AtomicBool,
        submit2_done: AtomicBool,
        done_reaping: AtomicBool,
        abort: AtomicBool,
        enter_calls: AtomicUsize,
        deadline: Instant,
    }
    struct AbortOnDrop<'a>(&'a AtomicBool);
    impl Drop for AbortOnDrop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    let gate = Arc::new(Gate {
        in_enter: AtomicBool::new(false),
        release_enter: AtomicBool::new(false),
        submit2_done: AtomicBool::new(false),
        done_reaping: AtomicBool::new(false),
        abort: AtomicBool::new(false),
        enter_calls: AtomicUsize::new(0),
        deadline: Instant::now() + Duration::from_secs(10),
    });

    let gate_for_enter = gate.clone();
    let io = AsyncIo::open_with(
        Box::new(move |submitter: &Submitter<'_>| {
            let call = gate_for_enter.enter_calls.fetch_add(1, Ordering::AcqRel);
            if call == 1 {
                gate_for_enter.in_enter.store(true, Ordering::Release);
                while !gate_for_enter.release_enter.load(Ordering::Acquire) {
                    assert!(
                        !gate_for_enter.abort.load(Ordering::Acquire),
                        "canceller thread aborted"
                    );
                    assert!(
                        Instant::now() < gate_for_enter.deadline,
                        "canceller never finished while sq was held"
                    );
                    std::thread::yield_now();
                }
            }
            submitter.submit()
        }),
        MAX_PIECE,
    )
    .unwrap();

    let (sock1, _peer1) = std::os::unix::net::UnixStream::pair().unwrap();
    let (sock2, _peer2) = std::os::unix::net::UnixStream::pair().unwrap();
    let op1_slot: Mutex<Option<OpId>> = Mutex::new(None);
    let op2_slot: Mutex<Option<OpId>> = Mutex::new(None);

    std::thread::scope(|scope| {
        let holder = scope.spawn(|| {
            let mut guard = Some(AbortOnDrop(&gate.abort));
            // Submit #0 puts op1 in the kernel on this thread's ring.
            let id1 = io
                .recv_with(sock1.as_raw_fd(), buf(16), OpOptions::default(), then(1))
                .unwrap();
            *lock_test(&op1_slot) = Some(id1);
            // Submit #1 pauses inside `enter` while holding `ring.sq`.
            let id2 = io
                .recv_with(sock2.as_raw_fd(), buf(16), OpOptions::default(), then(2))
                .unwrap();
            *lock_test(&op2_slot) = Some(id2);
            gate.submit2_done.store(true, Ordering::Release);
            while !gate.done_reaping.load(Ordering::Acquire) {
                assert!(!gate.abort.load(Ordering::Acquire), "peer thread aborted");
                assert!(Instant::now() < gate.deadline, "reap did not finish");
                std::thread::yield_now();
            }
            if let Some(g) = guard.take() {
                std::mem::forget(g);
            }
        });

        let canceller = scope.spawn(|| {
            let mut guard = Some(AbortOnDrop(&gate.abort));
            while !gate.in_enter.load(Ordering::Acquire) {
                assert!(!gate.abort.load(Ordering::Acquire), "holder thread aborted");
                assert!(Instant::now() < gate.deadline, "holder never entered sq");
                std::thread::yield_now();
            }
            let id1 = lock_test(&op1_slot).expect("op1 id published");
            // Returns immediately while `holder` still owns `ring.sq`.
            io.cancel(id1);
            gate.release_enter.store(true, Ordering::Release);

            while !gate.submit2_done.load(Ordering::Acquire) {
                assert!(!gate.abort.load(Ordering::Acquire), "holder thread aborted");
                assert!(
                    Instant::now() < gate.deadline,
                    "holder never finished submit2"
                );
                std::thread::yield_now();
            }
            // The holder's post-release re-check submitted `IORING_OP_ASYNC_CANCEL` (call #2).
            assert_eq!(gate.enter_calls.load(Ordering::Acquire), 3);
            let ring = uring_of(&io).rings[0].get().expect("ring 0");
            assert!(!ring.has_pending_cancels.load(Ordering::Acquire));

            let done1 = poll(&io, 1);
            assert_eq!(done1[0].0, 1);
            assert!(Cancelled::is(
                done1[0]
                    .1
                    .done
                    .as_ref()
                    .unwrap()
                    .result
                    .as_ref()
                    .unwrap_err()
            ));

            let id2 = lock_test(&op2_slot).expect("op2 id published");
            io.cancel(id2);
            let done2 = poll(&io, 1);
            assert_eq!(done2[0].0, 2);
            assert!(Cancelled::is(
                done2[0]
                    .1
                    .done
                    .as_ref()
                    .unwrap()
                    .result
                    .as_ref()
                    .unwrap_err()
            ));
            assert_eq!(io.pending(), 0);

            gate.done_reaping.store(true, Ordering::Release);
            if let Some(g) = guard.take() {
                std::mem::forget(g);
            }
        });

        holder.join().unwrap();
        canceller.join().unwrap();
    });
}

fn run_rename_durable(io: &AsyncIo, from: &Path, to: &Path) -> io::Result<()> {
    let slot = Arc::new(Mutex::new(None));
    let put = slot.clone();
    io.rename_durable(
        from,
        to,
        Box::new(move |result| {
            *lock_test(&put) = Some(result);
            FrameBox::new(
                FrameHeader::new(1),
                Done {
                    done: None,
                    accepted: None,
                },
            )
        }),
    )
    .unwrap();
    poll(io, 1);
    lock_test(&slot).take().unwrap()
}

fn rename_durable_moves_new_file_and_atomically_replaces_existing_file(io: Arc<AsyncIo>) {
    let (src1, _f1) = temp_file("durable_src1", b"first durable payload");
    let dst = TempFile(src1.0.with_extension("target"));
    let _ = std::fs::remove_file(&dst.0);

    // Move into place when destination does not yet exist.
    run_rename_durable(&io, &src1.0, &dst.0).unwrap();
    assert!(!src1.0.exists(), "source was moved into destination");
    assert_eq!(std::fs::read(&dst.0).unwrap(), b"first durable payload");
    assert_eq!(io.pending(), 0);

    // Atomically replace existing destination.
    let (src2, _f2) = temp_file("durable_src2", b"second durable payload, longer");
    run_rename_durable(&io, &src2.0, &dst.0).unwrap();
    assert!(!src2.0.exists(), "replacement source was moved");
    assert_eq!(
        std::fs::read(&dst.0).unwrap(),
        b"second durable payload, longer"
    );
    assert_eq!(io.pending(), 0);
}

fn rename_durable_missing_source_or_parent_fails_with_not_found_without_touching_destination(
    io: Arc<AsyncIo>,
) {
    // Missing `from` fails with NotFound and leaves existing `to` untouched.
    let (existing_to, _f) = temp_file("durable_untouched", b"keep me");
    let missing_from = existing_to.0.with_extension("missing");
    let _ = std::fs::remove_file(&missing_from);
    let err = run_rename_durable(&io, &missing_from, &existing_to.0).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::NotFound);
    assert_eq!(std::fs::read(&existing_to.0).unwrap(), b"keep me");

    // Missing parent directory of `to` fails with NotFound and leaves `from` untouched.
    let (existing_from, _f2) = temp_file("durable_from_stays", b"still here");
    let missing_parent_to = Path::new("/nonexistent-euhedral-dir/durable_target");
    let err = run_rename_durable(&io, &existing_from.0, missing_parent_to).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::NotFound);
    assert_eq!(std::fs::read(&existing_from.0).unwrap(), b"still here");
    assert_eq!(io.pending(), 0);
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let root = crate::test_scratch::test_scratch_dir(|| {
            std::env::current_exe()
                .expect("the test binary's path")
                .parent()
                .and_then(std::path::Path::parent)
                .expect("a target directory")
                .join("euhedral-graph-scratch")
        });
        let path = root.join(format!(
            "{name}-{}-{}-{:?}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn linux_backends() -> [Arc<AsyncIo>; 2] {
    let uring = AsyncIo::open().unwrap();
    assert_eq!(uring.backend(), IoBackend::IoUring);
    let positional = AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    assert_eq!(positional.backend(), IoBackend::Positional);
    [uring, positional]
}

fn drive_unit(io: &AsyncIo, submit: impl FnOnce(Continuation<io::Result<()>>)) -> io::Result<()> {
    let slot: Arc<Mutex<Option<io::Result<()>>>> = Arc::default();
    let store = slot.clone();
    submit(Box::new(move |res| {
        *lock_test(&store) = Some(res);
        RunnableFrame::new(1, Arc::new(|| {})).into_box()
    }));
    let deadline = Instant::now() + Duration::from_secs(10);
    while io.pending() > 0 {
        assert!(Instant::now() < deadline, "dir unit op did not complete");
        io.reap();
        io.pull(&mut drop, &mut |_| false, u64::MAX);
    }
    lock_test(&slot).take().expect("dir unit continuation ran")
}

fn drive_list(io: &AsyncIo, path: &std::path::Path) -> io::Result<Vec<DirEntry>> {
    let slot: Arc<Mutex<Option<io::Result<Vec<DirEntry>>>>> = Arc::default();
    let store = slot.clone();
    io.list(
        path,
        Box::new(move |res| {
            *lock_test(&store) = Some(res);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }),
    )
    .unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    while io.pending() > 0 {
        assert!(Instant::now() < deadline, "list op did not complete");
        io.reap();
        io.pull(&mut drop, &mut |_| false, u64::MAX);
    }
    lock_test(&slot).take().expect("list continuation ran")
}

#[test]
fn create_dir_mode_applies_requested_permissions_with_the_process_umask() {
    use std::os::unix::fs::{DirBuilderExt, PermissionsExt};

    for io in linux_backends() {
        let root = TempDir::new("dir-mode");
        for mode in [0o700, 0o500] {
            let expected = root.0.join(format!("reference-{mode:o}"));
            std::fs::DirBuilder::new()
                .mode(mode)
                .create(&expected)
                .unwrap();
            let target = root.0.join(format!("private-{mode:o}"));
            drive_unit(&io, |then| io.create_dir_mode(&target, mode, then).unwrap()).unwrap();
            let actual = target.metadata().unwrap().permissions().mode() & 0o777;
            assert_eq!(
                actual,
                expected.metadata().unwrap().permissions().mode() & 0o777
            );
            assert_eq!(actual & 0o077, 0);
            drive_unit(&io, |then| io.remove_dir(&target, then).unwrap()).unwrap();
            std::fs::remove_dir(expected).unwrap();
        }
    }
}

#[test]
fn remove_dir_removes_only_empty_directories() {
    for io in linux_backends() {
        let root = TempDir::new("remove-dir");
        let dir = root.0.join("stage");
        let file = dir.join("data");
        std::fs::create_dir(&dir).unwrap();
        std::fs::write(&file, b"keep").unwrap();
        let remove =
            |path: &std::path::Path| drive_unit(&io, |then| io.remove_dir(path, then).unwrap());
        assert_eq!(
            remove(&dir).unwrap_err().kind(),
            io::ErrorKind::DirectoryNotEmpty
        );
        assert_eq!(
            remove(&file).unwrap_err().kind(),
            io::ErrorKind::NotADirectory
        );
        assert_eq!(std::fs::read(&file).unwrap(), b"keep");
        drive_unit(&io, |then| io.unlink(&file, then).unwrap()).unwrap();
        remove(&dir).unwrap();
        assert!(!dir.try_exists().unwrap());
        assert_eq!(remove(&dir).unwrap_err().kind(), io::ErrorKind::NotFound);
        assert_eq!(io.pending(), 0);
    }
}

#[test]
fn create_dir_creates_single_directory_and_reports_exists_and_missing_parent() {
    for io in linux_backends() {
        let root = TempDir::new("create-dir");
        let target = root.0.join("single");

        drive_unit(&io, |then| io.create_dir(&target, then).unwrap()).unwrap();
        assert!(target.is_dir());

        let exists = drive_unit(&io, |then| io.create_dir(&target, then).unwrap()).unwrap_err();
        assert_eq!(exists.kind(), io::ErrorKind::AlreadyExists);

        let missing_parent = root.0.join("no-such-parent").join("child");
        let missing =
            drive_unit(&io, |then| io.create_dir(&missing_parent, then).unwrap()).unwrap_err();
        assert_eq!(missing.kind(), io::ErrorKind::NotFound);

        let empty = drive_unit(&io, |then| {
            io.create_dir(std::path::Path::new(""), then).unwrap()
        })
        .unwrap_err();
        assert_eq!(empty.kind(), io::ErrorKind::NotFound);
        assert_eq!(io.pending(), 0);
    }
}

#[test]
fn create_dir_all_creates_nested_is_idempotent_handles_symlinks_and_rejects_files() {
    for io in linux_backends() {
        let root = TempDir::new("create-dir-all");

        // Nested creation when missing.
        let nested = root.0.join("a").join("b").join("c");
        drive_unit(&io, |then| io.create_dir_all(&nested, then).unwrap()).unwrap();
        assert!(nested.is_dir());

        // Idempotent on an already-existing directory.
        drive_unit(&io, |then| io.create_dir_all(&nested, then).unwrap()).unwrap();

        // Trailing slash and `.` components normalize cleanly.
        let dotted = root.0.join("d").join(".").join("e").join(".");
        drive_unit(&io, |then| io.create_dir_all(&dotted, then).unwrap()).unwrap();
        assert!(root.0.join("d").join("e").is_dir());

        // Root `/` and current `.` succeed.
        drive_unit(&io, |then| {
            io.create_dir_all(std::path::Path::new("/"), then).unwrap()
        })
        .unwrap();
        drive_unit(&io, |then| {
            io.create_dir_all(std::path::Path::new("."), then).unwrap()
        })
        .unwrap();

        // Symlink to an existing directory succeeds (both as target and as ancestor).
        let real_dir = root.0.join("real-dir");
        std::fs::create_dir(&real_dir).unwrap();
        let dir_link = root.0.join("link-to-dir");
        std::os::unix::fs::symlink(&real_dir, &dir_link).unwrap();
        drive_unit(&io, |then| io.create_dir_all(&dir_link, then).unwrap()).unwrap();
        let through_link = dir_link.join("sub1").join("sub2");
        drive_unit(&io, |then| io.create_dir_all(&through_link, then).unwrap()).unwrap();
        assert!(real_dir.join("sub1").join("sub2").is_dir());

        // Existing regular file at target fails.
        let file_path = root.0.join("regular-file");
        std::fs::write(&file_path, b"x").unwrap();
        let target_file =
            drive_unit(&io, |then| io.create_dir_all(&file_path, then).unwrap()).unwrap_err();
        assert_eq!(target_file.kind(), io::ErrorKind::AlreadyExists);

        // Regular file as intermediate component fails.
        let under_file = file_path.join("child").join("grandchild");
        let mid_file =
            drive_unit(&io, |then| io.create_dir_all(&under_file, then).unwrap()).unwrap_err();
        assert_eq!(mid_file.kind(), io::ErrorKind::NotADirectory);

        // Empty path fails with NotFound.
        let empty = drive_unit(&io, |then| {
            io.create_dir_all(std::path::Path::new(""), then).unwrap()
        })
        .unwrap_err();
        assert_eq!(empty.kind(), io::ErrorKind::NotFound);

        // Concurrent create_dir_all submissions targeting the same nested path all succeed.
        let race_target = root.0.join("race").join("x").join("y").join("z");
        let outcomes: Arc<Mutex<Vec<io::Result<()>>>> = Arc::default();
        for _ in 0..8 {
            let store = outcomes.clone();
            io.create_dir_all(
                &race_target,
                Box::new(move |res| {
                    lock_test(&store).push(res);
                    RunnableFrame::new(1, Arc::new(|| {})).into_box()
                }),
            )
            .unwrap();
        }
        let deadline = Instant::now() + Duration::from_secs(10);
        while io.pending() > 0 {
            assert!(
                Instant::now() < deadline,
                "concurrent create_dir_all stalled"
            );
            io.reap();
            io.pull(&mut drop, &mut |_| false, u64::MAX);
        }
        let results = std::mem::take(&mut *lock_test(&outcomes));
        assert_eq!(results.len(), 8);
        for res in results {
            res.unwrap();
        }
        assert!(race_target.is_dir());
        assert_eq!(io.pending(), 0);
    }
}

#[test]
fn list_enumerates_empty_mixed_multi_chunk_and_reports_errors() {
    use std::collections::HashMap;
    use std::ffi::OsString;

    for io in linux_backends() {
        let root = TempDir::new("list-dir");

        // Empty directory.
        let empty_dir = root.0.join("empty");
        std::fs::create_dir(&empty_dir).unwrap();
        let listed = drive_list(&io, &empty_dir).unwrap();
        assert!(listed.is_empty());

        // Mixed directory: files, subdirectories, symlinks (excludes `.` and `..`).
        let mixed = root.0.join("mixed");
        std::fs::create_dir(&mixed).unwrap();
        std::fs::write(mixed.join("alpha.txt"), b"hello").unwrap();
        std::fs::create_dir(mixed.join("sub")).unwrap();
        std::os::unix::fs::symlink(mixed.join("alpha.txt"), mixed.join("link_file")).unwrap();
        std::os::unix::fs::symlink(mixed.join("sub"), mixed.join("link_dir")).unwrap();

        let entries = drive_list(&io, &mixed).unwrap();
        let by_name: HashMap<OsString, DirEntryKind> =
            entries.into_iter().map(|e| (e.name, e.kind)).collect();
        assert_eq!(by_name.len(), 4);
        assert!(!by_name.contains_key(&OsString::from(".")));
        assert!(!by_name.contains_key(&OsString::from("..")));
        assert_eq!(
            by_name.get(&OsString::from("alpha.txt")),
            Some(&DirEntryKind::File)
        );
        assert_eq!(
            by_name.get(&OsString::from("sub")),
            Some(&DirEntryKind::Dir)
        );
        assert_eq!(
            by_name.get(&OsString::from("link_file")),
            Some(&DirEntryKind::Symlink)
        );
        assert_eq!(
            by_name.get(&OsString::from("link_dir")),
            Some(&DirEntryKind::Symlink)
        );

        // Large directory spanning multiple 32 KiB `getdents64` chunks:
        // 240 entries with ~185-byte names (~208 bytes per dirent64 = ~50 KiB > 32 KiB).
        let large = root.0.join("large");
        std::fs::create_dir(&large).unwrap();
        let prefix = "x".repeat(175);
        let mut expected = HashMap::new();
        for i in 0..240usize {
            let name = format!("{prefix}-{i:04}");
            if i % 10 == 0 {
                std::fs::create_dir(large.join(&name)).unwrap();
                expected.insert(OsString::from(name), DirEntryKind::Dir);
            } else {
                std::fs::write(large.join(&name), b"").unwrap();
                expected.insert(OsString::from(name), DirEntryKind::File);
            }
        }
        let large_entries = drive_list(&io, &large).unwrap();
        let got: HashMap<OsString, DirEntryKind> = large_entries
            .into_iter()
            .map(|e| (e.name, e.kind))
            .collect();
        assert_eq!(got, expected);

        // Missing path fails with NotFound.
        let missing = drive_list(&io, &root.0.join("missing")).unwrap_err();
        assert_eq!(missing.kind(), io::ErrorKind::NotFound);

        // Regular file fails with NotADirectory.
        let not_dir = drive_list(&io, &mixed.join("alpha.txt")).unwrap_err();
        assert_eq!(not_dir.kind(), io::ErrorKind::NotADirectory);

        // Empty path fails with NotFound.
        let empty = drive_list(&io, std::path::Path::new("")).unwrap_err();
        assert_eq!(empty.kind(), io::ErrorKind::NotFound);
        assert_eq!(io.pending(), 0);
    }
}

#[test]
fn uring_list_drop_mid_flight_cleans_up_without_panicking() {
    let root = TempDir::new("drop-mid-list");
    let prefix = "y".repeat(175);
    for i in 0..220usize {
        std::fs::write(root.0.join(format!("{prefix}-{i:04}")), b"").unwrap();
    }
    // Refuse `io_uring_enter` with EBUSY so the directory open stays unsubmitted in flight
    // while `AsyncIo` is dropped mid-list.
    let io = AsyncIo::open_with(
        Box::new(move |_submitter: &Submitter<'_>| Err(io::Error::from_raw_os_error(libc::EBUSY))),
        MAX_PIECE,
    )
    .unwrap();
    io.list(
        &root.0,
        Box::new(|_| unreachable!("dropped before completion")),
    )
    .unwrap();
    // Drive the ListDir stage once so `OpenDir` actually submits into the `EBUSY` ring.
    assert_eq!(io.reap(), 0);
    assert_eq!(io.pending(), 1);
    assert_eq!(io.unreaped_count(), 1);
    drop(io);
}

/// A trailing linked timeout still occupies a ring entry after the receive completes.
#[test]
fn reaping_a_linked_timeout_with_no_unreaped_operations_unblocks_the_next_timed_receive() {
    use euhedral_core::frames::Failure;
    use euhedral_core::generics::LatticeTerminal;

    #[derive(Default)]
    struct CollectReceiver {
        frames: Mutex<Vec<u64>>,
    }
    impl LatticeTerminal for CollectReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }
    impl LatticeReceiver for CollectReceiver {
        fn push(&self, frame: FrameBox) {
            if frame.header().id_hash() == 1 || frame.header().id_hash() == 2 {
                lock_test(&self.frames).push(frame.header().id_hash());
            } else {
                DefaultExecutor::new().run(frame);
            }
        }
        fn on_complete(&self) {}
        fn on_error(&self, _error: Failure) {}
    }

    let (ours, mut theirs) = std::os::unix::net::UnixStream::pair().unwrap();
    theirs.write_all(&[0x11u8; 32]).unwrap();
    let io = AsyncIo::open_with_options(AsyncIoOptions {
        ring_entries: 2,
        cq_multiplier: 2,
        cancel_reserve_divisor: 2,
        ioring_flush_entries: 2,
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    assert_eq!(io.backend(), IoBackend::IoUring);

    let rx = Arc::new(CollectReceiver::default());
    io.clone().add_downstream(rx.clone());

    // Op 1 takes 2 SQ/CQ slots (Recv + LinkTimeout) on a ring with op_limit = 2.
    io.recv_with(
        ours.as_raw_fd(),
        buf(16),
        OpOptions {
            limit: Some(Duration::from_secs(5)),
        },
        then(1),
    )
    .unwrap();

    // Demand one leaves the generation-tagged `LINK_TIMEOUT` CQE for the next poll.
    let deadline = Instant::now() + Duration::from_secs(10);
    while lock_test(&rx.frames).is_empty() {
        assert!(Instant::now() < deadline, "timed op 1 did not complete");
        io.request(1);
    }
    assert_eq!(io.unreaped_count(), 0);
    let uring = uring_of(&io);
    let ring = uring.rings[0].get().expect("ring 0");
    assert_eq!(
        uring.aux_in_kernel.load(Ordering::Acquire),
        1,
        "linked timeout CQE must still be pending after polling for one frame"
    );
    assert!(uring.has_aux_pending());

    // Op 2 also needs 2 slots, so with `in_kernel == 1` (`1 + 2 > 2`) it hits `Busy` and
    // promotes into `DirectRetry` while `unreaped_count() == 0`.
    io.recv_with(
        ours.as_raw_fd(),
        buf(16),
        OpOptions {
            limit: Some(Duration::from_secs(5)),
        },
        then(2),
    )
    .unwrap();
    assert_eq!(io.unreaped_count(), 0);

    // Polling the linked timeout advances the ring timeline and wakes `DirectRetry`.
    while lock_test(&rx.frames).len() < 2 {
        assert!(
            Instant::now() < deadline,
            "the second receive did not complete after the first linked timeout"
        );
        io.request(1);
    }
    assert_eq!(*lock_test(&rx.frames), vec![1, 2]);

    // The second receive also leaves a linked timeout for `io.reap()`.
    while ring.in_kernel.load(Ordering::Acquire) > 0 {
        assert!(
            Instant::now() < deadline,
            "io.reap() did not drain the second linked timeout CQE"
        );
        io.reap();
    }
    assert_eq!(uring.aux_in_kernel.load(Ordering::Acquire), 0);
    assert!(!uring.has_aux_pending());
    assert_eq!(io.pending(), 0);
}

#[test]
fn ktls_uring_msgbuf_and_reap_result_handle_record_types_ctrunc_missing_and_send_control() {
    use euhedral_core::frames::{Frame, FrameHeader, TypedFrame};

    use super::super::{IoFrame, TlsRecvDone};
    use crate::transport::DirectCompletion;

    struct TlsTestFrame<O: Send + 'static>(Option<O>);
    impl<O: Send + 'static> Frame for TlsTestFrame<O> {}
    impl<O: Send + 'static> IoFrame<O> for TlsTestFrame<O> {
        fn complete_io(&mut self, _header: &mut FrameHeader, outcome: O) {
            self.0 = Some(outcome);
        }
    }

    // Unconditional `TlsMsgBuf` check (works even if kernel blocks `io_uring_setup`).
    let mut msg = TlsMsgBuf::new();
    let payload = [1u8, 0u8];
    let hdr_ptr = msg.prepare_send_control(&payload, TlsRecordType::ALERT);
    // SAFETY: `hdr_ptr` points to `msg.msghdr` with `msg.cmsg` populated.
    unsafe {
        let hdr = &*hdr_ptr;
        let first = libc::CMSG_FIRSTHDR(hdr);
        assert!(!first.is_null());
        assert_eq!((*first).cmsg_level, ktls::unix::SOL_TLS);
        assert_eq!((*first).cmsg_type, ktls::unix::TLS_SET_RECORD_TYPE);
        assert_eq!(*libc::CMSG_DATA(first), TlsRecordType::ALERT.0);
    }

    // Full `Ring::ops` + `Op::reap_result` path when `io_uring_setup` is available.
    let Ok(ring) = Ring::new(0, 16) else {
        return;
    };

    let run_recv_case = |fill_cmsg: &dyn Fn(&mut TlsMsgBuf), cqe_res: i32| -> TlsRecvDone {
        let frame = TypedFrame::new(FrameHeader::new(1), TlsTestFrame::<TlsRecvDone>(None));
        let op = Op {
            kind: OpKind::RecvTls {
                fd: 7,
                msg: TlsMsgBuf::new(),
            },
            buf: IoBuf {
                bytes: vec![0xAA; 32],
                filled: 0,
            }
            .into(),
            target: OpTarget::Direct(DirectCompletion {
                then: Then::tls_recv_frame(frame),
                kind: crate::transport::DirectKind::Single,
                deadline: None,
                hash: None,
                cancel: None,
            }),
            limit: None,
        };
        let slot = ring.ops.alloc().expect("alloc RecvTls slot");
        let (user_data, generation, piece, _sqe) = ring.ops.open(slot, op, |user_data, op| {
            let sqe = op.build_sqes(user_data, MAX_PIECE);
            let OpKind::RecvTls { msg, .. } = &mut op.kind else {
                unreachable!();
            };
            fill_cmsg(msg);
            sqe
        });
        let _ = ring.ops.finish_issue(slot, generation, piece);
        let (slot, _gen, cell) = ring.ops.take_busy(user_data).expect("expected busy slot");
        let cancelled = cell.is_cancelled();
        let aborted_cancel = cell.is_aborted_cancel();
        // SAFETY: `cell` belongs exclusively to this reap until `complete`.
        let outcome =
            unsafe { cell.with_op_mut(|op| op.reap_result(cqe_res, cancelled, aborted_cancel)) };
        let done_op = ring.ops.complete(slot, cell);
        let OpTarget::Direct(direct) = done_op.target else {
            unreachable!();
        };
        crate::transport::conclude_step(done_op.buf, direct.then, false, outcome)
            .downcast::<TlsTestFrame<TlsRecvDone>>()
            .unwrap()
            .into_inner()
            .1
            .0
            .unwrap()
    };

    for ty in [
        TlsRecordType::APPLICATION_DATA,
        TlsRecordType::HANDSHAKE,
        TlsRecordType::ALERT,
    ] {
        let done = run_recv_case(
            &|msg| {
                ktls::unix::encode_tls_set_record_type(&mut msg.msghdr, &mut msg.cmsg, ty);
                // SAFETY: `CMSG_FIRSTHDR` points into `msg.cmsg`.
                unsafe {
                    let ptr = libc::CMSG_FIRSTHDR(&msg.msghdr);
                    (*ptr).cmsg_type = ktls::unix::TLS_GET_RECORD_TYPE;
                }
            },
            5,
        );
        assert_eq!(done.result.unwrap(), (5, ty));
        assert_eq!(done.buf.filled, 5);
    }

    // Clean EOF with no cmsg.
    let eof = run_recv_case(
        &|msg| {
            msg.msghdr.msg_controllen = 0;
        },
        0,
    );
    assert_eq!(eof.result.unwrap(), (0, TlsRecordType::APPLICATION_DATA));

    // Missing cmsg on non-EOF fails closed with InvalidData.
    let missing = run_recv_case(
        &|msg| {
            msg.msghdr.msg_controllen = 0;
        },
        4,
    );
    assert_eq!(
        missing.result.unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );

    // MSG_CTRUNC fails closed.
    let ctrunc = run_recv_case(
        &|msg| {
            msg.msghdr.msg_flags = libc::MSG_CTRUNC;
        },
        4,
    );
    assert!(
        ctrunc
            .result
            .unwrap_err()
            .to_string()
            .contains("MSG_CTRUNC")
    );

    // SendTlsControl success and WriteZero.
    for (cqe_res, expect_ok) in [(2, true), (0, false)] {
        let frame = TypedFrame::new(FrameHeader::new(2), TlsTestFrame::<IoDone>(None));
        let op = Op {
            kind: OpKind::SendTlsControl {
                fd: 7,
                record_type: TlsRecordType::ALERT,
                msg: TlsMsgBuf::new(),
            },
            buf: IoBuf {
                bytes: vec![1, 0],
                filled: 2,
            }
            .into(),
            target: OpTarget::Direct(DirectCompletion {
                then: Then::io_frame(frame),
                kind: crate::transport::DirectKind::Single,
                deadline: None,
                hash: None,
                cancel: None,
            }),
            limit: None,
        };
        let slot = ring.ops.alloc().expect("alloc SendTlsControl slot");
        let (user_data, generation, piece, _sqe) = ring.ops.open(slot, op, |user_data, op| {
            op.build_sqes(user_data, MAX_PIECE)
        });
        let _ = ring.ops.finish_issue(slot, generation, piece);
        let (slot, _gen, cell) = ring.ops.take_busy(user_data).expect("expected busy slot");
        let cancelled = cell.is_cancelled();
        let aborted_cancel = cell.is_aborted_cancel();
        // SAFETY: `cell` belongs exclusively to this reap until `complete`.
        let outcome =
            unsafe { cell.with_op_mut(|op| op.reap_result(cqe_res, cancelled, aborted_cancel)) };
        let done_op = ring.ops.complete(slot, cell);
        let OpTarget::Direct(direct) = done_op.target else {
            unreachable!();
        };
        let done = crate::transport::conclude_step(done_op.buf, direct.then, false, outcome)
            .downcast::<TlsTestFrame<IoDone>>()
            .unwrap()
            .into_inner()
            .1
            .0
            .unwrap();
        if expect_ok {
            assert_eq!(done.result.unwrap(), 2);
        } else {
            assert_eq!(done.result.unwrap_err().kind(), io::ErrorKind::WriteZero);
        }
    }
}
