//! `AsyncIo::read_into`: reads into memory the caller owns, through the real engine of the
//! platform (io_uring, or IoRing / a completion port on Windows).
//!
//! The files are opened by `AsyncIo::open_path` (overlapped on Windows). The tests drive the source
//! by hand, as a lattice worker's polls do, and assume nothing about the number of cores.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its records"
)]
#![cfg(all(
    feature = "async-io",
    any(target_os = "linux", target_os = "android", windows)
))]
// Fixtures write files synchronously, outside any lattice.
#![allow(clippy::disallowed_methods)]

mod common;

use std::io;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameHeader};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::run_strictly;
#[cfg(target_os = "linux")]
use euhedral_io::MAX_PIECE;
use euhedral_io::{
    AsyncIo, AsyncIoOptions, Create, IoBackend, IoDoneOwned, IoMemory, OpenSpec, OwnedFile,
    RawFile, ReadOptions,
};

/// The default piece (`DEFAULT_PIECE`): a read of more is cut.
const PIECE: usize = 256 * 1024;
const SENTINEL: u8 = 0xAA;

/// The frame a completion's continuation emits: the result itself goes to a slot the test reads,
/// since these frames have no work to do.
struct Ended;

impl Ended {
    fn frame(tag: u64) -> FrameBox {
        FrameBox::new(FrameHeader::new(tag), Self)
    }
}

impl Frame for Ended {}

/// Polls as a worker does (the frames have no work to run) until `pending()` is
/// zero; fails after 10 s.
fn drain(io: &AsyncIo) {
    let deadline = Instant::now() + Duration::from_secs(10);
    while io.pending() > 0 {
        assert!(Instant::now() < deadline, "the operations did not complete");
        io.reap();
        io.pull(&mut |frame| drop(frame), &mut |_| false, u64::MAX);
    }
}

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn content(len: usize) -> Vec<u8> {
    let mut state = 0x9E37_79B9_7F4A_7C15_u64;
    (0..len)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        })
        .collect()
}

/// A file of `bytes` in cargo's scratch directory for these tests, opened through `io`.
fn open_file(io: &AsyncIo, name: &str, bytes: &[u8]) -> (Scratch, OwnedFile) {
    let path = common::scratch::test_scratch_dir(|| PathBuf::from(env!("CARGO_TARGET_TMPDIR")))
        .join(format!("io-owned-{name}-{}", std::process::id()));
    std::fs::write(&path, bytes).unwrap();
    let scratch = Scratch(path.clone());
    let slot = Arc::new(Mutex::new(None));
    let landing = slot.clone();
    io.open_path(
        &path,
        OpenSpec {
            create: Create::Never,
            ..OpenSpec::default()
        },
        Box::new(move |file| {
            *landing.lock().unwrap() = Some(file);
            Ended::frame(1)
        }),
    )
    .unwrap();
    drain(io);
    let file = slot.lock().unwrap().take().expect("the open ended");
    (scratch, file.unwrap())
}

#[cfg(unix)]
fn raw(file: &OwnedFile) -> RawFile {
    std::os::fd::AsRawFd::as_raw_fd(file)
}

#[cfg(windows)]
fn raw(file: &OwnedFile) -> RawFile {
    std::os::windows::io::AsRawHandle::as_raw_handle(file)
}

/// Reads `memory` from `file` at `offset` and returns how it ended.
fn read_into(io: &AsyncIo, file: &OwnedFile, offset: u64, memory: Vec<u8>) -> IoDoneOwned<Vec<u8>> {
    let slot = Arc::new(Mutex::new(None));
    let landing = slot.clone();
    io.read_into(
        raw(file),
        offset,
        memory,
        Box::new(move |done| {
            *landing.lock().unwrap() = Some(done);
            Ended::frame(2)
        }),
    )
    .unwrap();
    drain(io);
    slot.lock().unwrap().take().expect("the read ended")
}

fn read_into_fills_owned_region_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let data = content(64 * 1024);
    let (_scratch, file) = open_file(&io, "fills", &data);
    let memory = vec![SENTINEL; data.len()];
    let region = memory.as_ptr();
    let done = read_into(&io, &file, 0, memory);
    assert_eq!(done.result.unwrap(), data.len());
    let buf = done.buf.unwrap();
    assert_eq!(buf, data);
    assert_eq!(
        buf.as_ptr(),
        region,
        "the bytes landed in the caller's own region"
    );
    assert_eq!(io.pending(), 0);
}

#[test]
fn read_into_fills_owned_region() {
    for open in common::engines() {
        read_into_fills_owned_region_on(open);
    }
}

fn read_into_split_pieces_preserve_offsets_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let data = content(3 * PIECE + 777);
    let (_scratch, file) = open_file(&io, "pieces", &data);
    // Larger than a piece, from the start and from an offset that is not aligned to one.
    let done = read_into(&io, &file, 0, vec![SENTINEL; data.len()]);
    assert_eq!(done.result.unwrap(), data.len());
    assert!(
        done.buf.unwrap() == data,
        "every piece landed at its own offset"
    );
    let from = 5_000;
    let done = read_into(&io, &file, from as u64, vec![SENTINEL; 2 * PIECE + 13]);
    assert_eq!(done.result.unwrap(), 2 * PIECE + 13);
    assert!(
        done.buf.unwrap() == data[from..from + 2 * PIECE + 13],
        "and so did the pieces of a read from an offset"
    );
}

#[test]
fn read_into_split_pieces_preserve_offsets() {
    for open in common::engines() {
        read_into_split_pieces_preserve_offsets_on(open);
    }
}

fn read_into_short_read_reports_count_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let data = content(1000);
    let (_scratch, file) = open_file(&io, "short", &data);
    let done = read_into(&io, &file, 400, vec![SENTINEL; 4096]);
    assert_eq!(done.result.unwrap(), 600, "the file ended after 600 bytes");
    assert_eq!(done.filled, 600);
    let buf = done.buf.unwrap();
    assert_eq!(buf.len(), 4096, "the whole region comes back");
    assert_eq!(&buf[..600], &data[400..]);
    assert!(
        buf[600..].iter().all(|&b| b == SENTINEL),
        "past the end of the file the region is untouched"
    );
}

#[test]
fn read_into_short_read_reports_count() {
    for open in common::engines() {
        read_into_short_read_reports_count_on(open);
    }
}

fn owned_buffer_returned_on_error_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let data = content(100);
    let (_scratch, file) = open_file(&io, "error", &data);
    // A read at the end of the file fails, and the region comes back unchanged.
    let done = read_into(&io, &file, 4096, vec![SENTINEL; 512]);
    assert_eq!(
        done.result.unwrap_err().kind(),
        io::ErrorKind::UnexpectedEof
    );
    assert_eq!(done.buf.unwrap(), vec![SENTINEL; 512]);
    assert_eq!(io.pending(), 0);
    // An empty region is refused at submission: nothing started, nothing pending.
    let refused = io.read_into(
        raw(&file),
        0,
        Vec::new(),
        Box::new(|_| unreachable!("nothing was started")),
    );
    let refused = refused.unwrap_err();
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert!(refused.buf.is_empty());
    assert_eq!(io.pending(), 0);
}

#[test]
fn owned_buffer_returned_on_error() {
    for open in common::engines() {
        owned_buffer_returned_on_error_on(open);
    }
}

/// Takes each frame its upstream pushes and records its tag.
#[derive(Default)]
struct Collector {
    tags: Mutex<Vec<u64>>,
}

impl euhedral_core::generics::LatticeTerminal for Collector {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl euhedral_core::generics::LatticeReceiver for Collector {
    fn push(&self, frame: FrameBox) {
        // As a worker does: the reap frame the source pushes reaps, and what it reaped comes out within the demand.
        // Only the completions' frames (small tags) are recorded.
        let id = frame.header().id_hash();
        run_strictly(frame);
        if id < 1 << 32 {
            self.tags.lock().unwrap().push(id);
        }
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: euhedral_core::frames::Failure) {}
}

/// A file handle shared with reader threads: the file outlives them, and the engine takes the raw
/// value only to submit.
#[derive(Clone, Copy)]
struct SharedFile(RawFile);

// SAFETY: the handle is a plain value; the test keeps the owning `OwnedFile` alive past every thread.
#[allow(unsafe_code)]
unsafe impl Send for SharedFile {}
// SAFETY: as above.
#[allow(unsafe_code)]
unsafe impl Sync for SharedFile {}

impl SharedFile {
    fn get(&self) -> RawFile {
        self.0
    }
}

fn a_request_only_lattice_delivers_every_completion_on(open: fn() -> Arc<AsyncIo>) {
    const THREADS: u64 = 4;
    const EACH: u64 = 125;
    let io = open();
    let data = content(4096);
    let (_scratch, file) = open_file(&io, "request-only", &data);
    let collector = Arc::new(Collector::default());
    io.clone().add_downstream(collector.clone());
    let shared = SharedFile(raw(&file));
    std::thread::scope(|scope| {
        for thread in 0..THREADS {
            let io = &io;
            scope.spawn(move || {
                for index in 0..EACH {
                    let tag = thread * EACH + index;
                    io.read_into(
                        shared.get(),
                        0,
                        vec![SENTINEL; 64],
                        Box::new(move |_done| Ended::frame(tag)),
                    )
                    .unwrap();
                }
            });
        }
        // The driver is a lattice that only requests: no pull is ever made.
        let deadline = Instant::now() + Duration::from_secs(30);
        while collector.tags.lock().unwrap().len() < (THREADS * EACH) as usize {
            assert!(
                Instant::now() < deadline,
                "the completions did not all arrive"
            );
            io.request(8);
            std::thread::yield_now();
        }
    });
    let mut tags = collector.tags.lock().unwrap().clone();
    tags.sort_unstable();
    assert_eq!(
        tags,
        (0..THREADS * EACH).collect::<Vec<_>>(),
        "each arrived once"
    );
    assert_eq!(io.pending(), 0);
}

#[test]
fn a_request_only_lattice_delivers_every_completion() {
    for open in common::engines() {
        a_request_only_lattice_delivers_every_completion_on(open);
    }
}

fn a_request_while_a_pull_holds_the_front_returns_at_once_and_is_served_after_on(
    open: fn() -> Arc<AsyncIo>,
) {
    let io = open();
    let data = content(4096);
    let (_scratch, file) = open_file(&io, "refused-request", &data);
    let collector = Arc::new(Collector::default());
    io.clone().add_downstream(collector.clone());
    let raw = raw(&file);
    for tag in 0..2u64 {
        io.read_into(
            raw,
            0,
            vec![SENTINEL; 64],
            Box::new(move |_done| Ended::frame(tag)),
        )
        .unwrap();
    }
    let inside = std::sync::Barrier::new(2);
    let release = std::sync::Barrier::new(2);
    let pulled = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        scope.spawn(|| {
            // Poll until one completion is in hand; its consumer holds the front.
            let deadline = Instant::now() + Duration::from_secs(10);
            loop {
                assert!(Instant::now() < deadline, "no read completed");
                io.reap();
                let got = io.pull(
                    &mut |frame| {
                        pulled.lock().unwrap().push(frame.header().id_hash());
                        inside.wait();
                        release.wait();
                    },
                    &mut |_| false,
                    1,
                );
                if got == 1 {
                    break;
                }
            }
        });
        inside.wait();
        io.request(5);
        assert!(
            collector.tags.lock().unwrap().is_empty(),
            "the request did not wait for the pull, and pushed nothing yet"
        );
        release.wait();
        let deadline = Instant::now() + Duration::from_secs(10);
        while collector.tags.lock().unwrap().is_empty() {
            assert!(
                Instant::now() < deadline,
                "the other completion did not arrive"
            );
            io.request(1);
            std::thread::yield_now();
        }
    });
    let mut tags = pulled.lock().unwrap().clone();
    tags.extend(collector.tags.lock().unwrap().iter().copied());
    tags.sort_unstable();
    assert_eq!(tags, [0, 1], "each completion went to exactly one of them");
    assert_eq!(io.pending(), 0);
}

#[test]
fn a_request_while_a_pull_holds_the_front_returns_at_once_and_is_served_after() {
    for open in common::engines() {
        a_request_while_a_pull_holds_the_front_returns_at_once_and_is_served_after_on(open);
    }
}

/// Memory aligned to 4096 bytes, as a direct read needs.
#[cfg(target_os = "linux")]
struct Aligned {
    ptr: *mut u8,
    len: usize,
}

#[cfg(target_os = "linux")]
impl Aligned {
    fn new(len: usize) -> Self {
        let layout = std::alloc::Layout::from_size_align(len, 4096).unwrap();
        // SAFETY: `layout` has a non-zero size.
        let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
        assert!(!ptr.is_null());
        Self { ptr, len }
    }

    fn bytes(&self) -> &[u8] {
        // SAFETY: `ptr` addresses `len` initialised bytes that `self` owns.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

#[cfg(target_os = "linux")]
impl Drop for Aligned {
    fn drop(&mut self) {
        let layout = std::alloc::Layout::from_size_align(self.len, 4096).unwrap();
        // SAFETY: allocated in `new` with this layout.
        unsafe { std::alloc::dealloc(self.ptr, layout) };
    }
}

// SAFETY: the block is owned by the value, stays where it is when the value moves, and `len` bytes
// of it are valid for reads and writes.
#[cfg(target_os = "linux")]
unsafe impl Send for Aligned {}

// SAFETY: as above.
#[cfg(target_os = "linux")]
unsafe impl IoMemory for Aligned {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        self.ptr
    }

    fn len(&self) -> usize {
        self.len
    }
}

/// A read of a file opened for direct I/O, with the largest piece, lands every byte at its place
/// (a read of this size is 16 default pieces; here it is one).
#[cfg(target_os = "linux")]
#[test]
fn a_direct_read_with_the_largest_piece_lands_every_byte() {
    let io = common::open_default();
    let data = content(4 << 20);
    let path = common::scratch::test_scratch_dir(|| PathBuf::from(env!("CARGO_TARGET_TMPDIR")))
        .join(format!("io-owned-direct-{}", std::process::id()));
    std::fs::write(&path, &data).unwrap();
    let _scratch = Scratch(path.clone());
    let slot = Arc::new(Mutex::new(None));
    let landing = slot.clone();
    io.open_file(
        &path,
        libc::O_RDONLY | libc::O_DIRECT,
        0,
        Box::new(move |file| {
            *landing.lock().unwrap() = Some(file);
            Ended::frame(1)
        }),
    )
    .unwrap();
    drain(&io);
    let file = match slot.lock().unwrap().take().expect("the open ended") {
        Ok(file) => file,
        Err(error) if error.raw_os_error() == Some(libc::EINVAL) => {
            eprintln!("skipped: this file system does not take direct I/O");
            return;
        }
        Err(error) => panic!("the open failed: {error}"),
    };
    let slot = Arc::new(Mutex::new(None));
    let landing = slot.clone();
    io.read_into_with(
        raw(&file),
        0,
        Aligned::new(data.len()),
        ReadOptions::with_piece(MAX_PIECE),
        Box::new(move |done| {
            *landing.lock().unwrap() = Some(done);
            Ended::frame(2)
        }),
    )
    .unwrap();
    drain(&io);
    let done = slot.lock().unwrap().take().expect("the read ended");
    assert_eq!(done.result.unwrap(), data.len());
    assert!(done.buf.unwrap().bytes() == data, "every byte landed");
}

#[test]
fn backend_is_queryable_portably() {
    let io = AsyncIo::open().unwrap();
    let backend = io.backend();
    assert!(matches!(
        backend,
        IoBackend::IoUring | IoBackend::Positional | IoBackend::Iocp | IoBackend::IoRing
    ));
    assert_eq!(IoBackend::from_u8(backend.as_u8()), Some(backend));
    assert_eq!(u8::from(backend), backend.as_u8());
    assert!(!backend.to_string().is_empty());
}

/// Opens a scratch file with `spec` through `io`, returning its scratch guard, path, and handle.
fn open_file_with(
    io: &AsyncIo,
    name: &str,
    bytes: &[u8],
    spec: OpenSpec,
) -> (Scratch, PathBuf, OwnedFile) {
    let path = common::scratch::test_scratch_dir(|| PathBuf::from(env!("CARGO_TARGET_TMPDIR")))
        .join(format!(
            "io-owned-{name}-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
    std::fs::write(&path, bytes).unwrap();
    let scratch = Scratch(path.clone());
    let slot = Arc::new(Mutex::new(None));
    let landing = slot.clone();
    io.open_path(
        &path,
        spec,
        Box::new(move |file| {
            *landing.lock().unwrap() = Some(file);
            Ended::frame(1)
        }),
    )
    .unwrap();
    drain(io);
    let file = slot.lock().unwrap().take().expect("the open ended");
    (scratch, path, file.unwrap())
}

/// Custom `IoMemory` implementation with a drop counter to verify ownership and drop semantics.
struct TrackedMemory {
    bytes: Vec<u8>,
    drops: Arc<AtomicUsize>,
}

impl TrackedMemory {
    fn new(bytes: Vec<u8>) -> (Self, Arc<AtomicUsize>) {
        let drops = Arc::new(AtomicUsize::new(0));
        (
            Self {
                bytes,
                drops: drops.clone(),
            },
            drops,
        )
    }
}

impl Drop for TrackedMemory {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::AcqRel);
    }
}

// SAFETY: `bytes` is a `Vec<u8>`, whose heap allocation stays at the same address when the value
// moves and holds `len` initialized bytes exclusively owned by this value.
unsafe impl IoMemory for TrackedMemory {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        self.bytes.as_mut_ptr()
    }

    fn len(&self) -> usize {
        self.bytes.len()
    }
}

fn write_from<B: IoMemory>(io: &AsyncIo, file: RawFile, offset: u64, memory: B) -> IoDoneOwned<B> {
    let slot = Arc::new(Mutex::new(None));
    let landing = slot.clone();
    io.write_from(
        file,
        offset,
        memory,
        Box::new(move |done| {
            *landing.lock().unwrap() = Some(done);
            Ended::frame(2)
        }),
    )
    .unwrap();
    drain(io);
    slot.lock().unwrap().take().expect("the write ended")
}

fn write_from_vec_and_custom_memory_at_zero_and_nonzero_offset_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let rw = OpenSpec {
        read: true,
        write: true,
        create: Create::Never,
        ..OpenSpec::default()
    };

    // 1. `Vec<u8>` at offset 0.
    let (_scratch0, path0, file0) = open_file_with(&io, "write-vec-zero", &[], rw);
    let data0 = content(64 * 1024 + 19);
    let memory0 = data0.clone();
    let ptr0 = memory0.as_ptr();
    let done0 = write_from(&io, raw(&file0), 0, memory0);
    assert_eq!(done0.result.unwrap(), data0.len());
    assert_eq!(done0.filled, data0.len());
    let returned0 = done0.buf.expect("memory back");
    assert_eq!(returned0, data0);
    assert_eq!(
        returned0.as_ptr(),
        ptr0,
        "the caller's own allocation came back without a copy"
    );
    drop(file0);
    assert_eq!(std::fs::read(&path0).unwrap(), data0);

    // 2. Custom `TrackedMemory` at non-zero offset with drop counter.
    let prefix = vec![SENTINEL; 128];
    let (_scratch1, path1, file1) = open_file_with(&io, "write-custom-offset", &prefix, rw);
    let data1 = content(16 * 1024 + 73);
    let (memory1, drops1) = TrackedMemory::new(data1.clone());
    let ptr1 = memory1.bytes.as_ptr();
    let done1 = write_from(&io, raw(&file1), prefix.len() as u64, memory1);
    assert_eq!(done1.result.unwrap(), data1.len());
    assert_eq!(done1.filled, data1.len());
    assert_eq!(drops1.load(Ordering::Acquire), 0);
    let returned1 = done1.buf.expect("memory back");
    assert_eq!(returned1.bytes.as_ptr(), ptr1);
    assert_eq!(returned1.bytes, data1);
    drop(returned1);
    assert_eq!(drops1.load(Ordering::Acquire), 1);
    drop(file1);
    let on_disk = std::fs::read(&path1).unwrap();
    assert_eq!(&on_disk[..prefix.len()], &prefix[..]);
    assert_eq!(&on_disk[prefix.len()..], &data1[..]);
    assert_eq!(io.pending(), 0);
}

#[test]
fn write_from_vec_and_custom_memory_at_zero_and_nonzero_offset() {
    for open in common::engines() {
        write_from_vec_and_custom_memory_at_zero_and_nonzero_offset_on(open);
    }
}

fn read_into_offset_overflow_refused_and_boundary_accepted_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let data = content(64);
    let (_scratch, file) = open_file(&io, "offset-overflow", &data);

    for (offset, len) in [(u64::MAX - 10, 32usize), (u64::MAX, 1usize)] {
        let refused = io
            .read_into(
                raw(&file),
                offset,
                vec![SENTINEL; len],
                Box::new(|_| unreachable!("overflowing read_into must not start")),
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        let msg = refused.error.to_string();
        assert!(msg.contains(&offset.to_string()), "msg={msg}");
        assert!(msg.contains(&len.to_string()), "msg={msg}");
        assert_eq!(refused.buf, vec![SENTINEL; len]);
        assert_eq!(io.pending(), 0);

        let refused = io
            .read_into_with(
                raw(&file),
                offset,
                vec![SENTINEL; len],
                ReadOptions::with_piece(16),
                Box::new(|_| unreachable!("overflowing read_into_with must not start")),
            )
            .unwrap_err();
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        let msg = refused.error.to_string();
        assert!(msg.contains(&offset.to_string()), "msg={msg}");
        assert!(msg.contains(&len.to_string()), "msg={msg}");
        assert_eq!(refused.buf, vec![SENTINEL; len]);
        assert_eq!(io.pending(), 0);
    }

    // Exact boundary `offset + len == u64::MAX` is not refused at entry for overflow.
    let boundary = u64::MAX - 32;
    let slot = Arc::new(Mutex::new(None));
    let landing = slot.clone();
    io.read_into(
        raw(&file),
        boundary,
        vec![SENTINEL; 32],
        Box::new(move |done| {
            *landing.lock().unwrap() = Some(done);
            Ended::frame(3)
        }),
    )
    .expect("exact u64::MAX boundary must not be refused at entry");
    drain(&io);
    let done = slot.lock().unwrap().take().expect("the read ended");
    assert!(done.result.is_err());
    assert_eq!(done.buf.unwrap(), vec![SENTINEL; 32]);
    assert_eq!(io.pending(), 0);
}

#[test]
fn read_into_offset_overflow_refused_and_boundary_accepted() {
    for open in common::engines() {
        read_into_offset_overflow_refused_and_boundary_accepted_on(open);
    }
}

fn write_from_multi_piece_preserves_offsets_with_small_write_piece_on(positional_io: bool) {
    let small_piece = 4096;
    let io = AsyncIo::open_with_options(AsyncIoOptions {
        positional_io,
        write_piece: small_piece,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    let rw = OpenSpec {
        read: true,
        write: true,
        create: Create::Never,
        ..OpenSpec::default()
    };
    let (_scratch, path, file) = open_file_with(&io, "write-multi-piece", &[SENTINEL; 5000], rw);

    // Multi-piece write from offset 0.
    let data0 = content(3 * small_piece + 777);
    let done0 = write_from(&io, raw(&file), 0, data0.clone());
    assert_eq!(done0.result.unwrap(), data0.len());
    assert_eq!(done0.filled, data0.len());
    assert_eq!(done0.buf.unwrap(), data0);

    // Multi-piece write from a non-zero, unaligned offset.
    let offset = 5000usize;
    let data1 = content(2 * small_piece + 13);
    let (mem1, drops1) = TrackedMemory::new(data1.clone());
    let done1 = write_from(&io, raw(&file), offset as u64, mem1);
    assert_eq!(done1.result.unwrap(), data1.len());
    assert_eq!(done1.filled, data1.len());
    assert_eq!(drops1.load(Ordering::Acquire), 0);
    let returned1 = done1.buf.unwrap();
    assert_eq!(returned1.bytes, data1);
    drop(returned1);
    assert_eq!(drops1.load(Ordering::Acquire), 1);

    drop(file);
    let mut expected = data0;
    if expected.len() < offset + data1.len() {
        expected.resize(offset + data1.len(), 0);
    }
    expected[offset..offset + data1.len()].copy_from_slice(&data1);
    assert_eq!(std::fs::read(&path).unwrap(), expected);
    assert_eq!(io.pending(), 0);
}

#[test]
fn write_from_multi_piece_preserves_offsets_with_small_write_piece() {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    let modes = [false, true];
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    let modes = [false];
    for positional_io in modes {
        write_from_multi_piece_preserves_offsets_with_small_write_piece_on(positional_io);
    }
}

fn write_from_refusals_return_memory_and_continuation_untouched_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let rw = OpenSpec {
        read: true,
        write: true,
        create: Create::Never,
        ..OpenSpec::default()
    };
    let (_scratch, _path, file) = open_file_with(&io, "write-refusal", &[0; 16], rw);

    // 1. Empty `IoMemory` is refused at entry with `buf` and `then` untouched and uncalled.
    let (empty_mem, empty_drops) = TrackedMemory::new(Vec::new());
    let called = Arc::new(AtomicBool::new(false));
    let called_in = called.clone();
    let refused = io
        .write_from(
            raw(&file),
            0,
            empty_mem,
            Box::new(move |_| {
                called_in.store(true, Ordering::Release);
                Ended::frame(10)
            }),
        )
        .unwrap_err();
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert!(!called.load(Ordering::Acquire));
    assert_eq!(empty_drops.load(Ordering::Acquire), 0);
    assert!(refused.buf.bytes.is_empty());
    drop(refused);
    assert_eq!(empty_drops.load(Ordering::Acquire), 1);
    assert_eq!(io.pending(), 0);

    // 2. Overflowing `offset + buf.len()` is refused at entry with `buf` and `then` untouched.
    let (ovf_mem, ovf_drops) = TrackedMemory::new(vec![0x11; 32]);
    let ovf_ptr = ovf_mem.bytes.as_ptr();
    let ovf_called = Arc::new(AtomicBool::new(false));
    let ovf_called_in = ovf_called.clone();
    let refused = io
        .write_from(
            raw(&file),
            u64::MAX - 10,
            ovf_mem,
            Box::new(move |_| {
                ovf_called_in.store(true, Ordering::Release);
                Ended::frame(12)
            }),
        )
        .unwrap_err();
    assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
    assert!(!ovf_called.load(Ordering::Acquire));
    assert_eq!(ovf_drops.load(Ordering::Acquire), 0);
    assert_eq!(refused.buf.bytes.as_ptr(), ovf_ptr);
    assert_eq!(refused.buf.bytes, vec![0x11; 32]);
    drop(refused);
    assert_eq!(ovf_drops.load(Ordering::Acquire), 1);
    assert_eq!(io.pending(), 0);

    // 3. Submitting to a completed `AsyncIo` returns `buf` and `then` untouched and uncalled.
    io.complete();
    let (mem, drops) = TrackedMemory::new(vec![0x42; 64]);
    let ptr = mem.bytes.as_ptr();
    let called2 = Arc::new(AtomicBool::new(false));
    let called2_in = called2.clone();
    let refused = io
        .write_from(
            raw(&file),
            0,
            mem,
            Box::new(move |_| {
                called2_in.store(true, Ordering::Release);
                Ended::frame(11)
            }),
        )
        .unwrap_err();
    assert_eq!(refused.error.kind(), io::ErrorKind::Other);
    assert!(!called2.load(Ordering::Acquire));
    assert_eq!(drops.load(Ordering::Acquire), 0);
    assert_eq!(refused.buf.bytes.as_ptr(), ptr);
    assert_eq!(refused.buf.bytes, vec![0x42; 64]);
    drop(refused);
    assert_eq!(drops.load(Ordering::Acquire), 1);
    assert_eq!(io.pending(), 0);
}

#[test]
fn write_from_refusals_return_memory_and_continuation_untouched() {
    for open in common::engines() {
        write_from_refusals_return_memory_and_continuation_untouched_on(open);
    }
}

fn write_from_error_returns_memory_intact_on(open: fn() -> Arc<AsyncIo>) {
    let io = open();
    let ro = OpenSpec {
        read: true,
        write: false,
        create: Create::Never,
        ..OpenSpec::default()
    };
    let (_scratch, _path, file) = open_file_with(&io, "write-ro-err", &[0; 32], ro);
    let payload = vec![0x7E; 64];
    let (mem, drops) = TrackedMemory::new(payload.clone());
    let done = write_from(&io, raw(&file), 0, mem);
    assert!(
        done.result.is_err(),
        "writing to a read-only handle must fail"
    );
    assert_eq!(done.filled, 0);
    assert_eq!(drops.load(Ordering::Acquire), 0);
    let returned = done.buf.expect("memory back on error");
    assert_eq!(returned.bytes, payload);
    drop(returned);
    assert_eq!(drops.load(Ordering::Acquire), 1);

    #[cfg(unix)]
    {
        let (bad_mem, bad_drops) = TrackedMemory::new(payload.clone());
        let done = write_from(&io, -1, 0, bad_mem);
        assert_eq!(
            done.result.unwrap_err().raw_os_error(),
            Some(libc::EBADF),
            "invalid fd fails with EBADF"
        );
        assert_eq!(done.filled, 0);
        assert_eq!(bad_drops.load(Ordering::Acquire), 0);
        let returned = done.buf.expect("memory back on EBADF");
        assert_eq!(returned.bytes, payload);
        drop(returned);
        assert_eq!(bad_drops.load(Ordering::Acquire), 1);
    }
    assert_eq!(io.pending(), 0);
}

#[test]
fn write_from_error_returns_memory_intact() {
    for open in common::engines() {
        write_from_error_returns_memory_intact_on(open);
    }
}

/// A receiver that keeps what the source pushes, to be run by the test as a worker would.
#[derive(Default)]
struct Keep {
    frames: Mutex<Vec<FrameBox>>,
}

impl Keep {
    /// Runs every frame kept and returns each one's id hash, routing hash and whether it is ordered, as it was pushed.
    fn run_noting(&self) -> Vec<(u64, u64, bool)> {
        let frames = std::mem::take(&mut *self.frames.lock().unwrap());
        let mut pushed = Vec::with_capacity(frames.len());
        for frame in frames {
            let header = frame.header();
            pushed.push((header.id_hash(), header.routing_hash(), header.is_ordered()));
            run_strictly(frame);
        }
        pushed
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

/// The key frames a source pushes for `PUSHES` reads, each read followed by one request, a run of what the request
/// pushed and a drain of the read.
fn key_frames_pushed_by_requests<const PUSHES: usize>(
    io: &Arc<AsyncIo>,
    file: &OwnedFile,
) -> Vec<(u64, u64, bool)> {
    let keep = Arc::new(Keep::default());
    io.clone().add_downstream(keep.clone());
    let mut pushed = Vec::with_capacity(PUSHES);
    for _ in 0..PUSHES {
        // A new submission is something new for the key to look at, and nothing reaps it before the key does.
        io.read_into(
            raw(file),
            0,
            vec![SENTINEL; 16],
            Box::new(|_| Ended::frame(2)),
        )
        .unwrap();
        io.request(1);
        let frames = keep.run_noting();
        assert_eq!(frames.len(), 1, "a request pushes the key and nothing else");
        pushed.extend(frames);
        drain(io);
        // The read's own frame went to the receiver: run it, so the next request pushes the key alone.
        keep.run_noting();
    }
    pushed
}

fn two_sources_spread_their_key_frames_on(open: fn() -> Arc<AsyncIo>) {
    const PUSHES: usize = 8;
    let (a, b) = (open(), open());
    let (_scratch_a, file_a) = open_file(&a, "spread-a", &content(64));
    let (_scratch_b, file_b) = open_file(&b, "spread-b", &content(64));
    let from_a = key_frames_pushed_by_requests::<PUSHES>(&a, &file_a);
    let from_b = key_frames_pushed_by_requests::<PUSHES>(&b, &file_b);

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
