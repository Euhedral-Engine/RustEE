//! Asynchronous I/O whose completions are frames.
//!
//! [`AsyncIo`] is the one entry point, and this file is its portable half: the public API, the
//! buffer and continuation types, and the `LatticeSource` behaviour (`pending`, demand, the
//! downstream, `complete`, and the frames a pull's `stop` holds back). The platform's engine only
//! submits an operation and reports its end:
//!
//! | Platform | Engine | Module |
//! |---|---|---|
//! | Linux, Android | io_uring | `uring` |
//! | Linux, Android, where the system refuses io_uring | positional calls (`pread`, `pwrite`, ...) run on a worker | `positional` |
//! | Windows | IoRing for file reads and writes where the OS has a kernel ring, I/O completion ports for everything else | `win` |
//!
//! The feature `async-io` (default) builds the crate's contents; without it, or on a platform with no
//! engine (macOS yet), the crate is empty.
//!
//! Unsafe code lives here and in the engines, nowhere else in the crate: the handle conversions, and
//! the [`IoMemory`] contract that lets an operation read into or write from memory the caller owns
//! (`// SAFETY:` on every block).
#![allow(unsafe_code)]
#![cfg_attr(
    test,
    allow(
        clippy::disallowed_types,
        clippy::disallowed_methods,
        reason = "test fixtures lock their records and run peer threads"
    )
)]
#![cfg(all(
    feature = "async-io",
    any(target_os = "linux", target_os = "android", windows)
))]

use std::any::Any;
use std::cell::Cell;
use std::error::Error;
use std::ffi::OsString;
use std::fmt;
use std::io;
use std::mem::forget;
use std::net::SocketAddr;
use std::num::NonZeroUsize;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::Arc;
#[cfg(windows)]
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering, fence};
#[cfg(windows)]
use std::sync::{OnceLock, Weak};
use std::time::Duration;

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameHeader, TypedFrame};
use euhedral_core::generics::{AlreadyAttached, KeyPacing, LatticeReceiver, LatticeSource};
#[cfg(windows)]
use euhedral_core::generics::{DownstreamSlot, SourceCell};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_data_structures::pool::MAX_CAPACITY as MAX_POOL_CAPACITY;
use euhedral_data_structures::queues::queue_utils::MAX_SIZE as MAX_QUEUE_SIZE;
#[cfg(windows)]
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::HotScope;
use euhedral_graph::{Clock, GraphError};
#[cfg(windows)]
use euhedral_graph::{GraphRuntime, LanePool, RetryCounts, StageGraph, StageGraphSpec, Timeline};

/// What turns a completed operation's result into the frame that continues the work.
pub type Continuation<T> = Box<dyn FnOnce(T) -> FrameBox + Send>;

/// A reusable frame that receives an [`AsyncIo`] operation's outcome directly on reap without
/// allocating a boxed closure.
pub trait IoFrame<Outcome>: Frame {
    /// Stores `outcome` into `self` inside [`AsyncIo::reap`] right before `AsyncIo` queues this
    /// frame for hand-out. Must be O(1), non-blocking, and non-panicking.
    fn complete_io(&mut self, header: &mut FrameHeader, outcome: Outcome);
}

mod ktls;
#[cfg(any(target_os = "linux", target_os = "android"))]
mod linux;
#[cfg(any(target_os = "linux", target_os = "android"))]
mod positional;
#[deny(unsafe_code)]
mod stages;
#[deny(unsafe_code)]
mod transport;
mod udp;
#[cfg(any(target_os = "linux", target_os = "android"))]
mod uring;
mod vectored;
#[cfg(any(target_os = "linux", target_os = "android"))]
use linux::Platform;
#[cfg(test)]
#[path = "../tests/common/scratch.rs"]
mod test_scratch;
// Windows runs the engine; every other platform compiles it for its simulated tests.
#[cfg(any(windows, test))]
mod win;

pub use ktls::{AsTxSock, KtlsCipherInfo, KtlsProbe, KtlsSock, TlsRecordType, TlsRecvDone};
pub use udp::{
    EcnCodepoint, UdpCapabilities, UdpGsoRejected, UdpRecvDone, UdpRecvMeta, UdpSendDone,
    UdpSendMeta, UdpSocketOptions,
};
pub(crate) use vectored::VectoredCursor;
pub use vectored::{
    INLINE_IO_SLICES, IoDoneVectored, MAX_IO_SLICES, OwnedSlice, VectoredBuf, VectoredBufIter,
};

/// The platform's file handle, borrowed: what `AsyncIo` reads, writes and renames through.
#[cfg(unix)]
pub type RawFile = std::os::fd::RawFd;
/// The platform's socket handle, borrowed.
#[cfg(unix)]
pub type RawSock = std::os::fd::RawFd;
/// The platform's file handle, owned: what [`AsyncIo::open_path`] returns.
#[cfg(unix)]
pub type OwnedFile = std::os::fd::OwnedFd;
/// The platform's socket handle, owned: what [`AsyncIo::accept`] returns.
#[cfg(unix)]
pub type OwnedSock = std::os::fd::OwnedFd;
/// The platform's file handle, borrowed: what `AsyncIo` reads, writes and renames through.
#[cfg(windows)]
pub type RawFile = std::os::windows::io::RawHandle;
/// The platform's socket handle, borrowed.
#[cfg(windows)]
pub type RawSock = std::os::windows::io::RawSocket;
/// The platform's file handle, owned: what [`AsyncIo::open_path`] returns.
#[cfg(windows)]
pub type OwnedFile = std::os::windows::io::OwnedHandle;
/// The platform's socket handle, owned: what [`AsyncIo::accept`] returns.
#[cfg(windows)]
pub type OwnedSock = std::os::windows::io::OwnedSocket;

/// A buffer whose ownership passes to the kernel for the operation and comes back in its
/// [`IoDone`].
#[derive(Debug, Default)]
pub struct IoBuf {
    pub bytes: Vec<u8>,
    /// For reads and receives: how many bytes arrived (`bytes[..filled]`). For writes and sends:
    /// how many to send from the start. On Windows a read or receive that fails with a warning
    /// status (`ERROR_MORE_DATA` of a message-mode pipe, `WSAEMSGSIZE` of a datagram that did not
    /// fit) still moved bytes: the result is that error, and `filled` says how many arrived.
    pub filled: usize,
}

/// A finished operation: its buffer back, and the bytes moved or the error.
#[derive(Debug)]
pub struct IoDone {
    pub buf: IoBuf,
    pub result: io::Result<usize>,
}

/// What continues an operation once it ended.
pub type IoThen = Continuation<IoDone>;

/// The kind of a directory entry returned by [`AsyncIo::list`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DirEntryKind {
    File,
    Dir,
    Symlink,
    Other,
}

/// One entry in a directory listed by [`AsyncIo::list`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirEntry {
    pub name: OsString,
    pub kind: DirEntryKind,
}

/// Why an [`AsyncIo`] submission was refused without starting anything, handing the caller's
/// continuation (and buffer, for operations that take one) back uncalled.
///
/// Implements [`From<Refused<T, B>>`] for [`io::Error`], returning [`error`](Self::error) and
/// dropping the continuation and buffer, so `?` into an [`io::Result`] works at call sites that do
/// not need them back.
pub struct Refused<T, B = ()> {
    /// Why the submission was refused.
    pub error: io::Error,
    /// The continuation passed to the refused submission, uncalled.
    pub then: T,
    /// The buffer passed to the refused submission, or `()` for operations that take none.
    pub buf: B,
}

impl<T, B> Refused<T, B> {
    /// Why the submission was refused.
    pub fn error(&self) -> &io::Error {
        &self.error
    }

    /// Drops the returned continuation and buffer and returns only the [`io::Error`].
    pub fn into_error(self) -> io::Error {
        self.error
    }

    /// Unpacks the error, continuation, and buffer.
    pub fn into_parts(self) -> (io::Error, T, B) {
        (self.error, self.then, self.buf)
    }
}

impl<T, B> fmt::Debug for Refused<T, B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Refused")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}

impl<T, B> fmt::Display for Refused<T, B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}

impl<T, B> Error for Refused<T, B> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        Some(&self.error)
    }
}

impl<T, B> From<Refused<T, B>> for io::Error {
    fn from(refused: Refused<T, B>) -> Self {
        refused.error
    }
}

/// Names one operation in flight, for [`AsyncIo::cancel`]. Small, copyable, and valid only for the
/// operation that returned it, on the [`AsyncIo`] that returned it: once that operation ended,
/// cancelling the id does nothing, even after the engine reused the operation's slot for a later
/// one, and the id of another `AsyncIo` is never found.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OpId {
    engine: u64,
    lane: u32,
    token: u64,
}

impl OpId {
    pub(crate) fn new(engine: u64, lane: u32, token: u64) -> Self {
        Self {
            engine,
            lane,
            token,
        }
    }

    pub(crate) fn engine(self) -> u64 {
        self.engine
    }

    #[cfg_attr(
        windows,
        allow(dead_code, reason = "the Windows engine has one table and no lanes")
    )]
    pub(crate) fn lane(self) -> u32 {
        self.lane
    }

    pub(crate) fn token(self) -> u64 {
        self.token
    }
}

/// How a socket operation of [`AsyncIo`] is bounded: see [`AsyncIo::recv_with`], `send_with`,
/// `accept_with` and `connect_with`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OpOptions {
    /// The longest the operation may stay in flight, from the call that submitted it, the whole
    /// operation (every piece of a send) included. An operation still in flight when it passes
    /// ends with an error of kind [`io::ErrorKind::TimedOut`] carrying a [`LimitPassed`], and the
    /// socket stays usable. This holds for an operation that still waits for room in the engine's
    /// queues too: it ends at the limit without having started. `None` is no limit.
    pub limit: Option<Duration>,
}

/// How one read of [`AsyncIo::read_with`] or [`AsyncIo::read_into_with`] differs from the
/// `AsyncIo`'s defaults.
/// Build it with [`ReadOptions::with_piece`] or from `ReadOptions::default()`: it may gain fields.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct ReadOptions {
    /// The most bytes one piece of this read moves, in place of
    /// [`AsyncIoOptions::read_piece`]: `None` keeps that. Refused (the submission returns an
    /// error naming the value) if it is 0 or above [`MAX_PIECE`]. A read of a file opened for
    /// direct I/O must keep it a multiple of the device's logical block size (4096 is safe), as
    /// the kernel requires of every piece.
    pub piece: Option<usize>,
}

impl ReadOptions {
    /// Options with the piece of a read set to `piece` bytes.
    pub fn with_piece(piece: usize) -> Self {
        Self {
            piece: Some(piece),
            ..Self::default()
        }
    }
}

/// The error of an operation that [`AsyncIo::cancel`] ended before it finished: kind
/// [`io::ErrorKind::Other`] (not `Interrupted`, which means "retry"), carrying this value. Test for
/// it with [`Cancelled::is`]: it is none of the other ways an operation ends early, a passed limit
/// ([`LimitPassed`]) or an error of the operating system (which has an OS code).
///
/// A send that ended this way may have sent part of its bytes ([`moved`](Self::moved)); a stream on
/// which a send ended early is no longer at a position the caller knows, and is best closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cancelled {
    /// Bytes the operation moved before it ended.
    pub moved: usize,
}

impl Cancelled {
    /// Whether `error` is the error of a cancelled operation.
    pub fn is(error: &io::Error) -> bool {
        Self::moved_of(error).is_some()
    }

    /// The bytes a cancelled operation moved before it ended, or `None` if `error` is not the
    /// error of a cancelled operation.
    pub fn moved_of(error: &io::Error) -> Option<usize> {
        error
            .get_ref()
            .and_then(|inner| inner.downcast_ref::<Self>())
            .map(|cancelled| cancelled.moved)
    }

    pub(crate) fn error(moved: usize) -> io::Error {
        io::Error::other(Self { moved })
    }
}

impl fmt::Display for Cancelled {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the operation was cancelled")
    }
}

impl std::error::Error for Cancelled {}

/// The error of an operation whose limit passed: kind [`io::ErrorKind::TimedOut`], carrying this
/// value, so that it is told from an `ETIMEDOUT` of the operating system (which has an OS code and
/// no payload) with [`LimitPassed::is`]. As for [`Cancelled`], a send that ended this way may have
/// sent part of its bytes ([`moved`](Self::moved)).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitPassed {
    /// Bytes the operation moved before it ended.
    pub moved: usize,
}

impl LimitPassed {
    /// Whether `error` is the error of an operation whose limit passed.
    pub fn is(error: &io::Error) -> bool {
        Self::moved_of(error).is_some()
    }

    /// The bytes an operation moved before its limit passed, or `None` if `error` is not that
    /// error.
    pub fn moved_of(error: &io::Error) -> Option<usize> {
        error
            .get_ref()
            .and_then(|inner| inner.downcast_ref::<Self>())
            .map(|passed| passed.moved)
    }

    pub(crate) fn error(moved: usize) -> io::Error {
        io::Error::new(io::ErrorKind::TimedOut, Self { moved })
    }
}

impl fmt::Display for LimitPassed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the operation did not finish within its limit")
    }
}

impl std::error::Error for LimitPassed {}

/// Memory the caller owns, that [`AsyncIo::read_into`] reads into or [`AsyncIo::write_from`] writes
/// from: a pinned host arena, a mapped region, or any block the kernel may fill or read from. The
/// operation owns the value until it ends, and its continuation gets it back in an [`IoDoneOwned`].
///
/// # Safety
///
/// The engine hands the region to the kernel, which writes it (for `read_into`) or reads it (for
/// `write_from`) while the operation runs, at times the program cannot observe. So the implementor
/// promises, for the whole time from the call of [`as_mut_ptr`](Self::as_mut_ptr) until the value
/// is dropped or handed back in [`IoDoneOwned::buf`]:
///
/// - the pointer addresses [`len`](Self::len) bytes that are allocated, **initialized**, valid for
///   reads and writes, and not freed, remapped or reused;
/// - **moving the value does not move the region, and does not assert unique ownership of it**
///   (the pointer stays valid after the value moved into the operation): a value that owns its
///   memory through a heap block or a mapping behind a raw pointer, such as `Vec<u8>`, qualifies;
///   a value that holds the bytes inline does not, and neither does one whose move is a unique
///   retag of the region, such as `Box<[u8]>` (under Stacked Borrows a move of a `Box` invalidates
///   the raw pointers derived from it), unless the region is reached through a raw-pointer wrapper;
/// - the region is exclusively the operation's: nothing else, in this process or another, reads or
///   writes it (so a region of a shared arena must be one no other value refers to), and the value
///   itself touches it only through the pointer;
/// - `len` returns the same value on every call.
///
/// The engine calls `as_mut_ptr` and `len` once, when the operation is submitted, and promises that
/// the value is dropped or returned only after the kernel can no longer touch the region. When it
/// cannot tell (a ring that broke), it **leaks** the value instead: the value is never dropped, the
/// continuation still runs, and its [`IoDoneOwned::buf`] is `None`.
pub unsafe trait IoMemory: Send + 'static {
    /// The start of the region.
    fn as_mut_ptr(&mut self) -> *mut u8;

    /// The region's length in bytes.
    fn len(&self) -> usize;

    /// Whether the region has no bytes (a read into or write from an empty region is refused).
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

// SAFETY: a `Vec`'s elements live in one heap block that stays where it is when the `Vec` moves;
// `len` initialized bytes are valid for reads and writes; the `Vec` owns the block exclusively.
unsafe impl IoMemory for Vec<u8> {
    fn as_mut_ptr(&mut self) -> *mut u8 {
        Vec::as_mut_ptr(self)
    }

    fn len(&self) -> usize {
        Vec::len(self)
    }
}

/// A finished operation on caller-owned memory ([`AsyncIo::read_into`] or [`AsyncIo::write_from`]):
/// the memory back, and the bytes moved or the error.
#[derive(Debug)]
pub struct IoDoneOwned<B> {
    /// The memory, whether the operation succeeded or failed. `None` only when the engine could not
    /// tell that the kernel was done with it (a ring that broke) and leaked it instead: it is never
    /// dropped, and `result` is then the ring's failure.
    pub buf: Option<B>,
    pub result: io::Result<usize>,
    /// How many bytes at the start of the region moved: `n` for `Ok(n)` (bytes read for
    /// [`AsyncIo::read_into`], or total bytes written for [`AsyncIo::write_from`]). After an error,
    /// for a write it holds the total bytes written before the failure (for example, before a
    /// `WriteZero` or an error on a later piece); for a read it is non-zero only for a Windows read
    /// that failed with a warning status (`ERROR_MORE_DATA` of a message-mode pipe) and moved bytes
    /// anyway.
    pub filled: usize,
}

/// What [`AsyncIo::open_path`] does about a file that exists or is missing.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Create {
    /// The file must exist.
    #[default]
    Never,
    /// Create it if it is missing; open it if it exists.
    IfMissing,
    /// Create it; fail if it exists.
    New,
    /// Create it if it is missing; empty it if it exists.
    Truncate,
}

/// How [`AsyncIo::open_path`] opens a file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenSpec {
    /// Open for reading.
    pub read: bool,
    /// Open for writing.
    pub write: bool,
    /// What to do about a missing or existing file.
    pub create: Create,
    /// The permissions of a created file (Unix only; ignored on Windows).
    pub unix_mode: u32,
}

impl Default for OpenSpec {
    /// An existing file, for reading.
    fn default() -> Self {
        Self {
            read: true,
            write: false,
            create: Create::Never,
            unix_mode: 0o644,
        }
    }
}

/// The engine an [`AsyncIo`] runs on (see [`AsyncIo::backend`]).
///
/// Defined on every platform where `AsyncIo` builds so portable callers can inspect or log the
/// active backend without platform `cfg` guards.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum IoBackend {
    /// Linux and Android io_uring: the kernel performs the I/O operations.
    IoUring = 0,
    /// Linux and Android positional fallback (`pread`, `pwrite`, ...) executed on a worker: used
    /// where the system refuses io_uring (for example, a container's default seccomp profile,
    /// `kernel.io_uring_disabled`, or gVisor), or when [`AsyncIoOptions::positional_io`] requests
    /// it.
    Positional = 1,
    /// Windows I/O completion ports for all file and socket operations (with open, rename, and
    /// file length on the OS thread pool): used when the OS lacks a kernel IoRing for file reads
    /// and writes, or when [`AsyncIoOptions::windows_ioring`] is `false`.
    Iocp = 2,
    /// Windows kernel IoRing for file reads and writes (Windows 11 22H2 and later, not emulated in
    /// user mode), paired with an I/O completion port for sockets and the OS thread pool for open,
    /// rename, and file length.
    IoRing = 3,
}

impl IoBackend {
    /// The explicit `u8` discriminant of this backend.
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes a backend from its explicit `u8` discriminant, or `None` if `value` does not name
    /// a known backend.
    pub const fn from_u8(value: u8) -> Option<Self> {
        match value {
            0 => Some(Self::IoUring),
            1 => Some(Self::Positional),
            2 => Some(Self::Iocp),
            3 => Some(Self::IoRing),
            _ => None,
        }
    }
}

impl From<IoBackend> for u8 {
    fn from(backend: IoBackend) -> Self {
        backend.as_u8()
    }
}

impl fmt::Display for IoBackend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            Self::IoUring => "io_uring",
            Self::Positional => "positional",
            Self::Iocp => "iocp",
            Self::IoRing => "ioring",
        };
        f.write_str(name)
    }
}

/// How [`AsyncIo::open_with_options`] chooses its engine, and the sizes and hand-offs its operations use.
#[derive(Clone, Debug)]
pub struct AsyncIoOptions {
    /// On Windows, use IoRing for file reads and writes where the OS has a kernel ring (Windows 11 22H2 and
    /// later, which has file reads and writes); `false` forces completion ports everywhere. Ignored on other platforms.
    pub windows_ioring: bool,
    /// On Linux and Android, run on the positional engine (`pread`, `pwrite` and the like, run on
    /// a worker) even where io_uring works. Without it, the positional engine is used only where
    /// the system refuses io_uring. Ignored on other platforms.
    pub positional_io: bool,
    /// The most bytes one piece of a read moves, from 1 to [`MAX_PIECE`]: a read longer than that
    /// goes as several pieces, one after another, each piece's completion submitting the next.
    /// [`AsyncIo::open_with_options`] refuses a value outside that range, naming it. A read can
    /// choose its own through [`ReadOptions::piece`] (a system holding buffered and direct files
    /// sets the size per read).
    ///
    /// Guidance, by what a piece costs the worker, per engine:
    /// - **io_uring:** a read the page cache can serve is copied inside the submitting call, on
    ///   the submitting worker, so for a buffered file keep the default small piece, which bounds
    ///   how long one call holds a worker. A read of a file
    ///   opened for direct I/O copies nothing: the device works while no worker waits, and each
    ///   piece is a round trip, so for a direct file a large piece (up to [`MAX_PIECE`]) is
    ///   recommended: the device works on the whole read at once.
    /// - **Positional engine** (`positional_io`, or where io_uring is refused): every piece is a
    ///   synchronous `pread` made by the polling worker, buffered or direct, and the worker waits
    ///   for it (the copy, or the device). A visit makes up to
    ///   [`attempts_per_poll`](Self::attempts_per_poll) of them in a row for a lone read, so the
    ///   worker is held for about that many pieces' time: size the piece with that in mind.
    /// - **Windows:** as io_uring, where the call is the submitting worker's.
    ///
    /// For a direct file the piece must be a multiple of the device's logical block size (4096
    /// is safe).
    ///
    /// The default is [`DEFAULT_PIECE`] (256 KiB), kept so that callers that set nothing behave as
    /// before; it is a default, not a policy.
    pub read_piece: usize,
    /// As [`read_piece`](Self::read_piece), for the pieces of a send. A send is copied into the
    /// socket inside the submitting call, so the guidance for a buffered read holds for it.
    pub send_piece: usize,
    /// The most bytes one piece of a write moves, from 1 to [`MAX_PIECE`], on the positional engine
    /// and on Windows (a write that extends a file is synchronous on NTFS, so its size is the
    /// worker's wait; on the positional engine every `pwrite` is a worker's wait). The io_uring
    /// engine does not cut writes below [`MAX_PIECE`] and ignores it. Default [`DEFAULT_PIECE`].
    pub write_piece: usize,
    /// Positional engine only: the most attempts one visit of the poll makes (an attempt is one
    /// piece of a read or write, one non-blocking socket call, or a whole open, rename or length),
    /// at least 1. It bounds the work of a reap: a lone long read moves up to this many pieces in a
    /// visit. Default 64.
    pub attempts_per_poll: usize,
    /// Positional engine only: the most pieces of one read or write a visit moves in a row before
    /// the next operation's turn, while other operations are also due, at least 1. An operation
    /// that is alone in a visit is held to [`attempts_per_poll`](Self::attempts_per_poll)
    /// instead. When a visit's attempts run out inside a turn, the operation goes behind the others
    /// due, so none moves more pieces than this in a row while another waits. Default 4.
    pub pieces_per_turn: usize,
    /// Where the last drop of the [`AsyncIo`] sends the alive continuation frames it reaped and
    /// never handed out, with [`DeadLetterReason::SourceDropped`]; the handle's handler then owns
    /// each on a lattice worker. Default `None`: such frames are dropped plainly. A frame that is
    /// not alive is always dropped plainly. Either way no lifecycle method of the frame runs on
    /// the dropping thread.
    pub dead_letters: Option<DeadLetterHandle>,
    /// Number of partitions for the I/O runtime, or `None` to let the engine choose (at least 1).
    /// When `Some(n)`, `n` must be in `1..=max_rings`. Default `None`.
    pub partitions: Option<usize>,
    /// Submission-queue entry count per kernel ring. Must be a power of two in
    /// `2..=MAX_RING_ENTRIES` (`32_768`), and `ring_entries * cq_multiplier` must not overflow
    /// `u32`. Default [`DEFAULT_RING_ENTRIES`] (`256`).
    pub ring_entries: u32,
    /// Completion-queue size multiplier relative to [`ring_entries`](Self::ring_entries). Must be
    /// in `1..=8`. Linux io_uring only; ignored on other engines. Default
    /// [`DEFAULT_CQ_MULTIPLIER`] (`2`).
    pub cq_multiplier: u32,
    /// Fraction divisor of completion-queue capacity reserved for kernel cancellations (`0`
    /// disables the reserve; otherwise must be at least `2`, and `ring_entries * cq_multiplier`
    /// must be at least `3`). Linux io_uring only; ignored on other engines. Default
    /// [`DEFAULT_CANCEL_RESERVE_DIVISOR`] (`8`).
    pub cancel_reserve_divisor: u32,
    /// Maximum number of per-thread kernel rings. Must be in `1..=u16::MAX as usize` (Windows
    /// IoRing supports at most `256` rings). Default [`DEFAULT_MAX_RINGS`] (`256`).
    pub max_rings: usize,
    /// Maximum concurrent operations per operation slab. Must be in `64..=((1 << 20) - 1)`.
    /// Default [`DEFAULT_MAX_OPS_PER_SLAB`] (`(1 << 20) - 1`).
    pub max_ops_per_slab: u32,
    /// Initial chunk size of an operation slab. Must be a power of two `>= 1` and at most
    /// [`slab_max_chunk`](Self::slab_max_chunk). Default [`DEFAULT_SLAB_MIN_CHUNK`] (`64`).
    pub slab_min_chunk: u32,
    /// Maximum chunk size of an operation slab. Must be a power of two `>= 1`, at least
    /// [`slab_min_chunk`](Self::slab_min_chunk), and at most
    /// [`max_ops_per_slab`](Self::max_ops_per_slab). Default [`DEFAULT_SLAB_MAX_CHUNK`] (`4096`).
    pub slab_max_chunk: u32,
    /// Chunk size for work pool queues. Must be in `1..=MAX_SIZE`. Default
    /// [`DEFAULT_WORK_POOL_CHUNK_SIZE`] (`1024`, or `64` under Miri).
    pub work_pool_chunk_size: usize,
    /// Maximum number of pooled frames retained for reuse (`0` disables reuse). Must be in
    /// `0..=MAX_FRAME_POOL_CAPACITY`. Default [`DEFAULT_FRAME_POOL_CAPACITY`] (`8192`).
    pub frame_pool_capacity: usize,
    /// Backstop duration between retries when no progress event wakes a waiting operation. Must be
    /// greater than `Duration::ZERO`. Default [`DEFAULT_RETRY_BACKSTOP`] (`20 ms`).
    pub retry_backstop: Duration,
    /// Initial backoff window after an empty blind poll. Either both
    /// `poll_pacing_base` and [`poll_pacing_max`](Self::poll_pacing_max) are `Duration::ZERO`
    /// (unpaced), or both are non-zero with `poll_pacing_base <= poll_pacing_max`. Default
    /// [`DEFAULT_POLL_PACING_BASE`] (`16 us`).
    pub poll_pacing_base: Duration,
    /// Maximum backoff window between consecutive empty blind polls. Paired with
    /// [`poll_pacing_base`](Self::poll_pacing_base). Default [`DEFAULT_POLL_PACING_MAX`]
    /// (`100 us`).
    pub poll_pacing_max: Duration,
    /// Maximum completion packets dequeued per Windows I/O completion port poll. Must be in
    /// `1..=4096`. Ignored off Windows. Default [`DEFAULT_IOCP_BATCH`] (`64`).
    pub iocp_batch: usize,
    /// Maximum Windows IoRing entries submitted in one flush. Must be in
    /// `1..=(ring_entries as usize)`. Ignored off Windows. Default
    /// [`DEFAULT_IORING_FLUSH_ENTRIES`] (`16`).
    pub ioring_flush_entries: usize,
    /// Event buffer capacity for `epoll_wait` on the Linux positional engine. Must be in
    /// `1..=4096`. Ignored on other engines. Default [`DEFAULT_EPOLL_EVENTS`] (`64`).
    pub epoll_events: usize,
    /// Initial backoff duration when retrying a non-blocking open that cannot proceed yet. Either
    /// both `open_backoff_base` and [`open_backoff_max`](Self::open_backoff_max) are
    /// `Duration::ZERO` (no backoff), or both are non-zero with
    /// `open_backoff_base <= open_backoff_max`. Default [`DEFAULT_OPEN_BACKOFF_BASE`] (`16 us`).
    pub open_backoff_base: Duration,
    /// Maximum backoff duration between open retries. Paired with
    /// [`open_backoff_base`](Self::open_backoff_base). Default [`DEFAULT_OPEN_BACKOFF_MAX`]
    /// (`1 ms`).
    pub open_backoff_max: Duration,
    /// Clock source used for deadlines and timeouts. Default `Clock::wall()`.
    pub clock: Clock,
}

impl Default for AsyncIoOptions {
    fn default() -> Self {
        Self {
            windows_ioring: true,
            positional_io: false,
            read_piece: DEFAULT_PIECE,
            send_piece: DEFAULT_PIECE,
            write_piece: DEFAULT_PIECE,
            attempts_per_poll: DEFAULT_ATTEMPTS_PER_POLL,
            pieces_per_turn: DEFAULT_PIECES_PER_TURN,
            dead_letters: None,
            partitions: None,
            ring_entries: DEFAULT_RING_ENTRIES,
            cq_multiplier: DEFAULT_CQ_MULTIPLIER,
            cancel_reserve_divisor: DEFAULT_CANCEL_RESERVE_DIVISOR,
            max_rings: DEFAULT_MAX_RINGS,
            max_ops_per_slab: DEFAULT_MAX_OPS_PER_SLAB,
            slab_min_chunk: DEFAULT_SLAB_MIN_CHUNK,
            slab_max_chunk: DEFAULT_SLAB_MAX_CHUNK,
            work_pool_chunk_size: DEFAULT_WORK_POOL_CHUNK_SIZE,
            frame_pool_capacity: DEFAULT_FRAME_POOL_CAPACITY,
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
            poll_pacing_base: DEFAULT_POLL_PACING_BASE,
            poll_pacing_max: DEFAULT_POLL_PACING_MAX,
            iocp_batch: DEFAULT_IOCP_BATCH,
            ioring_flush_entries: DEFAULT_IORING_FLUSH_ENTRIES,
            epoll_events: DEFAULT_EPOLL_EVENTS,
            open_backoff_base: DEFAULT_OPEN_BACKOFF_BASE,
            open_backoff_max: DEFAULT_OPEN_BACKOFF_MAX,
            clock: Clock::wall(),
        }
    }
}

impl AsyncIoOptions {
    /// Refuses any out-of-range or inconsistent setting with `InvalidInput`, naming the field and
    /// rejected value.
    fn check(&self) -> io::Result<()> {
        check_piece("read_piece", self.read_piece)?;
        check_piece("send_piece", self.send_piece)?;
        check_piece("write_piece", self.write_piece)?;
        check_count("attempts_per_poll", self.attempts_per_poll)?;
        check_count("pieces_per_turn", self.pieces_per_turn)?;
        check_range("max_rings", self.max_rings, 1, MAX_MAX_RINGS)?;
        if let Some(partitions) = self.partitions {
            check_range("partitions", partitions, 1, self.max_rings)?;
        }
        if !(2..=MAX_RING_ENTRIES).contains(&self.ring_entries)
            || !self.ring_entries.is_power_of_two()
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "ring_entries is {}: must be a power of two in 2..={MAX_RING_ENTRIES}",
                    self.ring_entries
                ),
            ));
        }
        check_range_u32("cq_multiplier", self.cq_multiplier, 1, MAX_CQ_MULTIPLIER)?;
        if self.ring_entries.checked_mul(self.cq_multiplier).is_none() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "ring_entries ({}) * cq_multiplier ({}) overflows u32",
                    self.ring_entries, self.cq_multiplier
                ),
            ));
        }
        if self.cancel_reserve_divisor == 1 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "cancel_reserve_divisor is {}: must be 0 or at least 2",
                    self.cancel_reserve_divisor
                ),
            ));
        }
        if self.cancel_reserve_divisor != 0
            && self.ring_entries.saturating_mul(self.cq_multiplier) < 3
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "cancel_reserve_divisor is {} with ring_entries ({}) * cq_multiplier ({}) < 3: requires at least 3 completion-queue entries or cancel_reserve_divisor == 0",
                    self.cancel_reserve_divisor, self.ring_entries, self.cq_multiplier
                ),
            ));
        }
        check_range_u32(
            "max_ops_per_slab",
            self.max_ops_per_slab,
            MIN_OPS_PER_SLAB,
            MAX_OPS_PER_SLAB,
        )?;
        check_power_of_two_u32("slab_min_chunk", self.slab_min_chunk)?;
        check_power_of_two_u32("slab_max_chunk", self.slab_max_chunk)?;
        if self.slab_min_chunk > self.slab_max_chunk {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "slab_min_chunk is {}: must not exceed slab_max_chunk ({})",
                    self.slab_min_chunk, self.slab_max_chunk
                ),
            ));
        }
        if self.slab_max_chunk > self.max_ops_per_slab {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "slab_max_chunk is {}: must not exceed max_ops_per_slab ({})",
                    self.slab_max_chunk, self.max_ops_per_slab
                ),
            ));
        }
        check_range(
            "work_pool_chunk_size",
            self.work_pool_chunk_size,
            1,
            MAX_QUEUE_SIZE as usize,
        )?;
        if self.frame_pool_capacity > MAX_FRAME_POOL_CAPACITY {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "frame_pool_capacity is {}: must be in 0..={MAX_FRAME_POOL_CAPACITY}",
                    self.frame_pool_capacity
                ),
            ));
        }
        if self.retry_backstop.is_zero() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "retry_backstop is {:?}: must be greater than zero",
                    self.retry_backstop
                ),
            ));
        }
        check_duration_pair(
            "poll_pacing_base",
            self.poll_pacing_base,
            "poll_pacing_max",
            self.poll_pacing_max,
        )?;
        check_range("iocp_batch", self.iocp_batch, 1, MAX_IOCP_BATCH)?;
        check_range(
            "ioring_flush_entries",
            self.ioring_flush_entries,
            1,
            self.ring_entries as usize,
        )?;
        check_range("epoll_events", self.epoll_events, 1, MAX_EPOLL_EVENTS)?;
        check_duration_pair(
            "open_backoff_base",
            self.open_backoff_base,
            "open_backoff_max",
            self.open_backoff_max,
        )
    }
}

/// Refuses a count of 0, naming `what` and the value.
fn check_count(what: &str, count: usize) -> io::Result<()> {
    if count >= 1 {
        return Ok(());
    }
    Err(io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("{what} is {count}: it is at least 1"),
    ))
}

/// Refuses a `usize` outside `min..=max`, naming `what`, the value, and the bounds.
fn check_range(what: &str, value: usize, min: usize, max: usize) -> io::Result<()> {
    if (min..=max).contains(&value) {
        return Ok(());
    }
    Err(io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("{what} is {value}: must be in {min}..={max}"),
    ))
}

/// Refuses a `u32` outside `min..=max`, naming `what`, the value, and the bounds.
fn check_range_u32(what: &str, value: u32, min: u32, max: u32) -> io::Result<()> {
    if (min..=max).contains(&value) {
        return Ok(());
    }
    Err(io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("{what} is {value}: must be in {min}..={max}"),
    ))
}

/// Refuses a `u32` that is zero or not a power of two, naming `what` and the value.
fn check_power_of_two_u32(what: &str, value: u32) -> io::Result<()> {
    if value.is_power_of_two() {
        return Ok(());
    }
    Err(io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("{what} is {value}: must be a power of two >= 1"),
    ))
}

/// Refuses a `(base, max)` duration pair unless both are zero or both are non-zero with
/// `base <= max`.
fn check_duration_pair(
    base_name: &str,
    base: Duration,
    max_name: &str,
    max: Duration,
) -> io::Result<()> {
    if base.is_zero() && max.is_zero() {
        return Ok(());
    }
    if base.is_zero() || max.is_zero() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "{base_name} ({base:?}) and {max_name} ({max:?}) must either both be zero or both be non-zero"
            ),
        ));
    }
    if base > max {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{base_name} ({base:?}) must not exceed {max_name} ({max:?})"),
        ));
    }
    Ok(())
}

/// Refuses a piece size of 0 or above [`MAX_PIECE`], naming `what`, the value and the limit.
fn check_piece(what: &str, piece: usize) -> io::Result<()> {
    if (1..=MAX_PIECE).contains(&piece) {
        return Ok(());
    }
    Err(io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("{what} is {piece}: a piece moves 1 to {MAX_PIECE} bytes"),
    ))
}

/// The piece size of a read or send that no option changes: 256 KiB.
pub const DEFAULT_PIECE: usize = 256 * 1024;
/// The longest piece of a read, write or send handed to the kernel at once (the limit of
/// [`AsyncIoOptions::read_piece`], [`AsyncIoOptions::send_piece`], [`AsyncIoOptions::write_piece`] and [`ReadOptions::piece`]); the
/// rest follows as a short one's would.
pub const MAX_PIECE: usize = (i32::MAX as usize) & !4095;
/// The default of [`AsyncIoOptions::attempts_per_poll`].
pub const DEFAULT_ATTEMPTS_PER_POLL: usize = 64;
/// The default of [`AsyncIoOptions::pieces_per_turn`].
pub const DEFAULT_PIECES_PER_TURN: usize = 4;
/// The default of [`AsyncIoOptions::ring_entries`].
pub const DEFAULT_RING_ENTRIES: u32 = 256;
/// The maximum allowed value of [`AsyncIoOptions::ring_entries`].
pub const MAX_RING_ENTRIES: u32 = 32_768;
/// The default of [`AsyncIoOptions::cq_multiplier`].
pub const DEFAULT_CQ_MULTIPLIER: u32 = 2;
/// The maximum allowed value of [`AsyncIoOptions::cq_multiplier`].
pub const MAX_CQ_MULTIPLIER: u32 = 8;
/// The default of [`AsyncIoOptions::cancel_reserve_divisor`].
pub const DEFAULT_CANCEL_RESERVE_DIVISOR: u32 = 8;
/// The default of [`AsyncIoOptions::max_rings`].
pub const DEFAULT_MAX_RINGS: usize = 256;
/// The maximum allowed value of [`AsyncIoOptions::max_rings`].
pub const MAX_MAX_RINGS: usize = u16::MAX as usize;
/// The minimum allowed value of [`AsyncIoOptions::max_ops_per_slab`].
pub const MIN_OPS_PER_SLAB: u32 = 64;
/// The maximum allowed value of [`AsyncIoOptions::max_ops_per_slab`].
pub const MAX_OPS_PER_SLAB: u32 = (1 << 20) - 1;
/// The default of [`AsyncIoOptions::max_ops_per_slab`].
pub const DEFAULT_MAX_OPS_PER_SLAB: u32 = MAX_OPS_PER_SLAB;
/// The default of [`AsyncIoOptions::slab_min_chunk`].
pub const DEFAULT_SLAB_MIN_CHUNK: u32 = 64;
/// The default of [`AsyncIoOptions::slab_max_chunk`].
pub const DEFAULT_SLAB_MAX_CHUNK: u32 = 4096;
/// The default of [`AsyncIoOptions::work_pool_chunk_size`].
pub const DEFAULT_WORK_POOL_CHUNK_SIZE: usize = if cfg!(miri) { 64 } else { 1024 };
/// The default of [`AsyncIoOptions::frame_pool_capacity`].
pub const DEFAULT_FRAME_POOL_CAPACITY: usize = 8192;
/// The maximum allowed value of [`AsyncIoOptions::frame_pool_capacity`].
pub const MAX_FRAME_POOL_CAPACITY: usize = MAX_POOL_CAPACITY;
/// The default of [`AsyncIoOptions::retry_backstop`].
pub const DEFAULT_RETRY_BACKSTOP: Duration = Duration::from_millis(20);
/// The default of [`AsyncIoOptions::poll_pacing_base`].
pub const DEFAULT_POLL_PACING_BASE: Duration = KeyPacing::BASE_WINDOW;
/// The default of [`AsyncIoOptions::poll_pacing_max`].
pub const DEFAULT_POLL_PACING_MAX: Duration = KeyPacing::MAX_WINDOW;
/// The default of [`AsyncIoOptions::iocp_batch`].
pub const DEFAULT_IOCP_BATCH: usize = 64;
/// The maximum allowed value of [`AsyncIoOptions::iocp_batch`].
pub const MAX_IOCP_BATCH: usize = 4096;
/// The default of [`AsyncIoOptions::ioring_flush_entries`].
pub const DEFAULT_IORING_FLUSH_ENTRIES: usize = 16;
/// The default of [`AsyncIoOptions::epoll_events`].
pub const DEFAULT_EPOLL_EVENTS: usize = 64;
/// The maximum allowed value of [`AsyncIoOptions::epoll_events`].
pub const MAX_EPOLL_EVENTS: usize = 4096;
/// The default of [`AsyncIoOptions::open_backoff_base`].
pub const DEFAULT_OPEN_BACKOFF_BASE: Duration = Duration::from_micros(16);
/// The default of [`AsyncIoOptions::open_backoff_max`].
pub const DEFAULT_OPEN_BACKOFF_MAX: Duration = Duration::from_millis(1);

/// What an operation asks of an engine. Handles are the platform's raw values (a descriptor, a
/// handle or a socket) as a `usize`.
pub(crate) enum Request {
    Read {
        file: usize,
        offset: u64,
        /// The most bytes of one piece (1 to [`MAX_PIECE`], checked where it was chosen).
        piece: usize,
    },
    Write {
        file: usize,
        offset: u64,
    },
    Send {
        sock: usize,
        /// The most bytes of one piece (1 to [`MAX_PIECE`], checked where it was chosen).
        piece: usize,
    },
    SendVectored {
        sock: usize,
        /// The most bytes of one piece (1 to [`MAX_PIECE`], checked where it was chosen).
        piece: usize,
    },
    Recv {
        sock: usize,
    },
    Accept {
        listener: usize,
    },
    SendTo {
        sock: usize,
        to: std::net::SocketAddr,
    },
    SendUdp {
        sock: usize,
        meta: UdpSendMeta,
    },
    RecvUdp {
        sock: usize,
    },
    RecvTls {
        sock: usize,
    },
    SendTlsControl {
        sock: usize,
        record_type: TlsRecordType,
    },
    Connect {
        sock: usize,
        to: std::net::SocketAddr,
    },
    Open {
        path: PathBuf,
        spec: OpenSpec,
    },
    Rename {
        from: PathBuf,
        to: PathBuf,
    },
    RenameDurable {
        from: PathBuf,
        to: PathBuf,
    },
    /// The size in bytes of an open file.
    FileLen {
        file: usize,
    },
    /// Flushes modified data of an open file to storage without guaranteeing metadata sync.
    SyncData {
        file: usize,
    },
    /// Flushes modified data and metadata of an open file to storage.
    SyncAll {
        file: usize,
    },
    /// Sets the length in bytes of an open file (`len <= i64::MAX as u64`, validated at entry).
    Truncate {
        file: usize,
        len: u64,
    },
    /// Removes a file path (never a directory).
    Unlink {
        path: PathBuf,
    },
    /// Lists the entries of the directory at `path` (excluding `.` and `..`).
    ListDir {
        path: PathBuf,
    },
    /// Creates a single directory at `path`.
    CreateDir {
        path: PathBuf,
    },
    /// Creates `path` and any missing parent directories.
    CreateDirAll {
        path: PathBuf,
    },
    /// `open(2)` with raw flags (Linux and Android).
    #[cfg(any(target_os = "linux", target_os = "android"))]
    OpenAt {
        path: PathBuf,
        flags: i32,
        mode: u32,
    },
}

/// Which standard outcome a [`Then::Frame`] expects from [`conclude`].
#[derive(Clone, Copy)]
pub(crate) enum FrameOutcomeKind {
    Io,
    Vectored,
    UdpSend,
    UdpRecv,
    TlsRecv,
    Sock,
    Unit,
}

/// Raw completion outcome passed to a monomorphized [`IoFrame`] delivery function.
#[allow(
    clippy::large_enum_variant,
    reason = "transient stack argument to deliver fn pointer; keeping IoDoneVectored inline avoids heap allocation on hot-path reap"
)]
pub(crate) enum RawOutcome {
    Io(IoDone),
    Vectored(IoDoneVectored),
    UdpSend(UdpSendDone),
    UdpRecv(UdpRecvDone),
    TlsRecv(TlsRecvDone),
    Sock(io::Result<OwnedSock>),
    Unit(io::Result<()>),
}

fn deliver_io_frame<F: IoFrame<IoDone>>(frame: FrameBox, outcome: RawOutcome) -> FrameBox {
    let RawOutcome::Io(done) = outcome else {
        unreachable!("IoFrame<IoDone> always receives RawOutcome::Io");
    };
    let mut typed = frame
        .downcast::<F>()
        .unwrap_or_else(|_| unreachable!("FrameBox concrete type matches deliver_io_frame::<F>"));
    let (header, body) = typed.parts_mut();
    body.complete_io(header, done);
    typed.into_box()
}

fn deliver_vectored_frame<F: IoFrame<IoDoneVectored>>(
    frame: FrameBox,
    outcome: RawOutcome,
) -> FrameBox {
    let RawOutcome::Vectored(done) = outcome else {
        unreachable!("IoFrame<IoDoneVectored> always receives RawOutcome::Vectored");
    };
    let mut typed = frame.downcast::<F>().unwrap_or_else(|_| {
        unreachable!("FrameBox concrete type matches deliver_vectored_frame::<F>")
    });
    let (header, body) = typed.parts_mut();
    body.complete_io(header, done);
    typed.into_box()
}

fn deliver_sock_frame<F: IoFrame<io::Result<OwnedSock>>>(
    frame: FrameBox,
    outcome: RawOutcome,
) -> FrameBox {
    let RawOutcome::Sock(done) = outcome else {
        unreachable!("IoFrame<io::Result<OwnedSock>> always receives RawOutcome::Sock");
    };
    let mut typed = frame
        .downcast::<F>()
        .unwrap_or_else(|_| unreachable!("FrameBox concrete type matches deliver_sock_frame::<F>"));
    let (header, body) = typed.parts_mut();
    body.complete_io(header, done);
    typed.into_box()
}

fn deliver_unit_frame<F: IoFrame<io::Result<()>>>(
    frame: FrameBox,
    outcome: RawOutcome,
) -> FrameBox {
    let RawOutcome::Unit(done) = outcome else {
        unreachable!("IoFrame<io::Result<()>> always receives RawOutcome::Unit");
    };
    let mut typed = frame
        .downcast::<F>()
        .unwrap_or_else(|_| unreachable!("FrameBox concrete type matches deliver_unit_frame::<F>"));
    let (header, body) = typed.parts_mut();
    body.complete_io(header, done);
    typed.into_box()
}

fn deliver_udp_send_frame<F: IoFrame<UdpSendDone>>(
    frame: FrameBox,
    outcome: RawOutcome,
) -> FrameBox {
    let RawOutcome::UdpSend(done) = outcome else {
        unreachable!("IoFrame<UdpSendDone> always receives RawOutcome::UdpSend");
    };
    let mut typed = frame.downcast::<F>().unwrap_or_else(|_| {
        unreachable!("FrameBox concrete type matches deliver_udp_send_frame::<F>")
    });
    let (header, body) = typed.parts_mut();
    body.complete_io(header, done);
    typed.into_box()
}

fn deliver_udp_recv_frame<F: IoFrame<UdpRecvDone>>(
    frame: FrameBox,
    outcome: RawOutcome,
) -> FrameBox {
    let RawOutcome::UdpRecv(done) = outcome else {
        unreachable!("IoFrame<UdpRecvDone> always receives RawOutcome::UdpRecv");
    };
    let mut typed = frame.downcast::<F>().unwrap_or_else(|_| {
        unreachable!("FrameBox concrete type matches deliver_udp_recv_frame::<F>")
    });
    let (header, body) = typed.parts_mut();
    body.complete_io(header, done);
    typed.into_box()
}

fn deliver_tls_recv_frame<F: IoFrame<TlsRecvDone>>(
    frame: FrameBox,
    outcome: RawOutcome,
) -> FrameBox {
    let RawOutcome::TlsRecv(done) = outcome else {
        unreachable!("IoFrame<TlsRecvDone> always receives RawOutcome::TlsRecv");
    };
    let mut typed = frame.downcast::<F>().unwrap_or_else(|_| {
        unreachable!("FrameBox concrete type matches deliver_tls_recv_frame::<F>")
    });
    let (header, body) = typed.parts_mut();
    body.complete_io(header, done);
    typed.into_box()
}

/// What continues an operation, as an engine sees it.
pub(crate) enum Then {
    /// Reads, writes, sends and receives: the buffer and the bytes moved.
    Io(IoThen),
    /// Vectored socket sends: the [`VectoredBuf`] and the bytes moved.
    Vectored(Continuation<IoDoneVectored>),
    /// UDP datagram or GSO batch send: the buffer and bytes sent.
    UdpSend(Continuation<UdpSendDone>),
    /// UDP datagram or GRO batch receive: the buffer and received metadata.
    UdpRecv(Continuation<UdpRecvDone>),
    /// Kernel TLS receive: the buffer and `(bytes_read, TlsRecordType)`.
    TlsRecv(Continuation<TlsRecvDone>),
    /// Accept: a newly accepted socket.
    Sock(Continuation<io::Result<OwnedSock>>),
    /// Open: a newly opened file.
    File(Continuation<io::Result<OwnedFile>>),
    /// Connect, rename, sync, truncate and unlink: completion with no payload.
    Unit(Continuation<io::Result<()>>),
    /// File length: the size in bytes of an open file.
    Len(Continuation<io::Result<u64>>),
    /// Directory listing: the directory's entries (excluding `.` and `..`).
    DirList(Continuation<io::Result<Vec<DirEntry>>>),
    /// An operation on caller-owned memory (`read_into` or `write_from`): holds the [`IoMemory`]
    /// value and continuation so completion returns the memory and refusal hands both back
    /// uncalled.
    Owned(Box<dyn OwnedEnd>),
    /// Zero-allocation reusable [`IoFrame`] completion.
    Frame {
        frame: FrameBox,
        kind: FrameOutcomeKind,
        deliver: fn(FrameBox, RawOutcome) -> FrameBox,
    },
    /// Internal tests that pass simulated raw handle numbers without wrapping them in OS owned
    /// handles (which would close fake descriptors on drop).
    #[cfg(test)]
    Raw(Box<dyn FnOnce(io::Result<usize>) -> FrameBox + Send>),
}

impl Then {
    pub(crate) fn owned<B: Send + 'static>(buf: B, then: Continuation<IoDoneOwned<B>>) -> Self {
        Self::Owned(Box::new(OwnedParts { buf, then }))
    }

    pub(crate) fn io_frame<F: IoFrame<IoDone>>(frame: TypedFrame<F>) -> Self {
        Self::Frame {
            frame: frame.into_box(),
            kind: FrameOutcomeKind::Io,
            deliver: deliver_io_frame::<F>,
        }
    }

    pub(crate) fn vectored_frame<F: IoFrame<IoDoneVectored>>(frame: TypedFrame<F>) -> Self {
        Self::Frame {
            frame: frame.into_box(),
            kind: FrameOutcomeKind::Vectored,
            deliver: deliver_vectored_frame::<F>,
        }
    }

    pub(crate) fn sock_frame<F: IoFrame<io::Result<OwnedSock>>>(frame: TypedFrame<F>) -> Self {
        Self::Frame {
            frame: frame.into_box(),
            kind: FrameOutcomeKind::Sock,
            deliver: deliver_sock_frame::<F>,
        }
    }

    pub(crate) fn unit_frame<F: IoFrame<io::Result<()>>>(frame: TypedFrame<F>) -> Self {
        Self::Frame {
            frame: frame.into_box(),
            kind: FrameOutcomeKind::Unit,
            deliver: deliver_unit_frame::<F>,
        }
    }

    pub(crate) fn udp_send_frame<F: IoFrame<UdpSendDone>>(frame: TypedFrame<F>) -> Self {
        Self::Frame {
            frame: frame.into_box(),
            kind: FrameOutcomeKind::UdpSend,
            deliver: deliver_udp_send_frame::<F>,
        }
    }

    pub(crate) fn udp_recv_frame<F: IoFrame<UdpRecvDone>>(frame: TypedFrame<F>) -> Self {
        Self::Frame {
            frame: frame.into_box(),
            kind: FrameOutcomeKind::UdpRecv,
            deliver: deliver_udp_recv_frame::<F>,
        }
    }

    pub(crate) fn tls_recv_frame<F: IoFrame<TlsRecvDone>>(frame: TypedFrame<F>) -> Self {
        Self::Frame {
            frame: frame.into_box(),
            kind: FrameOutcomeKind::TlsRecv,
            deliver: deliver_tls_recv_frame::<F>,
        }
    }
}

/// What ends an operation on caller-owned memory: holds the [`IoMemory`] value and continuation so
/// completion calls the continuation with the memory back, and refusal hands both back uncalled.
pub(crate) trait OwnedEnd: Send {
    fn conclude(
        self: Box<Self>,
        result: io::Result<usize>,
        filled: usize,
        leaked: bool,
    ) -> FrameBox;

    fn into_any(self: Box<Self>) -> Box<dyn Any + Send>;
}

struct OwnedParts<B> {
    buf: B,
    then: Continuation<IoDoneOwned<B>>,
}

impl<B: Send + 'static> OwnedEnd for OwnedParts<B> {
    fn conclude(
        self: Box<Self>,
        result: io::Result<usize>,
        filled: usize,
        leaked: bool,
    ) -> FrameBox {
        let Self { buf, then } = *self;
        let buf = if leaked {
            // The kernel may still touch the region: the value that owns it is never dropped.
            forget(buf);
            None
        } else {
            Some(buf)
        };
        then(IoDoneOwned {
            buf,
            result,
            filled,
        })
    }

    fn into_any(self: Box<Self>) -> Box<dyn Any + Send> {
        self
    }
}

/// Why [`Engine::submit`] refused an operation without starting anything, handing `buf` and `then`
/// back uncalled.
pub(crate) struct SubmitRefused {
    pub(crate) error: io::Error,
    pub(crate) buf: Buf,
    pub(crate) then: Then,
}

impl fmt::Debug for SubmitRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SubmitRefused")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}

/// The memory of an operation, as an engine sees it.
#[allow(
    clippy::large_enum_variant,
    reason = "stored inline in preallocated op slabs so steady-state vectored sends allocate zero times"
)]
pub(crate) enum Buf {
    /// The buffer of [`IoBuf`], owned here.
    Vec(IoBuf),
    /// Caller-owned memory, owned by the operation's [`Then::Owned`].
    Region(Region),
    /// Non-contiguous scatter-gather buffer list for vectored sends.
    Vectored(VectoredBuf),
}

impl From<IoBuf> for Buf {
    fn from(buf: IoBuf) -> Self {
        Self::Vec(buf)
    }
}

impl From<VectoredBuf> for Buf {
    fn from(buf: VectoredBuf) -> Self {
        Self::Vectored(buf)
    }
}

/// A view of an [`IoMemory`] value's region. The value is held by the operation's continuation, so
/// the region outlives every use the engine makes of it unless the operation is leaked (the
/// continuation is then told, and forgets the value, see [`Buf::leak`]).
pub(crate) struct Region {
    ptr: *mut u8,
    len: usize,
    filled: usize,
    leaked: bool,
}

// SAFETY: the region is exclusively the operation's (the `IoMemory` contract), and an operation is
// used by one thread at a time (or by the kernel).
unsafe impl Send for Region {}

impl Region {
    /// The region of `memory`, which must stay alive (and in place) for as long as the view is
    /// used.
    pub(crate) fn of<B: IoMemory>(memory: &mut B) -> Self {
        Self {
            ptr: memory.as_mut_ptr(),
            len: memory.len(),
            filled: 0,
            leaked: false,
        }
    }
}

impl Buf {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Vec(buf) => buf.bytes.len(),
            Self::Region(region) => region.len,
            Self::Vectored(buf) => buf.total_bytes(),
        }
    }

    pub(crate) fn filled(&self) -> usize {
        match self {
            Self::Vec(buf) => buf.filled,
            Self::Region(region) => region.filled,
            Self::Vectored(_) => 0,
        }
    }

    pub(crate) fn set_filled(&mut self, filled: usize) {
        match self {
            Self::Vec(buf) => buf.filled = filled,
            Self::Region(region) => region.filled = filled,
            Self::Vectored(_) => {}
        }
    }

    /// Records the bytes moved for caller-owned memory without altering an [`IoBuf`]'s
    /// caller-supplied `filled` count.
    pub(crate) fn set_owned_filled(&mut self, filled: usize) {
        if let Self::Region(region) = self {
            region.filled = filled;
        }
    }

    /// The bytes to write or send: `bytes[..filled]` for an [`IoBuf`], or the entire region for
    /// caller-owned memory.
    pub(crate) fn write_bytes(&self) -> &[u8] {
        match self {
            Self::Vec(buf) => &buf.bytes[..buf.filled],
            // SAFETY: the `IoMemory` contract: `len` initialized bytes, exclusively the operation's,
            // alive while the operation's continuation holds the value.
            Self::Region(region) => unsafe { std::slice::from_raw_parts(region.ptr, region.len) },
            Self::Vectored(_) => unreachable!("vectored buffers are non-contiguous"),
        }
    }

    /// The total bytes a write or send will move: `filled` for an [`IoBuf`], `len` for
    /// caller-owned memory, or `total_bytes` for a [`VectoredBuf`].
    pub(crate) fn write_len(&self) -> usize {
        match self {
            Self::Vec(buf) => buf.filled,
            Self::Region(region) => region.len,
            Self::Vectored(buf) => buf.total_bytes(),
        }
    }

    pub(crate) fn bytes_mut(&mut self) -> &mut [u8] {
        match self {
            Self::Vec(buf) => &mut buf.bytes,
            // SAFETY: as in `write_bytes`; `&mut self` makes the view unique.
            Self::Region(region) => unsafe {
                std::slice::from_raw_parts_mut(region.ptr, region.len)
            },
            Self::Vectored(_) => unreachable!("vectored buffers are read-only"),
        }
    }

    /// The kernel may still touch the memory, so it must never be freed or returned: a buffer is
    /// leaked and the operation ends with an empty one; caller-owned memory is marked, and its
    /// continuation is told to leak the value it holds; a vectored buffer leaks all of its slice
    /// references without dropping them.
    #[cfg_attr(
        not(any(windows, test)),
        allow(
            dead_code,
            reason = "only the Windows engine ends operations that may still be in the kernel"
        )
    )]
    pub(crate) fn leak(&mut self) {
        match self {
            Self::Vec(buf) => std::mem::forget(std::mem::take(&mut buf.bytes)),
            Self::Region(region) => region.leaked = true,
            Self::Vectored(buf) => std::mem::forget(std::mem::take(buf)),
        }
    }

    /// Whether the continuation of this operation must be leaked rather than run.
    fn is_leaked(&self) -> bool {
        matches!(self, Self::Region(Region { leaked: true, .. }))
    }
}

fn catch_continuation(f: impl FnOnce() -> FrameBox) -> FrameBox {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(frame) => frame,
        Err(_) => {
            LOST.with(|lost| lost.set(lost.get() + 1));
            FrameBox::new(FrameHeader::new(0), Lost)
        }
    }
}

/// The continuation's frame for an ended operation, the part the engines share. `fills` says the
/// operation was a read or receive, whose success `Ok(n)` is how many bytes arrived.
///
/// The continuation is the application's code. One that panics is caught here, where the operation has already left
/// the engine: the panic does not unwind through the engine, and the operation's frame is a [`Lost`] one that does
/// nothing, and the reap drops it (no consumer sees it). The thread counts it for the [`AsyncIo::reap`] that is
/// running ([`take_lost`]).
pub(crate) fn conclude(buf: Buf, then: Then, fills: bool, result: io::Result<usize>) -> FrameBox {
    catch_continuation(|| run_continuation(buf, then, fills, result))
}

/// The continuation's frame for an ended directory listing, containing panics as [`conclude`] does.
pub(crate) fn conclude_dir_list(then: Then, result: io::Result<Vec<DirEntry>>) -> FrameBox {
    catch_continuation(|| {
        let Then::DirList(then) = then else {
            unreachable!("a list submission always carries Then::DirList")
        };
        then(result)
    })
}

/// The continuation's frame for an ended UDP receive, containing panics as [`conclude`] does.
pub(crate) fn conclude_udp_recv(
    mut buf: Buf,
    then: Then,
    result: io::Result<UdpRecvMeta>,
) -> FrameBox {
    catch_continuation(|| {
        if let Ok(meta) = &result {
            buf.set_filled(meta.bytes_received);
        }
        let Buf::Vec(buf) = buf else {
            unreachable!("a UDP receive submission always carries an IoBuf")
        };
        let done = UdpRecvDone { buf, result };
        match then {
            Then::UdpRecv(then) => then(done),
            Then::Frame {
                frame,
                kind: FrameOutcomeKind::UdpRecv,
                deliver,
            } => deliver(frame, RawOutcome::UdpRecv(done)),
            _ => unreachable!(
                "a UDP receive submission carries Then::UdpRecv or FrameOutcomeKind::UdpRecv"
            ),
        }
    })
}

/// The continuation's frame for an ended kTLS receive, containing panics as [`conclude`] does.
pub(crate) fn conclude_tls_recv(
    mut buf: Buf,
    then: Then,
    result: io::Result<(usize, TlsRecordType)>,
) -> FrameBox {
    catch_continuation(|| {
        if let Ok((n, _)) = &result {
            buf.set_filled(*n);
        }
        let Buf::Vec(buf) = buf else {
            unreachable!("a TLS receive submission always carries an IoBuf")
        };
        let done = TlsRecvDone { buf, result };
        match then {
            Then::TlsRecv(then) => then(done),
            Then::Frame {
                frame,
                kind: FrameOutcomeKind::TlsRecv,
                deliver,
            } => deliver(frame, RawOutcome::TlsRecv(done)),
            _ => unreachable!(
                "a TLS receive submission carries Then::TlsRecv or FrameOutcomeKind::TlsRecv"
            ),
        }
    })
}

thread_local! {
    /// The first completion of no operation a poll met on this thread, until the reap that ran it checks it.
    #[cfg(debug_assertions)]
    static STRAY: std::cell::Cell<Option<(&'static str, u64)>> = const { std::cell::Cell::new(None) };
    /// Continuations that panicked on this thread since the last [`take_lost`].
    static LOST: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Records a completion that belongs to no operation. The reap that ran the poll raises it once its counts are
/// done (in a debug build), so that no unwind skips them or holds an engine's lock.
#[cfg(any(target_os = "linux", target_os = "android"))]
#[cfg_attr(not(debug_assertions), allow(unused_variables))]
pub(crate) fn note_stray(what: &'static str, user_data: u64) {
    #[cfg(debug_assertions)]
    STRAY.with(|stray| {
        if stray.get().is_none() {
            stray.set(Some((what, user_data)));
        }
    });
}

/// Saves and clears any stray marker from an enclosing poll on this thread.
pub(crate) fn save_stray() -> Option<(&'static str, u64)> {
    #[cfg(debug_assertions)]
    {
        STRAY.with(Cell::take)
    }
    #[cfg(not(debug_assertions))]
    {
        None
    }
}

/// Restores an enclosing poll's stray marker and fails in debug builds if this poll recorded one.
#[cfg_attr(not(debug_assertions), allow(unused_variables))]
pub(crate) fn check_stray(enclosing: Option<(&'static str, u64)>) {
    #[cfg(debug_assertions)]
    {
        let stray = STRAY.with(|stray| stray.replace(enclosing));
        if let Some((what, user_data)) = stray {
            debug_assert!(false, "{what} ({user_data:#x}) of no operation");
        }
    }
}

/// How many continuations panicked on this thread since the last call.
pub(crate) fn take_lost() -> usize {
    LOST.with(Cell::take)
}

/// Whether `frame` is the [`Lost`] frame of an operation whose continuation panicked.
pub(crate) fn is_lost(frame: &FrameBox) -> bool {
    frame.is::<Lost>()
}

/// The frame of an operation whose continuation panicked: it has nothing to do. The reap counts it and drops it, so
/// no consumer sees it.
struct Lost;

impl Frame for Lost {}

fn run_continuation(mut buf: Buf, then: Then, fills: bool, result: io::Result<usize>) -> FrameBox {
    match then {
        Then::Io(then) => {
            if fills && let Ok(n) = result {
                buf.set_filled(n);
            }
            let Buf::Vec(buf) = buf else {
                unreachable!("an IoThen is paired with an IoBuf")
            };
            then(IoDone { buf, result })
        }
        Then::Vectored(then) => {
            let Buf::Vectored(buf) = buf else {
                unreachable!("a Then::Vectored is paired with a VectoredBuf")
            };
            then(IoDoneVectored { buf, result })
        }
        Then::UdpSend(then) => {
            let Buf::Vec(buf) = buf else {
                unreachable!("a Then::UdpSend is paired with an IoBuf")
            };
            then(UdpSendDone { buf, result })
        }
        Then::UdpRecv(then) => {
            let Buf::Vec(buf) = buf else {
                unreachable!("a Then::UdpRecv is paired with an IoBuf")
            };
            match result {
                Err(error) => then(UdpRecvDone {
                    buf,
                    result: Err(error),
                }),
                Ok(_) => unreachable!("a successful UDP receive must go through conclude_udp_recv"),
            }
        }
        Then::TlsRecv(then) => {
            let Buf::Vec(buf) = buf else {
                unreachable!("a Then::TlsRecv is paired with an IoBuf")
            };
            match result {
                Err(error) => then(TlsRecvDone {
                    buf,
                    result: Err(error),
                }),
                Ok(_) => unreachable!("a successful TLS receive must go through conclude_tls_recv"),
            }
        }
        Then::Sock(then) => then(result.map(owned_sock)),
        Then::File(then) => then(result.map(owned_file)),
        Then::Unit(then) => then(result.map(|_| ())),
        Then::Len(then) => then(result.map(|len| len as u64)),
        Then::DirList(then) => match result {
            Err(error) => then(Err(error)),
            Ok(_) => unreachable!("a list completion must go through conclude_dir_list"),
        },
        Then::Owned(then) => {
            if fills && let Ok(n) = result {
                buf.set_filled(n);
            }
            let leaked = buf.is_leaked();
            then.conclude(result, buf.filled(), leaked)
        }
        Then::Frame {
            frame,
            kind,
            deliver,
        } => {
            let outcome = match kind {
                FrameOutcomeKind::Io => {
                    if fills && let Ok(n) = result {
                        buf.set_filled(n);
                    }
                    let Buf::Vec(buf) = buf else {
                        unreachable!("a FrameOutcomeKind::Io submission carries an IoBuf")
                    };
                    RawOutcome::Io(IoDone { buf, result })
                }
                FrameOutcomeKind::Vectored => {
                    let Buf::Vectored(buf) = buf else {
                        unreachable!(
                            "a FrameOutcomeKind::Vectored submission carries a VectoredBuf"
                        )
                    };
                    RawOutcome::Vectored(IoDoneVectored { buf, result })
                }
                FrameOutcomeKind::UdpSend => {
                    let Buf::Vec(buf) = buf else {
                        unreachable!("a FrameOutcomeKind::UdpSend submission carries an IoBuf")
                    };
                    RawOutcome::UdpSend(UdpSendDone { buf, result })
                }
                FrameOutcomeKind::UdpRecv => {
                    let Buf::Vec(buf) = buf else {
                        unreachable!("a FrameOutcomeKind::UdpRecv submission carries an IoBuf")
                    };
                    match result {
                        Err(error) => RawOutcome::UdpRecv(UdpRecvDone {
                            buf,
                            result: Err(error),
                        }),
                        Ok(_) => {
                            unreachable!(
                                "a successful UDP receive must go through conclude_udp_recv"
                            )
                        }
                    }
                }
                FrameOutcomeKind::TlsRecv => {
                    let Buf::Vec(buf) = buf else {
                        unreachable!("a FrameOutcomeKind::TlsRecv submission carries an IoBuf")
                    };
                    match result {
                        Err(error) => RawOutcome::TlsRecv(TlsRecvDone {
                            buf,
                            result: Err(error),
                        }),
                        Ok(_) => {
                            unreachable!(
                                "a successful TLS receive must go through conclude_tls_recv"
                            )
                        }
                    }
                }
                FrameOutcomeKind::Sock => RawOutcome::Sock(result.map(owned_sock)),
                FrameOutcomeKind::Unit => RawOutcome::Unit(result.map(|_| ())),
            };
            deliver(frame, outcome)
        }
        #[cfg(test)]
        Then::Raw(then) => then(result),
    }
}

/// The platform's half of [`AsyncIo`]: it starts operations and finds their ends.
#[cfg(any(windows, test))]
pub(crate) trait Engine: Send + Sync {
    /// Starts the operation and returns at once, with the id that cancels it. On `Err`, nothing
    /// was started: `buf` and `then` are returned intact without running or dropping `then`. With
    /// a `limit`, the operation ends with a [`LimitPassed`] error if it is still in flight when
    /// the limit has passed.
    ///
    /// `taken` is set the moment the engine holds the operation (it will be reaped): an unwind after that is not a
    /// refusal, and the caller keeps the operation's counts.
    #[allow(
        clippy::result_large_err,
        reason = "SubmitRefused returns Buf inline so both hot-path submissions and refusals avoid heap allocation"
    )]
    fn submit(
        &self,
        request: Request,
        buf: Buf,
        then: Then,
        limit: Option<Duration>,
        taken: &Cell<bool>,
    ) -> Result<OpId, SubmitRefused>;

    /// Asks for the operation to end early, with [`Cancelled`] (or its real result, if that came
    /// first). Never waits. An id whose operation ended is ignored.
    fn cancel(&self, id: OpId);

    /// Finds ended operations. Each is given to `offer` as its continuation's frame while `room`
    /// says the caller can take more; once `offer` returns `false` (it kept the frame), the engine
    /// stops without reaping anything else.
    fn poll(&self, room: &mut dyn FnMut() -> bool, offer: &mut dyn FnMut(FrameBox) -> bool);

    /// The backend this engine runs on.
    fn backend(&self) -> IoBackend;
}

#[cfg(windows)]
type Platform = win::Engine;
#[cfg(windows)]
type LegacyEngine = win::Engine;

#[cfg(any(target_os = "linux", target_os = "android"))]
enum AsyncIoInner {
    Uring(Arc<stages::IoStageEngine<uring::UringTransport>>),
    Positional(Arc<stages::IoStageEngine<positional::EpollTransport>>),
}

/// File and socket I/O that holds no worker: a submission returns at once, and the operation's
/// completion is the frame its continuation builds, emitted when the lattice's workers poll this
/// source.
///
/// The engine is io_uring on Linux and Android, or, where the system refuses io_uring (or
/// [`AsyncIoOptions::positional_io`] asks for it), positional calls run on a worker. On
/// Windows it is IoRing for file reads and writes where the OS has a kernel ring, and I/O
/// completion ports for everything else (sockets, accept, connect, and files without a ring); open
/// and rename run on the OS thread pool, the one place this crate uses threads it did not create,
/// and post their result to the completion port. [`backend`](AsyncIo::backend) reports which
/// [`IoBackend`] was selected on every platform. Every
/// submitting worker has its own submission queue where the engine has queues (it is the queue's
/// only submitter); completions are reaped by the lattice's polls, one poll at a time. A read or
/// write is complete when all its bytes moved (a short one is resubmitted for the rest by the poll
/// that reaped it) or it failed. One send per connection is in flight at a time (the caller's
/// ordered stream ensures it), so bytes keep their order.
///
/// - **A read** completes with `Ok(n)`: `n` is the buffer's length, or less if the file ended
///   after some bytes (`filled` = `n`); a read that finds no bytes at all (at or past the end)
///   fails with `UnexpectedEof`.
/// - **A write** completes with `Ok(filled)`, or fails (`WriteZero` if the kernel wrote nothing).
/// - **A send** behaves like a write: a short send is resubmitted for the rest, and it completes
///   with `Ok(filled)` once every byte is in the kernel, or with the error that stopped it (bytes
///   sent before the error are not reported). On Linux it never raises `SIGPIPE`: a closed peer is
///   an `EPIPE` or `ECONNRESET` error.
/// - **A receive** completes with what one operation moved: `Ok(n)`, `filled` = `n`; `Ok(0)` is
///   the peer's end of stream.
/// - **A datagram** (`send_to`) is one operation.
/// - **A submission** returns `Err(Refused { error, then, buf })` only when nothing was submitted
///   (an empty read or write, a completed source, too many submitting threads, a handle that would
///   block the worker); `then` and any buffer are returned uncalled instead of dropped. When the
///   kernel's queue is full or the kernel refuses an enter for a while, the operation stays queued
///   and is handed over by a later submission or poll: it still completes, once.
/// - **An operation belongs to the thread that submitted it:** io_uring cancels it (`ECANCELED`, or
///   `EINTR`) if that thread exits first. Lattice workers live as long as the lattice. On
///   Windows an operation is not cancelled when its thread exits (a ring is not tied to a thread,
///   and a handle joined to a completion port keeps its I/O), but rely only on the contract above.
/// - **Handles on Windows** must be opened for overlapped I/O (`FILE_FLAG_OVERLAPPED`: [`open_path`]
///   does, and Rust's sockets are) and must not skip the port on success
///   (`FILE_SKIP_COMPLETION_PORT_ON_SUCCESS`): a handle of either kind is refused with
///   `InvalidInput`, since its operations would block the worker or never complete. A handle joins
///   this source's completion port when its first operation on the port is submitted, and a handle
///   can belong to one port only: **it can serve one `AsyncIo`, ever**, and a handle that already
///   belongs to another port is refused. File reads and writes through IoRing need no port.
/// - **Sockets on Windows** must belong to a provider that fills `OVERLAPPED`'s `Internal` and
///   `InternalHigh` on completion, as the system's own TCP and UDP do; a socket of a legacy,
///   non-IFS layered provider may not, and is not supported.
/// - **Writes that extend a file** are synchronous on NTFS (the call returns when the data is
///   written). On Windows every write goes in pieces of at most 256 KiB, so that one piece is a
///   bounded wait for the worker that submits it.
/// - **Dropping** an `AsyncIo` with unreaped operations still in flight in the engine leaks their
///   buffers (the kernel may still write them) and runs no continuation; the positional engine has
///   nothing in a kernel, so it frees them. Every continuation frame that was already reaped and
///   not yet handed out (held back by a pull's `stop` or waiting in the ready queue) is given up in
///   hand-out order when the last reference to the `AsyncIo` drops: an alive one goes to the
///   [`AsyncIoOptions::dead_letters`] handle if one is set (its handler runs on a lattice worker, with
///   [`DeadLetterReason::SourceDropped`]), and any other is dropped plainly. No `execute`, `do_finally`,
///   `do_finally_with_error` or `recycle` runs on the dropping thread, so a finalizer that does forward
///   work when alive never runs at teardown. A panic in a frame's `Drop` (or in dropping its panic
///   payload) is contained so remaining frames still drain and unwinding drops do not abort.
///
/// **Lifecycle and thread safety.** `AsyncIo` is `Send + Sync`: submissions, cancellations, and
/// lifecycle calls may run from any thread. Construct with [`attached`](Self::attached) to attach
/// directly to a [`ControlPlaneLattice`] (`source()` returns `None`), or with
/// [`unattached`](Self::unattached) / [`open`](Self::open) /
/// [`open_with_options`](Self::open_with_options) to drive through [`source`](Self::source) or
/// [`LatticeSource`]. Call [`complete_gracefully`](Self::complete_gracefully) to refuse new work
/// while draining in-flight operations to completion, or [`complete`](Self::complete) for immediate
/// shutdown.
///
/// **Driving it by hand** (tests, or any caller outside a lattice): call [`reap`](AsyncIo::reap),
/// then `pull(consumer, &mut |_| false, u64::MAX)` to drain reaped frames. `pull` never polls the
/// engine; `request` polls within the requested demand and emits ready frames directly. A pull
/// stops before the first frame `stop` matches, leaving it and later frames queued in order.
///
/// [`open_path`]: AsyncIo::open_path
pub struct AsyncIo {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    inner: AsyncIoInner,
    #[cfg(windows)]
    shared: Arc<IoShared>,
    #[cfg(windows)]
    graph: Arc<StageGraph<(), dyn Timeline>>,
    /// Validated configuration active for this `AsyncIo`.
    options: AsyncIoOptions,
    /// Whether this `AsyncIo` was constructed attached to a `ControlPlaneLattice`.
    attached: bool,
}

/// Shared state owned by [`AsyncIo`] and its `StageGraph` readiness callback for legacy engines.
#[cfg(windows)]
struct IoShared {
    engine: LegacyEngine,
    /// Operations submitted and not yet handed out (or lost to a panicking continuation).
    pending: AtomicUsize,
    /// Operations submitted to `engine` and not yet reaped.
    unreaped: AtomicUsize,
    /// Monotonic counter of submissions accepted by `engine`, used by `KeyPacing`.
    events: AtomicU64,
    /// Operations whose continuation panicked during reap or readiness polling.
    panicked: AtomicUsize,
    /// Set by `complete_gracefully()`, `complete()`, or `Drop`: refuses all new submissions.
    closing: AtomicBool,
    /// Set by `complete()` or `Drop` (forced shutdown): suppresses further delivery.
    forced_closed: AtomicBool,
    /// Dekker re-drain flag so a frame offered concurrently with `complete()` is never stranded.
    give_up_needed: AtomicBool,
    /// Set once the underlying `StageGraph` has been completed.
    graph_completed: AtomicBool,
    /// Optional blind-poll pacing (`None` when both poll pacing windows are zero).
    pacing: Option<KeyPacing>,
    /// Serializes engine polling so at most one thread polls `engine` at a time.
    poll_gate: SourceCell<()>,
    /// Pooled MPSC queue for frames reaped by hand-driven `reap()` until `pull()`/`request()`
    /// drains them.
    completed_producer: Producer<FrameBox, Multi>,
    completed_consumer: SourceCell<Consumer<FrameBox, Single>>,
    /// Compatibility downstream slot for unattached `AsyncIo` registered directly via
    /// `LatticeSource` (`lattice.add_upstream(io.clone())`).
    compat_downstream: DownstreamSlot,
    /// Where forced `complete()` or `Drop` sends alive frames not yet handed out.
    dead_letters: Option<DeadLetterHandle>,
    /// Weak reference to the owning `StageGraph` so graceful completion closes work sources once
    /// `closing && pending == 0`.
    graph: OnceLock<Weak<StageGraph<(), dyn Timeline>>>,
}

#[cfg(windows)]
impl Drop for IoShared {
    fn drop(&mut self) {
        let ready = self.completed_consumer.get_mut();
        let dead_letters = self.dead_letters.as_ref();
        ready.drain_all(|frame| give_up(frame, dead_letters));
    }
}

impl Drop for AsyncIo {
    fn drop(&mut self) {
        self.complete();
    }
}

/// The counts of an operation the engine has not accepted: taken back when it drops, which is when the engine
/// refuses the operation (returning or unwinding), and forgotten once the engine has it.
#[cfg(windows)]
struct Uncount<'a> {
    shared: &'a IoShared,
    /// Set by the engine once it holds the operation.
    taken: Cell<bool>,
}

#[cfg(windows)]
impl Drop for Uncount<'_> {
    fn drop(&mut self) {
        // The engine holds the operation (a panic came after it did): it will be reaped and counts itself.
        if self.taken.get() {
            return;
        }
        self.shared.unreaped.fetch_sub(1, Ordering::AcqRel);
        let prev = self.shared.pending.fetch_sub(1, Ordering::SeqCst);
        if prev == 1 && self.shared.closing.load(Ordering::SeqCst) {
            self.shared.try_finish_graceful();
        }
    }
}

/// Gives up a reaped frame that was never handed out: sent to `dead_letters` while it is alive,
/// dropped otherwise. A panic from the frame's `Drop` is contained.
pub(crate) fn give_up(frame: FrameBox, dead_letters: Option<&DeadLetterHandle>) {
    let result = catch_unwind(AssertUnwindSafe(|| match dead_letters {
        Some(handle) if frame.is_alive() => {
            let _ = handle.try_send(frame, DeadLetterReason::SourceDropped);
        }
        _ => drop(frame),
    }));
    if let Err(panic) = result {
        let _ = catch_unwind(AssertUnwindSafe(|| drop(panic)));
    }
}

#[cfg(windows)]
impl IoShared {
    fn try_finish_graceful(&self) {
        if !self.closing.load(Ordering::SeqCst) || self.pending.load(Ordering::SeqCst) != 0 {
            return;
        }
        if !self.graph_completed.swap(true, Ordering::AcqRel) {
            if let Some(graph) = self.graph.get().and_then(Weak::upgrade) {
                graph.complete_gracefully();
            }
            self.compat_downstream.complete();
        }
    }

    fn drain_completed_give_up(&self) {
        self.give_up_needed.store(true, Ordering::SeqCst);
        loop {
            let Some(mut ready) = self.completed_consumer.try_enter() else {
                return;
            };
            self.give_up_needed.store(false, Ordering::SeqCst);
            let dead_letters = self.dead_letters.as_ref();
            let mut drained = 0usize;
            ready.drain_all(|frame| {
                drained += 1;
                give_up(frame, dead_letters);
            });
            ready.release_seq_cst();
            if drained > 0 {
                self.pending.fetch_sub(drained, Ordering::SeqCst);
            }
            if !self.give_up_needed.load(Ordering::SeqCst) {
                return;
            }
        }
    }

    fn run_readiness(&self, limit: u64, emit: &mut dyn FnMut(FrameBox)) {
        if limit == 0 || self.forced_closed.load(Ordering::Acquire) {
            return;
        }
        let mut emitted = 0u64;
        // Drain any already-completed frames first, never delayed by blind-poll pacing.
        if let Some(mut ready) = self.completed_consumer.try_enter() {
            let mut finished = 0usize;
            emitted = ready.drain(
                |frame| {
                    finished += 1;
                    emit(frame);
                },
                limit,
            );
            let forced = self.forced_closed.load(Ordering::SeqCst);
            if forced {
                let dead_letters = self.dead_letters.as_ref();
                ready.drain_all(|frame| {
                    finished += 1;
                    give_up(frame, dead_letters);
                });
            }
            ready.release_seq_cst();
            if finished > 0 {
                let prev = self.pending.fetch_sub(finished, Ordering::SeqCst);
                if prev == finished && self.closing.load(Ordering::SeqCst) {
                    self.try_finish_graceful();
                }
            }
            if forced
                || self.forced_closed.load(Ordering::SeqCst)
                || self.give_up_needed.load(Ordering::SeqCst)
            {
                self.drain_completed_give_up();
                return;
            }
        }
        let remaining = limit - emitted;
        if remaining == 0 || self.unreaped.load(Ordering::Acquire) == 0 {
            return;
        }
        let events = self.events.load(Ordering::Acquire);
        if let Some(pacing) = &self.pacing
            && !pacing.due(events)
        {
            return;
        }
        let Some(_poll_guard) = self.poll_gate.try_enter() else {
            return;
        };
        if self.unreaped.load(Ordering::Acquire) == 0 || self.forced_closed.load(Ordering::Acquire)
        {
            return;
        }
        if let Some(pacing) = &self.pacing {
            pacing.polling(self.events.load(Ordering::Acquire));
        }
        take_lost();
        #[cfg(debug_assertions)]
        let enclosing = STRAY.with(Cell::take);

        let mut reaped = 0usize;
        let poll_emitted = Cell::new(0u64);
        let mut finished_pending = 0usize;
        self.engine.poll(
            &mut || poll_emitted.get() < remaining && !self.forced_closed.load(Ordering::Relaxed),
            &mut |frame| {
                reaped += 1;
                if is_lost(&frame) {
                    finished_pending += 1;
                    return true;
                }
                if self.forced_closed.load(Ordering::Acquire) {
                    finished_pending += 1;
                    give_up(frame, self.dead_letters.as_ref());
                    return false;
                }
                poll_emitted.set(poll_emitted.get() + 1);
                finished_pending += 1;
                emit(frame);
                true
            },
        );
        let lost = take_lost();
        if lost > 0 {
            self.panicked.fetch_add(lost, Ordering::Relaxed);
        }
        if reaped > 0 {
            self.unreaped.fetch_sub(reaped, Ordering::AcqRel);
        }
        if finished_pending > 0 {
            let prev = self.pending.fetch_sub(finished_pending, Ordering::SeqCst);
            if prev == finished_pending && self.closing.load(Ordering::SeqCst) {
                self.try_finish_graceful();
            }
        }
        if let Some(pacing) = &self.pacing {
            if reaped > 0 {
                pacing.found();
            } else {
                pacing.empty(self.events.load(Ordering::Acquire));
            }
        }
        #[cfg(debug_assertions)]
        let stray = STRAY.with(|stray| stray.replace(enclosing));
        #[cfg(debug_assertions)]
        if let Some((what, user_data)) = stray {
            debug_assert!(false, "{what} ({user_data:#x}) of no operation");
        }
    }
}

impl fmt::Debug for AsyncIo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AsyncIo")
            .field("backend", &self.backend())
            .field("pending", &self.pending())
            .finish_non_exhaustive()
    }
}

fn invalid(what: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, what)
}

/// Validates that `offset + len` fits in `u64`, refusing arithmetic overflow at entry.
fn validate_offset_len(offset: u64, len: usize) -> io::Result<()> {
    if u64::try_from(len)
        .ok()
        .and_then(|n| offset.checked_add(n))
        .is_none()
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("offset {offset} + length {len} overflows u64"),
        ));
    }
    Ok(())
}

/// Whether `path` contains an interior NUL code unit, which OS path calls reject.
pub(crate) fn path_has_nul(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        path.as_os_str().as_bytes().contains(&0)
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        path.as_os_str().encode_wide().any(|unit| unit == 0)
    }
}

fn validate_path_no_nul(role: &str, path: &Path) -> io::Result<()> {
    if path_has_nul(path) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{role} path contains an interior NUL byte: {path:?}"),
        ));
    }
    Ok(())
}

/// Rejects paths containing interior NUL bytes or code units at entry.
pub(crate) fn check_path(path: &Path) -> io::Result<()> {
    if path_has_nul(path) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("a path with a NUL byte: {path:?}"),
        ));
    }
    Ok(())
}
fn refused_io(refused: SubmitRefused) -> Refused<IoThen, IoBuf> {
    let SubmitRefused { error, buf, then } = refused;
    let Buf::Vec(buf) = buf else {
        unreachable!("an IoThen submission always carries an IoBuf")
    };
    let Then::Io(then) = then else {
        unreachable!("an IoThen submission always carries Then::Io")
    };
    Refused { error, then, buf }
}

fn refused_vectored(refused: SubmitRefused) -> Refused<Continuation<IoDoneVectored>, VectoredBuf> {
    let SubmitRefused { error, buf, then } = refused;
    let Buf::Vectored(buf) = buf else {
        unreachable!("a vectored send submission always carries a VectoredBuf")
    };
    let Then::Vectored(then) = then else {
        unreachable!("a vectored send submission always carries Then::Vectored")
    };
    Refused { error, then, buf }
}

fn refused_udp_send(refused: SubmitRefused) -> Refused<Continuation<UdpSendDone>, IoBuf> {
    let SubmitRefused { error, buf, then } = refused;
    let Buf::Vec(buf) = buf else {
        unreachable!("a UDP send submission always carries an IoBuf")
    };
    let Then::UdpSend(then) = then else {
        unreachable!("a UDP send submission always carries Then::UdpSend")
    };
    Refused { error, then, buf }
}

fn refused_udp_recv(refused: SubmitRefused) -> Refused<Continuation<UdpRecvDone>, IoBuf> {
    let SubmitRefused { error, buf, then } = refused;
    let Buf::Vec(buf) = buf else {
        unreachable!("a UDP receive submission always carries an IoBuf")
    };
    let Then::UdpRecv(then) = then else {
        unreachable!("a UDP receive submission always carries Then::UdpRecv")
    };
    Refused { error, then, buf }
}

fn refused_tls_recv(refused: SubmitRefused) -> Refused<Continuation<TlsRecvDone>, IoBuf> {
    let SubmitRefused { error, buf, then } = refused;
    let Buf::Vec(buf) = buf else {
        unreachable!("a TLS receive submission always carries an IoBuf")
    };
    let Then::TlsRecv(then) = then else {
        unreachable!("a TLS receive submission always carries Then::TlsRecv")
    };
    Refused { error, then, buf }
}

fn validate_tls_recv(buf: &IoBuf) -> io::Result<()> {
    if buf.bytes.is_empty() {
        return Err(invalid("a TLS receive into an empty buffer"));
    }
    if buf.bytes.len() > MAX_PIECE {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "TLS receive buffer length {} exceeds maximum {MAX_PIECE}",
                buf.bytes.len()
            ),
        ));
    }
    Ok(())
}

fn validate_tls_control(buf: &IoBuf) -> io::Result<()> {
    if buf.filled == 0 || buf.filled > buf.bytes.len() {
        return Err(invalid("a TLS control record needs 1..=bytes.len() bytes"));
    }
    if buf.filled > MAX_PIECE {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "TLS control record length {} exceeds maximum {MAX_PIECE}",
                buf.filled
            ),
        ));
    }
    Ok(())
}

fn validate_udp_send(buf: &IoBuf, meta: &UdpSendMeta) -> io::Result<()> {
    if buf.filled > buf.bytes.len() {
        return Err(invalid("filled is beyond the buffer"));
    }
    if buf.filled > MAX_PIECE {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("UDP send length {} exceeds maximum {MAX_PIECE}", buf.filled),
        ));
    }
    if meta.gso_stride.is_some() && buf.filled == 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "a UDP GSO send requires at least 1 byte",
        ));
    }
    Ok(())
}

fn validate_udp_recv(buf: &IoBuf) -> io::Result<()> {
    if buf.bytes.len() > MAX_PIECE {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "UDP receive buffer length {} exceeds maximum {MAX_PIECE}",
                buf.bytes.len()
            ),
        ));
    }
    Ok(())
}

fn refused_frame_io<F: Frame>(refused: SubmitRefused) -> Refused<TypedFrame<F>, IoBuf> {
    let SubmitRefused { error, buf, then } = refused;
    let Buf::Vec(buf) = buf else {
        unreachable!("a frame IoBuf submission always carries an IoBuf")
    };
    let Then::Frame { frame, .. } = then else {
        unreachable!("a frame submission always carries Then::Frame")
    };
    let then = frame
        .downcast::<F>()
        .unwrap_or_else(|_| unreachable!("FrameBox concrete type matches refused_frame_io::<F>"));
    Refused { error, then, buf }
}

fn refused_frame_vectored<F: Frame>(refused: SubmitRefused) -> Refused<TypedFrame<F>, VectoredBuf> {
    let SubmitRefused { error, buf, then } = refused;
    let Buf::Vectored(buf) = buf else {
        unreachable!("a frame vectored submission always carries a VectoredBuf")
    };
    let Then::Frame { frame, .. } = then else {
        unreachable!("a frame submission always carries Then::Frame")
    };
    let then = frame.downcast::<F>().unwrap_or_else(|_| {
        unreachable!("FrameBox concrete type matches refused_frame_vectored::<F>")
    });
    Refused { error, then, buf }
}

fn refused_frame_unit<F: Frame>(refused: SubmitRefused) -> Refused<TypedFrame<F>> {
    let SubmitRefused { error, then, .. } = refused;
    let Then::Frame { frame, .. } = then else {
        unreachable!("a frame submission always carries Then::Frame")
    };
    let then = frame
        .downcast::<F>()
        .unwrap_or_else(|_| unreachable!("FrameBox concrete type matches refused_frame_unit::<F>"));
    Refused {
        error,
        then,
        buf: (),
    }
}

/// Validates a [`VectoredBuf`] before touching the engine.
fn validate_vectored_buf(buf: &VectoredBuf) -> io::Result<()> {
    if buf.is_empty() || buf.total_bytes() == 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "a vectored send requires at least 1 byte",
        ));
    }
    if buf.len() > MAX_IO_SLICES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "vectored send slice count {} exceeds maximum {MAX_IO_SLICES}",
                buf.len()
            ),
        ));
    }
    if buf.total_bytes() > MAX_PIECE {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "vectored send total length {} exceeds maximum {MAX_PIECE}",
                buf.total_bytes()
            ),
        ));
    }
    Ok(())
}

fn refused_owned<B: Send + 'static>(
    refused: SubmitRefused,
) -> Refused<Continuation<IoDoneOwned<B>>, B> {
    let SubmitRefused { error, buf, then } = refused;
    drop(buf);
    let Then::Owned(owned) = then else {
        unreachable!("an owned-memory submission always carries Then::Owned")
    };
    let OwnedParts { buf, then } = *owned
        .into_any()
        .downcast::<OwnedParts<B>>()
        .unwrap_or_else(|_| unreachable!("an owned-memory submission always boxes OwnedParts<B>"));
    Refused { error, then, buf }
}

fn refused_sock(refused: SubmitRefused) -> Refused<Continuation<io::Result<OwnedSock>>> {
    let SubmitRefused { error, then, .. } = refused;
    let Then::Sock(then) = then else {
        unreachable!("an accept submission always carries Then::Sock")
    };
    Refused {
        error,
        then,
        buf: (),
    }
}

fn refused_file(refused: SubmitRefused) -> Refused<Continuation<io::Result<OwnedFile>>> {
    let SubmitRefused { error, then, .. } = refused;
    let Then::File(then) = then else {
        unreachable!("an open submission always carries Then::File")
    };
    Refused {
        error,
        then,
        buf: (),
    }
}

fn refused_unit(refused: SubmitRefused) -> Refused<Continuation<io::Result<()>>> {
    let SubmitRefused { error, then, .. } = refused;
    let Then::Unit(then) = then else {
        unreachable!("a unit submission always carries Then::Unit")
    };
    Refused {
        error,
        then,
        buf: (),
    }
}

fn refused_len(refused: SubmitRefused) -> Refused<Continuation<io::Result<u64>>> {
    let SubmitRefused { error, then, .. } = refused;
    let Then::Len(then) = then else {
        unreachable!("a file_len submission always carries Then::Len")
    };
    Refused {
        error,
        then,
        buf: (),
    }
}

fn refused_dir_list(refused: SubmitRefused) -> Refused<Continuation<io::Result<Vec<DirEntry>>>> {
    let SubmitRefused { error, then, .. } = refused;
    let Then::DirList(then) = then else {
        unreachable!("a list submission always carries Then::DirList")
    };
    Refused {
        error,
        then,
        buf: (),
    }
}

/// The platform's descriptor or handle as the engines' `usize`.
fn raw_file(file: RawFile) -> usize {
    file as usize
}

fn raw_sock(sock: RawSock) -> usize {
    sock as usize
}

/// A new file the engine opened for an operation, from its raw value.
#[cfg(unix)]
#[allow(unsafe_code)]
fn owned_file(raw: usize) -> OwnedFile {
    use std::os::fd::FromRawFd;
    // SAFETY: an open's or accept's result is a new descriptor the kernel opened for this
    // operation: no one else owns it.
    unsafe { OwnedFile::from_raw_fd(raw as std::os::fd::RawFd) }
}
#[cfg(windows)]
#[allow(unsafe_code)]
fn owned_file(raw: usize) -> OwnedFile {
    use std::os::windows::io::FromRawHandle;
    // SAFETY: the handle was just opened for this operation: no one else owns it.
    unsafe { OwnedFile::from_raw_handle(raw as std::os::windows::io::RawHandle) }
}
#[cfg(unix)]
fn owned_sock(raw: usize) -> OwnedSock {
    owned_file(raw)
}
#[cfg(windows)]
#[allow(unsafe_code)]
fn owned_sock(raw: usize) -> OwnedSock {
    use std::os::windows::io::FromRawSocket;
    // SAFETY: the socket was just made for this accept: no one else owns it.
    unsafe { OwnedSock::from_raw_socket(raw as std::os::windows::io::RawSocket) }
}

pub(crate) fn map_graph_error(error: GraphError) -> io::Error {
    match error {
        GraphError::Closed => io::Error::other(error),
        other => io::Error::new(io::ErrorKind::InvalidInput, other),
    }
}

#[cfg(windows)]
type LegacyParts = (Arc<IoShared>, Arc<StageGraph<(), dyn Timeline>>);

fn open_platform(options: &AsyncIoOptions, partitions: usize) -> io::Result<Platform> {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        Platform::choose(options, || {
            uring::UringTransport::native(options, partitions)
        })
    }
    #[cfg(windows)]
    {
        let _ = partitions;
        let sys: Arc<dyn win::sys::Sys> = Arc::new(win::real::RealSys::new());
        win::Engine::new(sys, options, MAX_PIECE)
    }
}

#[cfg(any(target_os = "linux", target_os = "android"))]
#[allow(
    clippy::result_large_err,
    reason = "SubmitRefused returns Buf inline so both hot-path submissions and refusals avoid heap allocation"
)]
fn submit_uring(
    engine: &stages::IoStageEngine<uring::UringTransport>,
    request: Request,
    buf: Buf,
    then: Then,
    limit: Option<Duration>,
) -> Result<OpId, SubmitRefused> {
    use stages::{BlockingOpKind, IoQuantum};
    use transport::{DirectKind, MultiPieceKind, PrimitiveOp};

    let _hot = HotScope::enter();
    let start_staged = |quantum: IoQuantum| -> Result<OpId, SubmitRefused> {
        engine.start_quantum(quantum, None).map_err(|(error, q)| {
            let (then, buf) = q.into_parts();
            SubmitRefused { error, buf, then }
        })
    };

    let (op, kind) = match request {
        Request::Read {
            file,
            offset,
            piece,
        } => {
            let total = buf.len();
            (
                PrimitiveOp::ReadPiece {
                    file,
                    offset,
                    buf_offset: 0,
                    len: total.min(piece),
                },
                DirectKind::Transfer {
                    kind: MultiPieceKind::Read { file, offset },
                    total,
                    piece_size: piece,
                },
            )
        }
        Request::Write { file, offset } => {
            let total = buf.write_len();
            (
                PrimitiveOp::WritePiece {
                    file,
                    offset,
                    buf_offset: 0,
                    len: total.min(MAX_PIECE),
                },
                DirectKind::Transfer {
                    kind: MultiPieceKind::Write { file, offset },
                    total,
                    piece_size: MAX_PIECE,
                },
            )
        }
        Request::Send { sock, piece } => {
            let total = buf.write_len();
            (
                PrimitiveOp::SendPiece {
                    sock,
                    buf_offset: 0,
                    len: total.min(piece),
                },
                DirectKind::Transfer {
                    kind: MultiPieceKind::Send { sock },
                    total,
                    piece_size: piece,
                },
            )
        }
        Request::SendVectored { sock, piece } => {
            let total = buf.write_len();
            (
                PrimitiveOp::SendVectoredPiece {
                    sock,
                    buf_offset: 0,
                    len: total.min(piece),
                },
                DirectKind::Transfer {
                    kind: MultiPieceKind::SendVectored { sock },
                    total,
                    piece_size: piece,
                },
            )
        }
        Request::Recv { sock } => (PrimitiveOp::Recv { sock }, DirectKind::SingleFills),
        Request::Accept { listener } => (PrimitiveOp::Accept { listener }, DirectKind::Single),
        Request::SendTo { sock, to } => (PrimitiveOp::SendTo { sock, to }, DirectKind::Single),
        Request::SendUdp { sock, meta } => {
            (PrimitiveOp::SendUdp { sock, meta }, DirectKind::Single)
        }
        Request::RecvUdp { sock } => (PrimitiveOp::RecvUdp { sock }, DirectKind::Single),
        Request::RecvTls { sock } => (PrimitiveOp::RecvTls { sock }, DirectKind::Single),
        Request::SendTlsControl { sock, record_type } => (
            PrimitiveOp::SendTlsControl { sock, record_type },
            DirectKind::Single,
        ),
        Request::Connect { sock, to } => (PrimitiveOp::Connect { sock, to }, DirectKind::Single),
        Request::Open { path, spec } => (PrimitiveOp::Open { path, spec }, DirectKind::Single),
        Request::OpenAt { path, flags, mode } => (
            PrimitiveOp::OpenRaw { path, flags, mode },
            DirectKind::Single,
        ),
        Request::Rename { from, to } => (PrimitiveOp::Rename { from, to }, DirectKind::Single),
        Request::RenameDurable { from, to } => {
            return start_staged(IoQuantum::rename_durable(from, to, then));
        }
        Request::FileLen { file } => (PrimitiveOp::FileLen { file }, DirectKind::Single),
        Request::SyncData { file } => (
            PrimitiveOp::SyncFile {
                file,
                data_only: true,
            },
            DirectKind::Single,
        ),
        Request::SyncAll { file } => (
            PrimitiveOp::SyncFile {
                file,
                data_only: false,
            },
            DirectKind::Single,
        ),
        Request::Truncate { file, len } => {
            if engine.transport().supports_ftruncate() {
                (PrimitiveOp::Ftruncate { file, len }, DirectKind::Single)
            } else {
                return start_staged(IoQuantum::blocking(
                    BlockingOpKind::Ftruncate { file, len },
                    None,
                    then,
                ));
            }
        }
        Request::Unlink { path } => (PrimitiveOp::Unlink { path }, DirectKind::Single),
        Request::ListDir { path } => return start_staged(IoQuantum::list_dir(path, then)),
        Request::CreateDir { path } => (PrimitiveOp::Mkdir { path }, DirectKind::Single),
        Request::CreateDirAll { path } => {
            return start_staged(IoQuantum::create_dir_all(path, then));
        }
    };
    engine
        .submit_direct(op, buf, kind, then, limit, None)
        .map(stages::DirectSubmitResult::op_id)
}

#[cfg(any(target_os = "linux", target_os = "android"))]
#[allow(
    clippy::result_large_err,
    reason = "SubmitRefused returns Buf inline so both hot-path submissions and refusals avoid heap allocation"
)]
fn submit_positional(
    engine: &stages::IoStageEngine<positional::EpollTransport>,
    options: &AsyncIoOptions,
    request: Request,
    buf: Buf,
    then: Then,
    limit: Option<Duration>,
) -> Result<OpId, SubmitRefused> {
    use stages::{BlockingOpKind, IoQuantum};
    use transport::{DirectKind, MultiPieceKind, PrimitiveOp};

    let _hot = HotScope::enter();
    let start_staged = |quantum: IoQuantum| -> Result<OpId, SubmitRefused> {
        engine.start_quantum(quantum, None).map_err(|(error, q)| {
            let (then, buf) = q.into_parts();
            SubmitRefused { error, buf, then }
        })
    };
    let max_piece = engine.transport().max_piece();

    let (op, kind) = match request {
        Request::Read {
            file,
            offset,
            piece,
        } => {
            let total = buf.len();
            let piece_size = piece.min(max_piece);
            let deadline = limit.map(|d| options.clock.now() + d);
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Read {
                    file,
                    offset,
                    piece_size,
                    total,
                    moved: 0,
                    deadline,
                },
                Some(buf),
                then,
            ));
        }
        Request::Write { file, offset } => {
            let total = buf.write_len();
            let piece_size = options.write_piece.min(max_piece);
            let deadline = limit.map(|d| options.clock.now() + d);
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Write {
                    file,
                    offset,
                    piece_size,
                    total,
                    moved: 0,
                    deadline,
                },
                Some(buf),
                then,
            ));
        }
        Request::Open { path, spec } => {
            if let Err(error) = check_path(&path) {
                return Err(SubmitRefused { error, buf, then });
            }
            let deadline = limit.map(|d| options.clock.now() + d);
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Open {
                    path,
                    spec,
                    attempt: 0,
                    deadline,
                },
                None,
                then,
            ));
        }
        Request::OpenAt { path, flags, mode } => {
            if let Err(error) = check_path(&path) {
                return Err(SubmitRefused { error, buf, then });
            }
            let deadline = limit.map(|d| options.clock.now() + d);
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::OpenRaw {
                    path,
                    flags,
                    mode,
                    attempt: 0,
                    deadline,
                },
                None,
                then,
            ));
        }
        Request::Rename { from, to } => {
            if let Err(error) = check_path(&from).and_then(|()| check_path(&to)) {
                return Err(SubmitRefused { error, buf, then });
            }
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::Rename { from, to },
                    fills: false,
                },
                None,
                then,
            ));
        }
        Request::RenameDurable { from, to } => {
            if let Err(error) = check_path(&from).and_then(|()| check_path(&to)) {
                return Err(SubmitRefused { error, buf, then });
            }
            return start_staged(IoQuantum::rename_durable(from, to, then));
        }
        Request::FileLen { file } => {
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::FileLen { file },
                    fills: false,
                },
                None,
                then,
            ));
        }
        Request::SyncData { file } => {
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::SyncFile {
                        file,
                        data_only: true,
                    },
                    fills: false,
                },
                None,
                then,
            ));
        }
        Request::SyncAll { file } => {
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::SyncFile {
                        file,
                        data_only: false,
                    },
                    fills: false,
                },
                None,
                then,
            ));
        }
        Request::Truncate { file, len } => {
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Ftruncate { file, len },
                None,
                then,
            ));
        }
        Request::Unlink { path } => {
            if let Err(error) = check_path(&path) {
                return Err(SubmitRefused { error, buf, then });
            }
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::Unlink { path },
                    fills: false,
                },
                None,
                then,
            ));
        }
        Request::ListDir { path } => {
            if let Err(error) = check_path(&path) {
                return Err(SubmitRefused { error, buf, then });
            }
            return start_staged(IoQuantum::list_dir(path, then));
        }
        Request::CreateDir { path } => {
            if let Err(error) = check_path(&path) {
                return Err(SubmitRefused { error, buf, then });
            }
            return start_staged(IoQuantum::blocking(
                BlockingOpKind::Single {
                    op: PrimitiveOp::Mkdir { path },
                    fills: false,
                },
                None,
                then,
            ));
        }
        Request::CreateDirAll { path } => {
            if let Err(error) = check_path(&path) {
                return Err(SubmitRefused { error, buf, then });
            }
            return start_staged(IoQuantum::create_dir_all(path, then));
        }
        Request::Send { sock, piece } => {
            let total = buf.write_len();
            let piece_size = piece.min(max_piece);
            (
                PrimitiveOp::SendPiece {
                    sock,
                    buf_offset: 0,
                    len: total.min(piece_size),
                },
                DirectKind::Transfer {
                    kind: MultiPieceKind::Send { sock },
                    total,
                    piece_size,
                },
            )
        }
        Request::SendVectored { sock, piece } => {
            let total = buf.write_len();
            let piece_size = piece.min(max_piece);
            (
                PrimitiveOp::SendVectoredPiece {
                    sock,
                    buf_offset: 0,
                    len: total.min(piece_size),
                },
                DirectKind::Transfer {
                    kind: MultiPieceKind::SendVectored { sock },
                    total,
                    piece_size,
                },
            )
        }
        Request::Recv { sock } => (PrimitiveOp::Recv { sock }, DirectKind::SingleFills),
        Request::Accept { listener } => (PrimitiveOp::Accept { listener }, DirectKind::Single),
        Request::SendTo { sock, to } => (PrimitiveOp::SendTo { sock, to }, DirectKind::Single),
        Request::SendUdp { sock, meta } => {
            (PrimitiveOp::SendUdp { sock, meta }, DirectKind::Single)
        }
        Request::RecvUdp { sock } => (PrimitiveOp::RecvUdp { sock }, DirectKind::Single),
        Request::RecvTls { sock } => (PrimitiveOp::RecvTls { sock }, DirectKind::Single),
        Request::SendTlsControl { sock, record_type } => (
            PrimitiveOp::SendTlsControl { sock, record_type },
            DirectKind::Single,
        ),
        Request::Connect { sock, to } => (PrimitiveOp::Connect { sock, to }, DirectKind::Single),
    };
    engine
        .submit_direct(op, buf, kind, then, limit, None)
        .map(stages::DirectSubmitResult::op_id)
}

impl AsyncIo {
    /// Opens an [`AsyncIo`] whose internal `StageGraph` work-pool partitions attach directly to
    /// `lattice`. Thread safe.
    ///
    /// Partition count uses `options.partitions` when set, otherwise
    /// `lattice.active_workers().max(1).min(options.max_rings)`.
    pub fn attached(
        lattice: &ControlPlaneLattice,
        options: AsyncIoOptions,
    ) -> io::Result<Arc<Self>> {
        options.check()?;
        let partitions = options
            .partitions
            .unwrap_or_else(|| lattice.active_workers().max(1).min(options.max_rings));
        let partitions =
            NonZeroUsize::new(partitions).expect("validated partitions is always at least 1");
        let engine = open_platform(&options, partitions.get())?;
        Self::build_with(engine, options, Some((lattice, partitions)))
    }

    /// Opens an unattached [`AsyncIo`] with one partition, driven through [`source`](Self::source),
    /// [`LatticeSource`], or hand-driven [`reap`](Self::reap) + [`pull`](LatticeSource::pull).
    /// Thread safe.
    pub fn unattached(options: AsyncIoOptions) -> io::Result<Arc<Self>> {
        options.check()?;
        let engine = open_platform(&options, 1)?;
        Self::build_with(engine, options, None)
    }

    /// Opens an unattached [`AsyncIo`] with default [`AsyncIoOptions`]. Thread safe.
    pub fn open() -> io::Result<Arc<Self>> {
        Self::unattached(AsyncIoOptions::default())
    }

    /// Opens an unattached [`AsyncIo`] with caller-supplied [`AsyncIoOptions`]. Thread safe.
    pub fn open_with_options(options: AsyncIoOptions) -> io::Result<Arc<Self>> {
        Self::unattached(options)
    }

    /// Returns the single [`LatticeSource`] for an unattached instance, or `None` when built with
    /// [`attached`](Self::attached). Thread safe.
    pub fn source(&self) -> Option<Arc<dyn LatticeSource>> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.source(),
            AsyncIoInner::Positional(engine) => engine.source(),
        }
        #[cfg(windows)]
        {
            self.graph.source()
        }
    }

    /// Stops accepting new submissions and keeps work sources open until [`pending`](Self::pending)
    /// reaches zero, then completes the underlying `StageGraph` gracefully. Idempotent and thread
    /// safe.
    pub fn complete_gracefully(&self) {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.complete_gracefully(),
            AsyncIoInner::Positional(engine) => engine.complete_gracefully(),
        }
        #[cfg(windows)]
        {
            self.shared.closing.store(true, Ordering::SeqCst);
            self.shared.try_finish_graceful();
        }
    }

    /// Forced immediate shutdown: refuses new submissions, completes the underlying `StageGraph`,
    /// and gives up any un-handed-out ready frames (sending alive frames to
    /// [`AsyncIoOptions::dead_letters`] with [`DeadLetterReason::SourceDropped`] and dropping dead
    /// frames plainly without calling any frame lifecycle method). Idempotent and thread safe.
    pub fn complete(&self) {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.complete(),
            AsyncIoInner::Positional(engine) => engine.complete(),
        }
        #[cfg(windows)]
        {
            self.shared.closing.store(true, Ordering::SeqCst);
            self.shared.forced_closed.store(true, Ordering::SeqCst);
            self.shared.graph_completed.store(true, Ordering::Release);
            self.graph.complete();
            self.shared.compat_downstream.complete();
            self.shared.drain_completed_give_up();
        }
    }

    #[cfg(all(test, unix))]
    fn from_engine(engine: Platform) -> Arc<Self> {
        Self::from_engine_with(engine, AsyncIoOptions::default())
    }

    /// Builds an unattached `AsyncIo` around `engine` with validated `options` (tests).
    #[cfg(test)]
    fn from_engine_with(engine: Platform, options: AsyncIoOptions) -> Arc<Self> {
        Self::build_with(engine, options, None).expect("validated test options")
    }

    #[cfg(windows)]
    fn build_legacy(
        engine: LegacyEngine,
        options: &AsyncIoOptions,
        attached: Option<(&ControlPlaneLattice, NonZeroUsize)>,
    ) -> io::Result<LegacyParts> {
        let pacing = if options.poll_pacing_base.is_zero() && options.poll_pacing_max.is_zero() {
            None
        } else {
            Some(
                KeyPacing::with_windows(options.poll_pacing_base, options.poll_pacing_max)
                    .expect("validated poll pacing windows"),
            )
        };
        let queue = MpscQueue::<FrameBox>::with_pool(options.work_pool_chunk_size, 2);
        let shared = Arc::new(IoShared {
            engine,
            pending: AtomicUsize::new(0),
            unreaped: AtomicUsize::new(0),
            events: AtomicU64::new(0),
            panicked: AtomicUsize::new(0),
            closing: AtomicBool::new(false),
            forced_closed: AtomicBool::new(false),
            give_up_needed: AtomicBool::new(false),
            graph_completed: AtomicBool::new(false),
            pacing,
            poll_gate: SourceCell::new(()),
            completed_producer: queue.producer(),
            completed_consumer: SourceCell::new(queue.consumer()),
            compat_downstream: DownstreamSlot::new(),
            dead_letters: options.dead_letters.clone(),
            graph: OnceLock::new(),
        });

        let lanes = Arc::new(
            LanePool::new(vec![Arc::new(transport::IoTimeline::new("io"))])
                .expect("single timeline lane pool is always valid"),
        );
        let mut spec = StageGraphSpec::new();
        spec.set_chunk_size(options.work_pool_chunk_size)
            .set_pooled_frames(options.frame_pool_capacity)
            .set_pooled_runs(options.frame_pool_capacity);
        let readiness_shared = shared.clone();
        spec.set_readiness(move |_partition, limit, emit| {
            readiness_shared.run_readiness(limit, emit);
        });
        let runtime = GraphRuntime {
            lanes,
            clock: options.clock.clone(),
            retries: Arc::new(RetryCounts::default()),
            retry_backstop: options.retry_backstop,
        };
        let graph = match attached {
            Some((lattice, partitions)) => {
                StageGraph::new(spec, Vec::new(), runtime, lattice, partitions, |(), _| {})
            }
            None => StageGraph::new_unattached(spec, Vec::new(), runtime, |(), _| {}),
        }
        .map_err(map_graph_error)?;
        if let Some(handle) = options.dead_letters.clone() {
            let _ = graph.set_dead_letters(handle);
        }
        let _ = shared.graph.set(Arc::downgrade(&graph));
        Ok((shared, graph))
    }

    fn build_with(
        engine: Platform,
        options: AsyncIoOptions,
        attached: Option<(&ControlPlaneLattice, NonZeroUsize)>,
    ) -> io::Result<Arc<Self>> {
        let is_attached = attached.is_some();
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            let inner = match engine {
                Platform::Uring(transport) => {
                    let transport = Arc::new(transport);
                    let stage_engine = match attached {
                        Some((lattice, _partitions)) => {
                            stages::IoStageEngine::attached(transport, lattice, &options)?
                        }
                        None => stages::IoStageEngine::unattached(transport, &options)?,
                    };
                    AsyncIoInner::Uring(stage_engine)
                }
                Platform::Positional(transport) => {
                    let transport = Arc::new(transport);
                    let stage_engine = match attached {
                        Some((lattice, _partitions)) => {
                            stages::IoStageEngine::attached(transport, lattice, &options)?
                        }
                        None => stages::IoStageEngine::unattached(transport, &options)?,
                    };
                    AsyncIoInner::Positional(stage_engine)
                }
            };
            Ok(Arc::new(Self {
                inner,
                options,
                attached: is_attached,
            }))
        }
        #[cfg(windows)]
        {
            let (shared, graph) = Self::build_legacy(engine, &options, attached)?;
            Ok(Arc::new(Self {
                shared,
                graph,
                options,
                attached: is_attached,
            }))
        }
    }

    #[cfg(test)]
    pub(crate) fn unreaped_count(&self) -> usize {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.unreaped_count(),
            AsyncIoInner::Positional(engine) => engine.unreaped_count(),
        }
        #[cfg(windows)]
        {
            self.shared.unreaped.load(Ordering::Acquire)
        }
    }

    #[cfg(test)]
    pub(crate) fn pacing(&self) -> Option<&KeyPacing> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.pacing(),
            AsyncIoInner::Positional(engine) => engine.pacing(),
        }
        #[cfg(windows)]
        {
            self.shared.pacing.as_ref()
        }
    }

    /// The piece of a read: the operation's own, checked, or the `AsyncIo`'s.
    fn read_piece_of(&self, options: ReadOptions) -> io::Result<usize> {
        options.piece.map_or(Ok(self.options.read_piece), |piece| {
            check_piece("ReadOptions::piece", piece).map(|()| piece)
        })
    }

    #[cfg(windows)]
    fn reap_legacy(shared: &IoShared) -> usize {
        if shared.unreaped.load(Ordering::Acquire) == 0
            || shared.forced_closed.load(Ordering::Acquire)
        {
            return 0;
        }
        let Some(_poll_guard) = shared.poll_gate.try_enter() else {
            return 0;
        };
        if shared.unreaped.load(Ordering::Acquire) == 0
            || shared.forced_closed.load(Ordering::Acquire)
        {
            return 0;
        }
        take_lost();
        let enclosing = save_stray();

        let mut reaped = 0usize;
        let mut lost_pending = 0usize;
        shared.engine.poll(&mut || true, &mut |frame| {
            reaped += 1;
            if is_lost(&frame) {
                lost_pending += 1;
                return true;
            }
            if shared.forced_closed.load(Ordering::Acquire) {
                lost_pending += 1;
                give_up(frame, shared.dead_letters.as_ref());
                return true;
            }
            let _ = shared.completed_producer.offer(frame);
            true
        });
        let lost = take_lost();
        if lost > 0 {
            shared.panicked.fetch_add(lost, Ordering::Relaxed);
        }
        if reaped > 0 {
            shared.unreaped.fetch_sub(reaped, Ordering::AcqRel);
        }
        if lost_pending > 0 {
            let prev = shared.pending.fetch_sub(lost_pending, Ordering::SeqCst);
            if prev == lost_pending && shared.closing.load(Ordering::SeqCst) {
                shared.try_finish_graceful();
            }
        }
        fence(Ordering::SeqCst);
        if shared.forced_closed.load(Ordering::SeqCst)
            || shared.give_up_needed.load(Ordering::SeqCst)
        {
            shared.drain_completed_give_up();
        }
        check_stray(enclosing);
        reaped
    }

    /// Reaps once, by the caller: drains every ended operation from the engine and queues its
    /// continuation frame for [`pull`](LatticeSource::pull) and `request`. Returns how many
    /// operations it reaped, counting those whose continuation panicked (no frame comes out for
    /// them). Returns 0 at once if another reap or readiness poll is inside. In a debug build it
    /// panics, after its counts are done, on a completion that belongs to no operation.
    pub fn reap(&self) -> usize {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.reap(),
            AsyncIoInner::Positional(engine) => engine.reap(),
        }
        #[cfg(windows)]
        {
            Self::reap_legacy(&self.shared)
        }
    }

    /// Operations whose continuation panicked while the engine reaped them: the panic was caught where the operation
    /// had already left the engine (it did not unwind through it), the operation's frame is dropped by the reap (no consumer sees
    /// it), and the operations behind it were reaped all the same.
    pub fn panicked(&self) -> usize {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.panicked(),
            AsyncIoInner::Positional(engine) => engine.panicked(),
        }
        #[cfg(windows)]
        {
            self.shared.panicked.load(Ordering::Relaxed)
        }
    }

    #[allow(
        clippy::result_large_err,
        reason = "SubmitRefused returns Buf inline so both hot-path submissions and refusals avoid heap allocation"
    )]
    fn submit(&self, request: Request, buf: Buf, then: Then) -> Result<(), SubmitRefused> {
        self.submit_with(request, buf, then, None).map(|_| ())
    }

    #[cfg(windows)]
    #[allow(
        clippy::result_large_err,
        reason = "SubmitRefused returns Buf inline so both hot-path submissions and refusals avoid heap allocation"
    )]
    fn submit_legacy(
        &self,
        shared: &IoShared,
        request: Request,
        buf: Buf,
        then: Then,
        limit: Option<Duration>,
    ) -> Result<OpId, SubmitRefused> {
        let _hot = HotScope::enter();
        if shared.closing.load(Ordering::Acquire) || self.is_complete() {
            return Err(SubmitRefused {
                error: io::Error::other("this AsyncIo is complete"),
                buf,
                then,
            });
        }
        // Counted before re-checking `closing` (Dekker ordering with `complete_gracefully`) and
        // before the engine sees the operation, so a poll never finds an end that is not pending.
        shared.pending.fetch_add(1, Ordering::SeqCst);
        shared.unreaped.fetch_add(1, Ordering::AcqRel);
        // Undoes the counts if closing raced, or if the engine refuses or unwinds before taking ownership.
        let counted = Uncount {
            shared,
            taken: Cell::new(false),
        };
        if shared.closing.load(Ordering::SeqCst) || self.is_complete() {
            return Err(SubmitRefused {
                error: io::Error::other("this AsyncIo is complete"),
                buf,
                then,
            });
        }
        let started = shared
            .engine
            .submit(request, buf, then, limit, &counted.taken);
        if started.is_ok() {
            std::mem::forget(counted);
            // Something new for pacing to observe, counted after the engine holds the operation.
            shared.events.fetch_add(1, Ordering::Release);
        }
        started
    }

    #[allow(
        clippy::result_large_err,
        reason = "SubmitRefused returns Buf inline so both hot-path submissions and refusals avoid heap allocation"
    )]
    fn submit_with(
        &self,
        request: Request,
        buf: Buf,
        then: Then,
        limit: Option<Duration>,
    ) -> Result<OpId, SubmitRefused> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => submit_uring(engine, request, buf, then, limit),
            AsyncIoInner::Positional(engine) => {
                submit_positional(engine, &self.options, request, buf, then, limit)
            }
        }
        #[cfg(windows)]
        {
            self.submit_legacy(&self.shared, request, buf, then, limit)
        }
    }

    /// Reads up to `buf.bytes.len()` bytes at `offset` of `file`.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn read(
        &self,
        file: RawFile,
        offset: u64,
        buf: IoBuf,
        then: IoThen,
    ) -> Result<(), Refused<IoThen, IoBuf>> {
        if buf.bytes.is_empty() {
            return Err(Refused {
                error: invalid("a read into an empty buffer"),
                then,
                buf,
            });
        }
        if let Err(error) = validate_offset_len(offset, buf.bytes.len()) {
            return Err(Refused { error, then, buf });
        }
        let file = raw_file(file);
        let piece = self.options.read_piece;
        self.submit(
            Request::Read {
                file,
                offset,
                piece,
            },
            buf.into(),
            Then::Io(then),
        )
        .map_err(refused_io)
    }

    /// As [`read`](Self::read), with `options`: [`ReadOptions::piece`] sets the size of this
    /// read's pieces (a direct file can read whole up to [`MAX_PIECE`] while a buffered one
    /// keeps small pieces); a bad one is refused, naming it, and nothing starts.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn read_with(
        &self,
        file: RawFile,
        offset: u64,
        buf: IoBuf,
        options: ReadOptions,
        then: IoThen,
    ) -> Result<(), Refused<IoThen, IoBuf>> {
        if buf.bytes.is_empty() {
            return Err(Refused {
                error: invalid("a read into an empty buffer"),
                then,
                buf,
            });
        }
        if let Err(error) = validate_offset_len(offset, buf.bytes.len()) {
            return Err(Refused { error, then, buf });
        }
        let piece = match self.read_piece_of(options) {
            Ok(piece) => piece,
            Err(error) => return Err(Refused { error, then, buf }),
        };
        let file = raw_file(file);
        self.submit(
            Request::Read {
                file,
                offset,
                piece,
            },
            buf.into(),
            Then::Io(then),
        )
        .map_err(refused_io)
    }

    /// Reads into memory the caller owns: up to `buf.len()` bytes at `offset` of `file`, straight
    /// into the region `buf` addresses (a pinned arena, say), with no copy. `buf` belongs to the
    /// operation until it ends and comes back in the [`IoDoneOwned`] that `then` receives, whether
    /// the read succeeded or failed.
    ///
    /// The result is as [`read`](Self::read)'s: `Ok(n)` with `n` the region's length, or less if
    /// the file ended after some bytes (the first `n` bytes of the region are the file's); a read
    /// that finds no bytes at all fails with `UnexpectedEof`. The region is cut into pieces as a
    /// `read`'s buffer is, and the pieces land at their own offsets. A submission that returns `Err`
    /// started nothing: `buf` and `then` are returned intact in [`Refused`] without running, and
    /// an empty region is refused. `then` runs once the read was submitted, unless the `AsyncIo` is
    /// dropped with the read in flight (it never runs then). If the engine can no longer tell
    /// whether the kernel still writes the region (a ring that broke), it leaks `buf`: `then` runs
    /// with `buf` `None` and the ring's failure as the result (see [`IoMemory`]).
    pub fn read_into<B: IoMemory>(
        &self,
        file: RawFile,
        offset: u64,
        buf: B,
        then: Continuation<IoDoneOwned<B>>,
    ) -> Result<(), Refused<Continuation<IoDoneOwned<B>>, B>> {
        self.read_into_with(file, offset, buf, ReadOptions::default(), then)
    }

    /// As [`read_into`](Self::read_into), with `options`: [`ReadOptions::piece`] sets the size of
    /// this read's pieces (a pinned region read from a direct file can go whole, up to
    /// [`MAX_PIECE`] at a time); a bad one is refused, naming it, and nothing starts.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn read_into_with<B: IoMemory>(
        &self,
        file: RawFile,
        offset: u64,
        mut buf: B,
        options: ReadOptions,
        then: Continuation<IoDoneOwned<B>>,
    ) -> Result<(), Refused<Continuation<IoDoneOwned<B>>, B>> {
        if buf.is_empty() {
            return Err(Refused {
                error: invalid("a read into an empty region"),
                then,
                buf,
            });
        }
        if let Err(error) = validate_offset_len(offset, buf.len()) {
            return Err(Refused { error, then, buf });
        }
        let piece = match self.read_piece_of(options) {
            Ok(piece) => piece,
            Err(error) => return Err(Refused { error, then, buf }),
        };
        let region = Region::of(&mut buf);
        let file = raw_file(file);
        // `OwnedParts` keeps `buf` alive and in place until the operation ends, and unpacks both
        // `buf` and `then` back out if the engine refuses the submission.
        let then = Then::owned(buf, then);
        self.submit(
            Request::Read {
                file,
                offset,
                piece,
            },
            Buf::Region(region),
            then,
        )
        .map_err(refused_owned::<B>)
    }

    /// Writes `buf.bytes[..buf.filled]` at `offset` of `file`.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn write(
        &self,
        file: RawFile,
        offset: u64,
        buf: IoBuf,
        then: IoThen,
    ) -> Result<(), Refused<IoThen, IoBuf>> {
        if buf.filled == 0 || buf.filled > buf.bytes.len() {
            return Err(Refused {
                error: invalid("a write needs 1..=bytes.len() bytes to write"),
                then,
                buf,
            });
        }
        if let Err(error) = validate_offset_len(offset, buf.filled) {
            return Err(Refused { error, then, buf });
        }
        let file = raw_file(file);
        self.submit(Request::Write { file, offset }, buf.into(), Then::Io(then))
            .map_err(refused_io)
    }

    /// Writes all `buf.len()` bytes from memory the caller owns at `offset` of `file`, straight
    /// from the region `buf` addresses (a pinned host arena or mapped region, say), with no copy.
    /// `buf` belongs to the operation until it ends and comes back in the [`IoDoneOwned`] that
    /// `then` receives, whether the write succeeded or failed.
    ///
    /// The result is as [`write`](Self::write)'s: `Ok(n)` with `n == buf.len()` once every byte
    /// moved, or an error (`WriteZero` if the kernel wrote nothing). [`IoDoneOwned::filled`] holds
    /// the total bytes written (`n` on success, or the bytes written before the failure on error).
    /// On the positional engine and on Windows the region is written in pieces of at most
    /// [`AsyncIoOptions::write_piece`]; io_uring does not cut writes below [`MAX_PIECE`]. A
    /// submission that returns `Err` started nothing: `buf` and `then` are returned intact in
    /// [`Refused`] without running, and an empty region or an `offset + buf.len()` that overflows
    /// `u64` is refused with `InvalidInput`. `then` runs once the write was submitted, unless the
    /// `AsyncIo` is dropped with the write in flight (it never runs then). If the engine can no
    /// longer tell whether the kernel still reads the region (a ring that broke), it leaks `buf`:
    /// `then` runs with `buf` `None` and the ring's failure as the result (see [`IoMemory`]).
    pub fn write_from<B: IoMemory>(
        &self,
        file: RawFile,
        offset: u64,
        mut buf: B,
        then: Continuation<IoDoneOwned<B>>,
    ) -> Result<(), Refused<Continuation<IoDoneOwned<B>>, B>> {
        let len = buf.len();
        if len == 0 {
            return Err(Refused {
                error: invalid("a write from an empty region"),
                then,
                buf,
            });
        }
        if u64::try_from(len)
            .ok()
            .and_then(|n| offset.checked_add(n))
            .is_none()
        {
            return Err(Refused {
                error: io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("write offset {offset} + length {len} overflows u64"),
                ),
                then,
                buf,
            });
        }
        let region = Region::of(&mut buf);
        let file = raw_file(file);
        // `OwnedParts` keeps `buf` alive and in place until the operation ends, and unpacks both
        // `buf` and `then` back out if the engine refuses the submission.
        let then = Then::owned(buf, then);
        self.submit(Request::Write { file, offset }, Buf::Region(region), then)
            .map_err(refused_owned::<B>)
    }

    /// Sends `buf.bytes[..buf.filled]` on a connected socket.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn send(
        &self,
        socket: RawSock,
        buf: IoBuf,
        then: IoThen,
    ) -> Result<(), Refused<IoThen, IoBuf>> {
        if buf.filled > buf.bytes.len() {
            return Err(Refused {
                error: invalid("filled is beyond the buffer"),
                then,
                buf,
            });
        }
        let sock = raw_sock(socket);
        let piece = self.options.send_piece;
        self.submit(Request::Send { sock, piece }, buf.into(), Then::Io(then))
            .map_err(refused_io)
    }

    /// Receives into `buf.bytes` from a connected socket; `Ok(0)` is the peer's end of stream.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn recv(
        &self,
        socket: RawSock,
        buf: IoBuf,
        then: IoThen,
    ) -> Result<(), Refused<IoThen, IoBuf>> {
        let sock = raw_sock(socket);
        self.submit(Request::Recv { sock }, buf.into(), Then::Io(then))
            .map_err(refused_io)
    }

    /// As [`send`](Self::send), bounded by `options`, and returning the [`OpId`] that
    /// [`cancel`](Self::cancel) takes. The buffer comes back in the [`IoDone`] whatever ended the
    /// operation. A send that ends early (limit or cancel) reports the bytes already sent in its
    /// error ([`Cancelled::moved_of`], [`LimitPassed::moved_of`]); the stream is then at a position
    /// only that count tells, and is best closed. The limit covers the whole send, every piece of
    /// it.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn send_with(
        &self,
        socket: RawSock,
        buf: IoBuf,
        options: OpOptions,
        then: IoThen,
    ) -> Result<OpId, Refused<IoThen, IoBuf>> {
        if buf.filled > buf.bytes.len() {
            return Err(Refused {
                error: invalid("filled is beyond the buffer"),
                then,
                buf,
            });
        }
        let piece = self.options.send_piece;
        let sock = raw_sock(socket);
        self.submit_with(
            Request::Send { sock, piece },
            buf.into(),
            Then::Io(then),
            options.limit,
        )
        .map_err(refused_io)
    }

    /// As [`send_with`](Self::send_with), delivering [`IoDone`] directly into a reusable
    /// [`IoFrame`] without allocating a boxed closure.
    ///
    /// On refusal nothing starts, and `frame` and `buf` are returned intact in [`Refused`].
    pub fn send_frame_with<F: IoFrame<IoDone>>(
        &self,
        socket: RawSock,
        buf: IoBuf,
        options: OpOptions,
        frame: TypedFrame<F>,
    ) -> Result<OpId, Refused<TypedFrame<F>, IoBuf>> {
        if buf.filled > buf.bytes.len() {
            return Err(Refused {
                error: invalid("filled is beyond the buffer"),
                then: frame,
                buf,
            });
        }
        let piece = self.options.send_piece;
        let sock = raw_sock(socket);
        self.submit_with(
            Request::Send { sock, piece },
            buf.into(),
            Then::io_frame(frame),
            options.limit,
        )
        .map_err(refused_frame_io::<F>)
    }

    /// Sends all non-contiguous slices in `buf` on a connected socket (either a plain [`RawSock`]
    /// or a `&`[`KtlsSock`]), bounded by `options`, returning the [`OpId`] that
    /// [`cancel`](Self::cancel) takes.
    ///
    /// Each individual kernel submission window is clamped to at most
    /// [`AsyncIoOptions::send_piece`] bytes, advancing across short writes until all bytes move,
    /// an error occurs, the limit passes, or the operation is cancelled. Refuses an empty buffer,
    /// more than [`MAX_IO_SLICES`] slices, or a total byte length above [`MAX_PIECE`] before
    /// touching the engine, returning `then` and `buf` untouched in [`Refused`].
    #[allow(
        clippy::result_large_err,
        reason = "Refused returns the caller's inline VectoredBuf by value with zero allocation on refusal"
    )]
    pub fn send_vectored_with(
        &self,
        socket: impl AsTxSock,
        buf: VectoredBuf,
        options: OpOptions,
        then: Continuation<IoDoneVectored>,
    ) -> Result<OpId, Refused<Continuation<IoDoneVectored>, VectoredBuf>> {
        if let Err(error) = validate_vectored_buf(&buf) {
            return Err(Refused { error, then, buf });
        }
        let piece = self.options.send_piece;
        let sock = ktls::raw_tx_sock(&socket);
        self.submit_with(
            Request::SendVectored { sock, piece },
            buf.into(),
            Then::Vectored(then),
            options.limit,
        )
        .map_err(refused_vectored)
    }

    /// As [`send_vectored_with`](Self::send_vectored_with), delivering [`IoDoneVectored`] directly
    /// into a reusable [`IoFrame`] without allocating a boxed closure.
    ///
    /// On refusal nothing starts, and `frame` and `buf` are returned intact in [`Refused`].
    #[allow(
        clippy::result_large_err,
        reason = "Refused returns the caller's inline VectoredBuf and TypedFrame by value with zero allocation on refusal"
    )]
    pub fn send_vectored_frame_with<F: IoFrame<IoDoneVectored>>(
        &self,
        socket: impl AsTxSock,
        buf: VectoredBuf,
        options: OpOptions,
        frame: TypedFrame<F>,
    ) -> Result<OpId, Refused<TypedFrame<F>, VectoredBuf>> {
        if let Err(error) = validate_vectored_buf(&buf) {
            return Err(Refused {
                error,
                then: frame,
                buf,
            });
        }
        let piece = self.options.send_piece;
        let sock = ktls::raw_tx_sock(&socket);
        self.submit_with(
            Request::SendVectored { sock, piece },
            buf.into(),
            Then::vectored_frame(frame),
            options.limit,
        )
        .map_err(refused_frame_vectored::<F>)
    }

    /// As [`recv`](Self::recv), bounded by `options`, and returning the [`OpId`] that
    /// [`cancel`](Self::cancel) takes. A receive that ends early (limit or cancel) took no bytes
    /// from the socket (`filled` is 0, and the error's byte count is 0), and the socket is usable
    /// for the next one.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn recv_with(
        &self,
        socket: RawSock,
        buf: IoBuf,
        options: OpOptions,
        then: IoThen,
    ) -> Result<OpId, Refused<IoThen, IoBuf>> {
        let sock = raw_sock(socket);
        self.submit_with(
            Request::Recv { sock },
            buf.into(),
            Then::Io(then),
            options.limit,
        )
        .map_err(refused_io)
    }

    /// As [`recv_with`](Self::recv_with), delivering [`IoDone`] directly into a reusable
    /// [`IoFrame`] without allocating a boxed closure.
    ///
    /// On refusal nothing starts, and `frame` and `buf` are returned intact in [`Refused`].
    pub fn recv_frame_with<F: IoFrame<IoDone>>(
        &self,
        socket: RawSock,
        buf: IoBuf,
        options: OpOptions,
        frame: TypedFrame<F>,
    ) -> Result<OpId, Refused<TypedFrame<F>, IoBuf>> {
        let sock = raw_sock(socket);
        self.submit_with(
            Request::Recv { sock },
            buf.into(),
            Then::io_frame(frame),
            options.limit,
        )
        .map_err(refused_frame_io::<F>)
    }

    /// As [`accept`](Self::accept), bounded by `options`, and returning the [`OpId`] that
    /// [`cancel`](Self::cancel) takes. The listener accepts again afterwards.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn accept_with(
        &self,
        listener: RawSock,
        options: OpOptions,
        then: Continuation<io::Result<OwnedSock>>,
    ) -> Result<OpId, Refused<Continuation<io::Result<OwnedSock>>>> {
        let listener = raw_sock(listener);
        self.submit_with(
            Request::Accept { listener },
            IoBuf::default().into(),
            Then::Sock(then),
            options.limit,
        )
        .map_err(refused_sock)
    }

    /// As [`accept_with`](Self::accept_with), delivering `io::Result<OwnedSock>` directly into a
    /// reusable [`IoFrame`] without allocating a boxed closure.
    ///
    /// On refusal nothing starts, and `frame` is returned intact in [`Refused`].
    pub fn accept_frame_with<F: IoFrame<io::Result<OwnedSock>>>(
        &self,
        listener: RawSock,
        options: OpOptions,
        frame: TypedFrame<F>,
    ) -> Result<OpId, Refused<TypedFrame<F>>> {
        let listener = raw_sock(listener);
        self.submit_with(
            Request::Accept { listener },
            IoBuf::default().into(),
            Then::sock_frame(frame),
            options.limit,
        )
        .map_err(refused_frame_unit::<F>)
    }

    /// As [`connect`](Self::connect), bounded by `options`, and returning the [`OpId`] that
    /// [`cancel`](Self::cancel) takes. A connect that ends early leaves the socket in whatever
    /// state its handshake had reached: close it rather than reuse it.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn connect_with(
        &self,
        socket: RawSock,
        to: SocketAddr,
        options: OpOptions,
        then: Continuation<io::Result<()>>,
    ) -> Result<OpId, Refused<Continuation<io::Result<()>>>> {
        let sock = raw_sock(socket);
        self.submit_with(
            Request::Connect { sock, to },
            IoBuf::default().into(),
            Then::Unit(then),
            options.limit,
        )
        .map_err(refused_unit)
    }

    /// As [`connect_with`](Self::connect_with), delivering `io::Result<()>` directly into a
    /// reusable [`IoFrame`] without allocating a boxed closure.
    ///
    /// On refusal nothing starts, and `frame` is returned intact in [`Refused`].
    pub fn connect_frame_with<F: IoFrame<io::Result<()>>>(
        &self,
        socket: RawSock,
        to: SocketAddr,
        options: OpOptions,
        frame: TypedFrame<F>,
    ) -> Result<OpId, Refused<TypedFrame<F>>> {
        let sock = raw_sock(socket);
        self.submit_with(
            Request::Connect { sock, to },
            IoBuf::default().into(),
            Then::unit_frame(frame),
            options.limit,
        )
        .map_err(refused_frame_unit::<F>)
    }

    /// Asks for the operation `id` names to end early. A request: it returns at once, from any
    /// thread, and never waits for the operation. The operation's continuation then runs exactly
    /// once: with an error of kind `Other` for which [`Cancelled::is`] holds, or with its real result if it
    /// finished first. Cancelling an operation that has already ended does nothing, and never
    /// reaches a later operation that took its place. An id of another `AsyncIo` does nothing.
    pub fn cancel(&self, id: OpId) {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.cancel(id),
            AsyncIoInner::Positional(engine) => engine.cancel(id),
        }
        #[cfg(windows)]
        {
            self.shared.engine.cancel(id);
        }
    }

    /// Accepts one connection on a listening socket.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn accept(
        &self,
        listener: RawSock,
        then: Continuation<io::Result<OwnedSock>>,
    ) -> Result<(), Refused<Continuation<io::Result<OwnedSock>>>> {
        let listener = raw_sock(listener);
        self.submit(
            Request::Accept { listener },
            IoBuf::default().into(),
            Then::Sock(then),
        )
        .map_err(refused_sock)
    }

    /// Opens `path` as `spec` says. The file is opened for overlapped I/O on Windows. The open
    /// itself runs on the kernel's workers (io_uring) or the OS thread pool (Windows), not on the
    /// submitting worker.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn open_path(
        &self,
        path: &Path,
        spec: OpenSpec,
        then: Continuation<io::Result<OwnedFile>>,
    ) -> Result<(), Refused<Continuation<io::Result<OwnedFile>>>> {
        if !spec.read && !spec.write {
            return Err(Refused {
                error: invalid("a file is opened for reading, writing or both"),
                then,
                buf: (),
            });
        }
        let request = Request::Open {
            path: path.to_owned(),
            spec,
        };
        self.submit(request, IoBuf::default().into(), Then::File(then))
            .map_err(refused_file)
    }

    /// Opens `path` with `open(2)` `flags` (`O_CLOEXEC` is always added) and `mode` for a created
    /// file: for example `O_WRONLY | O_CREAT | O_TRUNC` and `0o644` for the temporary file of an
    /// atomic save.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    #[cfg(any(target_os = "linux", target_os = "android"))]
    pub fn open_file(
        &self,
        path: &Path,
        flags: i32,
        mode: u32,
        then: Continuation<io::Result<OwnedFile>>,
    ) -> Result<(), Refused<Continuation<io::Result<OwnedFile>>>> {
        let request = Request::OpenAt {
            path: path.to_owned(),
            flags,
            mode,
        };
        self.submit(request, IoBuf::default().into(), Then::File(then))
            .map_err(refused_file)
    }

    /// Renames `from` to `to`, replacing `to` atomically if it exists (`renameat(2)`; on Windows
    /// `MoveFileExW` with `MOVEFILE_REPLACE_EXISTING`): the last step of an atomic save.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn rename(
        &self,
        from: &Path,
        to: &Path,
        then: Continuation<io::Result<()>>,
    ) -> Result<(), Refused<Continuation<io::Result<()>>>> {
        let request = Request::Rename {
            from: from.to_owned(),
            to: to.to_owned(),
        };
        self.submit(request, IoBuf::default().into(), Then::Unit(then))
            .map_err(refused_unit)
    }

    /// Atomically replaces `to` with `from` and flushes the destination directory entry to stable
    /// storage.
    ///
    /// On Linux and Android, runs `renameat(2)` followed by `openat` of `to`'s parent directory
    /// (`O_RDONLY | O_DIRECTORY | O_CLOEXEC`), full `fsync(2)` of that directory descriptor, and
    /// `close(2)`. On Windows, runs `MoveFileExW` with
    /// `MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH` on the OS thread pool.
    ///
    /// Callers must still sync `from`'s file contents before calling `rename_durable` if the file
    /// data must be durable before the rename becomes visible.
    ///
    /// On refusal (an interior NUL byte in `from` or `to`, a completed source, or an engine
    /// refusal), nothing starts and `then` is returned intact and uncalled in [`Refused`].
    pub fn rename_durable(
        &self,
        from: &Path,
        to: &Path,
        then: Continuation<io::Result<()>>,
    ) -> Result<(), Refused<Continuation<io::Result<()>>>> {
        if let Err(error) = validate_path_no_nul("from", from) {
            return Err(Refused {
                error,
                then,
                buf: (),
            });
        }
        if let Err(error) = validate_path_no_nul("to", to) {
            return Err(Refused {
                error,
                then,
                buf: (),
            });
        }
        let request = Request::RenameDurable {
            from: from.to_owned(),
            to: to.to_owned(),
        };
        self.submit(request, IoBuf::default().into(), Then::Unit(then))
            .map_err(refused_unit)
    }

    /// Finds the length in bytes of an open file, without blocking the caller (`statx(2)` on the
    /// descriptor on Linux and Android; `GetFileSizeEx` on the OS thread pool on Windows). The
    /// continuation gets the length or the error. `file` must stay open until the continuation
    /// runs, as for a read.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn file_len(
        &self,
        file: RawFile,
        then: Continuation<io::Result<u64>>,
    ) -> Result<(), Refused<Continuation<io::Result<u64>>>> {
        let file = raw_file(file);
        self.submit(
            Request::FileLen { file },
            IoBuf::default().into(),
            Then::Len(then),
        )
        .map_err(refused_len)
    }

    /// Flushes modified data of `file` to storage without guaranteeing metadata sync
    /// (`IORING_OP_FSYNC` with `DATASYNC` on io_uring, `fdatasync(2)` on the positional engine,
    /// `FlushFileBuffers` on the OS thread pool on Windows, which flushes both data and metadata).
    /// `file` must stay open until the continuation runs; a bad handle completes with an OS error
    /// rather than failing at submission.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn sync_data(
        &self,
        file: RawFile,
        then: Continuation<io::Result<()>>,
    ) -> Result<(), Refused<Continuation<io::Result<()>>>> {
        let file = raw_file(file);
        self.submit(
            Request::SyncData { file },
            IoBuf::default().into(),
            Then::Unit(then),
        )
        .map_err(refused_unit)
    }

    /// Flushes modified data and metadata of `file` to storage (`IORING_OP_FSYNC` on io_uring,
    /// `fsync(2)` on the positional engine, `FlushFileBuffers` on the OS thread pool on Windows).
    /// `file` must stay open until the continuation runs; a bad handle completes with an OS error
    /// rather than failing at submission.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn sync_all(
        &self,
        file: RawFile,
        then: Continuation<io::Result<()>>,
    ) -> Result<(), Refused<Continuation<io::Result<()>>>> {
        let file = raw_file(file);
        self.submit(
            Request::SyncAll { file },
            IoBuf::default().into(),
            Then::Unit(then),
        )
        .map_err(refused_unit)
    }

    /// Sets the length in bytes of an open file (`IORING_OP_FTRUNCATE` on Linux 6.9+ io_uring or
    /// `ftruncate64(2)` fallback on older kernels and the positional engine;
    /// `SetFileInformationByHandle` with `FileEndOfFileInfo` on the OS thread pool on Windows,
    /// leaving the file pointer unchanged). Shrinking discards bytes past `len`; growing
    /// zero-extends the file to `len`. `file` must stay open until the continuation runs; a bad or
    /// read-only handle completes with an OS error rather than failing at submission.
    ///
    /// Refuses `len > i64::MAX as u64` with [`io::ErrorKind::InvalidInput`]. On refusal nothing
    /// starts, and `then` is returned intact in [`Refused`].
    pub fn truncate(
        &self,
        file: RawFile,
        len: u64,
        then: Continuation<io::Result<()>>,
    ) -> Result<(), Refused<Continuation<io::Result<()>>>> {
        if len > i64::MAX as u64 {
            return Err(Refused {
                error: io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "truncate length {len} exceeds maximum supported file length ({})",
                        i64::MAX
                    ),
                ),
                then,
                buf: (),
            });
        }
        let file = raw_file(file);
        self.submit(
            Request::Truncate { file, len },
            IoBuf::default().into(),
            Then::Unit(then),
        )
        .map_err(refused_unit)
    }

    /// Removes the file at `path` (`IORING_OP_UNLINKAT` with flags 0 on io_uring, `unlink(2)` on
    /// the positional engine, `DeleteFileW` on the OS thread pool on Windows). Never removes
    /// directories: passing a directory path completes with an OS error.
    ///
    /// Refuses a path containing an interior NUL byte with [`io::ErrorKind::InvalidInput`]. On
    /// refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn unlink(
        &self,
        path: &Path,
        then: Continuation<io::Result<()>>,
    ) -> Result<(), Refused<Continuation<io::Result<()>>>> {
        if path_has_nul(path) {
            return Err(Refused {
                error: invalid("a path with a NUL byte"),
                then,
                buf: (),
            });
        }
        let request = Request::Unlink {
            path: path.to_owned(),
        };
        self.submit(request, IoBuf::default().into(), Then::Unit(then))
            .map_err(refused_unit)
    }

    /// Lists the entries of the directory at `path`, excluding `.` and `..`.
    ///
    /// Entry order is filesystem order and is unspecified. An empty path is accepted and fails in
    /// completion with `NotFound`. A path containing an interior NUL is refused at entry with
    /// `InvalidInput`, returning `then` uncalled in [`Refused`].
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn list(
        &self,
        path: &Path,
        then: Continuation<io::Result<Vec<DirEntry>>>,
    ) -> Result<(), Refused<Continuation<io::Result<Vec<DirEntry>>>>> {
        if let Err(error) = check_path(path) {
            return Err(Refused {
                error,
                then,
                buf: (),
            });
        }
        let request = Request::ListDir {
            path: path.to_owned(),
        };
        self.submit(request, IoBuf::default().into(), Then::DirList(then))
            .map_err(refused_dir_list)
    }

    /// Creates a single directory at `path`.
    ///
    /// Fails in completion if the parent does not exist (`NotFound`) or if `path` already exists
    /// (`AlreadyExists`). An empty path is accepted and fails in completion with `NotFound`. A path
    /// containing an interior NUL is refused at entry with `InvalidInput`, returning `then`
    /// uncalled in [`Refused`].
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn create_dir(
        &self,
        path: &Path,
        then: Continuation<io::Result<()>>,
    ) -> Result<(), Refused<Continuation<io::Result<()>>>> {
        if let Err(error) = check_path(path) {
            return Err(Refused {
                error,
                then,
                buf: (),
            });
        }
        let request = Request::CreateDir {
            path: path.to_owned(),
        };
        self.submit(request, IoBuf::default().into(), Then::Unit(then))
            .map_err(refused_unit)
    }

    /// Creates the directory at `path` and any missing parent directories.
    ///
    /// Succeeds if `path` already exists and is a directory (including a symlink to a directory).
    /// Fails in completion if `path` or an existing ancestor is not a directory, or if `path` is
    /// empty (`NotFound`). A path containing an interior NUL is refused at entry with
    /// `InvalidInput`, returning `then` uncalled in [`Refused`].
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn create_dir_all(
        &self,
        path: &Path,
        then: Continuation<io::Result<()>>,
    ) -> Result<(), Refused<Continuation<io::Result<()>>>> {
        if let Err(error) = check_path(path) {
            return Err(Refused {
                error,
                then,
                buf: (),
            });
        }
        let request = Request::CreateDirAll {
            path: path.to_owned(),
        };
        self.submit(request, IoBuf::default().into(), Then::Unit(then))
            .map_err(refused_unit)
    }

    /// Sends one datagram to `to`.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn send_to(
        &self,
        socket: RawSock,
        to: SocketAddr,
        buf: IoBuf,
        then: IoThen,
    ) -> Result<(), Refused<IoThen, IoBuf>> {
        if buf.filled > buf.bytes.len() {
            return Err(Refused {
                error: invalid("filled is beyond the buffer"),
                then,
                buf,
            });
        }
        let sock = raw_sock(socket);
        self.submit(Request::SendTo { sock, to }, buf.into(), Then::Io(then))
            .map_err(refused_io)
    }

    /// Connects a stream socket (made by the caller, blocking or not: the engine waits for the
    /// handshake either way) to `to`; `Ok(())` once connected. A client's connection, for instance
    /// to a service on the same host.
    ///
    /// On refusal nothing starts, and `then` is returned intact in [`Refused`].
    pub fn connect(
        &self,
        socket: RawSock,
        to: SocketAddr,
        then: Continuation<io::Result<()>>,
    ) -> Result<(), Refused<Continuation<io::Result<()>>>> {
        let sock = raw_sock(socket);
        self.submit(
            Request::Connect { sock, to },
            IoBuf::default().into(),
            Then::Unit(then),
        )
        .map_err(refused_unit)
    }

    /// A new, unconnected stream socket of `to`'s address family (IPv4 or IPv6), for
    /// [`connect`](Self::connect) or [`connect_with`](Self::connect_with) to connect to `to`, owned by the
    /// result: dropping it closes it. It is made as the engine needs it: close-on-exec on Linux and Android,
    /// and overlapped and not inheritable on Windows. The engine binds and joins it to its completion port
    /// when it connects, so the caller does nothing else. Nothing is in flight on it, and the call does not
    /// count in [`pending`](Self::pending).
    ///
    /// # Errors
    ///
    /// The operating system's error (for example, no descriptors left).
    pub fn socket_for(&self, to: std::net::SocketAddr) -> io::Result<OwnedSock> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            use std::os::fd::FromRawFd;
            let family = if to.is_ipv4() {
                libc::AF_INET
            } else {
                libc::AF_INET6
            };
            // SAFETY: a plain `socket(2)` call; it reads no memory of ours.
            let fd = unsafe { libc::socket(family, libc::SOCK_STREAM | libc::SOCK_CLOEXEC, 0) };
            if fd < 0 {
                return Err(io::Error::last_os_error());
            }
            // SAFETY: `fd` was just opened and nothing else owns it.
            Ok(unsafe { OwnedSock::from_raw_fd(fd) })
        }
        #[cfg(windows)]
        {
            self.shared.engine.new_socket(to).map(owned_sock)
        }
    }

    /// Creates, configures, probes, and binds a non-blocking-ready UDP socket on `bind`, returning
    /// the owned socket and the kernel offload/ancillary capabilities probed on it.
    ///
    /// Nothing is in flight on the returned socket and [`pending`](Self::pending) is unchanged.
    ///
    /// # Errors
    ///
    /// Returns the operating system's error if socket creation, required option configuration, or
    /// binding fails.
    pub fn udp_socket_bind(
        &self,
        bind: SocketAddr,
        opts: UdpSocketOptions,
    ) -> io::Result<(OwnedSock, UdpCapabilities)> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            udp::unix::bind_udp_socket(bind, opts)
        }
        #[cfg(windows)]
        {
            let (raw, caps) = self.shared.engine.udp_socket_bind(bind, opts)?;
            Ok((owned_sock(raw), caps))
        }
    }

    /// Sends one UDP datagram or GSO batch (`buf.bytes[..buf.filled]`) with ancillary metadata
    /// `meta`, bounded by `options`, returning the [`OpId`] that [`cancel`](Self::cancel) takes.
    ///
    /// When `meta.gso_stride` is `Some` and the kernel rejects GSO segmentation, the completion's
    /// error carries [`UdpGsoRejected`]. On refusal nothing starts, and `then` and `buf` are
    /// returned intact in [`Refused`].
    pub fn send_udp_with(
        &self,
        socket: RawSock,
        buf: IoBuf,
        meta: UdpSendMeta,
        options: OpOptions,
        then: Continuation<UdpSendDone>,
    ) -> Result<OpId, Refused<Continuation<UdpSendDone>, IoBuf>> {
        if let Err(error) = validate_udp_send(&buf, &meta) {
            return Err(Refused { error, then, buf });
        }
        let sock = raw_sock(socket);
        self.submit_with(
            Request::SendUdp { sock, meta },
            buf.into(),
            Then::UdpSend(then),
            options.limit,
        )
        .map_err(refused_udp_send)
    }

    /// As [`send_udp_with`](Self::send_udp_with), delivering [`UdpSendDone`] directly into a
    /// reusable [`IoFrame`] without allocating a boxed closure.
    ///
    /// On refusal nothing starts, and `frame` and `buf` are returned intact in [`Refused`].
    pub fn send_udp_frame_with<F: IoFrame<UdpSendDone>>(
        &self,
        socket: RawSock,
        buf: IoBuf,
        meta: UdpSendMeta,
        options: OpOptions,
        frame: TypedFrame<F>,
    ) -> Result<OpId, Refused<TypedFrame<F>, IoBuf>> {
        if let Err(error) = validate_udp_send(&buf, &meta) {
            return Err(Refused {
                error,
                then: frame,
                buf,
            });
        }
        let sock = raw_sock(socket);
        self.submit_with(
            Request::SendUdp { sock, meta },
            buf.into(),
            Then::udp_send_frame(frame),
            options.limit,
        )
        .map_err(refused_frame_io::<F>)
    }

    /// Receives one UDP datagram (or GRO coalesced batch) into `buf.bytes` along with peer
    /// address, optional `PKTINFO` local IP, ECN codepoint, and GRO stride, bounded by `options`.
    ///
    /// Fails closed if the kernel reports ancillary control-message truncation (`MSG_CTRUNC`). On
    /// refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn recv_udp_with(
        &self,
        socket: RawSock,
        buf: IoBuf,
        options: OpOptions,
        then: Continuation<UdpRecvDone>,
    ) -> Result<OpId, Refused<Continuation<UdpRecvDone>, IoBuf>> {
        if let Err(error) = validate_udp_recv(&buf) {
            return Err(Refused { error, then, buf });
        }
        let sock = raw_sock(socket);
        self.submit_with(
            Request::RecvUdp { sock },
            buf.into(),
            Then::UdpRecv(then),
            options.limit,
        )
        .map_err(refused_udp_recv)
    }

    /// As [`recv_udp_with`](Self::recv_udp_with), delivering [`UdpRecvDone`] directly into a
    /// reusable [`IoFrame`] without allocating a boxed closure.
    ///
    /// On refusal nothing starts, and `frame` and `buf` are returned intact in [`Refused`].
    pub fn recv_udp_frame_with<F: IoFrame<UdpRecvDone>>(
        &self,
        socket: RawSock,
        buf: IoBuf,
        options: OpOptions,
        frame: TypedFrame<F>,
    ) -> Result<OpId, Refused<TypedFrame<F>, IoBuf>> {
        if let Err(error) = validate_udp_recv(&buf) {
            return Err(Refused {
                error,
                then: frame,
                buf,
            });
        }
        let sock = raw_sock(socket);
        self.submit_with(
            Request::RecvUdp { sock },
            buf.into(),
            Then::udp_recv_frame(frame),
            options.limit,
        )
        .map_err(refused_frame_io::<F>)
    }

    /// Enables or disables Nagle's algorithm (`IPPROTO_TCP` / `TCP_NODELAY`) on `socket`.
    ///
    /// This is a synchronous socket option call; nothing is enqueued and [`pending`](Self::pending)
    /// is unchanged.
    ///
    /// # Errors
    ///
    /// Returns the operating system's error if `socket` is invalid or does not support
    /// `TCP_NODELAY`.
    pub fn set_tcp_nodelay(&self, socket: RawSock, nodelay: bool) -> io::Result<()> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            let value: libc::c_int = libc::c_int::from(nodelay);
            // SAFETY: `value` is a live `c_int` of size `size_of::<libc::c_int>()` for
            // `IPPROTO_TCP` / `TCP_NODELAY`.
            let rc = unsafe {
                libc::setsockopt(
                    socket,
                    libc::IPPROTO_TCP,
                    libc::TCP_NODELAY,
                    std::ptr::from_ref(&value).cast(),
                    size_of::<libc::c_int>() as libc::socklen_t,
                )
            };
            if rc < 0 {
                Err(io::Error::last_os_error())
            } else {
                Ok(())
            }
        }
        #[cfg(windows)]
        {
            self.shared
                .engine
                .set_tcp_nodelay(raw_sock(socket), nodelay)
        }
    }

    /// Probes kernel TLS (`SOL_TLS`) cipher family support on this machine.
    ///
    /// On Linux and Android, runs a cached `OnceLock` probe against ephemeral connected loopback
    /// TCP sockets (one fresh socket per cipher family). On Windows, returns
    /// [`KtlsProbe::Unsupported`] with zero syscalls.
    pub fn ktls_probe(&self) -> KtlsProbe {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            ktls::unix::probe()
        }
        #[cfg(windows)]
        {
            KtlsProbe::Unsupported
        }
    }

    /// Attaches the Linux `"tls"` TCP Upper Layer Protocol (`IPPROTO_TCP` / `TCP_ULP`) to `sock`
    /// without consuming TLS handshake state.
    ///
    /// Call this before extracting secrets from the userspace TLS handshake; if the kernel refuses
    /// `TCP_ULP`, the caller still owns the intact handshake state and can remain on userspace TLS.
    /// Returns [`io::ErrorKind::Unsupported`] on Windows.
    ///
    /// # Errors
    ///
    /// Returns the operating system's error if the socket is not a connected TCP socket, the
    /// kernel lacks the `tls` ULP module, or the platform does not support kTLS.
    pub fn attach_ktls_ulp(&self, sock: &OwnedSock) -> io::Result<()> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            use std::os::fd::AsRawFd;
            ktls::unix::attach_ulp(sock.as_raw_fd())
        }
        #[cfg(windows)]
        {
            let _ = sock;
            Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "kernel TLS is not supported on Windows",
            ))
        }
    }

    /// Installs bidirectional kernel TLS (`SOL_TLS` `TLS_TX` and `TLS_RX`) on `sock` (which must
    /// already have `"tls"` attached via [`attach_ktls_ulp`](Self::attach_ktls_ulp)) and wraps it
    /// in a move-only [`KtlsSock`].
    ///
    /// Both `tx` and `rx` key structs (and any temporary C copies) are zeroized before return.
    /// On failure, returns `(error, sock)`; note that if `TLS_TX` succeeded and `TLS_RX` failed,
    /// `TLS_TX` remains installed on `sock`, so the caller should close `sock` on error rather
    /// than reusing it as a plain TCP socket. Returns `Unsupported` on Windows.
    ///
    /// # Errors
    ///
    /// Returns `(error, sock)` if either `TLS_TX` or `TLS_RX` `setsockopt` fails or the platform
    /// does not support kTLS.
    pub fn configure_ktls(
        &self,
        sock: OwnedSock,
        tx: KtlsCipherInfo,
        rx: KtlsCipherInfo,
    ) -> Result<KtlsSock, (io::Error, OwnedSock)> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            ktls::unix::configure(sock, tx, rx)
        }
        #[cfg(windows)]
        {
            let _ = (tx, rx);
            Err((
                io::Error::new(
                    io::ErrorKind::Unsupported,
                    "kernel TLS is not supported on Windows",
                ),
                sock,
            ))
        }
    }

    /// Receives one kernel-decrypted TLS record from `sock` into `buf.bytes`, returning
    /// `(bytes_read, TlsRecordType)` in [`TlsRecvDone`], bounded by `options`.
    ///
    /// Fails closed if the kernel reports ancillary control-message truncation (`MSG_CTRUNC`) or
    /// omits the `SOL_TLS` / `TLS_GET_RECORD_TYPE` control message on a non-EOF read. Clean TCP
    /// EOF completes with `Ok((0, TlsRecordType::APPLICATION_DATA))`.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn recv_tls_with(
        &self,
        sock: &KtlsSock,
        buf: IoBuf,
        options: OpOptions,
        then: Continuation<TlsRecvDone>,
    ) -> Result<OpId, Refused<Continuation<TlsRecvDone>, IoBuf>> {
        if let Err(error) = validate_tls_recv(&buf) {
            return Err(Refused { error, then, buf });
        }
        let sock = sock.raw_tx();
        self.submit_with(
            Request::RecvTls { sock },
            buf.into(),
            Then::TlsRecv(then),
            options.limit,
        )
        .map_err(refused_tls_recv)
    }

    /// As [`recv_tls_with`](Self::recv_tls_with), delivering [`TlsRecvDone`] directly into a
    /// reusable [`IoFrame`] without allocating a boxed closure.
    ///
    /// On refusal nothing starts, and `frame` and `buf` are returned intact in [`Refused`].
    pub fn recv_tls_frame_with<F: IoFrame<TlsRecvDone>>(
        &self,
        sock: &KtlsSock,
        buf: IoBuf,
        options: OpOptions,
        frame: TypedFrame<F>,
    ) -> Result<OpId, Refused<TypedFrame<F>, IoBuf>> {
        if let Err(error) = validate_tls_recv(&buf) {
            return Err(Refused {
                error,
                then: frame,
                buf,
            });
        }
        let sock = sock.raw_tx();
        self.submit_with(
            Request::RecvTls { sock },
            buf.into(),
            Then::tls_recv_frame(frame),
            options.limit,
        )
        .map_err(refused_frame_io::<F>)
    }

    /// Sends one outbound TLS control record of `record_type` (for example [`TlsRecordType::ALERT`]
    /// carrying a 2-byte `[1, 0]` `close_notify` alert) on `sock` using `SOL_TLS` /
    /// `TLS_SET_RECORD_TYPE`, bounded by `options`.
    ///
    /// On refusal nothing starts, and `then` and `buf` are returned intact in [`Refused`].
    pub fn send_tls_control_with(
        &self,
        sock: &KtlsSock,
        record_type: TlsRecordType,
        buf: IoBuf,
        options: OpOptions,
        then: IoThen,
    ) -> Result<OpId, Refused<IoThen, IoBuf>> {
        if let Err(error) = validate_tls_control(&buf) {
            return Err(Refused { error, then, buf });
        }
        let sock = sock.raw_tx();
        self.submit_with(
            Request::SendTlsControl { sock, record_type },
            buf.into(),
            Then::Io(then),
            options.limit,
        )
        .map_err(refused_io)
    }

    /// As [`send_tls_control_with`](Self::send_tls_control_with), delivering [`IoDone`] directly
    /// into a reusable [`IoFrame`] without allocating a boxed closure.
    ///
    /// On refusal nothing starts, and `frame` and `buf` are returned intact in [`Refused`].
    pub fn send_tls_control_frame_with<F: IoFrame<IoDone>>(
        &self,
        sock: &KtlsSock,
        record_type: TlsRecordType,
        buf: IoBuf,
        options: OpOptions,
        frame: TypedFrame<F>,
    ) -> Result<OpId, Refused<TypedFrame<F>, IoBuf>> {
        if let Err(error) = validate_tls_control(&buf) {
            return Err(Refused {
                error,
                then: frame,
                buf,
            });
        }
        let sock = sock.raw_tx();
        self.submit_with(
            Request::SendTlsControl { sock, record_type },
            buf.into(),
            Then::io_frame(frame),
            options.limit,
        )
        .map_err(refused_frame_io::<F>)
    }

    /// Tells the engine that a socket the caller made is about to be closed, with nothing in flight on it. On
    /// Windows the engine remembers which handle values it joined to its completion port, and the system gives a
    /// closed handle's value to the next one made: call this before the close, so that a new handle of the same
    /// value is not taken for the old one. Sockets and files the engine made itself ([`socket_for`](Self::socket_for),
    /// accepted sockets, [`open_path`](Self::open_path)) need no call (on the engine that made them: used with a different `AsyncIo` they count as the caller's there, and the caller forgets them on it). A handle forgotten while it is still open
    /// is not harmed beyond this: its next join is refused by the system, the engine no longer takes that for its
    /// own, and every later operation on it is taken and ends in its completion with `InvalidInput` ("belongs to
    /// another completion port"); none hangs. Does nothing off Windows.
    pub fn forget_socket(&self, socket: RawSock) {
        #[cfg(windows)]
        self.shared.engine.forget(raw_sock(socket));
        #[cfg(not(windows))]
        let _ = socket;
    }

    /// As [`forget_socket`](Self::forget_socket), for a file or handle the caller opened (or that another `AsyncIo`
    /// opened) and is about to close.
    pub fn forget_file(&self, file: RawFile) {
        #[cfg(windows)]
        self.shared.engine.forget(raw_file(file));
        #[cfg(not(windows))]
        let _ = file;
    }

    /// Operations in flight.
    pub fn pending(&self) -> usize {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.pending(),
            AsyncIoInner::Positional(engine) => engine.pending(),
        }
        #[cfg(windows)]
        {
            self.shared.pending.load(Ordering::Acquire)
        }
    }

    /// The backend this `AsyncIo` runs on.
    ///
    /// On Linux and Android this is [`IoBackend::IoUring`] or [`IoBackend::Positional`]; on
    /// Windows it is [`IoBackend::IoRing`] when kernel IoRing is active for file reads and writes,
    /// or [`IoBackend::Iocp`] when completion ports serve all operations.
    pub fn backend(&self) -> IoBackend {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(_) => IoBackend::IoUring,
            AsyncIoInner::Positional(_) => IoBackend::Positional,
        }
        #[cfg(windows)]
        {
            self.shared.engine.backend()
        }
    }

    /// The active validated options for this `AsyncIo`.
    pub fn options(&self) -> &AsyncIoOptions {
        &self.options
    }

    #[cfg(windows)]
    fn pull_legacy(
        &self,
        shared: &IoShared,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if self.attached || demand == 0 || shared.forced_closed.load(Ordering::Acquire) {
            return 0;
        }
        let mut handed = 0u64;
        let mut stopped = false;
        if let Some(mut ready) = shared.completed_consumer.try_enter() {
            struct PullGracefulGuard<'a> {
                shared: &'a IoShared,
                armed: bool,
            }
            impl Drop for PullGracefulGuard<'_> {
                fn drop(&mut self) {
                    if self.armed {
                        self.shared.try_finish_graceful();
                    }
                }
            }
            let mut need_graceful = false;
            let mut graceful_guard = PullGracefulGuard {
                shared,
                armed: false,
            };
            handed = ready.drain_while(
                |frame| {
                    let prev = shared.pending.fetch_sub(1, Ordering::SeqCst);
                    if prev == 1 && shared.closing.load(Ordering::SeqCst) {
                        need_graceful = true;
                        graceful_guard.armed = true;
                    }
                    consumer(frame);
                },
                |frame| {
                    if stop(frame) {
                        stopped = true;
                        true
                    } else {
                        false
                    }
                },
                demand,
            );
            let forced = shared.forced_closed.load(Ordering::SeqCst);
            let mut given_up = 0usize;
            if forced {
                let dead_letters = shared.dead_letters.as_ref();
                ready.drain_all(|frame| {
                    given_up += 1;
                    give_up(frame, dead_letters);
                });
            }
            ready.release_seq_cst();
            if given_up > 0 {
                let prev = shared.pending.fetch_sub(given_up, Ordering::SeqCst);
                if prev == given_up && shared.closing.load(Ordering::SeqCst) {
                    need_graceful = true;
                }
            }
            graceful_guard.armed = false;
            if need_graceful {
                shared.try_finish_graceful();
            }
            if forced
                || shared.forced_closed.load(Ordering::SeqCst)
                || shared.give_up_needed.load(Ordering::SeqCst)
            {
                shared.drain_completed_give_up();
                return handed;
            }
        }
        if !stopped
            && handed < demand
            && let Some(source) = self.source()
        {
            handed += source.pull(consumer, stop, demand - handed);
        }
        handed
    }

    #[cfg(windows)]
    fn request_legacy(&self, shared: &IoShared, demand: u64) {
        if self.attached || demand == 0 || shared.forced_closed.load(Ordering::Acquire) {
            return;
        }
        if let Some(receiver) = shared.compat_downstream.fast_receiver() {
            let mut delivered = 0u64;
            shared.run_readiness(demand, &mut |frame| {
                delivered += 1;
                receiver.push(frame);
            });
            if delivered < demand
                && let Some(source) = self.source()
            {
                source.pull(
                    &mut |frame| receiver.push(frame),
                    &mut |_| false,
                    demand - delivered,
                );
            }
        } else if let Some(source) = self.source() {
            source.request(demand);
        }
    }
}

impl LatticeSource for AsyncIo {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        if self.attached {
            downstream.on_error(Failure::from(AlreadyAttached));
            return;
        }
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.add_compat_downstream(self.clone(), downstream),
            AsyncIoInner::Positional(engine) => {
                engine.add_compat_downstream(self.clone(), downstream);
            }
        }
        #[cfg(windows)]
        {
            self.shared
                .compat_downstream
                .attach(self.clone(), downstream);
        }
    }

    /// Hands up to `demand` already-reaped frames to `consumer`, stopping before the first frame
    /// matched by `stop` without polling the engine. Returns 0 when constructed with
    /// [`attached`](Self::attached).
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.pull_compat(consumer, stop, demand),
            AsyncIoInner::Positional(engine) => engine.pull_compat(consumer, stop, demand),
        }
        #[cfg(windows)]
        {
            self.pull_legacy(&self.shared, consumer, stop, demand)
        }
    }

    /// Polls completions within `demand` and pushes ready frames directly downstream. No-op when
    /// constructed with [`attached`](Self::attached).
    fn request(&self, demand: u64) {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.request_compat(demand),
            AsyncIoInner::Positional(engine) => engine.request_compat(demand),
        }
        #[cfg(windows)]
        {
            self.request_legacy(&self.shared, demand);
        }
    }

    /// Forced immediate shutdown; delegates to [`AsyncIo::complete`].
    fn complete(&self) {
        AsyncIo::complete(self);
    }

    fn is_complete(&self) -> bool {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        match &self.inner {
            AsyncIoInner::Uring(engine) => engine.is_complete(),
            AsyncIoInner::Positional(engine) => engine.is_complete(),
        }
        #[cfg(windows)]
        {
            self.shared.graph_completed.load(Ordering::Acquire)
                || self.shared.compat_downstream.is_complete()
                || self.source().is_some_and(|source| source.is_complete())
        }
    }
}

/// Compiles the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;

#[cfg(test)]
#[path = "../tests/unit/lib.rs"]
mod tests;
