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
//! | Linux, Android, where the system refuses io_uring | positional calls (`pread`, `pwrite`, ...) made by the reap frame | `positional` |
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
use std::collections::VecDeque;
use std::error::Error;
use std::ffi::OsString;
use std::fmt;
use std::io;
use std::mem::forget;
use std::net::SocketAddr;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::time::Duration;

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, KeyPacing, KeySlot, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_data_structures::queues::{Consumer, Producer, Single, SpscQueue};
use euhedral_data_structures::sync::HotScope;
use euhedral_hashing::hasher_api::mix_with_zero_check;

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
    /// Linux and Android positional fallback (`pread`, `pwrite`, ...) executed by the reap frame
    /// on a worker: used where the system refuses io_uring (for example, a container's default
    /// seccomp profile, `kernel.io_uring_disabled`, or gVisor), or when
    /// [`AsyncIoOptions::positional_io`] requests it.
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
    /// On Linux and Android, run on the positional engine (`pread`, `pwrite` and the like, made by the reap
    /// frame) even where io_uring works. Without it, the positional engine is used only where the system
    /// refuses io_uring. Ignored on other platforms.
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
        }
    }
}

impl AsyncIoOptions {
    /// Refuses a piece size outside `1..=MAX_PIECE` and a count of 0, naming the value.
    fn check(&self) -> io::Result<()> {
        check_piece("read_piece", self.read_piece)?;
        check_piece("send_piece", self.send_piece)?;
        check_piece("write_piece", self.write_piece)?;
        check_count("attempts_per_poll", self.attempts_per_poll)?;
        check_count("pieces_per_turn", self.pieces_per_turn)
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

/// How many continuations panicked on this thread since the last call.
fn take_lost() -> usize {
    LOST.with(std::cell::Cell::take)
}

/// Whether `frame` is the [`Lost`] frame of an operation whose continuation panicked.
fn is_lost(frame: &FrameBox) -> bool {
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

/// File and socket I/O that holds no worker: a submission returns at once, and the operation's
/// completion is the frame its continuation builds, emitted when the lattice's workers poll this
/// source.
///
/// The engine is io_uring on Linux and Android, or, where the system refuses io_uring (or
/// [`AsyncIoOptions::positional_io`] asks for it), positional calls made by the reap frame. On
/// Windows it is IoRing for file reads and writes where the OS has a kernel ring, and I/O
/// completion ports for everything else (sockets, accept, connect, and files without a ring); open
/// and rename run on the OS thread pool, the one place this crate uses threads it did not create,
/// and post their result to the completion port. [`backend`](AsyncIo::backend) reports which
/// [`IoBackend`] was selected on every platform. Every
/// submitting worker has its own submission queue where the engine has queues (it is the queue's
/// only submitter); completions are reaped by the lattice's polls, one poll at a time. A read or
/// write is complete when all its bytes moved (a short one is resubmitted for the rest by the poll
/// that reaped it) or it failed. One send per connection is in flight at a time (the caller's
/// ordered lane ensures it), so bytes keep their order.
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
/// **Who does what.** `request` and `pull` run at every visit of a worker, and reaping asks the kernel (a system call)
/// and calls the application's continuations, which is heavy and high-frequency work. So they only hand
/// out: they pass on the continuations that were already reaped, within the demand, and never ask the engine for
/// anything. The reaping
/// (looking at the kernel's completions, resubmitting a short read, calling each operation's
/// continuation to build its frame) is the work of a *key frame*: the source owns one, and a
/// `request` pushes it into the lattice while operations are in flight and no reap frame is out. A reap is long work (a
/// system call and the application's continuations), so it leaves only through a `request`'s
/// push. A `pull` neither pushes it nor hands it out (a worker handed it by a pull would run it through its executor
/// with the handle's lock held).
/// Reaping drains every ended operation from the engine into the internal ready queue regardless of
/// banked demand (keeping kernel completion queues clear so backlogged submissions can enter,
/// advancing multi-piece operations, and keeping hand-driven `reap`/`pull` and lattice `pull`
/// liveness independent of banked demand); the ready queue stays bounded by the caller's in-flight
/// submissions, and `request` and `pull` strictly enforce `demand` and `stop` at hand-out.
/// A worker runs the key frame as it runs any frame, so its cost is measured like any other frame's; its
/// recycle sends the key home. At most one reap runs at a time. A reap that found nothing is followed by a window of
/// time (16 us, doubling to 100 us: `KeyPacing`) in which a visit pushes the key again only for something new (a
/// submission), so that a source that only waits reads unproductive and the worker parks; a find ends the window. A continuation that
/// panics loses its operation (counted, [`panicked`](AsyncIo::panicked)) and the panic does not unwind out of the
/// reap.
///
/// **Driving it by hand** (tests, or any caller outside a lattice): call [`reap`](AsyncIo::reap),
/// which does what the key frame does, then `pull(consumer, &mut |_| false, u64::MAX)`, which hands
/// the reaped continuations' frames to `consumer`. `AsyncIo` never runs a frame. The consumer
/// decides when the frame runs: a lattice queues it for a worker, and a test may run it inside the
/// consumer or after `pull` returns. A reap finds only what completed by then: reap and pull again
/// until the completions you expect came out, and count an operation whose continuation panicked as ended though no
/// frame comes out for it (see [`panicked`](AsyncIo::panicked), [`pending`](AsyncIo::pending)).
///
/// A pull stops before the first continuation its `stop` matches; that one (and what is reaped
/// after it) goes out on a later pull, in order. The lattice's direct pulls stop before ordered
/// frames, which so reach their ordered lane through `request`'s pushes and the lattice's routing,
/// in the order they were reaped.
///
/// [`open_path`]: AsyncIo::open_path
pub struct AsyncIo {
    front: Front,
    engine: Platform,
    /// Operations submitted and not yet reaped: what a reap has to find. The key is pushed only
    /// while there are some.
    unreaped: AtomicUsize,
    /// The key frame whose `execute` reaps, while it is home.
    key: KeySlot<ReapFrame>,
    /// The back-off of the key while it reaps blind (see [`KeyPacing`]).
    pacing: KeyPacing,
    /// Operations submitted, counted once the engine has them: what gives the key something new to look at.
    events: AtomicU64,
    /// Operations whose continuation panicked (their frame is a [`Lost`] one, dropped by the reap).
    panicked: AtomicUsize,
    /// The pieces of a read and of a send that no [`ReadOptions::piece`] changes (checked at open).
    read_piece: usize,
    send_piece: usize,
}

/// The counts of an operation the engine has not accepted: taken back when it drops, which is when the engine
/// refuses the operation (returning or unwinding), and forgotten once the engine has it.
struct Uncount<'a> {
    pending: &'a AtomicUsize,
    unreaped: &'a AtomicUsize,
    /// Set by the engine once it holds the operation.
    taken: Cell<bool>,
}

impl Drop for Uncount<'_> {
    fn drop(&mut self) {
        // The engine holds the operation (a panic came after it did): it will be reaped and counts itself.
        if self.taken.get() {
            return;
        }
        self.pending.fetch_sub(1, Ordering::AcqRel);
        self.unreaped.fetch_sub(1, Ordering::AcqRel);
    }
}

/// The portable state of the `LatticeSource`.
///
/// Two sides, each plain state in a cell that one thread enters at a time. The *reaping* side
/// (`reaper`) is entered by the reap frame, or by a caller driving by hand: it asks the engine for the
/// operations that ended and puts the continuations' frames, in the order they were reaped, in
/// `ready`. The *hand-out* side (`out`) is entered by `request` and `pull`, which only take frames
/// out of `ready` and pass them on. Like Java's `AsyncReads.Delegate` (an ingest sink's delegate),
/// `request` banks its demand and pushes what is ready within it; a request that finds the hand-out
/// side entered leaves a wakeup that the next `request` serves (a holder that is a `pull` pushes nothing).
pub(crate) struct Front {
    /// The reaping side: the producer end of the queue the continuations' frames wait in.
    reaper: SourceCell<Producer<FrameBox, Single>>,
    /// The hand-out side.
    out: SourceCell<Out>,
    pending: AtomicUsize,
    demand: AtomicU64,
    /// A request waiting for the holder of `out`; its demand is already banked.
    request_pending: AtomicBool,
    downstream: DownstreamSlot,
    /// Where the last drop sends the alive frames it never handed out (see
    /// [`AsyncIoOptions::dead_letters`]); fixed at construction.
    dead_letters: Option<DeadLetterHandle>,
}

/// What only the hand-out side touches.
struct Out {
    /// The reaped continuations' frames, in the order they were reaped.
    ready: Consumer<FrameBox, Single>,
    /// Continuations a pull's `stop` matched, the oldest first: they go out before anything in
    /// `ready`.
    held: VecDeque<FrameBox>,
}

/// Gives up a reaped frame that was never handed out: sent to `dead_letters` while it is alive, dropped plainly
/// otherwise (a frame that is not alive, or no queue configured). No lifecycle method of the frame runs.
/// A panic from the frame's `Drop` (or from dropping its payload) is contained.
fn give_up(frame: FrameBox, dead_letters: Option<&DeadLetterHandle>) {
    let result = catch_unwind(AssertUnwindSafe(|| match dead_letters {
        Some(handle) if frame.is_alive() => handle.send(frame, DeadLetterReason::SourceDropped),
        _ => drop(frame),
    }));
    if let Err(panic) = result {
        let _ = catch_unwind(AssertUnwindSafe(|| drop(panic)));
    }
}

impl Drop for Front {
    /// Gives up every reaped continuation frame that was never handed out (`held`, then `ready`), in
    /// hand-out order: an alive frame goes to the dead-letter queue if one is configured
    /// ([`AsyncIoOptions::dead_letters`]), and any other frame is dropped plainly. No `execute`,
    /// `do_finally`, `do_finally_with_error` or `recycle` runs on the dropping thread: the frame's
    /// finalizer, if it is to run, runs on a lattice worker, from the handle's handler. A panic from a
    /// frame's `Drop` (or from dropping its payload) is caught, so the remaining frames still
    /// drain and dropping during an unwind cannot abort the process.
    fn drop(&mut self) {
        let out = self.out.get_mut();
        let dead_letters = self.dead_letters.as_ref();
        while let Some(frame) = out.held.pop_front() {
            give_up(frame, dead_letters);
        }
        while let Some(frame) = out.ready.poll() {
            give_up(frame, dead_letters);
        }
    }
}

impl Front {
    pub(crate) fn new(dead_letters: Option<DeadLetterHandle>) -> Self {
        let queue = SpscQueue::<FrameBox>::with_pool(64, 2);
        Self {
            reaper: SourceCell::new(queue.producer()),
            out: SourceCell::new(Out {
                ready: queue.consumer(),
                held: VecDeque::new(),
            }),
            pending: AtomicUsize::new(0),
            demand: AtomicU64::new(0),
            request_pending: AtomicBool::new(false),
            downstream: DownstreamSlot::new(),
            dead_letters,
        }
    }

    pub(crate) fn pending(&self) -> usize {
        self.pending.load(Ordering::Acquire)
    }

    pub(crate) fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    /// The reaping: drains every ended operation from `engine` and queues its continuation frame
    /// for the hand-out. Returns how many operations were reaped, or 0 at once if another reap is
    /// inside.
    ///
    /// Reaping is intentionally not capped by banked `demand`:
    /// - Reaping and hand-out are separate layers; `out` (`request` and `pull`) enforces `demand`
    ///   and `stop`, while `reaper` keeps kernel completion queues drained so backlogged
    ///   submissions can enter and multi-piece operations advance their next piece.
    /// - Hand-driven callers (`AsyncIo::reap` then `pull`) never call `request` (`demand == 0`),
    ///   and lattice `pull` takes ready frames without banking demand; capping reaping by banked
    ///   demand would stall both and push the key frame into empty-poll backoff while completions
    ///   wait in the engine.
    /// - Queued frames in `ready` and `held` are bounded by the caller's own in-flight submissions
    ///   (`pending`), and `Front`'s `Drop` gives up any un-handed-out frame (to the dead-letter queue, or a plain drop).
    ///
    /// This is the work of the reap frame; it is never done by `request` or `pull`.
    pub(crate) fn reap_ready(&self, engine: &dyn Engine) -> usize {
        if self.pending() == 0 {
            return 0;
        }
        let Some(mut ready) = self.reaper.try_enter() else {
            return 0;
        };
        let mut reaped = 0;
        engine.poll(&mut || true, &mut |frame| {
            reaped += 1;
            // An operation whose continuation panicked has no work to hand out: it is counted
            // reaped and dropped here.
            if is_lost(&frame) {
                self.pending.fetch_sub(1, Ordering::AcqRel);
                return true;
            }
            // The queue is unbounded: an offer is never refused.
            let _ = ready.offer(frame);
            true
        });
        reaped
    }

    /// One poll of the old, direct kind, for the tests of the engines: hands up to `demand` frames to
    /// `consumer`, the held-back and the already reaped first, then what the engine has ended, which it is asked
    /// for only while the demand has room (so that a packet it has no room for stays with the engine). A lattice
    /// reaps in a frame and hands out in `request` and `pull`.
    #[cfg(test)]
    pub(crate) fn reap(
        &self,
        engine: &dyn Engine,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || self.pending() == 0 {
            return 0;
        }
        let Some(mut out) = self.out.try_enter() else {
            return 0;
        };
        let handed = Self::hand_out(&self.pending, &mut out, consumer, stop, demand);
        if handed >= demand || !out.held.is_empty() {
            return handed;
        }
        let handed = std::cell::Cell::new(handed);
        engine.poll(&mut || handed.get() < demand, &mut |frame| {
            if is_lost(&frame) {
                self.pending.fetch_sub(1, Ordering::AcqRel);
                return true;
            }
            if stop(&frame) {
                out.held.push_back(frame);
                return false;
            }
            self.pending.fetch_sub(1, Ordering::AcqRel);
            consumer(frame);
            handed.set(handed.get() + 1);
            true
        });
        handed.get()
    }

    /// The hand-out of a pull: hands up to `demand` reaped frames to `consumer`, holding back the
    /// first one `stop` matches. Returns 0 at once if another hand-out is inside.
    pub(crate) fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || self.pending() == 0 {
            return 0;
        }
        let Some(mut out) = self.out.try_enter() else {
            return 0;
        };
        Self::hand_out(&self.pending, &mut out, consumer, stop, demand)
    }

    /// [`pull`](Self::pull) by the holder of `out`.
    fn hand_out(
        pending: &AtomicUsize,
        out: &mut Out,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let mut handed = 0u64;
        while handed < demand {
            // Continuations an earlier pull's `stop` held back go first, in the order they were
            // reaped.
            let frame = match out.held.pop_front() {
                Some(frame) => frame,
                None => match out.ready.poll() {
                    Some(frame) => frame,
                    None => break,
                },
            };
            if stop(&frame) {
                // The lattice's direct pulls stop before ordered frames: this one goes out
                // through a later poll (the lattice's routing), and nothing reaped after it
                // passes it.
                out.held.push_front(frame);
                break;
            }
            pending.fetch_sub(1, Ordering::AcqRel);
            consumer(frame);
            handed += 1;
        }
        handed
    }

    /// Adds `demand` (Java's `accumulate`: saturating) and returns the total.
    fn add_demand(&self, demand: u64) {
        let _ = self
            .demand
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |current| {
                Some(current.saturating_add(demand))
            });
    }

    /// Pushes reaped frames to the downstream, up to the banked demand, while requests are waiting
    /// and the hand-out side is free (Java's `drainRequests`).
    fn serve_requests(&self) {
        // The wakeup is published before the side is entered: the releasing holder either sees
        // it, or the requester enters it itself.
        while self.request_pending.load(Ordering::SeqCst) {
            let Some(mut out) = self.out.try_enter() else {
                return;
            };
            // One read-modify-write takes the wakeup and synchronizes with the store that set it, so
            // the demand banked before that store is seen below (a plain store of `false` could
            // overwrite a racing request's and leave this holder reading older demand).
            if !self.request_pending.swap(false, Ordering::SeqCst) {
                drop(out);
                continue;
            }
            let Some(downstream) = self.downstream.receiver() else {
                return;
            };
            if self.is_complete() {
                return;
            }
            let handed = Self::hand_out(
                &self.pending,
                &mut out,
                &mut |frame| downstream.push(frame),
                &mut |_| false,
                self.demand.load(Ordering::SeqCst),
            );
            if handed > 0 {
                // Accounted before the side is let go, so the next holder cannot over-deliver.
                let _ = self
                    .demand
                    .try_update(Ordering::SeqCst, Ordering::SeqCst, |d| {
                        Some(d.saturating_sub(handed))
                    });
            }
        }
    }
}

/// The key frame of an [`AsyncIo`]: its `execute` reaps. Pushed by `request` while operations are in
/// flight, and home again once it has run. Its id hash and starting routing seed derive from the
/// source's address so distinct sources spread independently across workers.
struct ReapFrame {
    io: std::sync::Weak<AsyncIo>,
    /// Per-source push counter seeded from the source's id hash so each push routes independently.
    seed: u64,
}

impl ReapFrame {
    fn new(io: std::sync::Weak<AsyncIo>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(io.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { io, seed: id })
    }

    /// Unordered, and a new routing hash for each push: the reap may run on any worker.
    fn arm(frame: &mut TypedFrame<Self>) {
        let (header, body) = frame.parts_mut();
        body.seed = body.seed.wrapping_add(1);
        header.randomize_hash(body.seed);
    }
}

impl Frame for ReapFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(io) = self.io.upgrade() {
            // A reap that found nothing is followed by a window of time in which a visit pushes this frame only for
            // something new, so that the handle reads unproductive between reaps and the worker parks.
            io.pacing.polling(io.events.load(Ordering::Acquire));
            if io.reap() > 0 {
                io.pacing.found();
            } else {
                io.pacing.empty(io.events.load(Ordering::Acquire));
            }
        }
        Ok(())
    }

    /// The key goes home. (A source that is gone has no home: the frame is dropped.)
    fn recycle(frame: TypedFrame<Self>) {
        if let Some(io) = frame.io.upgrade() {
            let slot = &io.key;
            slot.home(frame);
        }
    }
}

impl Drop for ReapFrame {
    /// A key that is dropped without having run (a lattice that discarded it) must not strand the
    /// reaping: a new one goes home. A key that is homed does not get here, and there is no other: the slot is empty.
    fn drop(&mut self) {
        if let Some(io) = self.io.upgrade() {
            io.key
                .home_replacement(ReapFrame::new(self.io.clone()), |frame| {
                    frame.io = std::sync::Weak::new();
                });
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

impl AsyncIo {
    #[cfg(all(test, unix))]
    fn from_engine(engine: Platform) -> Arc<Self> {
        Self::from_engine_with(engine, &AsyncIoOptions::default())
    }

    /// As `from_engine`, with the piece sizes of `options` (already checked).
    fn from_engine_with(engine: Platform, options: &AsyncIoOptions) -> Arc<Self> {
        Arc::new_cyclic(|me| Self {
            front: Front::new(options.dead_letters.clone()),
            engine,
            unreaped: AtomicUsize::new(0),
            key: KeySlot::with_key(ReapFrame::new(me.clone())),
            pacing: KeyPacing::new(),
            events: AtomicU64::new(0),
            panicked: AtomicUsize::new(0),
            read_piece: options.read_piece,
            send_piece: options.send_piece,
        })
    }

    /// The piece of a read: the operation's own, checked, or the `AsyncIo`'s.
    fn read_piece_of(&self, options: ReadOptions) -> io::Result<usize> {
        options.piece.map_or(Ok(self.read_piece), |piece| {
            check_piece("ReadOptions::piece", piece).map(|()| piece)
        })
    }

    /// Reaps once, by the caller: drains every ended operation from the engine and queues its
    /// continuation frame for [`pull`](LatticeSource::pull) and `request`, regardless of banked
    /// demand (which `request` and `pull` enforce at hand-out). Returns how many operations it
    /// reaped, counting those whose continuation panicked (no frame comes out for them). Returns 0
    /// at once if another reap is inside. In a debug build it panics, after its counts are done, on
    /// a completion that belongs to no operation.
    ///
    /// This is the work of the key frame that `request` pushes into a lattice, which runs on a worker
    /// like any other frame. A caller that drives an `AsyncIo` by hand calls it before it pulls.
    pub fn reap(&self) -> usize {
        // Continuations that panicked on this thread before this reap are none of its business.
        take_lost();
        // A stray an enclosing reap of this thread noted (this reap may run inside its continuation) is not this
        // reap's: it is put back at the end.
        #[cfg(debug_assertions)]
        let enclosing = STRAY.with(std::cell::Cell::take);
        let reaped = self.front.reap_ready(&self.engine);
        let lost = take_lost();
        if lost > 0 {
            self.panicked.fetch_add(lost, Ordering::Relaxed);
        }
        if reaped > 0 {
            self.unreaped.fetch_sub(reaped, Ordering::AcqRel);
            // What was found goes out within the demand already banked, without waiting for the
            // next request: the worker that found it is the one that has it.
            if self.front.demand.load(Ordering::SeqCst) > 0 {
                self.front.request_pending.store(true, Ordering::SeqCst);
                self.front.serve_requests();
            }
        }
        // The counts are done: a completion of no operation fails here, in a debug build, and leaves them right.
        #[cfg(debug_assertions)]
        let stray = STRAY.with(|stray| stray.replace(enclosing));
        #[cfg(debug_assertions)]
        if let Some((what, user_data)) = stray {
            debug_assert!(false, "{what} ({user_data:#x}) of no operation");
        }
        reaped
    }

    /// Operations whose continuation panicked while the engine reaped them: the panic was caught where the operation
    /// had already left the engine (it did not unwind through it), the operation's frame is dropped by the reap (no consumer sees
    /// it), and the operations behind it were reaped all the same.
    pub fn panicked(&self) -> usize {
        self.panicked.load(Ordering::Relaxed)
    }

    /// Whether the key frame is wanted now: operations are in flight, the source is not complete, there is a
    /// downstream (a caller driving by hand has none), and there is something to look at.
    fn key_due(&self) -> bool {
        self.unreaped.load(Ordering::Acquire) != 0
            && !self.front.is_complete()
            && self.front.downstream.receiver().is_some()
            && self.pacing.due(self.events.load(Ordering::Acquire))
    }

    /// Pushes the key frame to the downstream when it is wanted and home. The key is a control frame, not part of the
    /// demand (like a hot source's pushes), and there is at most one. Only `request` calls it: the key is long, so no
    /// `pull` hands it out or pushes it.
    fn push_reap(&self) {
        let Some(downstream) = self.front.downstream.receiver() else {
            return;
        };
        if !self.key_due() {
            return;
        }
        let Some(mut key) = self.key.take() else {
            return;
        };
        ReapFrame::arm(&mut key);
        downstream.push(key.into_box());
    }

    #[allow(
        clippy::result_large_err,
        reason = "SubmitRefused returns Buf inline so both hot-path submissions and refusals avoid heap allocation"
    )]
    fn submit(&self, request: Request, buf: Buf, then: Then) -> Result<(), SubmitRefused> {
        self.submit_with(request, buf, then, None).map(|_| ())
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
        let _hot = HotScope::enter();
        if self.front.is_complete() {
            return Err(SubmitRefused {
                error: io::Error::other("this AsyncIo is complete"),
                buf,
                then,
            });
        }
        // Counted before the engine may see the operation: a poll then never finds an end that is
        // not pending.
        self.front.pending.fetch_add(1, Ordering::AcqRel);
        self.unreaped.fetch_add(1, Ordering::AcqRel);
        // Undoes the counts if the engine refuses the operation or unwinds before taking ownership.
        let counted = Uncount {
            pending: &self.front.pending,
            unreaped: &self.unreaped,
            taken: Cell::new(false),
        };
        let started = self
            .engine
            .submit(request, buf, then, limit, &counted.taken);
        if started.is_ok() {
            std::mem::forget(counted);
            // Something new for the key to look at, however far its back-off had come (counted after the engine has
            // the operation, so a reap that sees the count sees the operation).
            self.events.fetch_add(1, Ordering::Release);
        }
        started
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
        let piece = self.read_piece;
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
        let piece = self.send_piece;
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
        let piece = self.send_piece;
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
        let piece = self.send_piece;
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
        let piece = self.send_piece;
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
        let piece = self.send_piece;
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
        self.engine.cancel(id);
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
            self.engine.new_socket(to).map(owned_sock)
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
            let (raw, caps) = self.engine.udp_socket_bind(bind, opts)?;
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
            self.engine.set_tcp_nodelay(raw_sock(socket), nodelay)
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
        self.engine.forget(raw_sock(socket));
        #[cfg(not(windows))]
        let _ = socket;
    }

    /// As [`forget_socket`](Self::forget_socket), for a file or handle the caller opened (or that another `AsyncIo`
    /// opened) and is about to close.
    pub fn forget_file(&self, file: RawFile) {
        #[cfg(windows)]
        self.engine.forget(raw_file(file));
        #[cfg(not(windows))]
        let _ = file;
    }

    /// Operations in flight.
    pub fn pending(&self) -> usize {
        self.front.pending()
    }

    /// The backend this `AsyncIo` runs on.
    ///
    /// On Linux and Android this is [`IoBackend::IoUring`] or [`IoBackend::Positional`]; on
    /// Windows it is [`IoBackend::IoRing`] when kernel IoRing is active for file reads and writes,
    /// or [`IoBackend::Iocp`] when completion ports serve all operations.
    pub fn backend(&self) -> IoBackend {
        self.engine.backend()
    }

    /// The per-source id hash assigned to this source's reap frame.
    #[cfg(all(test, any(target_os = "linux", target_os = "android")))]
    pub(crate) fn key_id(&self) -> u64 {
        mix_with_zero_check(std::ptr::from_ref(self).cast::<()>().addr() as u64)
    }
}

impl LatticeSource for AsyncIo {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.front.downstream.attach(self.clone(), downstream);
    }

    /// Hands up to `demand` reaped continuations' frames to `consumer`, unless another hand-out is
    /// inside: then it returns 0 at once. It pushes nothing, whatever it finds: a request that arrived while it held the
    /// hand-out stays banked, and the next `pull` hands the ready frames out or the next `request` pushes them. It asks
    /// the engine for nothing: reaping is a frame's work (see [`reap`](AsyncIo::reap)), which a `request` pushes to the
    /// downstream, if there is one, while operations are in flight.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.front.pull(consumer, stop, demand)
    }

    /// Banks `demand`, pushes reaped continuations' frames to the downstream up to the total, and
    /// pushes the key frame that reaps while operations are in flight (the frame is not part of the demand).
    fn request(&self, demand: u64) {
        if demand == 0 || self.front.is_complete() || self.front.downstream.receiver().is_none() {
            return;
        }
        self.front.add_demand(demand);
        self.front.request_pending.store(true, Ordering::SeqCst);
        self.front.serve_requests();
        self.push_reap();
    }

    /// Stops new submissions (they fail) and tells the downstream. Complete it once
    /// [`AsyncIo::pending`] is zero.
    fn complete(&self) {
        self.front.downstream.complete();
    }

    fn is_complete(&self) -> bool {
        self.front.is_complete()
    }
}

/// Compiles the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::collections::VecDeque;
    use std::error::Error;
    use std::io;
    use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4};
    use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};
    use std::path::Path;
    #[cfg(windows)]
    use std::ptr::null_mut;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};
    use std::time::Duration;

    use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
    use euhedral_core::generics::{
        AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal,
    };
    use euhedral_core::impls::DefaultExecutor;
    use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};

    use super::{
        AsyncIo, AsyncIoOptions, Buf, Continuation, DirEntry, Engine, Front, IoBackend, IoBuf,
        IoDone, IoDoneOwned, IoMemory, MAX_PIECE, OpId, OpOptions, OpenSpec, RawFile, RawSock,
        ReadOptions, Refused, Region, Request, SubmitRefused, Then,
    };

    #[derive(Default)]
    struct Record {
        executed: Mutex<Vec<u64>>,
        finished: Mutex<Vec<u64>>,
        failed: Mutex<Vec<u64>>,
        dropped: Mutex<Vec<u64>>,
    }

    impl Record {
        fn executed(&self) -> Vec<u64> {
            self.executed.lock().unwrap().clone()
        }

        fn finished(&self) -> Vec<u64> {
            self.finished.lock().unwrap().clone()
        }

        fn failed(&self) -> Vec<u64> {
            self.failed.lock().unwrap().clone()
        }

        fn dropped(&self) -> Vec<u64> {
            self.dropped.lock().unwrap().clone()
        }

        /// No lifecycle method ran on any frame.
        fn assert_no_lifecycle_call(&self) {
            assert!(self.executed().is_empty(), "execute ran");
            assert!(self.finished().is_empty(), "do_finally ran");
            assert!(self.failed().is_empty(), "do_finally_with_error ran");
        }
    }

    enum DropPanic {
        None,
        Message(&'static str),
        PanickingPayload,
    }

    struct PanickingPayload;

    impl Drop for PanickingPayload {
        fn drop(&mut self) {
            panic!("panic payload drop failed");
        }
    }

    struct TrackedFrame {
        id: u64,
        record: Arc<Record>,
        drop_panic: DropPanic,
    }

    impl Drop for TrackedFrame {
        fn drop(&mut self) {
            self.record.dropped.lock().unwrap().push(self.id);
            match self.drop_panic {
                DropPanic::None => {}
                DropPanic::Message(msg) => panic!("{msg}"),
                DropPanic::PanickingPayload => panic_any(PanickingPayload),
            }
        }
    }

    impl TrackedFrame {
        fn with(header: FrameHeader, record: &Arc<Record>, drop_panic: DropPanic) -> FrameBox {
            let id = header.id_hash();
            FrameBox::new(
                header,
                Self {
                    id,
                    record: record.clone(),
                    drop_panic,
                },
            )
        }

        fn boxed(id: u64, record: &Arc<Record>) -> FrameBox {
            Self::with(FrameHeader::new(id), record, DropPanic::None)
        }

        /// A frame whose kill switch is already set.
        fn killed(id: u64, record: &Arc<Record>) -> FrameBox {
            let switch = Arc::new(AtomicBool::new(true));
            let header = FrameHeader::with_kill_switch(id, Some(switch));
            Self::with(header, record, DropPanic::None)
        }

        fn panicking_on_drop(id: u64, record: &Arc<Record>) -> FrameBox {
            let panic = DropPanic::Message("frame drop panicked");
            Self::with(FrameHeader::new(id), record, panic)
        }

        fn panicking_payload_on_drop(id: u64, record: &Arc<Record>) -> FrameBox {
            let panic = DropPanic::PanickingPayload;
            Self::with(FrameHeader::new(id), record, panic)
        }
    }

    impl Frame for TrackedFrame {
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

    #[derive(Default)]
    struct FakeEngine {
        completed: Mutex<VecDeque<FrameBox>>,
        room_checks: AtomicUsize,
    }

    impl FakeEngine {
        fn remaining(&self) -> usize {
            self.completed.lock().unwrap().len()
        }

        fn room_checks(&self) -> usize {
            self.room_checks.load(Ordering::Relaxed)
        }
    }

    impl Engine for FakeEngine {
        fn submit(
            &self,
            _request: Request,
            buf: Buf,
            then: Then,
            _limit: Option<Duration>,
            _taken: &Cell<bool>,
        ) -> Result<OpId, SubmitRefused> {
            Err(SubmitRefused {
                error: io::Error::other("fake engine refused submission"),
                buf,
                then,
            })
        }

        fn cancel(&self, _id: OpId) {}

        fn poll(&self, room: &mut dyn FnMut() -> bool, offer: &mut dyn FnMut(FrameBox) -> bool) {
            let mut completed = self.completed.lock().unwrap();
            while {
                self.room_checks.fetch_add(1, Ordering::Relaxed);
                room()
            } {
                let Some(frame) = completed.pop_front() else {
                    break;
                };
                if !offer(frame) {
                    break;
                }
            }
        }

        fn backend(&self) -> IoBackend {
            IoBackend::IoUring
        }
    }

    struct FakeSource {
        front: Front,
    }

    impl FakeSource {
        fn new() -> Arc<Self> {
            Arc::new(Self {
                front: Front::new(None),
            })
        }

        fn with_dead_letters(handle: DeadLetterHandle) -> Arc<Self> {
            Arc::new(Self {
                front: Front::new(Some(handle)),
            })
        }

        fn enqueue_completed(&self, engine: &FakeEngine, frame: FrameBox) {
            self.front.pending.fetch_add(1, Ordering::AcqRel);
            engine.completed.lock().unwrap().push_back(frame);
        }
    }

    impl LatticeSource for FakeSource {
        fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
            self.front.downstream.attach(self.clone(), downstream);
        }

        fn pull(
            &self,
            consumer: &mut dyn FnMut(FrameBox),
            stop: &mut dyn FnMut(&FrameBox) -> bool,
            demand: u64,
        ) -> u64 {
            self.front.pull(consumer, stop, demand)
        }

        fn request(&self, demand: u64) {
            if demand == 0 || self.front.is_complete() || self.front.downstream.receiver().is_none()
            {
                return;
            }
            self.front.add_demand(demand);
            self.front.request_pending.store(true, Ordering::SeqCst);
            self.front.serve_requests();
        }

        fn complete(&self) {
            self.front.downstream.complete();
        }

        fn is_complete(&self) -> bool {
            self.front.is_complete()
        }
    }

    #[derive(Default)]
    struct CollectReceiver {
        frames: Mutex<Vec<FrameBox>>,
    }

    impl CollectReceiver {
        fn ids(&self) -> Vec<u64> {
            self.frames
                .lock()
                .unwrap()
                .iter()
                .map(|frame| frame.header().id_hash())
                .collect()
        }
    }

    impl LatticeTerminal for CollectReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for CollectReceiver {
        fn push(&self, frame: FrameBox) {
            self.frames.lock().unwrap().push(frame);
        }

        fn on_complete(&self) {}

        fn on_error(&self, _error: Failure) {}
    }

    /// What a dead-letter handler saw, in the order it saw it.
    type Seen = Arc<Mutex<Vec<(u64, DeadLetterReason)>>>;

    /// Pushes each frame through the default executor on the calling thread.
    struct RunInline;

    impl LatticeTerminal for RunInline {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for RunInline {
        fn push(&self, frame: FrameBox) {
            DefaultExecutor::new().run(frame);
        }

        fn on_complete(&self) {}

        fn on_error(&self, _error: Failure) {}
    }

    /// A sink behind a dead-letter handle whose handler records the frame and the reason, then
    /// drops the frame; the test drives the sink by hand with `request`.
    fn recording_queue() -> (Arc<QueueIngestSink>, DeadLetterHandle, Seen) {
        let seen = Seen::default();
        let record = seen.clone();
        let queue = Arc::new(QueueIngestSink::new());
        let handle = DeadLetterHandle::new(queue.clone(), move |frame, reason| {
            record
                .lock()
                .unwrap()
                .push((frame.header().id_hash(), reason));
        });
        queue.delegate().add_downstream(Arc::new(RunInline));
        (queue, handle, seen)
    }

    fn enqueue_and_reap(source: &FakeSource, engine: &FakeEngine, frames: Vec<FrameBox>) {
        let count = frames.len();
        for frame in frames {
            source.enqueue_completed(engine, frame);
        }
        assert_eq!(source.front.reap_ready(engine), count);
    }

    #[test]
    fn dropping_front_without_a_queue_drops_held_and_ready_frames_plainly_in_hand_out_order() {
        let record = Arc::new(Record::default());
        let engine = FakeEngine::default();
        let source = FakeSource::new();
        let frames = [1, 2, 3, 4].map(|id| TrackedFrame::boxed(id, &record));
        enqueue_and_reap(&source, &engine, frames.into());

        // Pull frame 1 and stop on frame 2: frame 2 moves into `out.held`, while 3 and 4 stay in
        // `out.ready`.
        let mut handed = Vec::new();
        let pulled = source.pull(
            &mut |frame| handed.push(frame),
            &mut |frame| frame.header().id_hash() == 2,
            8,
        );
        assert_eq!(pulled, 1);
        assert_eq!(handed[0].header().id_hash(), 1);
        assert!(record.dropped().is_empty());

        drop(source);

        assert_eq!(
            record.dropped(),
            vec![2, 3, 4],
            "Front::drop must drop held then ready frames in hand-out order"
        );
        record.assert_no_lifecycle_call();
    }

    #[test]
    fn dropping_front_sends_alive_ready_frames_to_the_queue_when_none_are_held() {
        let record = Arc::new(Record::default());
        let engine = FakeEngine::default();
        let (queue, handle, seen) = recording_queue();
        let source = FakeSource::with_dead_letters(handle);
        let frames = [10, 20, 30].map(|id| TrackedFrame::boxed(id, &record));
        enqueue_and_reap(&source, &engine, frames.into());

        drop(source);

        assert!(record.dropped().is_empty(), "the frames wait for a worker");
        queue.delegate().request(u64::MAX);
        let reason = DeadLetterReason::SourceDropped;
        assert_eq!(
            *seen.lock().unwrap(),
            vec![(10, reason), (20, reason), (30, reason)]
        );
        assert_eq!(record.dropped(), vec![10, 20, 30]);
        record.assert_no_lifecycle_call();
    }

    #[test]
    fn dropping_front_sends_an_alive_held_frame_to_the_queue_when_ready_is_empty() {
        let record = Arc::new(Record::default());
        let engine = FakeEngine::default();
        let (queue, handle, seen) = recording_queue();
        let source = FakeSource::with_dead_letters(handle);
        enqueue_and_reap(&source, &engine, vec![TrackedFrame::boxed(42, &record)]);

        let pulled = source.pull(
            &mut |_| panic!("stop matched the only frame"),
            &mut |_| true,
            8,
        );
        assert_eq!(pulled, 0);
        assert!(seen.lock().unwrap().is_empty());

        drop(source);

        queue.delegate().request(u64::MAX);
        assert_eq!(
            *seen.lock().unwrap(),
            vec![(42, DeadLetterReason::SourceDropped)]
        );
        record.assert_no_lifecycle_call();
    }

    #[test]
    fn dropping_front_sends_held_then_ready_alive_frames_once_each_in_hand_out_order() {
        let record = Arc::new(Record::default());
        let engine = FakeEngine::default();
        let (queue, handle, seen) = recording_queue();
        let source = FakeSource::with_dead_letters(handle);
        let frames = [1, 2, 3, 4].map(|id| TrackedFrame::boxed(id, &record));
        enqueue_and_reap(&source, &engine, frames.into());
        let pulled = source.pull(&mut |_| {}, &mut |frame| frame.header().id_hash() == 1, 8);
        assert_eq!(pulled, 0);

        drop(source);
        queue.delegate().request(u64::MAX);
        queue.delegate().request(u64::MAX);

        let reason = DeadLetterReason::SourceDropped;
        assert_eq!(
            *seen.lock().unwrap(),
            vec![(1, reason), (2, reason), (3, reason), (4, reason)]
        );
        record.assert_no_lifecycle_call();
    }

    #[test]
    fn dropping_front_drops_a_killed_frame_plainly_without_reaching_the_queue() {
        let record = Arc::new(Record::default());
        let engine = FakeEngine::default();
        let (queue, handle, seen) = recording_queue();
        let source = FakeSource::with_dead_letters(handle);
        let frames = vec![
            TrackedFrame::killed(1, &record),
            TrackedFrame::boxed(2, &record),
        ];
        enqueue_and_reap(&source, &engine, frames);

        drop(source);

        assert_eq!(record.dropped(), vec![1], "the dead frame drops at once");
        queue.delegate().request(u64::MAX);
        assert_eq!(
            *seen.lock().unwrap(),
            vec![(2, DeadLetterReason::SourceDropped)]
        );
        record.assert_no_lifecycle_call();
    }

    #[test]
    fn dropping_front_drops_alive_frames_plainly_once_the_queue_is_complete() {
        let record = Arc::new(Record::default());
        let engine = FakeEngine::default();
        let (queue, handle, seen) = recording_queue();
        let source = FakeSource::with_dead_letters(handle);
        enqueue_and_reap(&source, &engine, vec![TrackedFrame::boxed(5, &record)]);
        queue.complete();

        drop(source);

        assert_eq!(record.dropped(), vec![5]);
        assert!(seen.lock().unwrap().is_empty());
        record.assert_no_lifecycle_call();
    }

    #[test]
    fn reap_ready_drains_engine_regardless_of_demand_while_hand_out_caps_delivery() {
        let record = Arc::new(Record::default());
        let engine = FakeEngine::default();
        let source = FakeSource::new();
        let downstream = Arc::new(CollectReceiver::default());
        source.clone().add_downstream(downstream.clone());

        for id in [1, 2, 3, 4, 5] {
            source.enqueue_completed(&engine, TrackedFrame::boxed(id, &record));
        }

        // With zero banked demand, reaping still drains every completed operation from the engine
        // into `ready`, and pushes nothing downstream.
        assert_eq!(source.front.reap_ready(&engine), 5);
        assert_eq!(engine.remaining(), 0);
        assert!(engine.room_checks() >= 5);
        assert!(downstream.ids().is_empty());
        assert_eq!(source.front.pending(), 5);

        // Requesting 2 pushes only 2 frames downstream, leaving 3, 4, and 5 queued.
        source.request(2);
        assert_eq!(downstream.ids(), vec![1, 2]);
        assert_eq!(source.front.pending(), 3);

        // A pull that stops on frame 3 holds frame 3 in `out.held` without banking demand.
        assert_eq!(
            source.pull(
                &mut |_| panic!("stop matched frame 3"),
                &mut |frame| frame.header().id_hash() == 3,
                4,
            ),
            0
        );

        // More completions arriving while banked demand is 0 and frames wait in `held` and `ready`
        // are still drained from the engine on the next reap.
        for id in [6, 7] {
            source.enqueue_completed(&engine, TrackedFrame::boxed(id, &record));
        }
        assert_eq!(source.front.reap_ready(&engine), 2);
        assert_eq!(engine.remaining(), 0);
        assert_eq!(source.front.pending(), 5);

        // Pulling with demand 2 delivers `held` first (3), then `ready` (4), never exceeding demand.
        let mut pulled_ids = Vec::new();
        let pulled = source.pull(
            &mut |frame| pulled_ids.push(frame.header().id_hash()),
            &mut |_| false,
            2,
        );
        assert_eq!(pulled, 2);
        assert_eq!(pulled_ids, vec![3, 4]);
        assert_eq!(source.front.pending(), 3);

        // The pulled frames (3, 4) were dropped by the consumer; dropping the source drops the
        // remaining reaped frames (5, 6, 7) plainly after them.
        assert_eq!(record.dropped(), vec![3, 4]);
        drop(source);
        assert_eq!(record.dropped(), vec![3, 4, 5, 6, 7]);
        record.assert_no_lifecycle_call();
    }

    #[test]
    fn dropping_front_contains_frame_drop_panics_across_held_and_ready() {
        let record = Arc::new(Record::default());
        let engine = FakeEngine::default();
        let source = FakeSource::new();
        let frames = vec![
            TrackedFrame::panicking_on_drop(1, &record),
            TrackedFrame::boxed(2, &record),
            TrackedFrame::panicking_payload_on_drop(3, &record),
            TrackedFrame::boxed(4, &record),
        ];
        enqueue_and_reap(&source, &engine, frames);

        // Hold frame 1 in `out.held` while frames 2, 3, and 4 wait in `out.ready`.
        let pulled = source.pull(
            &mut |_| panic!("stop matched frame 1"),
            &mut |frame| frame.header().id_hash() == 1,
            8,
        );
        assert_eq!(pulled, 0);

        drop(source);

        assert_eq!(
            record.dropped(),
            vec![1, 2, 3, 4],
            "a panic in a frame's drop or its payload's drop must not skip remaining queued frames"
        );
        record.assert_no_lifecycle_call();
    }

    #[test]
    fn dropping_front_during_unwind_contains_frame_drop_panics_without_aborting() {
        let record = Arc::new(Record::default());
        let engine = FakeEngine::default();
        let source = FakeSource::new();
        let frames = vec![
            TrackedFrame::panicking_on_drop(10, &record),
            TrackedFrame::boxed(20, &record),
            TrackedFrame::panicking_payload_on_drop(30, &record),
            TrackedFrame::boxed(40, &record),
        ];
        enqueue_and_reap(&source, &engine, frames);

        let pulled = source.pull(
            &mut |_| panic!("stop matched frame 10"),
            &mut |frame| frame.header().id_hash() == 10,
            8,
        );
        assert_eq!(pulled, 0);

        let outer = catch_unwind(AssertUnwindSafe(move || {
            let _guard = source;
            panic!("outer unwind");
        }));
        let err = outer.expect_err("outer panic should unwind past Front::drop");
        assert_eq!(err.downcast_ref::<&str>().copied(), Some("outer unwind"));
        assert_eq!(
            record.dropped(),
            vec![10, 20, 30, 40],
            "dropping Front during unwind must drop every held and ready frame in order"
        );
        record.assert_no_lifecycle_call();
    }

    #[test]
    fn io_backend_discriminants_round_trip_and_reject_unknown_values() {
        let cases = [
            (IoBackend::IoUring, 0u8),
            (IoBackend::Positional, 1u8),
            (IoBackend::Iocp, 2u8),
            (IoBackend::IoRing, 3u8),
        ];
        for (backend, expected) in cases {
            assert_eq!(backend as u8, expected);
            assert_eq!(backend.as_u8(), expected);
            assert_eq!(u8::from(backend), expected);
            assert_eq!(IoBackend::from_u8(expected), Some(backend));
        }
        for unknown in 4..=u8::MAX {
            assert_eq!(IoBackend::from_u8(unknown), None, "unknown code {unknown}");
        }
    }

    #[test]
    fn io_backend_display_names_all_variants() {
        assert_eq!(IoBackend::IoUring.to_string(), "io_uring");
        assert_eq!(IoBackend::Positional.to_string(), "positional");
        assert_eq!(IoBackend::Iocp.to_string(), "iocp");
        assert_eq!(IoBackend::IoRing.to_string(), "ioring");
    }

    #[test]
    fn async_io_backend_is_callable_without_platform_cfg() {
        let io = AsyncIo::open().unwrap();
        let backend = io.backend();
        assert_eq!(IoBackend::from_u8(backend.as_u8()), Some(backend));
        assert!(!backend.to_string().is_empty());
    }

    #[test]
    fn two_async_io_sources_spread_reap_frame_routing_hashes() {
        const PUSHES: usize = 8;

        #[derive(Default)]
        struct Capture {
            frames: Mutex<Vec<FrameBox>>,
        }

        impl LatticeTerminal for Capture {
            fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
        }

        impl LatticeReceiver for Capture {
            fn push(&self, frame: FrameBox) {
                self.frames.lock().unwrap().push(frame);
            }

            fn on_complete(&self) {}

            fn on_error(&self, _error: Failure) {}
        }

        let options = AsyncIoOptions {
            positional_io: true,
            windows_ioring: false,
            ..AsyncIoOptions::default()
        };
        let a = AsyncIo::open_with_options(options.clone()).unwrap();
        let b = AsyncIo::open_with_options(options).unwrap();
        let cap_a = Arc::new(Capture::default());
        let cap_b = Arc::new(Capture::default());
        a.clone().add_downstream(cap_a.clone());
        b.clone().add_downstream(cap_b.clone());

        a.unreaped.store(1, Ordering::Release);
        b.unreaped.store(1, Ordering::Release);

        let mut seq_a = Vec::with_capacity(PUSHES);
        let mut seq_b = Vec::with_capacity(PUSHES);
        let mut id_a = None;
        let mut id_b = None;

        for _ in 0..PUSHES {
            a.request(1);
            b.request(1);
            let mut frames_a = std::mem::take(&mut *cap_a.frames.lock().unwrap());
            let mut frames_b = std::mem::take(&mut *cap_b.frames.lock().unwrap());
            assert_eq!(frames_a.len(), 1);
            assert_eq!(frames_b.len(), 1);
            let fa = frames_a.remove(0);
            let fb = frames_b.remove(0);

            assert!(!fa.header().is_ordered(), "reap frame must be unordered");
            assert!(!fb.header().is_ordered(), "reap frame must be unordered");
            if let Some(expected) = id_a {
                assert_eq!(fa.header().id_hash(), expected);
            } else {
                id_a = Some(fa.header().id_hash());
            }
            if let Some(expected) = id_b {
                assert_eq!(fb.header().id_hash(), expected);
            } else {
                id_b = Some(fb.header().id_hash());
            }
            seq_a.push(fa.header().routing_hash());
            seq_b.push(fb.header().routing_hash());

            // Recycling homes the key frame without executing a reap or entering pacing back-off.
            fa.do_finally();
            fb.do_finally();
        }

        a.unreaped.store(0, Ordering::Release);
        b.unreaped.store(0, Ordering::Release);

        assert_ne!(
            id_a.unwrap(),
            id_b.unwrap(),
            "distinct AsyncIo sources must not share a key-frame id hash"
        );
        for k in 0..PUSHES {
            assert_ne!(
                seq_a[k], seq_b[k],
                "two AsyncIo sources collided on push {k}"
            );
        }
        for k in 1..PUSHES {
            assert_ne!(seq_a[k - 1], seq_a[k], "source A must advance routing hash");
            assert_ne!(seq_b[k - 1], seq_b[k], "source B must advance routing hash");
        }
        let first_xor = seq_a[0] ^ seq_b[0];
        assert!(
            (1..PUSHES).any(|k| (seq_a[k] ^ seq_b[k]) != first_xor),
            "routing hashes across AsyncIo sources must not differ only by a constant XOR"
        );
    }

    #[cfg(unix)]
    fn dummy_file() -> RawFile {
        -1
    }

    #[cfg(windows)]
    fn dummy_file() -> RawFile {
        null_mut()
    }

    #[cfg(unix)]
    fn dummy_sock() -> RawSock {
        -1
    }

    #[cfg(windows)]
    fn dummy_sock() -> RawSock {
        0
    }

    fn loopback() -> SocketAddr {
        SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9))
    }

    /// Owned state moved into a continuation: records whether it was dropped without running, or
    /// carries its identity into the frame when the continuation is invoked.
    struct DropGuard {
        id: u64,
        dropped: Arc<AtomicBool>,
    }

    impl DropGuard {
        fn new(id: u64) -> (Self, Arc<AtomicBool>) {
            let dropped = Arc::new(AtomicBool::new(false));
            (
                Self {
                    id,
                    dropped: dropped.clone(),
                },
                dropped,
            )
        }
    }

    impl Drop for DropGuard {
        fn drop(&mut self) {
            self.dropped.store(true, Ordering::Release);
        }
    }

    /// Custom `IoMemory` implementation that tracks drop and preserves an identity tag.
    struct OwnedMemory {
        tag: u64,
        bytes: Vec<u8>,
        dropped: Arc<AtomicBool>,
    }

    impl OwnedMemory {
        fn new(tag: u64, bytes: Vec<u8>) -> (Self, Arc<AtomicBool>) {
            let dropped = Arc::new(AtomicBool::new(false));
            (
                Self {
                    tag,
                    bytes,
                    dropped: dropped.clone(),
                },
                dropped,
            )
        }
    }

    impl Drop for OwnedMemory {
        fn drop(&mut self) {
            self.dropped.store(true, Ordering::Release);
        }
    }

    // SAFETY: `self.bytes` is a heap-allocated `Vec<u8>` whose data address stays fixed on move
    // and is initialized for `len()` bytes.
    unsafe impl IoMemory for OwnedMemory {
        fn as_mut_ptr(&mut self) -> *mut u8 {
            self.bytes.as_mut_ptr()
        }

        fn len(&self) -> usize {
            self.bytes.len()
        }
    }

    /// Frame produced when a caller invokes a recovered continuation with the refusal error.
    struct RecoveredFrame {
        guard_id: u64,
        error_kind: io::ErrorKind,
        error_message: String,
    }

    impl Frame for RecoveredFrame {}

    fn tracked_io_then(id: u64) -> (Continuation<IoDone>, Arc<AtomicBool>) {
        let (guard, dropped) = DropGuard::new(id);
        let then: Continuation<IoDone> = Box::new(move |done| {
            let guard = guard;
            let guard_id = guard.id;
            let err = done.result.expect_err("recovered error");
            FrameBox::new(
                FrameHeader::new(guard_id),
                RecoveredFrame {
                    guard_id,
                    error_kind: err.kind(),
                    error_message: err.to_string(),
                },
            )
        });
        (then, dropped)
    }

    fn tracked_res_then<T: 'static>(id: u64) -> (Continuation<io::Result<T>>, Arc<AtomicBool>) {
        let (guard, dropped) = DropGuard::new(id);
        let then: Continuation<io::Result<T>> = Box::new(move |res| {
            let guard = guard;
            let guard_id = guard.id;
            let err = match res {
                Ok(_) => panic!("expected recovered error"),
                Err(err) => err,
            };
            FrameBox::new(
                FrameHeader::new(guard_id),
                RecoveredFrame {
                    guard_id,
                    error_kind: err.kind(),
                    error_message: err.to_string(),
                },
            )
        });
        (then, dropped)
    }

    fn tracked_owned_then(id: u64) -> (Continuation<IoDoneOwned<OwnedMemory>>, Arc<AtomicBool>) {
        let (guard, dropped) = DropGuard::new(id);
        let then: Continuation<IoDoneOwned<OwnedMemory>> = Box::new(move |done| {
            let guard = guard;
            let guard_id = guard.id;
            let err = done.result.expect_err("recovered error");
            FrameBox::new(
                FrameHeader::new(guard_id),
                RecoveredFrame {
                    guard_id,
                    error_kind: err.kind(),
                    error_message: err.to_string(),
                },
            )
        });
        (then, dropped)
    }

    fn downcast_recovered(frame: FrameBox) -> RecoveredFrame {
        frame
            .downcast::<RecoveredFrame>()
            .expect("RecoveredFrame")
            .into_inner()
            .1
    }

    fn all_backends() -> Vec<Arc<AsyncIo>> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            vec![
                AsyncIo::open_with_options(AsyncIoOptions {
                    positional_io: false,
                    ..AsyncIoOptions::default()
                })
                .unwrap(),
                AsyncIo::open_with_options(AsyncIoOptions {
                    positional_io: true,
                    ..AsyncIoOptions::default()
                })
                .unwrap(),
            ]
        }
        #[cfg(windows)]
        {
            vec![
                AsyncIo::open_with_options(AsyncIoOptions {
                    windows_ioring: true,
                    ..AsyncIoOptions::default()
                })
                .unwrap(),
                AsyncIo::open_with_options(AsyncIoOptions {
                    windows_ioring: false,
                    ..AsyncIoOptions::default()
                })
                .unwrap(),
            ]
        }
    }

    #[test]
    fn refused_error_conversions_and_formatting_preserve_error() {
        let (then, dropped) = tracked_io_then(77);
        let refused = Refused {
            error: io::Error::new(io::ErrorKind::InvalidInput, "bad piece size"),
            then,
            buf: IoBuf {
                bytes: vec![1, 2, 3],
                filled: 2,
            },
        };
        assert_eq!(refused.error().kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.to_string(), "bad piece size");
        assert!(format!("{refused:?}").contains("Refused"));
        assert!(format!("{refused:?}").contains("bad piece size"));
        assert_eq!(
            refused.source().expect("source").to_string(),
            "bad piece size"
        );
        assert!(!dropped.load(Ordering::Acquire));

        let (error, then, buf) = refused.into_parts();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(buf.bytes, vec![1, 2, 3]);
        assert_eq!(buf.filled, 2);
        let recovered = downcast_recovered(then(IoDone {
            buf,
            result: Err(error),
        }));
        assert_eq!(recovered.guard_id, 77);
        assert_eq!(recovered.error_kind, io::ErrorKind::InvalidInput);
        assert_eq!(recovered.error_message, "bad piece size");
        assert!(dropped.load(Ordering::Acquire));

        // `From<Refused<T, B>> for io::Error` preserves kind and message.
        let (then2, dropped2) = tracked_res_then::<()>(88);
        let refused2 = Refused {
            error: io::Error::new(io::ErrorKind::PermissionDenied, "denied"),
            then: then2,
            buf: (),
        };
        let converted: io::Error = refused2.into();
        assert!(dropped2.load(Ordering::Acquire));
        assert_eq!(converted.kind(), io::ErrorKind::PermissionDenied);
        assert_eq!(converted.to_string(), "denied");

        // `into_error` preserves kind and message.
        let (then3, dropped3) = tracked_res_then::<()>(99);
        let refused3 = Refused {
            error: io::Error::other("other refusal"),
            then: then3,
            buf: (),
        };
        let converted3 = refused3.into_error();
        assert!(dropped3.load(Ordering::Acquire));
        assert_eq!(converted3.kind(), io::ErrorKind::Other);
        assert_eq!(converted3.to_string(), "other refusal");
    }

    #[test]
    fn fake_engine_refusal_hands_back_continuation_and_buffer_without_dropping() {
        let engine = FakeEngine::default();
        let taken = Cell::new(false);

        // `Then::Io` + `IoBuf`.
        let (then, dropped) = tracked_io_then(11);
        let refused = engine
            .submit(
                Request::Recv { sock: 0 },
                IoBuf {
                    bytes: vec![9, 8, 7],
                    filled: 0,
                }
                .into(),
                Then::Io(then),
                None,
                &taken,
            )
            .unwrap_err();
        assert!(!taken.get());
        assert!(!dropped.load(Ordering::Acquire));
        let refused = super::refused_io(refused);
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.bytes, vec![9, 8, 7]);
        assert_eq!(refused.error.kind(), io::ErrorKind::Other);
        let frame = downcast_recovered((refused.then)(IoDone {
            buf: refused.buf,
            result: Err(refused.error),
        }));
        assert_eq!(frame.guard_id, 11);
        assert!(frame.error_message.contains("fake engine refused"));

        // `Then::Owned` + `OwnedMemory`.
        let (mut mem, mem_dropped) = OwnedMemory::new(55, vec![4, 5, 6]);
        let region = Region::of(&mut mem);
        let (then, then_dropped) = tracked_owned_then(12);
        let refused = engine
            .submit(
                Request::Read {
                    file: 0,
                    offset: 0,
                    piece: 64,
                },
                Buf::Region(region),
                Then::owned(mem, then),
                None,
                &taken,
            )
            .unwrap_err();
        assert!(!taken.get());
        assert!(!mem_dropped.load(Ordering::Acquire));
        assert!(!then_dropped.load(Ordering::Acquire));
        let refused = super::refused_owned::<OwnedMemory>(refused);
        assert!(!mem_dropped.load(Ordering::Acquire));
        assert!(!then_dropped.load(Ordering::Acquire));
        assert_eq!(refused.buf.tag, 55);
        assert_eq!(refused.buf.bytes, vec![4, 5, 6]);
        drop(refused);
        assert!(mem_dropped.load(Ordering::Acquire));
        assert!(then_dropped.load(Ordering::Acquire));
    }

    #[test]
    fn completed_async_io_refuses_every_submission_and_returns_continuation_and_buffer() {
        for io in all_backends() {
            io.complete();

            // `read`
            let (then, dropped) = tracked_io_then(1);
            let refused = io
                .read(
                    dummy_file(),
                    0,
                    IoBuf {
                        bytes: vec![1, 2, 3, 4],
                        filled: 0,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.bytes, vec![1, 2, 3, 4]);
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            assert!(refused.error.to_string().contains("complete"));
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
            let frame = downcast_recovered((refused.then)(IoDone {
                buf: refused.buf,
                result: Err(refused.error),
            }));
            assert_eq!(frame.guard_id, 1);

            // `read_with`
            let (then, dropped) = tracked_io_then(2);
            let refused = io
                .read_with(
                    dummy_file(),
                    0,
                    IoBuf {
                        bytes: vec![5; 8],
                        filled: 0,
                    },
                    ReadOptions::with_piece(4096),
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.bytes, vec![5; 8]);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
            drop(refused);
            assert!(dropped.load(Ordering::Acquire));

            // `read_into`
            let (mem, mem_dropped) = OwnedMemory::new(201, vec![7; 16]);
            let (then, then_dropped) = tracked_owned_then(3);
            let refused = io.read_into(dummy_file(), 0, mem, then).unwrap_err();
            assert!(!mem_dropped.load(Ordering::Acquire));
            assert!(!then_dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.tag, 201);
            assert_eq!(refused.buf.bytes, vec![7; 16]);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
            drop(refused);
            assert!(mem_dropped.load(Ordering::Acquire));
            assert!(then_dropped.load(Ordering::Acquire));

            // `write`
            let (then, dropped) = tracked_io_then(4);
            let refused = io
                .write(
                    dummy_file(),
                    0,
                    IoBuf {
                        bytes: vec![1, 2],
                        filled: 2,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.bytes, vec![1, 2]);
            assert_eq!(io.pending(), 0);
            drop(refused);

            // `write_from`
            let (mem, mem_dropped) = OwnedMemory::new(202, vec![9; 16]);
            let (then, then_dropped) = tracked_owned_then(40);
            let refused = io.write_from(dummy_file(), 0, mem, then).unwrap_err();
            assert!(!mem_dropped.load(Ordering::Acquire));
            assert!(!then_dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.tag, 202);
            assert_eq!(refused.buf.bytes, vec![9; 16]);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
            drop(refused);
            assert!(mem_dropped.load(Ordering::Acquire));
            assert!(then_dropped.load(Ordering::Acquire));

            // `send`, `send_with`, `recv`, `recv_with`, `send_to`
            let (then, dropped) = tracked_io_then(5);
            let refused = io
                .send(
                    dummy_sock(),
                    IoBuf {
                        bytes: vec![9],
                        filled: 1,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.bytes, vec![9]);
            drop(refused);

            let (then, dropped) = tracked_io_then(6);
            let refused = io
                .send_with(
                    dummy_sock(),
                    IoBuf {
                        bytes: vec![8],
                        filled: 1,
                    },
                    OpOptions::default(),
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.bytes, vec![8]);
            drop(refused);

            let (then, dropped) = tracked_io_then(7);
            let refused = io
                .recv(
                    dummy_sock(),
                    IoBuf {
                        bytes: vec![0; 4],
                        filled: 0,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.bytes.len(), 4);
            drop(refused);

            let (then, dropped) = tracked_io_then(8);
            let refused = io
                .recv_with(
                    dummy_sock(),
                    IoBuf {
                        bytes: vec![0; 4],
                        filled: 0,
                    },
                    OpOptions::default(),
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.bytes.len(), 4);
            drop(refused);

            let (then, dropped) = tracked_io_then(9);
            let refused = io
                .send_to(
                    dummy_sock(),
                    loopback(),
                    IoBuf {
                        bytes: vec![3],
                        filled: 1,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.buf.bytes, vec![3]);
            drop(refused);

            // `accept`, `accept_with`, `connect`, `connect_with`, `open_path`, `open_file`, `rename`, `file_len`
            let (then, dropped) = tracked_res_then(10);
            let refused = io.accept(dummy_sock(), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 10);

            let (then, dropped) = tracked_res_then(11);
            let refused = io
                .accept_with(dummy_sock(), OpOptions::default(), then)
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            drop(refused);

            let (then, dropped) = tracked_res_then(12);
            let refused = io.connect(dummy_sock(), loopback(), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            drop(refused);

            let (then, dropped) = tracked_res_then(13);
            let refused = io
                .connect_with(dummy_sock(), loopback(), OpOptions::default(), then)
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 13);

            let (then, dropped) = tracked_res_then(14);
            let refused = io
                .open_path(Path::new("x"), OpenSpec::default(), then)
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            drop(refused);

            #[cfg(any(target_os = "linux", target_os = "android"))]
            {
                let (then, dropped) = tracked_res_then(15);
                let refused = io
                    .open_file(Path::new("x"), libc::O_RDONLY, 0, then)
                    .unwrap_err();
                assert!(!dropped.load(Ordering::Acquire));
                drop(refused);
            }

            let (then, dropped) = tracked_res_then(16);
            let refused = io.rename(Path::new("a"), Path::new("b"), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            drop(refused);

            let (then, dropped) = tracked_res_then(18);
            let refused = io
                .rename_durable(Path::new("a"), Path::new("b"), then)
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 18);

            let (then, dropped) = tracked_res_then(17);
            let refused = io.file_len(dummy_file(), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 17);

            let (then, dropped) = tracked_res_then(18);
            let refused = io.sync_data(dummy_file(), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert!(refused.error.to_string().contains("complete"));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 18);

            let (then, dropped) = tracked_res_then(19);
            let refused = io.sync_all(dummy_file(), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert!(refused.error.to_string().contains("complete"));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 19);

            let (then, dropped) = tracked_res_then(20);
            let refused = io.truncate(dummy_file(), 0, then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert!(refused.error.to_string().contains("complete"));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 20);

            let (then, dropped) = tracked_res_then(21);
            let refused = io.unlink(Path::new("x"), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert!(refused.error.to_string().contains("complete"));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 21);

            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
        }
    }

    #[test]
    fn validation_refusals_return_continuation_and_buffer_without_dropping() {
        let io = AsyncIo::open().unwrap();

        // Empty read buffer.
        let (then, dropped) = tracked_io_then(30);
        let refused = io
            .read(dummy_file(), 0, IoBuf::default(), then)
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert!(refused.buf.bytes.is_empty());
        drop(refused);
        assert!(dropped.load(Ordering::Acquire));

        // Bad `ReadOptions::piece` on `read_with`.
        for bad in [0, MAX_PIECE + 1] {
            let (then, dropped) = tracked_io_then(31);
            let refused = io
                .read_with(
                    dummy_file(),
                    0,
                    IoBuf {
                        bytes: vec![1, 2, 3],
                        filled: 0,
                    },
                    ReadOptions::with_piece(bad),
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert_eq!(refused.buf.bytes, vec![1, 2, 3]);
            drop(refused);
        }

        // Empty region on `read_into` and bad piece on `read_into_with`.
        let (mem, mem_dropped) = OwnedMemory::new(32, Vec::new());
        let (then, then_dropped) = tracked_owned_then(32);
        let refused = io.read_into(dummy_file(), 0, mem, then).unwrap_err();
        assert!(!mem_dropped.load(Ordering::Acquire));
        assert!(!then_dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.buf.tag, 32);
        drop(refused);
        assert!(mem_dropped.load(Ordering::Acquire));
        assert!(then_dropped.load(Ordering::Acquire));

        let (mem, mem_dropped) = OwnedMemory::new(33, vec![42; 8]);
        let (then, then_dropped) = tracked_owned_then(33);
        let refused = io
            .read_into_with(dummy_file(), 0, mem, ReadOptions::with_piece(0), then)
            .unwrap_err();
        assert!(!mem_dropped.load(Ordering::Acquire));
        assert!(!then_dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.buf.tag, 33);
        assert_eq!(refused.buf.bytes, vec![42; 8]);
        drop(refused);

        // Zero-filled and over-filled `write`.
        for filled in [0, 5] {
            let (then, dropped) = tracked_io_then(34);
            let refused = io
                .write(
                    dummy_file(),
                    0,
                    IoBuf {
                        bytes: vec![1, 2, 3],
                        filled,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert_eq!(refused.buf.bytes, vec![1, 2, 3]);
            assert_eq!(refused.buf.filled, filled);
            drop(refused);
        }

        // Empty region and overflowing `offset + len` on `write_from`.
        let (mem, mem_dropped) = OwnedMemory::new(340, Vec::new());
        let (then, then_dropped) = tracked_owned_then(340);
        let refused = io.write_from(dummy_file(), 0, mem, then).unwrap_err();
        assert!(!mem_dropped.load(Ordering::Acquire));
        assert!(!then_dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(refused.buf.tag, 340);
        drop(refused);
        assert!(mem_dropped.load(Ordering::Acquire));
        assert!(then_dropped.load(Ordering::Acquire));

        for (offset, len) in [(u64::MAX - 10, 32usize), (u64::MAX, 1usize)] {
            let (mem, mem_dropped) = OwnedMemory::new(341, vec![0x5A; len]);
            let (then, then_dropped) = tracked_owned_then(341);
            let refused = io.write_from(dummy_file(), offset, mem, then).unwrap_err();
            assert!(!mem_dropped.load(Ordering::Acquire));
            assert!(!then_dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            let msg = refused.error.to_string();
            assert!(msg.contains(&offset.to_string()), "{msg}");
            assert!(msg.contains(&len.to_string()), "{msg}");
            assert_eq!(refused.buf.tag, 341);
            assert_eq!(refused.buf.bytes, vec![0x5A; len]);
            drop(refused);
            assert!(mem_dropped.load(Ordering::Acquire));
            assert!(then_dropped.load(Ordering::Acquire));
        }

        // Over-filled `send`, `send_with`, `send_to`.
        let (then, dropped) = tracked_io_then(35);
        let refused = io
            .send(
                dummy_sock(),
                IoBuf {
                    bytes: vec![1],
                    filled: 2,
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        drop(refused);

        let (then, dropped) = tracked_io_then(36);
        let refused = io
            .send_with(
                dummy_sock(),
                IoBuf {
                    bytes: vec![1],
                    filled: 2,
                },
                OpOptions::default(),
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        drop(refused);

        let (then, dropped) = tracked_io_then(37);
        let refused = io
            .send_to(
                dummy_sock(),
                loopback(),
                IoBuf {
                    bytes: vec![1],
                    filled: 2,
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        drop(refused);

        // `open_path` with neither read nor write.
        let (then, dropped) = tracked_res_then(38);
        let refused = io
            .open_path(
                Path::new("x"),
                OpenSpec {
                    read: false,
                    write: false,
                    ..OpenSpec::default()
                },
                then,
            )
            .unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        drop(refused);

        // `truncate` with `len > i64::MAX as u64` refuses at entry and names the rejected value.
        for bad_len in [i64::MAX as u64 + 1, u64::MAX] {
            let (then, dropped) = tracked_res_then(39);
            let refused = io.truncate(dummy_file(), bad_len, then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert!(
                refused.error.to_string().contains(&bad_len.to_string()),
                "error should name rejected value {bad_len}, got: {}",
                refused.error
            );
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 39);
            assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);
        }

        // `unlink` with an interior NUL byte refuses at entry without dropping `then`.
        let (then, dropped) = tracked_res_then(40);
        let refused = io.unlink(Path::new("bad\0path"), then).unwrap_err();
        assert!(!dropped.load(Ordering::Acquire));
        assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
        let frame = downcast_recovered((refused.then)(Err(refused.error)));
        assert_eq!(frame.guard_id, 40);
        assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

        // `rename_durable` with an interior NUL byte in `from` or `to`.
        for (id, from, to, expected_fragment) in [
            (41, Path::new("bad\0from"), Path::new("ok_to"), "bad\\0from"),
            (42, Path::new("ok_from"), Path::new("bad\0to"), "bad\\0to"),
        ] {
            let (then, dropped) = tracked_res_then(id);
            let refused = io.rename_durable(from, to, then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert!(
                refused.error.to_string().contains(expected_fragment),
                "refusal message must name the rejected path, got: {}",
                refused.error
            );
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, id);
            assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);
            assert!(dropped.load(Ordering::Acquire));
        }
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
    }

    #[cfg(any(target_os = "linux", target_os = "android"))]
    #[test]
    fn engine_refusals_on_uring_and_positional_return_continuation_without_dropping() {
        for io in all_backends() {
            // Engine-level NUL byte rejection in `Uring::kind` / `positional::kind`.
            let (then, dropped) = tracked_res_then(50);
            let refused = io
                .open_path(Path::new("bad\0path"), OpenSpec::default(), then)
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 50);
            assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

            let (then, dropped) = tracked_res_then(51);
            let refused = io
                .open_file(Path::new("bad\0path"), libc::O_RDONLY, 0, then)
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
            drop(refused);

            let (then, dropped) = tracked_res_then(52);
            let refused = io
                .rename(Path::new("a"), Path::new("b\0c"), then)
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
            drop(refused);

            let (then, dropped) = tracked_res_then(53);
            let refused = io.unlink(Path::new("bad\0path"), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
            drop(refused);
        }
    }

    #[test]
    fn question_mark_converts_refused_into_io_error() {
        fn try_read(io: &AsyncIo) -> io::Result<()> {
            let (then, _) = tracked_io_then(60);
            io.read(dummy_file(), 0, IoBuf::default(), then)?;
            Ok(())
        }
        fn try_connect(io: &AsyncIo) -> io::Result<OpId> {
            let (then, _) = tracked_res_then(61);
            let id = io.connect_with(dummy_sock(), loopback(), OpOptions::default(), then)?;
            Ok(id)
        }
        let io = AsyncIo::open().unwrap();
        let err = try_read(&io).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
        io.complete();
        let err = try_connect(&io).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::Other);
        assert!(err.to_string().contains("complete"));
        assert_eq!(io.pending(), 0);
    }

    #[test]
    fn offset_overflow_refuses_reads_and_writes_at_entry_and_allows_u64_max_boundary() {
        let overflow_cases = [(u64::MAX - 10, 32usize), (u64::MAX, 1usize)];

        for io in all_backends() {
            for (offset, len) in overflow_cases {
                // `read`
                let (then, dropped) = tracked_io_then(100);
                let refused = io
                    .read(
                        dummy_file(),
                        offset,
                        IoBuf {
                            bytes: vec![0x5A; len],
                            filled: 0,
                        },
                        then,
                    )
                    .unwrap_err();
                assert!(!dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
                let msg = refused.error.to_string();
                assert!(msg.contains(&offset.to_string()), "msg={msg}");
                assert!(msg.contains(&len.to_string()), "msg={msg}");
                assert_eq!(refused.buf.bytes, vec![0x5A; len]);
                assert_eq!(io.pending(), 0);
                assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
                let frame = downcast_recovered((refused.then)(IoDone {
                    buf: refused.buf,
                    result: Err(refused.error),
                }));
                assert_eq!(frame.guard_id, 100);
                assert!(dropped.load(Ordering::Acquire));

                // `read_with`
                let (then, dropped) = tracked_io_then(101);
                let refused = io
                    .read_with(
                        dummy_file(),
                        offset,
                        IoBuf {
                            bytes: vec![0x6B; len],
                            filled: 0,
                        },
                        ReadOptions::with_piece(16),
                        then,
                    )
                    .unwrap_err();
                assert!(!dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
                let msg = refused.error.to_string();
                assert!(msg.contains(&offset.to_string()), "msg={msg}");
                assert!(msg.contains(&len.to_string()), "msg={msg}");
                assert_eq!(refused.buf.bytes, vec![0x6B; len]);
                assert_eq!(io.pending(), 0);
                assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
                drop(refused);
                assert!(dropped.load(Ordering::Acquire));

                // `read_into`
                let (mem, mem_dropped) = OwnedMemory::new(102, vec![0x7C; len]);
                let (then, then_dropped) = tracked_owned_then(102);
                let refused = io.read_into(dummy_file(), offset, mem, then).unwrap_err();
                assert!(!mem_dropped.load(Ordering::Acquire));
                assert!(!then_dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
                let msg = refused.error.to_string();
                assert!(msg.contains(&offset.to_string()), "msg={msg}");
                assert!(msg.contains(&len.to_string()), "msg={msg}");
                assert_eq!(refused.buf.tag, 102);
                assert_eq!(refused.buf.bytes, vec![0x7C; len]);
                assert_eq!(io.pending(), 0);
                assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
                drop(refused);
                assert!(mem_dropped.load(Ordering::Acquire));
                assert!(then_dropped.load(Ordering::Acquire));

                // `read_into_with`
                let (mem, mem_dropped) = OwnedMemory::new(103, vec![0x8D; len]);
                let (then, then_dropped) = tracked_owned_then(103);
                let refused = io
                    .read_into_with(dummy_file(), offset, mem, ReadOptions::with_piece(16), then)
                    .unwrap_err();
                assert!(!mem_dropped.load(Ordering::Acquire));
                assert!(!then_dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
                let msg = refused.error.to_string();
                assert!(msg.contains(&offset.to_string()), "msg={msg}");
                assert!(msg.contains(&len.to_string()), "msg={msg}");
                assert_eq!(refused.buf.tag, 103);
                assert_eq!(refused.buf.bytes, vec![0x8D; len]);
                assert_eq!(io.pending(), 0);
                assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
                drop(refused);
                assert!(mem_dropped.load(Ordering::Acquire));
                assert!(then_dropped.load(Ordering::Acquire));

                // `write`
                let (then, dropped) = tracked_io_then(104);
                let refused = io
                    .write(
                        dummy_file(),
                        offset,
                        IoBuf {
                            bytes: vec![0x9E; len],
                            filled: len,
                        },
                        then,
                    )
                    .unwrap_err();
                assert!(!dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
                let msg = refused.error.to_string();
                assert!(msg.contains(&offset.to_string()), "msg={msg}");
                assert!(msg.contains(&len.to_string()), "msg={msg}");
                assert_eq!(refused.buf.bytes, vec![0x9E; len]);
                assert_eq!(refused.buf.filled, len);
                assert_eq!(io.pending(), 0);
                assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
                drop(refused);
                assert!(dropped.load(Ordering::Acquire));
            }

            // On a completed source, overflowing (offset, len) is still refused at entry with
            // `InvalidInput`, while the exact boundary `offset + len == u64::MAX` passes entry
            // validation and reaches `submit` (refused as complete with `ErrorKind::Other`).
            io.complete();

            for len in [1usize, 32usize] {
                let boundary = u64::MAX - len as u64;

                let (then, dropped) = tracked_io_then(110);
                let refused = io
                    .read(
                        dummy_file(),
                        boundary,
                        IoBuf {
                            bytes: vec![1; len],
                            filled: 0,
                        },
                        then,
                    )
                    .unwrap_err();
                assert!(!dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::Other);
                drop(refused);

                let (then, dropped) = tracked_io_then(111);
                let refused = io
                    .read_with(
                        dummy_file(),
                        boundary,
                        IoBuf {
                            bytes: vec![2; len],
                            filled: 0,
                        },
                        ReadOptions::with_piece(16),
                        then,
                    )
                    .unwrap_err();
                assert!(!dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::Other);
                drop(refused);

                let (mem, mem_dropped) = OwnedMemory::new(112, vec![3; len]);
                let (then, then_dropped) = tracked_owned_then(112);
                let refused = io.read_into(dummy_file(), boundary, mem, then).unwrap_err();
                assert!(!mem_dropped.load(Ordering::Acquire));
                assert!(!then_dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::Other);
                drop(refused);

                let (mem, mem_dropped) = OwnedMemory::new(113, vec![4; len]);
                let (then, then_dropped) = tracked_owned_then(113);
                let refused = io
                    .read_into_with(
                        dummy_file(),
                        boundary,
                        mem,
                        ReadOptions::with_piece(16),
                        then,
                    )
                    .unwrap_err();
                assert!(!mem_dropped.load(Ordering::Acquire));
                assert!(!then_dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::Other);
                drop(refused);

                let (then, dropped) = tracked_io_then(114);
                let refused = io
                    .write(
                        dummy_file(),
                        boundary,
                        IoBuf {
                            bytes: vec![5; len],
                            filled: len,
                        },
                        then,
                    )
                    .unwrap_err();
                assert!(!dropped.load(Ordering::Acquire));
                assert_eq!(refused.error.kind(), io::ErrorKind::Other);
                drop(refused);
            }

            // `write` checks `buf.filled`, not `buf.bytes.len()`: `offset + filled == u64::MAX`
            // passes entry validation even if `offset + bytes.len()` would wrap.
            let (then, dropped) = tracked_io_then(115);
            let refused = io
                .write(
                    dummy_file(),
                    u64::MAX - 10,
                    IoBuf {
                        bytes: vec![6; 32],
                        filled: 10,
                    },
                    then,
                )
                .unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            drop(refused);
        }
    }

    #[test]
    fn dir_ops_refuse_interior_nul_and_completed_source_with_then_untouched() {
        let nul_path = Path::new("dir\0entry");
        let expected_path = format!("{nul_path:?}");
        for io in all_backends() {
            // Interior NUL is refused at entry for all three directory methods.
            let (then, dropped) = tracked_res_then::<Vec<DirEntry>>(70);
            let refused = io.list(nul_path, then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert!(
                refused.error.to_string().contains(&expected_path),
                "expected error to name rejected path {expected_path}, got: {}",
                refused.error
            );
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 70);
            assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

            let (then, dropped) = tracked_res_then::<()>(71);
            let refused = io.create_dir(nul_path, then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert!(
                refused.error.to_string().contains(&expected_path),
                "expected error to name rejected path {expected_path}, got: {}",
                refused.error
            );
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 71);
            assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

            let (then, dropped) = tracked_res_then::<()>(72);
            let refused = io.create_dir_all(nul_path, then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert!(
                refused.error.to_string().contains(&expected_path),
                "expected error to name rejected path {expected_path}, got: {}",
                refused.error
            );
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 72);
            assert_eq!(frame.error_kind, io::ErrorKind::InvalidInput);

            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);

            // A completed AsyncIo refuses all three methods with `then` untouched.
            io.complete();

            let (then, dropped) = tracked_res_then::<Vec<DirEntry>>(73);
            let refused = io.list(Path::new("."), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 73);

            let (then, dropped) = tracked_res_then::<()>(74);
            let refused = io.create_dir(Path::new("some_dir"), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 74);

            let (then, dropped) = tracked_res_then::<()>(75);
            let refused = io.create_dir_all(Path::new("some/dir"), then).unwrap_err();
            assert!(!dropped.load(Ordering::Acquire));
            let frame = downcast_recovered((refused.then)(Err(refused.error)));
            assert_eq!(frame.guard_id, 75);

            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
        }
    }

    #[test]
    fn dir_list_continuation_panic_is_contained_and_counted() {
        for io in all_backends() {
            io.list(
                Path::new("."),
                Box::new(|_res| panic!("list continuation panic")),
            )
            .unwrap();
            let deadline = std::time::Instant::now() + Duration::from_secs(10);
            while io.pending() > 0 {
                assert!(
                    std::time::Instant::now() < deadline,
                    "list did not complete"
                );
                io.reap();
                io.pull(
                    &mut |_| panic!("lost frame must not be handed out"),
                    &mut |_| false,
                    u64::MAX,
                );
            }
            assert_eq!(io.panicked(), 1);
            assert_eq!(io.pending(), 0);
        }
    }

    #[test]
    fn io_frame_conclude_delivers_all_outcome_kinds_and_contains_panics() {
        use super::{
            IoDoneVectored, IoFrame, OwnedSlice, OwnedSock, VectoredBuf, conclude, is_lost,
            take_lost,
        };
        use bytes::Bytes;

        struct CaptureFrame<O> {
            tag: u64,
            outcome: Option<O>,
        }
        impl<O: Send + 'static> Frame for CaptureFrame<O> {}
        impl<O: Send + 'static> IoFrame<O> for CaptureFrame<O> {
            fn complete_io(&mut self, header: &mut FrameHeader, outcome: O) {
                assert_eq!(header.id_hash(), self.tag);
                self.outcome = Some(outcome);
            }
        }

        // IoDone with fills = true (recv path).
        let frame = TypedFrame::new(
            FrameHeader::new(11),
            CaptureFrame::<IoDone> {
                tag: 11,
                outcome: None,
            },
        );
        let out = conclude(
            IoBuf {
                bytes: vec![0xAA; 8],
                filled: 0,
            }
            .into(),
            Then::io_frame(frame),
            true,
            Ok(5),
        );
        let typed = out
            .downcast::<CaptureFrame<IoDone>>()
            .expect("IoDone frame");
        let done = typed.into_inner().1.outcome.expect("outcome stored");
        assert_eq!(done.result.unwrap(), 5);
        assert_eq!(done.buf.filled, 5);
        assert_eq!(done.buf.bytes.len(), 8);

        // IoDoneVectored.
        let mut vbuf = VectoredBuf::new();
        vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"abc")))
            .unwrap();
        vbuf.push(OwnedSlice::from_bytes(Bytes::from_static(b"defg")))
            .unwrap();
        let frame = TypedFrame::new(
            FrameHeader::new(22),
            CaptureFrame::<IoDoneVectored> {
                tag: 22,
                outcome: None,
            },
        );
        let out = conclude(vbuf.into(), Then::vectored_frame(frame), false, Ok(7));
        let typed = out
            .downcast::<CaptureFrame<IoDoneVectored>>()
            .expect("IoDoneVectored frame");
        let done = typed.into_inner().1.outcome.expect("outcome stored");
        assert_eq!(done.result.unwrap(), 7);
        assert_eq!(done.buf.len(), 2);
        assert_eq!(done.buf.total_bytes(), 7);

        // io::Result<OwnedSock> (error path, no fake fd closed).
        let frame = TypedFrame::new(
            FrameHeader::new(33),
            CaptureFrame::<io::Result<OwnedSock>> {
                tag: 33,
                outcome: None,
            },
        );
        let out = conclude(
            IoBuf::default().into(),
            Then::sock_frame(frame),
            false,
            Err(io::Error::from(io::ErrorKind::ConnectionAborted)),
        );
        let typed = out
            .downcast::<CaptureFrame<io::Result<OwnedSock>>>()
            .expect("sock frame");
        let err = typed
            .into_inner()
            .1
            .outcome
            .expect("outcome stored")
            .unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::ConnectionAborted);

        // io::Result<()>.
        let frame = TypedFrame::new(
            FrameHeader::new(44),
            CaptureFrame::<io::Result<()>> {
                tag: 44,
                outcome: None,
            },
        );
        let out = conclude(
            IoBuf::default().into(),
            Then::unit_frame(frame),
            false,
            Ok(0),
        );
        let typed = out
            .downcast::<CaptureFrame<io::Result<()>>>()
            .expect("unit frame");
        assert!(
            typed
                .into_inner()
                .1
                .outcome
                .expect("outcome stored")
                .is_ok()
        );

        // Panicking complete_io is contained as a Lost frame.
        struct PanicIoFrame;
        impl Frame for PanicIoFrame {}
        impl IoFrame<io::Result<()>> for PanicIoFrame {
            fn complete_io(&mut self, _header: &mut FrameHeader, _outcome: io::Result<()>) {
                panic!("boom inside complete_io");
            }
        }
        take_lost();
        let out = conclude(
            IoBuf::default().into(),
            Then::unit_frame(TypedFrame::new(FrameHeader::new(55), PanicIoFrame)),
            false,
            Ok(0),
        );
        assert!(is_lost(&out));
        assert_eq!(take_lost(), 1);
    }

    #[test]
    fn io_frame_and_vectored_refusals_return_exact_frame_and_buf_untouched() {
        use super::{IoDoneVectored, IoFrame, OwnedSlice, OwnedSock, VectoredBuf};
        use bytes::Bytes;

        struct TagIoFrame<O> {
            token: u64,
            called: Arc<AtomicBool>,
            _marker: std::marker::PhantomData<O>,
        }
        impl<O: Send + 'static> Frame for TagIoFrame<O> {}
        impl<O: Send + 'static> IoFrame<O> for TagIoFrame<O> {
            fn complete_io(&mut self, _header: &mut FrameHeader, _outcome: O) {
                self.called.store(true, Ordering::Release);
            }
        }
        fn mk_frame<O: Send + 'static>(token: u64) -> (TypedFrame<TagIoFrame<O>>, Arc<AtomicBool>) {
            let called = Arc::new(AtomicBool::new(false));
            let frame = TypedFrame::new(
                FrameHeader::new(token),
                TagIoFrame {
                    token,
                    called: called.clone(),
                    _marker: std::marker::PhantomData,
                },
            );
            (frame, called)
        }

        let addr = SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9));

        for io in all_backends() {
            // Empty VectoredBuf refused at entry for both closure and frame variants.
            let called = Arc::new(AtomicBool::new(false));
            let c = called.clone();
            let refused = io
                .send_vectored_with(
                    dummy_sock(),
                    VectoredBuf::new(),
                    OpOptions::default(),
                    Box::new(move |_| {
                        c.store(true, Ordering::Release);
                        unreachable!()
                    }),
                )
                .unwrap_err();
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert!(refused.buf.is_empty());
            assert!(!called.load(Ordering::Acquire));

            let (frame, fcalled) = mk_frame::<IoDoneVectored>(101);
            let refused = io
                .send_vectored_frame_with(
                    dummy_sock(),
                    VectoredBuf::new(),
                    OpOptions::default(),
                    frame,
                )
                .unwrap_err();
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert!(refused.buf.is_empty());
            assert_eq!(refused.then.header().id_hash(), 101);
            assert_eq!(refused.then.into_inner().1.token, 101);
            assert!(!fcalled.load(Ordering::Acquire));

            // Total length > MAX_PIECE refused at entry using 64 clones of one 34 MiB Bytes.
            let chunk = Bytes::from(vec![0x5A; 34 * 1024 * 1024]);
            let mut oversized = VectoredBuf::new();
            for _ in 0..super::MAX_IO_SLICES {
                oversized
                    .push(OwnedSlice::from_bytes(chunk.clone()))
                    .unwrap();
            }
            assert!(oversized.total_bytes() > MAX_PIECE);
            let (frame, fcalled) = mk_frame::<IoDoneVectored>(102);
            let refused = io
                .send_vectored_frame_with(dummy_sock(), oversized, OpOptions::default(), frame)
                .unwrap_err();
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert!(refused.error.to_string().contains(&MAX_PIECE.to_string()));
            assert_eq!(refused.buf.len(), super::MAX_IO_SLICES);
            assert_eq!(refused.then.into_inner().1.token, 102);
            assert!(!fcalled.load(Ordering::Acquire));

            // send_frame_with refuses filled > bytes.len() at entry.
            let (frame, fcalled) = mk_frame::<IoDone>(103);
            let refused = io
                .send_frame_with(
                    dummy_sock(),
                    IoBuf {
                        bytes: vec![1, 2, 3],
                        filled: 4,
                    },
                    OpOptions::default(),
                    frame,
                )
                .unwrap_err();
            assert_eq!(refused.error.kind(), io::ErrorKind::InvalidInput);
            assert_eq!(refused.buf.bytes, vec![1, 2, 3]);
            assert_eq!(refused.buf.filled, 4);
            assert_eq!(refused.then.into_inner().1.token, 103);
            assert!(!fcalled.load(Ordering::Acquire));

            // Completed source refuses every *_frame_with and send_vectored_with untouched.
            io.complete();

            let (frame, fcalled) = mk_frame::<IoDone>(201);
            let refused = io
                .recv_frame_with(
                    dummy_sock(),
                    IoBuf {
                        bytes: vec![0; 16],
                        filled: 0,
                    },
                    OpOptions::default(),
                    frame,
                )
                .unwrap_err();
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            assert_eq!(refused.buf.bytes.len(), 16);
            assert_eq!(refused.then.into_inner().1.token, 201);
            assert!(!fcalled.load(Ordering::Acquire));

            let (frame, fcalled) = mk_frame::<IoDone>(202);
            let refused = io
                .send_frame_with(
                    dummy_sock(),
                    IoBuf {
                        bytes: vec![9; 4],
                        filled: 4,
                    },
                    OpOptions::default(),
                    frame,
                )
                .unwrap_err();
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            assert_eq!(refused.buf.bytes, vec![9; 4]);
            assert_eq!(refused.then.into_inner().1.token, 202);
            assert!(!fcalled.load(Ordering::Acquire));

            let mut small = VectoredBuf::new();
            small
                .push(OwnedSlice::from_bytes(Bytes::from_static(b"hi")))
                .unwrap();
            let (frame, fcalled) = mk_frame::<IoDoneVectored>(203);
            let refused = io
                .send_vectored_frame_with(dummy_sock(), small, OpOptions::default(), frame)
                .unwrap_err();
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            assert_eq!(refused.buf.get(0), Some(b"hi".as_slice()));
            assert_eq!(refused.then.into_inner().1.token, 203);
            assert!(!fcalled.load(Ordering::Acquire));

            let (frame, fcalled) = mk_frame::<io::Result<OwnedSock>>(204);
            let refused = io
                .accept_frame_with(dummy_sock(), OpOptions::default(), frame)
                .unwrap_err();
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            assert_eq!(refused.then.into_inner().1.token, 204);
            assert!(!fcalled.load(Ordering::Acquire));

            let (frame, fcalled) = mk_frame::<io::Result<()>>(205);
            let refused = io
                .connect_frame_with(dummy_sock(), addr, OpOptions::default(), frame)
                .unwrap_err();
            assert_eq!(refused.error.kind(), io::ErrorKind::Other);
            assert_eq!(refused.then.into_inner().1.token, 205);
            assert!(!fcalled.load(Ordering::Acquire));

            assert_eq!(io.pending(), 0);
            assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
        }
    }
}
