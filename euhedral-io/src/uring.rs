//! The io_uring backend of [`AsyncIo`], for Linux and Android.
//!
//! Every hot-path structure is lock-free:
//! - [`Uring::rings`] is a fixed `OnceLock` table indexed by ring lane, read during polling with
//!   zero allocations and no locks.
//! - [`Ring::sq`] uses a [`ClaimCell`] over the single-owner submission queue and [`Backlog`];
//!   contended submitters and cancellers enqueue onto `Ring::incoming` and return immediately.
//! - [`Ring::cq`] uses a [`SourceCell`] enforcing single-poller access to completions.
//! - [`Ring::ops`] is a chunked, generation-tagged [`OpSlab`] coordinating `submit`, `cancel`,
//!   short-piece resubmission, and `reap_one` through a single atomic state word per slot.
//!
//! Every `unsafe` block carries a `// SAFETY:` comment naming the invariant that makes it sound.
#![allow(unsafe_code)]

mod backlog;
mod ops;

use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::ffi::{CStr, CString};
use std::io;
use std::os::fd::RawFd;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock, Weak};
use std::time::Duration;

use euhedral_core::frames::FrameBox;
use euhedral_core::generics::SourceCell;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::ClaimCell;
use io_uring::{IoUring, Probe, Submitter, opcode, squeue, types};

use self::backlog::{Backlog, WaitingItem};
use self::ops::{CancelAction, MAX_OPS, OpSlab};
use super::ktls::{self, TLS_CMSG_BYTES, TLS_CMSG_WORDS, TlsRecordType};
use super::linux::{
    CreateDirAllStack, GETDENTS_BUF_LEN, dir_entry_kind_from_mode, getdents64_chunk,
    parse_getdents64,
};
use super::udp::{self, UDP_CMSG_BYTES, UDP_CMSG_WORDS, UdpRecvMeta, UdpSendMeta};
use super::{
    AsyncIo, AsyncIoOptions, Buf, Cancelled, Create, DEFAULT_CANCEL_RESERVE_DIVISOR,
    DEFAULT_CQ_MULTIPLIER, DirEntry, DirEntryKind, Engine, INLINE_IO_SLICES, IoBackend,
    LimitPassed, MAX_PIECE, OpId, OpenSpec, Request, SubmitRefused, Then, VectoredBuf,
    VectoredCursor, conclude as conclude_io, conclude_dir_list, conclude_tls_recv,
    conclude_udp_recv, note_stray,
};
#[cfg(test)]
use super::{DEFAULT_MAX_RINGS, DEFAULT_RING_ENTRIES};

/// Entries of each ring's submission queue (its completion queue has twice as many).
#[cfg(test)]
const RING_ENTRIES: u32 = DEFAULT_RING_ENTRIES;
/// Slots per chunk of a ring's queue of entries that wait for `sq`.
const INCOMING_CHUNK: usize = 256;
/// Submitting threads (rings) one `AsyncIo` serves by default.
#[cfg(test)]
const MAX_RINGS: usize = DEFAULT_MAX_RINGS;

/// Replaces `io_uring_enter` (the submission of a ring's queued entries): the native call, or a
/// test's stand-in. It returns how many entries the kernel took, or why it refused; refused entries
/// stay queued and the next enter on the ring (a later submission or poll) hands them over.
type Enter = dyn Fn(&Submitter<'_>) -> io::Result<usize> + Send + Sync;

/// The io_uring engine: a ring per submitting thread.
pub(super) struct Uring {
    id: usize,
    /// The rings, by lane index: each slot is initialized once after its index is reserved in
    /// `ring_count` (a poll that observes an uninitialized slot skips it).
    rings: Box<[OnceLock<Arc<Ring>>]>,
    ring_count: AtomicUsize,
    enter: Box<Enter>,
    /// Entries of each ring's submission queue.
    ring_entries: u32,
    /// Completion-queue multiplier relative to `ring_entries`.
    cq_multiplier: u32,
    /// Divisor of CQ capacity reserved for async cancels (`0` disables reserve).
    cancel_reserve_divisor: u32,
    /// Maximum concurrent operations per ring slab.
    max_ops_per_slab: u32,
    /// The most bytes one read, write or send hands the kernel; a test's stand-in lowers it to
    /// force short ones.
    max_piece: usize,
    /// Whether this kernel supports `IORING_OP_FTRUNCATE` (Linux 6.9+). When false, truncate
    /// submits a no-op through the ring and runs `ftruncate64(2)` on reap.
    supports_ftruncate: bool,
}

/// The user data of entries whose completion means nothing to an operation: an async cancel, and a
/// linked timeout (which ends with `ETIME` when it fired, or `ECANCELED` when its operation ended
/// first; either way the operation's own completion says what happened).
const IGNORED: u64 = u64::MAX;

static NEXT_ID: AtomicUsize = AtomicUsize::new(1);

thread_local! {
    /// This thread's ring of each `AsyncIo` it submitted to (by id).
    static MINE: RefCell<Vec<(usize, Weak<Ring>)>> = const { RefCell::new(Vec::new()) };
}

/// One submitting thread's ring and the operations in flight on it.
///
/// Field drop order matters: `uring` drops before `ops`, and `OpSlab::drop` leaks every operation
/// whose slot is still active so the kernel can never write into freed heap buffers while tearing
/// down.
struct Ring {
    uring: IoUring,
    /// Where this ring is in the engine's table: the lane of its operations' [`OpId`]s.
    index: u32,
    /// Pushing entries and entering the kernel: one claimant at a time. A thread that finds `sq`
    /// claimed has already published its item to `incoming` and set `needs_flush`; the holder
    /// re-checks `needs_flush` after releasing with `release_seq_cst`.
    sq: ClaimCell<Queue>,
    /// Lock-free hand-off queue for entries offered by submitters, cancellers, and short-piece
    /// resumptions. The `sq` claimant drains it into [`Queue::backlog`].
    incoming: Producer<Item, Multi>,
    /// Dekker wakeup flag paired with `sq`: set only *after* `incoming.offer` publishes a slot (or
    /// after `poll` frees room in `in_kernel`), cleared before `drain_incoming`, and re-checked
    /// after `release_seq_cst`. Never signals for a merely reserved, unpublished queue slot.
    needs_flush: AtomicBool,
    /// Reaping: one poll at a time, enforced by [`SourceCell`].
    cq: SourceCell<Consumer<Ended, Single>>,
    /// Lock-free generation-tagged table of active operations on this ring.
    ops: OpSlab<Op>,
    /// Entries handed to the submission queue and not yet reaped; at most the completion queue's
    /// size, so the completion queue never overflows.
    in_kernel: AtomicUsize,
    capacity: usize,
    /// Completion-queue entries only async cancels may use: operations stop at `capacity -
    /// reserve`, so a cancel always finds room once the cancels before it completed (they need no
    /// peer to speak), and never waits for an operation. A cancel whose operation's piece still
    /// waits in the backlog ends that operation there, and takes no room.
    reserve: usize,
}

/// What goes to the submission queue as one: an entry, or an entry and the timeout linked to it (the
/// kernel must get the two together, so they are never split between two flushes).
enum Item {
    One(squeue::Entry),
    /// The entry, its linked timeout, and the limit's point on the monotonic clock (a piece that
    /// still waits when that passes never goes in).
    Linked(Box<[squeue::Entry; 2]>, u64),
    /// An async cancel of the operation with this user data. It is built when it goes in, may use
    /// the completion queue's reserve (see [`Ring::reserve`]), and never goes in before an item of
    /// its operation that still waits (the kernel must already hold what it cancels).
    Cancel(u64),
}

struct Queue {
    /// The drain side of [`Ring::incoming`]: only the `sq` claimant holds it.
    incoming: Consumer<Item, Single>,
    /// Waiting operations (FIFO + indexed deadline heap) and waiting kernel cancels.
    backlog: Backlog,
    /// Entries are in the submission queue that the kernel has not taken (an enter was refused).
    unsubmitted: bool,
    /// Operations that ended while their next piece waited in the backlog (a cancel, or their
    /// limit): nothing of them is in the kernel. The poll concludes them.
    ended: Producer<Ended, Multi>,
}

/// An operation that ended before its next piece reached the kernel, and why.
struct Ended {
    user_data: u64,
    why: End,
}

#[derive(Clone, Copy)]
enum End {
    Cancelled,
    LimitPassed,
}

/// The empty path of a `statx` of a descriptor.
static EMPTY_PATH: &CStr = c"";

/// Allocates a zeroed `libc::statx` result block on the heap so its address stays stable across
/// io_uring submissions.
fn zeroed_statx() -> Box<libc::statx> {
    // SAFETY: `libc::statx` is plain integers; all zeros is a valid value.
    Box::new(unsafe { std::mem::zeroed() })
}

/// Phase of a multi-step `create_dir_all` state machine in io_uring.
enum CreateDirAllPhase {
    Mkdir,
    Statx(Box<libc::statx>),
}

/// State of a multi-step `create_dir_all` operation in io_uring.
struct CreateDirAllState {
    stack: CreateDirAllStack,
    phase: CreateDirAllPhase,
}

impl CreateDirAllState {
    /// Advances the state machine for a completion `result`, returning `Some(outcome)` when done or
    /// `None` when the caller should resubmit the next SQE.
    fn step(&mut self, result: i32) -> Option<io::Result<usize>> {
        if result == -libc::EINTR {
            return None;
        }
        match &self.phase {
            CreateDirAllPhase::Mkdir => {
                if result == 0 {
                    if self.stack.pop() { Some(Ok(0)) } else { None }
                } else if result == -libc::EEXIST || result == -libc::EISDIR {
                    self.phase = CreateDirAllPhase::Statx(zeroed_statx());
                    None
                } else if result == -libc::ENOENT {
                    if self.stack.push_parent() {
                        None
                    } else {
                        Some(Err(io::Error::from_raw_os_error(libc::ENOENT)))
                    }
                } else {
                    Some(Err(io::Error::from_raw_os_error(-result)))
                }
            }
            CreateDirAllPhase::Statx(out) => {
                let is_dir = result == 0
                    && (out.stx_mask & libc::STATX_TYPE) != 0
                    && dir_entry_kind_from_mode(libc::mode_t::from(out.stx_mode))
                        == DirEntryKind::Dir;
                if is_dir {
                    self.phase = CreateDirAllPhase::Mkdir;
                    if self.stack.pop() { Some(Ok(0)) } else { None }
                } else {
                    let code = if self.stack.is_final() {
                        libc::EEXIST
                    } else {
                        libc::ENOTDIR
                    };
                    Some(Err(io::Error::from_raw_os_error(code)))
                }
            }
        }
    }
}

/// Phase of an asynchronous directory listing in io_uring.
enum ListPhase {
    /// Phase 1: `OpenAt(O_RDONLY | O_DIRECTORY | O_CLOEXEC)` in flight.
    Opening { path: CString },
    /// Phase 2a: `fd` is open; a `Nop` SQE yields between `getdents64` chunks.
    Reading { fd: RawFd },
    /// Phase 2b: `fd` is open; `Statx(fd, name, AT_SYMLINK_NOFOLLOW, STATX_TYPE)` resolves a
    /// `DT_UNKNOWN` entry.
    StatUnknown {
        fd: RawFd,
        current_index: usize,
        current_name: CString,
        out: Box<libc::statx>,
        eof: bool,
    },
    /// Phase 3: `Close(fd)` in flight before concluding with `outcome`.
    Closing {
        fd: RawFd,
        outcome: Option<io::Result<Vec<DirEntry>>>,
    },
}

/// State of an asynchronous directory listing in io_uring.
struct ListState {
    phase: ListPhase,
    entries: Vec<DirEntry>,
    unknown: VecDeque<(usize, CString)>,
    scratch: Vec<u8>,
}

impl ListState {
    fn new(path: CString) -> Self {
        Self {
            phase: ListPhase::Opening { path },
            entries: Vec::new(),
            unknown: VecDeque::new(),
            scratch: Vec::new(),
        }
    }

    /// Reads one `getdents64` chunk from `fd` and transitions to `StatUnknown`, `Reading`, or
    /// `Closing` for the next SQE.
    fn read_chunk(&mut self, fd: RawFd) {
        match getdents64_chunk(fd, &mut self.scratch) {
            Err(error) if error.raw_os_error() == Some(libc::EINTR) => {
                self.phase = ListPhase::Reading { fd };
            }
            Err(error) => {
                self.phase = ListPhase::Closing {
                    fd,
                    outcome: Some(Err(error)),
                };
            }
            Ok(0) => self.advance_after_unknowns(fd, true),
            Ok(n) => {
                if let Err(error) =
                    parse_getdents64(&self.scratch[..n], &mut self.entries, &mut self.unknown)
                {
                    self.phase = ListPhase::Closing {
                        fd,
                        outcome: Some(Err(error)),
                    };
                    return;
                }
                self.advance_after_unknowns(fd, false);
            }
        }
    }

    fn advance_after_unknowns(&mut self, fd: RawFd, eof: bool) {
        if let Some((current_index, current_name)) = self.unknown.pop_front() {
            self.phase = ListPhase::StatUnknown {
                fd,
                current_index,
                current_name,
                out: zeroed_statx(),
                eof,
            };
        } else if eof {
            let entries = std::mem::take(&mut self.entries);
            self.phase = ListPhase::Closing {
                fd,
                outcome: Some(Ok(entries)),
            };
        } else {
            self.phase = ListPhase::Reading { fd };
        }
    }

    /// Advances the listing state machine for a completion `result`, returning `Some(outcome)` when
    /// finished or `None` when the caller should resubmit the next SQE.
    fn step(&mut self, result: i32) -> Option<io::Result<Vec<DirEntry>>> {
        match &mut self.phase {
            ListPhase::Opening { .. } => {
                if result == -libc::EINTR {
                    return None;
                }
                if result < 0 {
                    return Some(Err(io::Error::from_raw_os_error(-result)));
                }
                let fd = result as RawFd;
                self.scratch = vec![0u8; GETDENTS_BUF_LEN];
                self.read_chunk(fd);
                None
            }
            ListPhase::Reading { fd } => {
                let fd = *fd;
                self.read_chunk(fd);
                None
            }
            ListPhase::StatUnknown {
                fd,
                current_index,
                out,
                eof,
                ..
            } => {
                if result == -libc::EINTR {
                    return None;
                }
                let (fd, index, eof) = (*fd, *current_index, *eof);
                if result == 0 {
                    let kind = if (out.stx_mask & libc::STATX_TYPE) != 0 {
                        dir_entry_kind_from_mode(libc::mode_t::from(out.stx_mode))
                    } else {
                        DirEntryKind::Other
                    };
                    self.entries[index].kind = kind;
                } else if result == -libc::ENOENT {
                    self.entries[index].kind = DirEntryKind::Other;
                } else {
                    self.phase = ListPhase::Closing {
                        fd,
                        outcome: Some(Err(io::Error::from_raw_os_error(-result))),
                    };
                    return None;
                }
                self.advance_after_unknowns(fd, eof);
                None
            }
            ListPhase::Closing { outcome, .. } => {
                // Never retry `Close` on `EINTR`; the descriptor is closed either way.
                Some(outcome.take().expect("closing list op holds outcome"))
            }
        }
    }
}

/// Scatter-gather `iovec` backing for `IORING_OP_SENDMSG`, stored inline up to
/// [`INLINE_IO_SLICES`] and heap-allocated for overflow counts (`9..=MAX_IO_SLICES`).
enum IovecStorage {
    Inline([libc::iovec; INLINE_IO_SLICES]),
    Heap(Box<[libc::iovec]>),
}

impl IovecStorage {
    fn for_len(len: usize) -> Self {
        let zero = libc::iovec {
            iov_base: std::ptr::null_mut(),
            iov_len: 0,
        };
        if len <= INLINE_IO_SLICES {
            Self::Inline([zero; INLINE_IO_SLICES])
        } else {
            Self::Heap(vec![zero; len].into_boxed_slice())
        }
    }

    fn as_mut_slice(&mut self) -> &mut [libc::iovec] {
        match self {
            Self::Inline(arr) => arr,
            Self::Heap(boxed) => boxed,
        }
    }
}

/// `msghdr` and `iovec` storage owned exclusively by one in-flight `SendVectored` `Op`.
///
/// Never self-referential before `OpSlab::open` moves `Op` into its stable `OpCell` address;
/// [`prepare`](Self::prepare) populates `iovecs` and `msghdr` in place inside `OpSlab::open`'s
/// `build` callback and `reap_one`'s `with_op_mut` closure.
struct SendMsgBuf {
    iovecs: IovecStorage,
    msghdr: libc::msghdr,
}

// SAFETY: `SendMsgBuf` is owned exclusively by one `Op` inside its `OpCell` (mutated only under
// `State::Idle` before publication and `State::Busy` on reap); its pointers are populated only
// once `Op` rests at its stable `OpCell` address and refer only to `self.iovecs` and `Op::buf`.
unsafe impl Send for SendMsgBuf {}

impl SendMsgBuf {
    fn new(slice_count: usize) -> Self {
        Self {
            iovecs: IovecStorage::for_len(slice_count),
            // SAFETY: `libc::msghdr` is a C struct of pointers and integers; all zeros is a valid
            // empty message header.
            msghdr: unsafe { std::mem::zeroed() },
        }
    }

    fn prepare(
        &mut self,
        buf: &VectoredBuf,
        cursor: VectoredCursor,
        window_limit: usize,
    ) -> *const libc::msghdr {
        let iov_slice = self.iovecs.as_mut_slice();
        let mut count = 0usize;
        cursor.for_each_window_segment(buf, window_limit, |ptr, len| {
            iov_slice[count] = libc::iovec {
                iov_base: ptr.cast_mut().cast(),
                iov_len: len,
            };
            count += 1;
        });
        debug_assert!(count > 0, "vectored send window must cover at least 1 byte");
        self.msghdr.msg_iov = iov_slice.as_mut_ptr();
        self.msghdr.msg_iovlen = count as _;
        std::ptr::from_ref(&self.msghdr)
    }
}

/// Inline address, `iovec`, 256-byte aligned `cmsg`, and `msghdr` storage for one UDP `sendmsg` or
/// `recvmsg` operation inside an `OpCell`.
///
/// Populated in place inside `OpSlab::open`'s `build` callback once `Op` rests at its stable
/// `OpCell` address; never self-referential before insertion into `OpSlab`.
struct UdpMsgBuf {
    addr: libc::sockaddr_storage,
    iovec: libc::iovec,
    cmsg: [u64; UDP_CMSG_WORDS],
    msghdr: libc::msghdr,
}

// SAFETY: `UdpMsgBuf` is owned exclusively by one `Op` inside its `OpCell` (mutated only under
// `State::Idle` before publication and `State::Busy` on reap); its raw pointers are set only once
// `Op` rests at its stable `OpCell` address and refer only to fields of `self` and `Op::buf`.
unsafe impl Send for UdpMsgBuf {}

impl UdpMsgBuf {
    fn new() -> Self {
        // SAFETY: `sockaddr_storage`, `iovec`, and `msghdr` are C POD structs; all zeros is valid.
        unsafe {
            Self {
                addr: std::mem::zeroed(),
                iovec: std::mem::zeroed(),
                cmsg: [0u64; UDP_CMSG_WORDS],
                msghdr: std::mem::zeroed(),
            }
        }
    }

    fn prepare_send(&mut self, bytes: &[u8], meta: &UdpSendMeta) -> *const libc::msghdr {
        let (addr, addr_len) = udp::unix::sockaddr_from_addr(meta.peer);
        self.addr = addr;
        self.iovec = libc::iovec {
            iov_base: bytes.as_ptr().cast_mut().cast(),
            iov_len: bytes.len(),
        };
        // SAFETY: `libc::msghdr` is a C POD struct; all zeros is valid.
        self.msghdr = unsafe { std::mem::zeroed() };
        self.msghdr.msg_name = std::ptr::from_mut(&mut self.addr).cast();
        self.msghdr.msg_namelen = addr_len;
        self.msghdr.msg_iov = std::ptr::from_mut(&mut self.iovec);
        self.msghdr.msg_iovlen = 1 as _;
        udp::unix::encode_send_cmsgs(&mut self.msghdr, &mut self.cmsg, meta);
        std::ptr::from_ref(&self.msghdr)
    }

    fn prepare_recv(&mut self, bytes: &mut [u8]) -> *mut libc::msghdr {
        // SAFETY: `sockaddr_storage` and `msghdr` are C POD structs; all zeros is valid.
        unsafe {
            self.addr = std::mem::zeroed();
            self.msghdr = std::mem::zeroed();
        }
        self.cmsg.fill(0);
        self.iovec = libc::iovec {
            iov_base: bytes.as_mut_ptr().cast(),
            iov_len: bytes.len(),
        };
        self.msghdr.msg_name = std::ptr::from_mut(&mut self.addr).cast();
        self.msghdr.msg_namelen = size_of::<libc::sockaddr_storage>() as libc::socklen_t;
        self.msghdr.msg_iov = std::ptr::from_mut(&mut self.iovec);
        self.msghdr.msg_iovlen = 1 as _;
        self.msghdr.msg_control = self.cmsg.as_mut_ptr().cast();
        self.msghdr.msg_controllen = UDP_CMSG_BYTES as _;
        std::ptr::from_mut(&mut self.msghdr)
    }
}

/// Inline `iovec`, 64-byte aligned `cmsg`, and `msghdr` storage for one kTLS `sendmsg` or
/// `recvmsg` operation inside an `OpCell`.
struct TlsMsgBuf {
    iovec: libc::iovec,
    cmsg: [u64; TLS_CMSG_WORDS],
    msghdr: libc::msghdr,
}

// SAFETY: `TlsMsgBuf` is owned exclusively by one `Op` inside its `OpCell` (mutated only under
// `State::Idle` before publication and `State::Busy` on reap); its raw pointers are set only once
// `Op` rests at its stable `OpCell` address and refer only to fields of `self` and `Op::buf`.
unsafe impl Send for TlsMsgBuf {}

impl TlsMsgBuf {
    fn new() -> Self {
        // SAFETY: `iovec` and `msghdr` are C POD structs; all zeros is valid.
        unsafe {
            Self {
                iovec: std::mem::zeroed(),
                cmsg: [0u64; TLS_CMSG_WORDS],
                msghdr: std::mem::zeroed(),
            }
        }
    }

    fn prepare_recv(&mut self, bytes: &mut [u8]) -> *mut libc::msghdr {
        // SAFETY: `msghdr` is a C POD struct; all zeros is valid.
        self.msghdr = unsafe { std::mem::zeroed() };
        self.cmsg.fill(0);
        self.iovec = libc::iovec {
            iov_base: bytes.as_mut_ptr().cast(),
            iov_len: bytes.len(),
        };
        self.msghdr.msg_iov = std::ptr::from_mut(&mut self.iovec);
        self.msghdr.msg_iovlen = 1 as _;
        self.msghdr.msg_control = self.cmsg.as_mut_ptr().cast();
        self.msghdr.msg_controllen = TLS_CMSG_BYTES as _;
        std::ptr::from_mut(&mut self.msghdr)
    }

    fn prepare_send_control(
        &mut self,
        bytes: &[u8],
        record_type: TlsRecordType,
    ) -> *const libc::msghdr {
        // SAFETY: `msghdr` is a C POD struct; all zeros is valid.
        self.msghdr = unsafe { std::mem::zeroed() };
        self.iovec = libc::iovec {
            iov_base: bytes.as_ptr().cast_mut().cast(),
            iov_len: bytes.len(),
        };
        self.msghdr.msg_iov = std::ptr::from_mut(&mut self.iovec);
        self.msghdr.msg_iovlen = 1 as _;
        ktls::unix::encode_tls_set_record_type(&mut self.msghdr, &mut self.cmsg, record_type);
        std::ptr::from_ref(&self.msghdr)
    }
}

enum Kind {
    Read {
        fd: RawFd,
        offset: u64,
        /// The most bytes of one piece.
        piece: usize,
    },
    Write {
        fd: RawFd,
        offset: u64,
    },
    Send {
        fd: RawFd,
        /// The most bytes of one piece.
        piece: usize,
    },
    SendVectored {
        fd: RawFd,
        /// The most bytes of one piece.
        piece: usize,
        cursor: VectoredCursor,
        msg: SendMsgBuf,
    },
    Recv {
        fd: RawFd,
    },
    Accept {
        fd: RawFd,
    },
    /// The path stays in its own heap block (a `CString`) where the kernel reads it.
    OpenAt {
        path: CString,
        flags: i32,
        mode: libc::mode_t,
    },
    RenameAt {
        from: CString,
        to: CString,
    },
    /// Multi-step durable rename: `renameat` -> `openat(parent)` -> `fsync(parent)` -> `close(parent)`.
    /// All three `CString`s stay heap-pinned while SQEs reference them.
    RenameDurable {
        from: CString,
        to: CString,
        parent: CString,
        phase: DurableRenamePhase,
    },
    /// `statx(2)` of the descriptor itself (an empty path with `AT_EMPTY_PATH`). The result block
    /// is boxed so that it stays where the kernel writes it.
    Statx {
        fd: RawFd,
        out: Box<libc::statx>,
    },
    /// `IORING_OP_FSYNC` with `IORING_FSYNC_DATASYNC`.
    SyncData {
        fd: RawFd,
    },
    /// `IORING_OP_FSYNC` without `DATASYNC` (full data and metadata flush).
    SyncAll {
        fd: RawFd,
    },
    /// `IORING_OP_FTRUNCATE` (Linux 6.9+).
    Ftruncate {
        fd: RawFd,
        len: u64,
    },
    /// Truncate fallback for kernels lacking `IORING_OP_FTRUNCATE`: submits a no-op to the ring
    /// and executes `ftruncate64(2)` when reaped.
    FtruncateFallback {
        fd: RawFd,
        len: u64,
    },
    /// `IORING_OP_UNLINKAT` with `AT_FDCWD` and flags 0. The path stays in its own heap block
    /// (`CString`) where the kernel reads it until completion.
    UnlinkAt {
        path: CString,
    },
    /// Single directory creation via `IORING_OP_MKDIRAT`.
    MkDirAt {
        path: CString,
    },
    /// Recursive directory creation via `IORING_OP_MKDIRAT` and `IORING_OP_STATX`.
    CreateDirAll(Box<CreateDirAllState>),
    /// Directory listing via `OpenAt` -> `getdents64` chunks + `Nop`/`Statx` -> `Close`.
    ListDir(Box<ListState>),
    /// The address is boxed so that it stays where the kernel reads it.
    SendTo {
        fd: RawFd,
        addr: Box<libc::sockaddr_storage>,
        len: libc::socklen_t,
    },
    /// UDP datagram or GSO batch send via `IORING_OP_SENDMSG` with inline cmsg buffer.
    SendUdp {
        fd: RawFd,
        meta: UdpSendMeta,
        msg: UdpMsgBuf,
    },
    /// UDP datagram or GRO batch receive via `IORING_OP_RECVMSG` with inline cmsg buffer.
    RecvUdp {
        fd: RawFd,
        msg: UdpMsgBuf,
    },
    /// Kernel TLS record receive via `IORING_OP_RECVMSG` with inline `SOL_TLS` cmsg buffer.
    RecvTls {
        fd: RawFd,
        msg: TlsMsgBuf,
    },
    /// Outbound TLS control record via `IORING_OP_SENDMSG` with `TLS_SET_RECORD_TYPE` cmsg.
    SendTlsControl {
        fd: RawFd,
        record_type: TlsRecordType,
        msg: TlsMsgBuf,
    },
    /// As `SendTo`, the address is boxed.
    Connect {
        fd: RawFd,
        addr: Box<libc::sockaddr_storage>,
        len: libc::socklen_t,
    },
}

/// Phase of a [`Kind::RenameDurable`] io_uring state machine.
///
/// Drop safety relies on [`OpSlab::drop`] forgetting active in-flight operations when a ring
/// drops, so `parent_fd` is never closed while an `Fsync` or `Close` SQE referencing it is still
/// in flight in the kernel.
enum DurableRenamePhase {
    Rename,
    OpenParent,
    FsyncParent {
        parent_fd: RawFd,
    },
    CloseParent {
        parent_fd: RawFd,
        fsync_result: io::Result<()>,
    },
}

/// An operation in flight. Its heap-owned buffers stay put until the operation is reaped.
///
/// Cancellation state lives in the owning slot's atomic state word in [`OpSlab`].
struct Op {
    kind: Kind,
    buf: Buf,
    /// Bytes moved so far (reads, writes, and sends resubmit the rest).
    moved: usize,
    then: Then,
    /// The time limit, if the operation has one.
    limit: Option<Box<Limit>>,
}

/// An operation's time limit as an absolute point of the monotonic clock: the kernel's linked
/// timeout reads `spec` (so it stays in its own block) at every submission of a piece, and the
/// whole operation, not each piece, is bound by it.
struct Limit {
    spec: types::Timespec,
    at_ns: u64,
}

/// The monotonic clock in nanoseconds, the clock a linked timeout counts on.
fn monotonic_ns() -> u64 {
    let mut now = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `now` is a valid `timespec` for the call to write.
    unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &raw mut now) };
    (now.tv_sec as u64)
        .saturating_mul(1_000_000_000)
        .saturating_add(now.tv_nsec as u64)
}

impl Limit {
    /// A limit that ends `limit` from now.
    fn after(limit: Duration) -> Box<Self> {
        let at_ns =
            monotonic_ns().saturating_add(u64::try_from(limit.as_nanos()).unwrap_or(u64::MAX));
        // Seconds beyond what a `Timespec` holds are far past any process's life.
        let spec = types::Timespec::new()
            .sec((at_ns / 1_000_000_000).min(i64::MAX as u64))
            .nsec((at_ns % 1_000_000_000) as u32);
        Box::new(Self { spec, at_ns })
    }

    fn passed(&self) -> bool {
        monotonic_ns() >= self.at_ns
    }
}

impl Op {
    /// What goes to the submission queue for the operation's next piece: its entry, with the
    /// linked timeout of its limit.
    fn item(&mut self, user_data: u64, max_piece: usize) -> Item {
        let entry = self.entry(user_data, max_piece);
        match &self.limit {
            None => Item::One(entry),
            Some(limit) => {
                let timeout = opcode::LinkTimeout::new(&raw const limit.spec)
                    .flags(types::TimeoutFlags::ABS)
                    .build()
                    .user_data(IGNORED);
                Item::Linked(
                    Box::new([entry.flags(squeue::Flags::IO_LINK), timeout]),
                    limit.at_ns,
                )
            }
        }
    }

    /// The submission entry for the operation's next piece.
    fn entry(&mut self, user_data: u64, max_piece: usize) -> squeue::Entry {
        let piece = |n: usize| u32::try_from(n.min(max_piece)).unwrap_or(u32::MAX);
        let entry = match &mut self.kind {
            Kind::Read {
                fd,
                offset,
                piece: whole,
            } => {
                let rest = &mut self.buf.bytes_mut()[self.moved..];
                // A read goes in pieces of at most the caller's size, each piece's completion
                // submitting the next (`IOSQE_ASYNC` instead made the submitting worker create an
                // io worker thread now and then: worse).
                let len = piece(rest.len().min(*whole));
                opcode::Read::new(types::Fd(*fd), rest.as_mut_ptr(), len)
                    .offset(*offset + self.moved as u64)
                    .build()
            }
            Kind::Write { fd, offset } => {
                let rest = &self.buf.write_bytes()[self.moved..];
                opcode::Write::new(types::Fd(*fd), rest.as_ptr(), piece(rest.len()))
                    .offset(*offset + self.moved as u64)
                    .build()
            }
            Kind::Send { fd, piece: whole } => {
                // Pieces of at most the caller's size, as reads.
                let bytes = &self.buf.write_bytes()[self.moved..];
                opcode::Send::new(
                    types::Fd(*fd),
                    bytes.as_ptr(),
                    piece(bytes.len().min(*whole)),
                )
                .flags(libc::MSG_NOSIGNAL)
                .build()
            }
            Kind::SendVectored {
                fd,
                piece: whole,
                cursor,
                msg,
            } => {
                let Buf::Vectored(vbuf) = &self.buf else {
                    unreachable!("Kind::SendVectored always carries Buf::Vectored");
                };
                let window = (*whole).min(max_piece);
                let msghdr_ptr = msg.prepare(vbuf, *cursor, window);
                opcode::SendMsg::new(types::Fd(*fd), msghdr_ptr)
                    .flags(libc::MSG_NOSIGNAL as u32)
                    .build()
            }
            Kind::Recv { fd } => {
                let bytes = self.buf.bytes_mut();
                opcode::Recv::new(types::Fd(*fd), bytes.as_mut_ptr(), piece(bytes.len())).build()
            }
            Kind::Accept { fd } => {
                opcode::Accept::new(types::Fd(*fd), std::ptr::null_mut(), std::ptr::null_mut())
                    .flags(libc::SOCK_CLOEXEC)
                    .build()
            }
            Kind::OpenAt { path, flags, mode } => {
                opcode::OpenAt::new(types::Fd(libc::AT_FDCWD), path.as_ptr())
                    .flags(*flags | libc::O_CLOEXEC)
                    .mode(*mode)
                    .build()
            }
            Kind::RenameAt { from, to } => opcode::RenameAt::new(
                types::Fd(libc::AT_FDCWD),
                from.as_ptr(),
                types::Fd(libc::AT_FDCWD),
                to.as_ptr(),
            )
            .build(),
            Kind::RenameDurable {
                from,
                to,
                parent,
                phase,
            } => match phase {
                DurableRenamePhase::Rename => opcode::RenameAt::new(
                    types::Fd(libc::AT_FDCWD),
                    from.as_ptr(),
                    types::Fd(libc::AT_FDCWD),
                    to.as_ptr(),
                )
                .build(),
                DurableRenamePhase::OpenParent => {
                    opcode::OpenAt::new(types::Fd(libc::AT_FDCWD), parent.as_ptr())
                        .flags(libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC)
                        .build()
                }
                DurableRenamePhase::FsyncParent { parent_fd } => {
                    opcode::Fsync::new(types::Fd(*parent_fd)).build()
                }
                DurableRenamePhase::CloseParent { parent_fd, .. } => {
                    opcode::Close::new(types::Fd(*parent_fd)).build()
                }
            },
            Kind::Statx { fd, out } => opcode::Statx::new(
                types::Fd(*fd),
                EMPTY_PATH.as_ptr(),
                // The kernel writes through this pointer: it comes from a mutable borrow.
                (&raw mut **out).cast(),
            )
            .flags(libc::AT_EMPTY_PATH)
            .mask(libc::STATX_SIZE)
            .build(),
            Kind::SyncData { fd } => opcode::Fsync::new(types::Fd(*fd))
                .flags(types::FsyncFlags::DATASYNC)
                .build(),
            Kind::SyncAll { fd } => opcode::Fsync::new(types::Fd(*fd)).build(),
            Kind::Ftruncate { fd, len } => opcode::Ftruncate::new(types::Fd(*fd), *len).build(),
            Kind::FtruncateFallback { .. } => opcode::Nop::new().build(),
            Kind::UnlinkAt { path } => {
                opcode::UnlinkAt::new(types::Fd(libc::AT_FDCWD), path.as_ptr()).build()
            }
            Kind::MkDirAt { path } => {
                opcode::MkDirAt::new(types::Fd(libc::AT_FDCWD), path.as_ptr())
                    .mode(0o777)
                    .build()
            }
            Kind::CreateDirAll(state) => match &mut state.phase {
                CreateDirAllPhase::Mkdir => opcode::MkDirAt::new(
                    types::Fd(libc::AT_FDCWD),
                    state.stack.current_cstr().as_ptr(),
                )
                .mode(0o777)
                .build(),
                CreateDirAllPhase::Statx(out) => opcode::Statx::new(
                    types::Fd(libc::AT_FDCWD),
                    state.stack.current_cstr().as_ptr(),
                    (&raw mut **out).cast(),
                )
                .flags(0)
                .mask(libc::STATX_TYPE)
                .build(),
            },
            Kind::ListDir(state) => match &mut state.phase {
                ListPhase::Opening { path } => {
                    opcode::OpenAt::new(types::Fd(libc::AT_FDCWD), path.as_ptr())
                        .flags(libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC)
                        .mode(0)
                        .build()
                }
                ListPhase::Reading { .. } => opcode::Nop::new().build(),
                ListPhase::StatUnknown {
                    fd,
                    current_name,
                    out,
                    ..
                } => opcode::Statx::new(
                    types::Fd(*fd),
                    current_name.as_ptr(),
                    (&raw mut **out).cast(),
                )
                .flags(libc::AT_SYMLINK_NOFOLLOW)
                .mask(libc::STATX_TYPE)
                .build(),
                ListPhase::Closing { fd, .. } => opcode::Close::new(types::Fd(*fd)).build(),
            },
            Kind::SendTo { fd, addr, len } => {
                let bytes = self.buf.write_bytes();
                opcode::Send::new(types::Fd(*fd), bytes.as_ptr(), piece(bytes.len()))
                    .flags(libc::MSG_NOSIGNAL)
                    .dest_addr(std::ptr::from_ref(&**addr).cast())
                    .dest_addr_len(*len)
                    .build()
            }
            Kind::SendUdp { fd, meta, msg } => {
                let bytes = self.buf.write_bytes();
                let msghdr_ptr = msg.prepare_send(bytes, meta);
                opcode::SendMsg::new(types::Fd(*fd), msghdr_ptr)
                    .flags(libc::MSG_NOSIGNAL as u32)
                    .build()
            }
            Kind::RecvUdp { fd, msg } => {
                let bytes = self.buf.bytes_mut();
                let msghdr_ptr = msg.prepare_recv(bytes);
                opcode::RecvMsg::new(types::Fd(*fd), msghdr_ptr).build()
            }
            Kind::RecvTls { fd, msg } => {
                let bytes = self.buf.bytes_mut();
                let msghdr_ptr = msg.prepare_recv(bytes);
                opcode::RecvMsg::new(types::Fd(*fd), msghdr_ptr).build()
            }
            Kind::SendTlsControl {
                fd,
                record_type,
                msg,
            } => {
                let bytes = self.buf.write_bytes();
                let msghdr_ptr = msg.prepare_send_control(bytes, *record_type);
                opcode::SendMsg::new(types::Fd(*fd), msghdr_ptr)
                    .flags(libc::MSG_NOSIGNAL as u32)
                    .build()
            }
            Kind::Connect { fd, addr, len } => {
                opcode::Connect::new(types::Fd(*fd), std::ptr::from_ref(&**addr).cast(), *len)
                    .build()
            }
        };
        entry.user_data(user_data)
    }

    /// Closes an open directory descriptor held by an in-flight `ListDir` during `Ring::drop` when
    /// no kernel SQE references that descriptor.
    fn close_safe_fd(&mut self, not_in_kernel: bool) {
        let Kind::ListDir(state) = &mut self.kind else {
            return;
        };
        let fd = match &mut state.phase {
            ListPhase::Reading { fd } => Some(fd),
            ListPhase::StatUnknown { fd, .. } | ListPhase::Closing { fd, .. } if not_in_kernel => {
                Some(fd)
            }
            _ => None,
        };
        if let Some(fd) = fd
            && *fd >= 0
        {
            // SAFETY: either `ListPhase::Reading` (whose only SQE is a `Nop`, never referencing
            // `fd`) or the SQE referencing `fd` is still in user space and was never handed to the
            // kernel; `Ring::drop` holds exclusive ownership of the ring.
            unsafe { libc::close(*fd) };
            *fd = -1;
        }
    }
}

/// Completed operation payload handed from `reap_one` to `conclude`.
enum Outcome {
    Int(io::Result<usize>),
    DirList(io::Result<Vec<DirEntry>>),
    UdpRecv(io::Result<UdpRecvMeta>),
    TlsRecv(io::Result<(usize, TlsRecordType)>),
}

/// What reached an operation: a completion, or the end of an operation whose next piece never went
/// in.
enum Arrival {
    Completion(i32),
    Unsubmitted(End),
}

/// Decision made while holding exclusive `Busy` access to an operation's payload.
enum Step {
    End(Outcome),
    Resubmit(Item, usize),
}

/// What a reaped completion means for its operation.
#[allow(
    clippy::large_enum_variant,
    reason = "transient stack return from reap_one; keeping Op inline avoids heap allocation on hot-path completion"
)]
enum Reaped {
    /// It ended: its continuation's frame goes out.
    Ended(Op, Outcome),
    /// A short read, write, send, or multi-step directory operation: the next step was offered to
    /// the ring's queue (coordinated through the slot's atomic state word so any cancel queues
    /// behind it); the caller flushes.
    Again,
    /// A completion of no operation (never expected).
    Stray,
}

impl Drop for Ring {
    fn drop(&mut self) {
        if let Some(mut queue) = self.sq.try_claim() {
            Self::drain_incoming(&mut queue);
            self.ops.for_each_active_mut(|user_data, op| {
                let not_in_kernel = queue.backlog.has_waiting(user_data);
                op.close_safe_fd(not_in_kernel);
            });
        }
    }
}

/// Builds a kernel `IoUring` with `ring_entries` SQ entries and `cq_multiplier` CQ sizing.
fn build_uring(ring_entries: u32, cq_multiplier: u32) -> io::Result<IoUring> {
    let mut builder = IoUring::builder();
    builder.setup_clamp();
    if cq_multiplier != DEFAULT_CQ_MULTIPLIER {
        let cq_entries = ring_entries.checked_mul(cq_multiplier).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "ring_entries ({ring_entries}) * cq_multiplier ({cq_multiplier}) overflows u32"
                ),
            )
        })?;
        builder.setup_cqsize(cq_entries);
    }
    builder.build(ring_entries)
}

impl Ring {
    fn new(index: u32, entries: u32) -> io::Result<Self> {
        let uring = IoUring::builder().setup_clamp().build(entries)?;
        Ok(Self::from_uring(
            uring,
            index,
            DEFAULT_CANCEL_RESERVE_DIVISOR,
            MAX_OPS,
        ))
    }

    /// Wraps an already-constructed `IoUring` at lane `index`. Infallible so slot reservation can
    /// happen after `io_uring_setup` succeeds.
    fn from_uring(
        uring: IoUring,
        index: u32,
        cancel_reserve_divisor: u32,
        max_ops_per_slab: u32,
    ) -> Self {
        let capacity = uring.params().cq_entries() as usize;
        // A linked pair must always fit between the operations' room and the reserve.
        let reserve = if cancel_reserve_divisor == 0 {
            0
        } else {
            (capacity / cancel_reserve_divisor as usize)
                .max(1)
                .min(capacity.saturating_sub(2))
        };
        debug_assert!(
            capacity - reserve >= 2,
            "a ring too small for a linked pair"
        );
        let incoming: MpscQueue<Item> = MpscQueue::with_pool(INCOMING_CHUNK, 2);
        let ended: MpscQueue<Ended> = MpscQueue::with_pool(INCOMING_CHUNK, 2);
        Self {
            uring,
            index,
            sq: ClaimCell::new(Queue {
                incoming: incoming.consumer(),
                backlog: Backlog::new(),
                unsubmitted: false,
                ended: ended.producer(),
            }),
            incoming: incoming.producer(),
            needs_flush: AtomicBool::new(false),
            cq: SourceCell::new(ended.consumer()),
            ops: OpSlab::new(max_ops_per_slab),
            in_kernel: AtomicUsize::new(0),
            capacity,
            reserve,
        }
    }

    /// Appends `item` to the entries waiting for `sq`, without handing anything to the kernel:
    /// [`flush_waiting`](Self::flush_waiting) does that. Ordering between a piece and its cancel
    /// is enforced by the slot's `Issuing -> InFlight` handoff in [`OpSlab`].
    fn offer(&self, item: Item) {
        // Cannot fail: the queue is unbounded. Were it ever to, the entry would be lost with its
        // operation still in `ops`: say so loudly.
        let queued = self.incoming.offer(item);
        assert!(
            queued.is_ok(),
            "the unbounded incoming queue refused an entry"
        );
        // Set only after `incoming.offer` returns (post-slot-publish) so a drainer never observes
        // `needs_flush == true` for a reserved-but-unpublished queue slot. Using `swap` chains
        // concurrent producers into a single release-acquire sequence with the drainer's
        // `swap(false, SeqCst)`.
        self.needs_flush.swap(true, Ordering::SeqCst);
    }

    /// Signals that work waits for `sq` (for example after freeing room in `in_kernel`) and
    /// flushes if `sq` is free.
    fn request_flush(&self, enter: &Enter) {
        self.needs_flush.swap(true, Ordering::SeqCst);
        self.flush_waiting(enter);
    }

    /// Records that the operation ended with its next piece never reaching the kernel.
    fn end_unsubmitted(ended: &Producer<Ended, Multi>, user_data: u64, why: End) {
        // Cannot fail: the queue is unbounded.
        let queued = ended.offer(Ended { user_data, why });
        assert!(
            queued.is_ok(),
            "the unbounded queue of ended operations refused an entry"
        );
    }

    /// Drains published items from `queue.incoming` into `queue.backlog`, immediately canceling
    /// any operation whose next piece is still waiting in `backlog`.
    fn drain_incoming(queue: &mut Queue) {
        let Queue {
            incoming,
            backlog,
            ended,
            ..
        } = queue;
        incoming.drain_all(|item| match item {
            Item::One(entry) => backlog.push_one(entry),
            Item::Linked(pair, at_ns) => backlog.push_linked(pair, at_ns),
            Item::Cancel(target) => {
                if backlog.push_cancel(target) {
                    Self::end_unsubmitted(ended, target, End::Cancelled);
                }
            }
        });
    }

    /// Ends operations whose next piece waits in the backlog past their limit: no piece starts
    /// after the limit. Skips the clock read when no limited piece waits, and pops only expired
    /// entries from the deadline min-heap (`O(1)` when nothing expired, `O(K log B)` for `K`
    /// expirations).
    fn end_passed_limits(queue: &mut Queue) {
        if !queue.backlog.has_deadlines() {
            return;
        }
        let now = monotonic_ns();
        let Queue { backlog, ended, .. } = queue;
        backlog.expire_before(now, |user_data| {
            Self::end_unsubmitted(ended, user_data, End::LimitPassed);
        });
    }

    /// Moves backlog entries into the submission queue while the completion queue has room for
    /// them, and enters the kernel when there is anything for it.
    fn flush(&self, queue: &mut Queue, enter: &Enter) {
        let mut pushed = false;
        if !queue.backlog.is_empty() {
            Self::end_passed_limits(queue);
            if !queue.backlog.is_empty() {
                // SAFETY: the `sq` claim is held, so this is the only `SubmissionQueue` of the
                // ring.
                let mut sq = unsafe { self.uring.submission_shared() };
                let mut sq_full = false;

                // Queued cancels target operations already in the kernel (cancels for waiting
                // operations were resolved in `drain_incoming`) and may use the CQ reserve.
                while let Some(target) = queue.backlog.front_cancel() {
                    let in_kernel = self.in_kernel.load(Ordering::Acquire);
                    if in_kernel + 1 > self.capacity {
                        break;
                    }
                    let cancel = opcode::AsyncCancel::new(target).build().user_data(IGNORED);
                    // SAFETY: an async cancel reads no user-space buffer.
                    if unsafe { sq.push(&cancel) }.is_err() {
                        sq_full = true;
                        break;
                    }
                    queue.backlog.pop_cancel();
                    self.in_kernel.fetch_add(1, Ordering::AcqRel);
                    pushed = true;
                }

                // Operations go in strict FIFO order and stop at `capacity - reserve`.
                if !sq_full {
                    while let Some((node_idx, item)) = queue.backlog.front_op() {
                        let entries = item.entries();
                        let in_kernel = self.in_kernel.load(Ordering::Acquire);
                        if in_kernel + entries > self.capacity - self.reserve {
                            break;
                        }
                        // SAFETY: every pointer in the entry is into its operation's heap-owned
                        // buffer, path, address, statx block, or `Limit`, which `ops` keeps
                        // untouched until reaped (and leaks if the ring drops while in flight).
                        let pushed_item = match item {
                            // SAFETY: as above.
                            WaitingItem::One(entry) => unsafe { sq.push(entry) },
                            // SAFETY: as above.
                            WaitingItem::Linked(pair) => unsafe { sq.push_multiple(&pair[..]) },
                        };
                        if pushed_item.is_err() {
                            break;
                        }
                        queue.backlog.pop_front_op(node_idx);
                        self.in_kernel.fetch_add(entries, Ordering::AcqRel);
                        pushed = true;
                    }
                }
                sq.sync();
            }
        }
        if pushed || queue.unsubmitted {
            // Set before the call: if the enter unwinds, the entries are queued and a later poll
            // hands them over.
            queue.unsubmitted = true;
            queue.unsubmitted = enter(&self.uring.submitter()).is_err();
        }
    }

    /// Hands over what waits (queued entries, a backlog, or entries an enter refused), unless
    /// another thread holds `sq` right now: the holder re-checks `needs_flush` after releasing.
    ///
    /// # Why no published entry is stranded and nothing spins
    ///
    /// A producer P publishes its entry to `incoming` (`Release` on the slot), sets `needs_flush`
    /// via `swap(true, SeqCst)`, and attempts `sq.try_claim()` (`SeqCst` CAS). A holder H clears
    /// `needs_flush` via `swap(false, SeqCst)` before `drain_incoming()`, releases `sq` via
    /// `release_seq_cst()` (`SeqCst` store + fence), and reads `needs_flush.load(SeqCst)`.
    ///
    /// - If P fails `try_claim()`, P's `swap(true)` precedes P's failed `try_claim()`, which
    ///   precedes H's `release_seq_cst()`, which precedes H's `load(SeqCst)` in the total `SeqCst`
    ///   order. Thus H observes `true` and loops to drain P's entry (or a later holder's
    ///   `swap(false)` already synchronized with P's `swap(true)` and drained it).
    /// - Because `needs_flush` is set only after `incoming.offer` returns, a producer paused
    ///   between reserving a queue slot and publishing it leaves `needs_flush == false`: H exits
    ///   cleanly without spinning, and the paused producer sets `needs_flush = true` and drains
    ///   both its own slot and any slots published behind it once it resumes.
    fn flush_waiting(&self, enter: &Enter) {
        self.flush_waiting_with(enter, Self::drain_incoming);
    }

    fn flush_waiting_with(&self, enter: &Enter, mut drain: impl FnMut(&mut Queue)) {
        loop {
            let Some(mut queue) = self.sq.try_claim() else {
                return;
            };
            // Clear before draining: `swap(false, SeqCst)` synchronizes with every prior
            // `swap(true, SeqCst)` so `drain` observes every item published before this swap, while
            // any later publish sets `needs_flush` back to `true` for the post-release re-check.
            self.needs_flush.swap(false, Ordering::SeqCst);
            drain(&mut queue);
            if queue.unsubmitted || !queue.backlog.is_empty() {
                self.flush(&mut queue, enter);
            }
            queue.release_seq_cst();
            if !self.needs_flush.load(Ordering::SeqCst) {
                return;
            }
        }
    }

    fn reap_one(&self, user_data: u64, arrival: Arrival, max_piece: usize) -> Reaped {
        let Some((slot, generation, cell)) = self.ops.take_busy(user_data) else {
            return Reaped::Stray;
        };
        // SAFETY: `take_busy` moved the slot to `State::Busy`, granting exclusive access to
        // `cell.op`; the closure does not transition slot state.
        let step = unsafe {
            cell.with_op_mut(|op| match arrival {
                Arrival::Unsubmitted(why) => {
                    // As in the kernel's path: a cancelled operation ends as cancelled, whatever
                    // else ended it too.
                    let error = match why {
                        End::LimitPassed if !cell.is_cancelled() => LimitPassed::error(op.moved),
                        _ => Cancelled::error(op.moved),
                    };
                    Step::End(Outcome::Int(Err(error)))
                }
                Arrival::Completion(result) => match &mut op.kind {
                    Kind::RenameDurable { phase, .. } => match step_durable_rename(phase, result) {
                        None => Step::Resubmit(op.item(user_data, max_piece), 0),
                        Some(ended) => Step::End(Outcome::Int(ended)),
                    },
                    Kind::MkDirAt { .. } => {
                        if result == -libc::EINTR {
                            Step::Resubmit(op.item(user_data, max_piece), 0)
                        } else if result < 0 {
                            Step::End(Outcome::Int(Err(io::Error::from_raw_os_error(-result))))
                        } else {
                            Step::End(Outcome::Int(Ok(0)))
                        }
                    }
                    Kind::CreateDirAll(state) => match state.step(result) {
                        Some(done) => Step::End(Outcome::Int(done)),
                        None => Step::Resubmit(op.item(user_data, max_piece), 0),
                    },
                    Kind::ListDir(state) => match state.step(result) {
                        Some(done) => Step::End(Outcome::DirList(done)),
                        None => Step::Resubmit(op.item(user_data, max_piece), 0),
                    },
                    Kind::Read { .. } | Kind::Write { .. } | Kind::Send { .. } if result > 0 => {
                        op.moved += result as usize;
                        let total = if matches!(op.kind, Kind::Read { .. }) {
                            op.buf.len()
                        } else {
                            op.buf.write_len()
                        };
                        if op.moved < total {
                            if cell.is_cancelled() {
                                // The cancel found the operation between two pieces: nothing in
                                // the kernel was left to cancel, so this is where it ends.
                                Step::End(Outcome::Int(Err(Cancelled::error(op.moved))))
                            } else if op.limit.as_ref().is_some_and(|l| l.passed()) {
                                // The whole operation is bound by the limit: no piece starts after
                                // it.
                                Step::End(Outcome::Int(Err(LimitPassed::error(op.moved))))
                            } else {
                                Step::Resubmit(op.item(user_data, max_piece), op.moved)
                            }
                        } else {
                            Step::End(Outcome::Int(Ok(op.moved)))
                        }
                    }
                    Kind::SendVectored { cursor, .. } if result > 0 => {
                        let moved_now = result as usize;
                        op.moved += moved_now;
                        let Buf::Vectored(vbuf) = &op.buf else {
                            unreachable!("Kind::SendVectored always carries Buf::Vectored");
                        };
                        let total = vbuf.total_bytes();
                        if op.moved < total {
                            cursor.advance(vbuf, moved_now);
                            if cell.is_cancelled() {
                                Step::End(Outcome::Int(Err(Cancelled::error(op.moved))))
                            } else if op.limit.as_ref().is_some_and(|l| l.passed()) {
                                Step::End(Outcome::Int(Err(LimitPassed::error(op.moved))))
                            } else {
                                Step::Resubmit(op.item(user_data, max_piece), op.moved)
                            }
                        } else {
                            Step::End(Outcome::Int(Ok(op.moved)))
                        }
                    }
                    Kind::Read { .. } if result == 0 => {
                        if op.moved == 0 {
                            Step::End(Outcome::Int(Err(io::Error::new(
                                io::ErrorKind::UnexpectedEof,
                                "the read is at or past the end of the file",
                            ))))
                        } else {
                            Step::End(Outcome::Int(Ok(op.moved)))
                        }
                    }
                    Kind::Write { .. } if result == 0 => {
                        Step::End(Outcome::Int(Err(io::Error::from(io::ErrorKind::WriteZero))))
                    }
                    Kind::Send { .. } | Kind::SendVectored { .. } | Kind::SendTlsControl { .. }
                        if result == 0 && op.buf.write_len() > 0 =>
                    {
                        Step::End(Outcome::Int(Err(io::Error::from(io::ErrorKind::WriteZero))))
                    }
                    // Ended by the cancel (`ECANCELED`), or interrupted while it was being
                    // cancelled.
                    _ if (result == -libc::ECANCELED || result == -libc::EINTR)
                        && cell.is_cancelled() =>
                    {
                        Step::End(Outcome::Int(Err(Cancelled::error(op.moved))))
                    }
                    // The linked timeout cancelled it: the clock it counted on has reached the
                    // limit.
                    _ if (result == -libc::ECANCELED || result == -libc::EINTR)
                        && op.limit.as_ref().is_some_and(|l| l.passed()) =>
                    {
                        Step::End(Outcome::Int(Err(LimitPassed::error(op.moved))))
                    }
                    Kind::Write { .. } if result == -libc::EINTR => {
                        Step::Resubmit(op.item(user_data, max_piece), op.moved)
                    }
                    Kind::SendUdp { meta, .. } if result < 0 => {
                        let error = udp::unix::map_send_error(
                            io::Error::from_raw_os_error(-result),
                            meta.gso_stride.is_some(),
                        );
                        Step::End(Outcome::Int(Err(error)))
                    }
                    _ if result < 0 => {
                        Step::End(Outcome::Int(Err(io::Error::from_raw_os_error(-result))))
                    }
                    Kind::RecvUdp { msg, .. } => {
                        let decoded =
                            udp::unix::decode_recv_msg(&msg.addr, &msg.msghdr, result as usize);
                        Step::End(Outcome::UdpRecv(decoded))
                    }
                    Kind::RecvTls { msg, .. } => {
                        let decoded = ktls::unix::decode_tls_recv_msg(&msg.msghdr, result as usize);
                        Step::End(Outcome::TlsRecv(decoded))
                    }
                    Kind::Statx { out, .. } => {
                        let len = if out.stx_mask & libc::STATX_SIZE == 0 {
                            Err(io::Error::other("the file system gave no size"))
                        } else {
                            usize::try_from(out.stx_size)
                                .map_err(|_| io::Error::from_raw_os_error(libc::EOVERFLOW))
                        };
                        Step::End(Outcome::Int(len))
                    }
                    Kind::FtruncateFallback { fd, len } => match ftruncate_fallback(*fd, *len) {
                        Ok(()) => Step::End(Outcome::Int(Ok(0))),
                        Err(error) if error.raw_os_error() == Some(libc::EINTR) => {
                            Step::Resubmit(op.item(user_data, max_piece), 0)
                        }
                        Err(error) => Step::End(Outcome::Int(Err(error))),
                    },
                    _ => Step::End(Outcome::Int(Ok(result as usize))),
                },
            })
        };
        match step {
            Step::Resubmit(item, moved) => match cell.begin_resubmit(generation) {
                Ok(piece) => {
                    self.offer(item);
                    if cell.finish_issue(generation, piece) {
                        self.offer(Item::Cancel(user_data));
                    }
                    Reaped::Again
                }
                Err(()) => {
                    // Cancelled after `item` was built and before entering `Issuing`: drop the
                    // unoffered item and end as cancelled here.
                    drop(item);
                    let op = self.ops.complete(slot, cell);
                    Reaped::Ended(op, Outcome::Int(Err(Cancelled::error(moved))))
                }
            },
            Step::End(ended) => {
                let op = self.ops.complete(slot, cell);
                Reaped::Ended(op, ended)
            }
        }
    }
}

/// Advances a [`Kind::RenameDurable`] operation on CQE `result`.
///
/// Returns `None` when another SQE must be submitted for the current or next phase, or
/// `Some(outcome)` when the operation is complete.
fn step_durable_rename(phase: &mut DurableRenamePhase, result: i32) -> Option<io::Result<usize>> {
    match phase {
        DurableRenamePhase::Rename => {
            if result == -libc::EINTR {
                return None;
            }
            if result < 0 {
                return Some(Err(io::Error::from_raw_os_error(-result)));
            }
            *phase = DurableRenamePhase::OpenParent;
            None
        }
        DurableRenamePhase::OpenParent => {
            if result == -libc::EINTR {
                return None;
            }
            if result < 0 {
                return Some(Err(io::Error::from_raw_os_error(-result)));
            }
            *phase = DurableRenamePhase::FsyncParent {
                parent_fd: result as RawFd,
            };
            None
        }
        DurableRenamePhase::FsyncParent { parent_fd } => {
            if result == -libc::EINTR {
                return None;
            }
            let fsync_result = if result < 0 {
                Err(io::Error::from_raw_os_error(-result))
            } else {
                Ok(())
            };
            let fd = *parent_fd;
            *phase = DurableRenamePhase::CloseParent {
                parent_fd: fd,
                fsync_result,
            };
            None
        }
        DurableRenamePhase::CloseParent { fsync_result, .. } => {
            // On Linux, `close(2)` releases the descriptor even on `EINTR`; retrying would risk
            // closing a descriptor reused by another thread.
            let close_result = if result < 0 && result != -libc::EINTR {
                Err(io::Error::from_raw_os_error(-result))
            } else {
                Ok(())
            };
            let fsync_result = std::mem::replace(fsync_result, Ok(()));
            Some(fsync_result.and(close_result).map(|()| 0))
        }
    }
}

/// The continuation's frame for an ended operation.
fn conclude(op: Op, outcome: Outcome) -> FrameBox {
    let Op {
        kind,
        mut buf,
        moved,
        then,
        ..
    } = op;
    match outcome {
        Outcome::Int(result) => {
            let fills = matches!(kind, Kind::Read { .. } | Kind::Recv { .. });
            if matches!(kind, Kind::Write { .. }) {
                buf.set_owned_filled(moved);
            }
            conclude_io(buf, then, fills, result)
        }
        Outcome::DirList(result) => conclude_dir_list(then, result),
        Outcome::UdpRecv(result) => conclude_udp_recv(buf, then, result),
        Outcome::TlsRecv(result) => conclude_tls_recv(buf, then, result),
    }
}

pub(super) fn c_path(path: &Path) -> io::Result<CString> {
    use std::os::unix::ffi::OsStrExt;
    CString::new(path.as_os_str().as_bytes())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "a path with a NUL byte"))
}

/// Parent directory of `path` to open and `fsync` after renaming to `path`.
///
/// A bare relative filename (whose [`Path::parent`] is `Some("")`) resolves to `"."`, and a path
/// with no parent (such as `"/"`) resolves to `"/"`.
pub(super) fn parent_dir_for(path: &Path) -> &Path {
    match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        Some(_) => Path::new("."),
        None => Path::new("/"),
    }
}

pub(super) fn socket_address(
    to: std::net::SocketAddr,
) -> (Box<libc::sockaddr_storage>, libc::socklen_t) {
    // SAFETY: `sockaddr_storage` is plain old data; all zeros is a valid (unspecified) address.
    let mut storage: Box<libc::sockaddr_storage> = Box::new(unsafe { std::mem::zeroed() });
    let len = match to {
        std::net::SocketAddr::V4(v4) => {
            let addr = libc::sockaddr_in {
                sin_family: libc::AF_INET as libc::sa_family_t,
                sin_port: v4.port().to_be(),
                sin_addr: libc::in_addr {
                    s_addr: u32::from_ne_bytes(v4.ip().octets()),
                },
                sin_zero: [0; 8],
            };
            // SAFETY: `sockaddr_storage` is larger than and aligned for every socket address type.
            unsafe {
                std::ptr::from_mut(&mut *storage)
                    .cast::<libc::sockaddr_in>()
                    .write(addr)
            };
            size_of::<libc::sockaddr_in>()
        }
        std::net::SocketAddr::V6(v6) => {
            let addr = libc::sockaddr_in6 {
                sin6_family: libc::AF_INET6 as libc::sa_family_t,
                sin6_port: v6.port().to_be(),
                sin6_flowinfo: v6.flowinfo(),
                sin6_addr: libc::in6_addr {
                    s6_addr: v6.ip().octets(),
                },
                sin6_scope_id: v6.scope_id(),
            };
            // SAFETY: as above.
            unsafe {
                std::ptr::from_mut(&mut *storage)
                    .cast::<libc::sockaddr_in6>()
                    .write(addr)
            };
            size_of::<libc::sockaddr_in6>()
        }
    };
    (
        storage,
        libc::socklen_t::try_from(len).expect("a socket address length"),
    )
}

impl Uring {
    /// The engine on the native `io_uring_enter`; the error is the first ring's setup refusal.
    pub(super) fn native(options: &AsyncIoOptions) -> io::Result<Self> {
        Self::probed_with_options(
            Box::new(|submitter: &Submitter<'_>| submitter.submit()),
            MAX_PIECE,
            options,
        )
    }

    /// As [`with`](Self::with), after proving that the kernel accepts a submission: some seccomp profiles allow
    /// `io_uring_setup` and refuse `io_uring_enter`, and every operation would then wait for ever. A no-op is
    /// submitted through `enter` on a ring of its own, which returns at once (it does not wait for the
    /// completion); the error is whatever `enter` refused with.
    #[cfg(test)]
    pub(super) fn probed(enter: Box<Enter>, max_piece: usize) -> io::Result<Self> {
        Self::probed_with_options(enter, max_piece, &AsyncIoOptions::default())
    }

    fn probed_with_options(
        enter: Box<Enter>,
        max_piece: usize,
        options: &AsyncIoOptions,
    ) -> io::Result<Self> {
        let ring = Ring::new(0, 2)?;
        {
            // SAFETY: the ring is this function's own: this is its only `SubmissionQueue`.
            let mut sq = unsafe { ring.uring.submission_shared() };
            let nop = opcode::Nop::new().build().user_data(IGNORED);
            // SAFETY: a no-op entry reads no memory.
            if unsafe { sq.push(&nop) }.is_err() {
                return Err(io::Error::other("the probe ring has no room"));
            }
        }
        enter(&ring.uring.submitter())?;
        drop(ring);
        Self::with_options(enter, max_piece, options)
    }

    /// An engine with `enter` in place of `io_uring_enter` and pieces of at most `max_piece` bytes
    /// (tests: the stand-in backend).
    #[cfg(test)]
    fn with(enter: Box<Enter>, max_piece: usize) -> io::Result<Self> {
        Self::with_options(enter, max_piece, &AsyncIoOptions::default())
    }

    /// As [`with`](Self::with), with rings of `ring_entries` submission-queue entries.
    #[cfg(test)]
    fn sized(enter: Box<Enter>, max_piece: usize, ring_entries: u32) -> io::Result<Self> {
        Self::with_options(
            enter,
            max_piece,
            &AsyncIoOptions {
                ring_entries,
                ..AsyncIoOptions::default()
            },
        )
    }

    /// Builds an engine with `enter`, `max_piece`, and the validated ring settings of `options`.
    fn with_options(
        enter: Box<Enter>,
        max_piece: usize,
        options: &AsyncIoOptions,
    ) -> io::Result<Self> {
        // A ring proves the kernel allows io_uring before anything relies on it.
        let probe_ring = build_uring(options.ring_entries, options.cq_multiplier)?;
        let supports_ftruncate = probe_opcode(&probe_ring, opcode::Ftruncate::CODE);
        drop(probe_ring);
        Ok(Self {
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            rings: (0..options.max_rings).map(|_| OnceLock::new()).collect(),
            ring_count: AtomicUsize::new(0),
            enter,
            ring_entries: options.ring_entries,
            cq_multiplier: options.cq_multiplier,
            cancel_reserve_divisor: options.cancel_reserve_divisor,
            max_ops_per_slab: options.max_ops_per_slab,
            max_piece: max_piece.clamp(1, MAX_PIECE),
            supports_ftruncate,
        })
    }

    /// The calling thread's ring, made on first use without locking.
    fn ring(&self) -> io::Result<Arc<Ring>> {
        MINE.with_borrow_mut(|mine| {
            mine.retain(|(_, ring)| ring.strong_count() > 0);
            if let Some(ring) = mine
                .iter()
                .find(|(id, _)| *id == self.id)
                .and_then(|(_, ring)| ring.upgrade())
            {
                return Ok(ring);
            }
            let max_rings = self.rings.len();
            if self.ring_count.load(Ordering::Acquire) >= max_rings {
                return Err(io::Error::other("too many threads submit to this AsyncIo"));
            }
            // Build the kernel ring before reserving a slot so a setup failure never wastes or
            // strands an empty slot. If another thread claimed the last slot meanwhile, `uring`
            // drops cleanly and closes its descriptor.
            let uring = build_uring(self.ring_entries, self.cq_multiplier)?;
            let Ok(index) = self
                .ring_count
                .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                    (n < max_rings).then_some(n + 1)
                })
            else {
                return Err(io::Error::other("too many threads submit to this AsyncIo"));
            };
            let ring = Arc::new(Ring::from_uring(
                uring,
                index as u32,
                self.cancel_reserve_divisor,
                self.max_ops_per_slab,
            ));
            let installed = self.rings[index].set(ring.clone());
            debug_assert!(installed.is_ok(), "reserved ring slot already initialized");
            mine.push((self.id, Arc::downgrade(&ring)));
            Ok(ring)
        })
    }

    fn kind(&self, request: Request, slice_count: usize) -> io::Result<Kind> {
        Ok(match request {
            Request::Read {
                file,
                offset,
                piece,
            } => Kind::Read {
                fd: file as RawFd,
                offset,
                piece,
            },
            Request::Write { file, offset } => Kind::Write {
                fd: file as RawFd,
                offset,
            },
            Request::Send { sock, piece } => Kind::Send {
                fd: sock as RawFd,
                piece,
            },
            Request::SendVectored { sock, piece } => Kind::SendVectored {
                fd: sock as RawFd,
                piece,
                cursor: VectoredCursor::default(),
                msg: SendMsgBuf::new(slice_count),
            },
            Request::Recv { sock } => Kind::Recv { fd: sock as RawFd },
            Request::Accept { listener } => Kind::Accept {
                fd: listener as RawFd,
            },
            Request::OpenAt { path, flags, mode } => Kind::OpenAt {
                path: c_path(&path)?,
                flags,
                mode: mode as libc::mode_t,
            },
            Request::Open { path, spec } => Kind::OpenAt {
                path: c_path(&path)?,
                flags: open_flags(spec),
                mode: spec.unix_mode as libc::mode_t,
            },
            Request::Rename { from, to } => Kind::RenameAt {
                from: c_path(&from)?,
                to: c_path(&to)?,
            },
            Request::RenameDurable { from, to } => Kind::RenameDurable {
                from: c_path(&from)?,
                parent: c_path(parent_dir_for(&to))?,
                to: c_path(&to)?,
                phase: DurableRenamePhase::Rename,
            },
            Request::FileLen { file } => Kind::Statx {
                fd: file as RawFd,
                out: zeroed_statx(),
            },
            Request::SyncData { file } => Kind::SyncData { fd: file as RawFd },
            Request::SyncAll { file } => Kind::SyncAll { fd: file as RawFd },
            Request::Truncate { file, len } => {
                if self.supports_ftruncate {
                    Kind::Ftruncate {
                        fd: file as RawFd,
                        len,
                    }
                } else {
                    Kind::FtruncateFallback {
                        fd: file as RawFd,
                        len,
                    }
                }
            }
            Request::Unlink { path } => Kind::UnlinkAt {
                path: c_path(&path)?,
            },
            Request::ListDir { path } => Kind::ListDir(Box::new(ListState::new(c_path(&path)?))),
            Request::CreateDir { path } => Kind::MkDirAt {
                path: c_path(&path)?,
            },
            Request::CreateDirAll { path } => Kind::CreateDirAll(Box::new(CreateDirAllState {
                stack: CreateDirAllStack::new(&path)?,
                phase: CreateDirAllPhase::Mkdir,
            })),
            Request::SendTo { sock, to } => {
                let (addr, len) = socket_address(to);
                Kind::SendTo {
                    fd: sock as RawFd,
                    addr,
                    len,
                }
            }
            Request::SendUdp { sock, meta } => Kind::SendUdp {
                fd: sock as RawFd,
                meta,
                msg: UdpMsgBuf::new(),
            },
            Request::RecvUdp { sock } => Kind::RecvUdp {
                fd: sock as RawFd,
                msg: UdpMsgBuf::new(),
            },
            Request::RecvTls { sock } => Kind::RecvTls {
                fd: sock as RawFd,
                msg: TlsMsgBuf::new(),
            },
            Request::SendTlsControl { sock, record_type } => Kind::SendTlsControl {
                fd: sock as RawFd,
                record_type,
                msg: TlsMsgBuf::new(),
            },
            Request::Connect { sock, to } => {
                let (addr, len) = socket_address(to);
                Kind::Connect {
                    fd: sock as RawFd,
                    addr,
                    len,
                }
            }
        })
    }
}

/// Returns whether the kernel backing `uring` advertises support for `op` via
/// `IORING_REGISTER_PROBE`.
fn probe_opcode(uring: &IoUring, op: u8) -> bool {
    let mut probe = Probe::new();
    uring
        .submitter()
        .register_probe(&mut probe)
        .is_ok_and(|()| probe.is_supported(op))
}

/// Truncates `fd` to `len` bytes when the kernel lacks `IORING_OP_FTRUNCATE`.
fn ftruncate_fallback(fd: RawFd, len: u64) -> io::Result<()> {
    // SAFETY: `fd` is the caller's open descriptor and `len <= i64::MAX as u64` was validated at
    // entry.
    let rc = unsafe { libc::ftruncate64(fd, len as libc::off64_t) };
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

/// `open(2)` flags for an [`OpenSpec`].
pub(super) fn open_flags(spec: OpenSpec) -> i32 {
    let access = match (spec.read, spec.write) {
        (_, false) => libc::O_RDONLY,
        (false, true) => libc::O_WRONLY,
        (true, true) => libc::O_RDWR,
    };
    let create = match spec.create {
        Create::Never => 0,
        Create::IfMissing => libc::O_CREAT,
        Create::New => libc::O_CREAT | libc::O_EXCL,
        Create::Truncate => libc::O_CREAT | libc::O_TRUNC,
    };
    access | create
}

impl Engine for Uring {
    fn submit(
        &self,
        request: Request,
        buf: Buf,
        then: Then,
        limit: Option<Duration>,
        taken: &Cell<bool>,
    ) -> Result<OpId, SubmitRefused> {
        let slice_count = match &buf {
            Buf::Vectored(vbuf) => vbuf.len(),
            _ => 0,
        };
        let kind = match self.kind(request, slice_count) {
            Ok(kind) => kind,
            Err(error) => return Err(SubmitRefused { error, buf, then }),
        };
        let ring = match self.ring() {
            Ok(ring) => ring,
            Err(error) => return Err(SubmitRefused { error, buf, then }),
        };
        let Some(slot) = ring.ops.alloc() else {
            return Err(SubmitRefused {
                error: io::Error::other("too many operations in flight on this ring"),
                buf,
                then,
            });
        };
        let op = Op {
            kind,
            buf,
            moved: 0,
            then,
            limit: limit.map(Limit::after),
        };
        let (user_data, generation, piece, item) = ring
            .ops
            .open(slot, op, |user_data, op| op.item(user_data, self.max_piece));
        ring.offer(item);
        // The ring has the operation: from here on a panic is not a refusal.
        taken.set(true);
        if ring.ops.finish_issue(slot, generation, piece) {
            ring.offer(Item::Cancel(user_data));
        }
        ring.flush_waiting(&*self.enter);
        Ok(OpId::new(self.id as u64, ring.index, user_data))
    }

    fn cancel(&self, id: OpId) {
        if id.engine() != self.id as u64 {
            return;
        }
        let Some(ring) = self.rings.get(id.lane() as usize).and_then(OnceLock::get) else {
            return;
        };
        if ring.ops.request_cancel(id.token()) == CancelAction::OfferCancel {
            ring.offer(Item::Cancel(id.token()));
            ring.flush_waiting(&*self.enter);
        }
    }

    fn poll(&self, room: &mut dyn FnMut() -> bool, offer: &mut dyn FnMut(FrameBox) -> bool) {
        let count = self
            .ring_count
            .load(Ordering::Acquire)
            .min(self.rings.len());
        for slot in &self.rings[..count] {
            let Some(ring) = slot.get() else {
                continue;
            };
            ring.flush_waiting(&*self.enter);
            let Some(mut reaping) = ring.cq.try_enter() else {
                continue;
            };
            // Operations that ended in the backlog, a cancel or a limit: no completion will say so.
            while room() {
                let Some(Ended { user_data, why }) = reaping.poll() else {
                    break;
                };
                match ring.reap_one(user_data, Arrival::Unsubmitted(why), self.max_piece) {
                    Reaped::Ended(op, result) => {
                        if !offer(conclude(op, result)) {
                            ring.flush_waiting(&*self.enter);
                            return;
                        }
                    }
                    Reaped::Again | Reaped::Stray => {
                        note_stray("an ended operation", user_data);
                    }
                }
            }
            let mut freed_in_kernel = false;
            loop {
                if !room() {
                    break;
                }
                let next = {
                    // SAFETY: `ring.cq` is entered via `SourceCell`, so this is the only
                    // `CompletionQueue` reader of the ring. It is dropped (publishing the new
                    // head) before anything else runs.
                    let mut cq = unsafe { ring.uring.completion_shared() };
                    cq.next().map(|cqe| (cqe.user_data(), cqe.result()))
                };
                let Some((user_data, result)) = next else {
                    break;
                };
                ring.in_kernel.fetch_sub(1, Ordering::AcqRel);
                freed_in_kernel = true;
                if user_data == IGNORED {
                    continue;
                }
                match ring.reap_one(user_data, Arrival::Completion(result), self.max_piece) {
                    Reaped::Ended(op, result) => {
                        if !offer(conclude(op, result)) {
                            ring.request_flush(&*self.enter);
                            return;
                        }
                    }
                    Reaped::Again => ring.flush_waiting(&*self.enter),
                    Reaped::Stray => {
                        note_stray("a completion", user_data);
                    }
                }
            }
            // Room freed in the completion queue may let the backlog in.
            if freed_in_kernel {
                ring.request_flush(&*self.enter);
            }
        }
    }

    fn backend(&self) -> IoBackend {
        IoBackend::IoUring
    }
}

#[cfg(test)]
use super::Platform;

impl AsyncIo {
    /// An `AsyncIo` on io_uring with `enter` in place of `io_uring_enter` and pieces of at most
    /// `max_piece` bytes (tests: the stand-in backend).
    #[cfg(test)]
    fn open_with(enter: Box<Enter>, max_piece: usize) -> io::Result<Arc<Self>> {
        Ok(Self::from_engine(Platform::Uring(Uring::with(
            enter, max_piece,
        )?)))
    }

    /// As [`open_with`](Self::open_with), with the piece sizes of `options` (tests).
    #[cfg(test)]
    fn open_with_pieces(
        enter: Box<Enter>,
        options: crate::AsyncIoOptions,
    ) -> io::Result<Arc<Self>> {
        Ok(Self::from_engine_with(
            Platform::Uring(Uring::with_options(enter, MAX_PIECE, &options)?),
            options,
        ))
    }

    /// As [`open_with`](Self::open_with), with rings of `ring_entries` submission-queue entries
    /// (tests: a ring small enough to fill).
    #[cfg(test)]
    fn open_sized(enter: Box<Enter>, max_piece: usize, ring_entries: u32) -> io::Result<Arc<Self>> {
        Ok(Self::from_engine(Platform::Uring(Uring::sized(
            enter,
            max_piece,
            ring_entries,
        )?)))
    }

    /// Native io_uring engine with `supports_ftruncate` forced off (tests: exercises the
    /// pre-Linux-6.9 fallback path on newer kernels).
    #[cfg(test)]
    fn open_uring_without_ftruncate() -> io::Result<Arc<Self>> {
        let mut engine = Uring::native(&AsyncIoOptions::default())?;
        engine.supports_ftruncate = false;
        Ok(Self::from_engine(Platform::Uring(engine)))
    }
}

/// Tests of the io_uring engine: reads, writes, sockets and datagrams.
/// A stand-in for `io_uring_enter` plays the kernel's submission.
#[cfg(test)]
#[path = "../tests/unit/uring.rs"]
mod tests;
