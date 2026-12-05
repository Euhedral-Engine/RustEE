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
    AsyncIo, Buf, Cancelled, Create, DirEntry, DirEntryKind, Engine, INLINE_IO_SLICES, IoBackend,
    LimitPassed, MAX_PIECE, OpId, OpenSpec, Request, SubmitRefused, Then, VectoredBuf,
    VectoredCursor, conclude as conclude_io, conclude_dir_list, conclude_tls_recv,
    conclude_udp_recv, note_stray,
};

/// Entries of each ring's submission queue (its completion queue has twice as many).
const RING_ENTRIES: u32 = 256;
/// Slots per chunk of a ring's queue of entries that wait for `sq`.
const INCOMING_CHUNK: usize = 256;
/// Submitting threads (rings) one `AsyncIo` serves.
const MAX_RINGS: usize = 256;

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

impl Ring {
    fn new(index: u32, entries: u32) -> io::Result<Self> {
        let uring = IoUring::builder().setup_clamp().build(entries)?;
        Ok(Self::from_uring(uring, index))
    }

    /// Wraps an already-constructed `IoUring` at lane `index`. Infallible so slot reservation can
    /// happen after `io_uring_setup` succeeds.
    fn from_uring(uring: IoUring, index: u32) -> Self {
        let capacity = uring.params().cq_entries() as usize;
        // A linked pair must always fit between the operations' room and the reserve.
        let reserve = (capacity / 8).max(1);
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
            ops: OpSlab::new(MAX_OPS),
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
    pub(super) fn native() -> io::Result<Self> {
        Self::probed(
            Box::new(|submitter: &Submitter<'_>| submitter.submit()),
            MAX_PIECE,
        )
    }

    /// As [`with`](Self::with), after proving that the kernel accepts a submission: some seccomp profiles allow
    /// `io_uring_setup` and refuse `io_uring_enter`, and every operation would then wait for ever. A no-op is
    /// submitted through `enter` on a ring of its own, which returns at once (it does not wait for the
    /// completion); the error is whatever `enter` refused with.
    pub(super) fn probed(enter: Box<Enter>, max_piece: usize) -> io::Result<Self> {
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
        Self::with(enter, max_piece)
    }

    /// An engine with `enter` in place of `io_uring_enter` and pieces of at most `max_piece` bytes
    /// (tests: the stand-in backend).
    fn with(enter: Box<Enter>, max_piece: usize) -> io::Result<Self> {
        Self::sized(enter, max_piece, RING_ENTRIES)
    }

    /// As [`with`](Self::with), with rings of `ring_entries` submission-queue entries.
    fn sized(enter: Box<Enter>, max_piece: usize, ring_entries: u32) -> io::Result<Self> {
        // A ring proves the kernel allows io_uring before anything relies on it.
        let probe_ring: IoUring = IoUring::builder().setup_clamp().build(ring_entries)?;
        let supports_ftruncate = probe_opcode(&probe_ring, opcode::Ftruncate::CODE);
        drop(probe_ring);
        Ok(Self {
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            rings: (0..MAX_RINGS).map(|_| OnceLock::new()).collect(),
            ring_count: AtomicUsize::new(0),
            enter,
            ring_entries,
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
            if self.ring_count.load(Ordering::Acquire) >= MAX_RINGS {
                return Err(io::Error::other("too many threads submit to this AsyncIo"));
            }
            // Build the kernel ring before reserving a slot so a setup failure never wastes or
            // strands an empty slot. If another thread claimed the last slot meanwhile, `uring`
            // drops cleanly and closes its descriptor.
            let uring = IoUring::builder().setup_clamp().build(self.ring_entries)?;
            let Ok(index) = self
                .ring_count
                .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                    (n < MAX_RINGS).then_some(n + 1)
                })
            else {
                return Err(io::Error::other("too many threads submit to this AsyncIo"));
            };
            let ring = Arc::new(Ring::from_uring(uring, index as u32));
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
            Platform::Uring(Uring::with(enter, MAX_PIECE)?),
            &options,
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
        let mut engine = Uring::native()?;
        engine.supports_ftruncate = false;
        Ok(Self::from_engine(Platform::Uring(engine)))
    }
}

/// Tests of the io_uring engine: reads, writes, sockets and datagrams.
/// A stand-in for `io_uring_enter` plays the kernel's submission.
#[cfg(test)]
mod tests {
    #![allow(
        clippy::disallowed_methods,
        reason = "test driver: runs the frame a worker would; fixtures write files and open sockets synchronously"
    )]

    use std::io::{Read, Write};
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    use std::path::PathBuf;
    use std::sync::{Mutex, MutexGuard, PoisonError};
    use std::time::{Duration, Instant};

    use euhedral_core::frames::{Frame, FrameBox, FrameHeader, RunnableFrame};
    use euhedral_core::generics::{LatticeReceiver, LatticeSource};
    use euhedral_core::impls::run_strictly;

    use super::super::{
        AsyncIoOptions, Continuation, DEFAULT_PIECE, IoBuf, IoDone, IoDoneOwned, IoMemory, IoThen,
        OpOptions, ReadOptions,
    };
    use super::*;

    fn lock_test<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
        mutex.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The io_uring engine of an `AsyncIo` opened with `open_with`.
    fn uring_of(io: &AsyncIo) -> &Uring {
        match &io.engine {
            Platform::Uring(uring) => uring,
            Platform::Positional(_) => unreachable!("opened on io_uring"),
        }
    }

    /// A completion frame: carries what the operation ended with.
    struct Done {
        done: Option<IoDone>,
        accepted: Option<io::Result<OwnedFd>>,
    }

    impl Done {
        fn boxed(
            tag: u64,
            done: Option<IoDone>,
            accepted: Option<io::Result<OwnedFd>>,
        ) -> FrameBox {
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
                    lock_test(&returned)
                        .push((done.buf.expect("memory back"), done.result.unwrap()));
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

    /// `Ring::reap_one` on `Kind::Write` with `Buf::Region` advances on short writes, retries
    /// `-EINTR`, and turns a 0-byte write into `WriteZero` while returning `buf: Some(b)` and
    /// `filled` equal to the bytes written before the 0-byte write.
    #[test]
    fn write_from_reap_one_handles_short_write_eintr_retry_and_write_zero() {
        let ring = Ring::new(0, RING_ENTRIES).unwrap();
        let data = content(250, 23);
        let mut memory = data.clone();
        let region = crate::Region::of(&mut memory);
        let seen: Arc<Mutex<Option<IoDoneOwned<Vec<u8>>>>> = Arc::default();
        let landing = seen.clone();
        let then = Then::owned(
            memory,
            Box::new(move |done| {
                *lock_test(&landing) = Some(done);
                RunnableFrame::new(1, Arc::new(|| {})).into_box()
            }),
        );
        let slot = ring.ops.alloc().unwrap();
        let op = Op {
            kind: Kind::Write { fd: -1, offset: 16 },
            buf: Buf::Region(region),
            moved: 0,
            then,
            limit: None,
        };
        let (user_data, generation, piece, _first_item) =
            ring.ops.open(slot, op, |ud, op| op.item(ud, MAX_PIECE));
        assert!(!ring.ops.finish_issue(slot, generation, piece));

        let drain_offered = || {
            let mut count = 0usize;
            ring.sq.try_claim().unwrap().incoming.drain_all(|_| {
                count += 1;
            });
            count
        };

        // Short write of 100 bytes resubmits remaining 150 bytes.
        assert!(matches!(
            ring.reap_one(user_data, Arrival::Completion(100), MAX_PIECE),
            Reaped::Again
        ));
        assert_eq!(drain_offered(), 1);
        // EINTR retries without losing the 100 bytes already moved.
        assert!(matches!(
            ring.reap_one(user_data, Arrival::Completion(-libc::EINTR), MAX_PIECE),
            Reaped::Again
        ));
        assert_eq!(drain_offered(), 1);
        // A 0-byte write ends with WriteZero and reports filled == 100.
        let Reaped::Ended(op, Outcome::Int(result)) =
            ring.reap_one(user_data, Arrival::Completion(0), MAX_PIECE)
        else {
            panic!("expected 0-byte write to end the operation");
        };
        assert_eq!(
            result.as_ref().unwrap_err().kind(),
            io::ErrorKind::WriteZero
        );
        drop(conclude(op, Outcome::Int(result)));
        let done = lock_test(&seen).take().expect("continuation ran");
        assert_eq!(done.result.unwrap_err().kind(), io::ErrorKind::WriteZero);
        assert_eq!(done.filled, 100);
        assert_eq!(done.buf.unwrap(), data);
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
    fn short_reads_and_writes_are_resubmitted_until_every_byte_moved(
        short: fn(usize) -> Arc<AsyncIo>,
    ) {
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
            crate::positional::Positional::with_piece(max_piece),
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
    fn a_short_send_is_resubmitted_until_every_byte_is_in_the_kernel(
        short: fn(usize) -> Arc<AsyncIo>,
    ) {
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
        while io.front.out.enter().held.is_empty() {
            assert!(Instant::now() < deadline, "the read did not complete");
            io.reap();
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

    fn truncate_shrinks_grows_zeroes_and_fails_in_completion_for_bad_or_readonly_fd(
        io: Arc<AsyncIo>,
    ) {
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
                run_strictly(frame);
            }
            fn on_complete(&self) {
                self.1.store(true, Ordering::Release);
            }
            fn on_error(&self, _: euhedral_core::frames::Failure) {}
        }
        let (_guard, file) = temp_file("request", &content(64, 29));
        let recorder = Arc::new(Recorder::default());
        io.clone().add_downstream(recorder.clone());
        io.read(file.as_raw_fd(), 0, buf(8), then(5)).unwrap();
        let deadline = Instant::now() + Duration::from_secs(10);
        while !lock_test(&recorder.0).contains(&5) {
            assert!(Instant::now() < deadline);
            io.request(1);
        }
        let pushed = lock_test(&recorder.0).clone();
        let key_id = io.key_id();
        assert_eq!(
            pushed.iter().filter(|id| **id == key_id).count(),
            pushed.len() - 1,
            "the reap frame, as many times as it was pushed, and the one completion"
        );
        assert_eq!(pushed.iter().filter(|id| **id == 5).count(), 1);
        io.complete();
        assert!(recorder.1.load(Ordering::Acquire));
    }

    /// Entries queued while another thread holds `sq` are submitted by that thread or by a re-check,
    /// never stranded: no entry is left in `incoming` or the backlog once every pusher returned,
    /// with no later flush to rescue it. Each round, 4 threads queue 2 entries each on one ring
    /// whose enter is slow, so the holder is inside it when the others push, and the last pushes
    /// come together (a rescue by a later push would hide a stranded entry).
    #[test]
    #[allow(clippy::disallowed_types)] // The pushers start together.
    fn entries_queued_while_another_thread_holds_sq_are_never_stranded() {
        const ROUNDS: usize = 1000;
        const THREADS: usize = 4;
        const EACH: usize = 2;
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            for round in 0..ROUNDS {
                let ring = Arc::new(Ring::new(0, RING_ENTRIES).unwrap());
                let slow: Arc<Enter> = Arc::new(|submitter: &Submitter<'_>| {
                    // Long enough for the other threads to push meanwhile.
                    let until = Instant::now() + Duration::from_micros(30);
                    while Instant::now() < until {
                        std::hint::spin_loop();
                    }
                    submitter.submit()
                });
                let go = Arc::new(std::sync::Barrier::new(THREADS));
                let threads: Vec<_> = (0..THREADS)
                    .map(|t| {
                        let (ring, slow, go) = (ring.clone(), slow.clone(), go.clone());
                        std::thread::spawn(move || {
                            go.wait();
                            for i in 0..EACH {
                                let entry =
                                    opcode::Nop::new().build().user_data((t * EACH + i) as u64);
                                ring.offer(Item::One(entry));
                                ring.flush_waiting(&*slow);
                            }
                        })
                    })
                    .collect();
                for thread in threads {
                    thread.join().unwrap();
                }
                let queue = ring.sq.try_claim().expect("every pusher has returned");
                assert!(
                    ring.incoming.is_empty()
                        && queue.backlog.is_empty()
                        && !queue.unsubmitted
                        && ring.in_kernel.load(Ordering::Acquire) == THREADS * EACH,
                    "round {round}: {} in the kernel of {}, {} backlogged, {} still queued",
                    ring.in_kernel.load(Ordering::Acquire),
                    THREADS * EACH,
                    queue.backlog.len(),
                    ring.incoming.size_long()
                );
            }
            let _ = tx.send(());
        });
        rx.recv_timeout(Duration::from_secs(120))
            .expect("the rounds did not finish in time");
    }

    /// What an engine's polls found, until `count` operations ended (10 s at most).
    fn engine_polls(engine: &Uring, count: usize) -> Vec<Done> {
        let mut out = Vec::new();
        let deadline = Instant::now() + Duration::from_secs(10);
        while out.len() < count {
            assert!(Instant::now() < deadline, "the operations did not end");
            engine.poll(&mut || true, &mut |frame| {
                out.push(
                    frame
                        .downcast::<Done>()
                        .expect("a Done frame")
                        .into_inner()
                        .1,
                );
                true
            });
        }
        out
    }

    /// A cancel made after a poll reaped a piece and before the next piece went in must not be
    /// lost: both are offered in one order, under the lock the reaping holds, so the kernel gets
    /// the piece first and the cancel finds it. Driven by hand, the interleaving being the point.
    #[test]
    fn a_cancel_between_two_pieces_queues_behind_the_next_piece_and_ends_the_send() {
        let engine = Uring::with(
            Box::new(|submitter: &Submitter<'_>| submitter.submit()),
            4096,
        )
        .unwrap();
        let (ours, _theirs) = socket_pair(4096);
        let total = 8 * 4096;
        let id = engine
            .submit(
                Request::Send {
                    sock: crate::raw_sock(ours.as_raw_fd()),
                    piece: crate::DEFAULT_PIECE,
                },
                IoBuf {
                    bytes: vec![7; total],
                    filled: total,
                }
                .into(),
                Then::Io(then(1)),
                None,
                &Cell::new(false),
            )
            .unwrap();
        let ring = engine.ring().unwrap();
        // The first piece's completion, taken by hand: this is the poll that is about to reap it.
        let deadline = Instant::now() + Duration::from_secs(10);
        let (user_data, result) = loop {
            let next = {
                // SAFETY: the test is the only reader of the ring's completion queue.
                let mut cq = unsafe { ring.uring.completion_shared() };
                cq.next().map(|cqe| (cqe.user_data(), cqe.result()))
            };
            if let Some(found) = next {
                break found;
            }
            assert!(
                Instant::now() < deadline,
                "the first piece did not complete"
            );
        };
        ring.in_kernel.fetch_sub(1, Ordering::AcqRel);
        let first = usize::try_from(result).expect("the first piece moved bytes");
        assert!(first < total);
        // No room is left in the socket: the next piece waits for the peer, which never reads.
        let fill = [0_u8; 1];
        loop {
            // SAFETY: a non-blocking send of one byte from a live buffer on a socket we own.
            let sent = unsafe {
                libc::send(
                    ours.as_raw_fd(),
                    fill.as_ptr().cast(),
                    1,
                    libc::MSG_DONTWAIT,
                )
            };
            if sent < 0 {
                break;
            }
        }
        assert!(matches!(
            ring.reap_one(user_data, Arrival::Completion(result), engine.max_piece),
            Reaped::Again
        ));
        // The cancel arrives here: after the piece was queued, before the poll handed it over.
        engine.cancel(id);
        let done = engine_polls(&engine, 1).pop().unwrap().done.unwrap();
        let error = done.result.unwrap_err();
        assert_eq!(Cancelled::moved_of(&error), Some(first));
        assert_eq!(done.buf.bytes.len(), total);
        assert_eq!(ring.in_kernel.load(Ordering::Acquire), 0);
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
        // The handshake ran non-blocking: the engine asked `epoll_wait(2)` about the socket.
        assert!(
            counts(&io).0 >= 1,
            "the connect went through the readiness call"
        );
    }

    fn fd_flags(fd: RawFd) -> i32 {
        // SAFETY: a plain `fcntl` of a descriptor the test owns.
        unsafe { libc::fcntl(fd, libc::F_GETFL) }
    }

    /// The positional engine of an `AsyncIo` opened on it.
    fn positional_of(io: &AsyncIo) -> &crate::positional::Positional {
        match &io.engine {
            Platform::Positional(engine) => engine,
            Platform::Uring(_) => unreachable!("opened on the positional engine"),
        }
    }

    fn counts(io: &AsyncIo) -> (usize, usize) {
        let engine = positional_of(io);
        (
            engine.readiness_calls.load(Ordering::Relaxed),
            engine.attempts.load(Ordering::Relaxed),
        )
    }

    /// Operations that wait for a descriptor cost one readiness call between them, and no attempt of their own.
    #[test]
    fn idle_receives_cost_one_readiness_call_per_reap_and_no_attempts() {
        let io = positional();
        let pairs: Vec<_> = (0..50).map(|_| socket_pair(4096)).collect();
        for (n, (ours, _theirs)) in pairs.iter().enumerate() {
            io.recv(ours.as_raw_fd(), buf(64), then(n as u64)).unwrap();
        }
        assert_eq!(io.reap(), 0);
        assert_eq!(counts(&io), (1, 0), "one call, no receive attempted");
        assert_eq!(io.reap(), 0);
        assert_eq!(counts(&io), (2, 0));
        // A file read beside them is attempted (it needs no readiness) and the idle ones still are not.
        let data = content(100, 9);
        let (_guard, file) = temp_file("beside", &data);
        io.read(file.as_raw_fd(), 0, buf(100), then(1000)).unwrap();
        assert_eq!(io.reap(), 1);
        assert_eq!(counts(&io), (3, 1));
        // One of them becomes ready: only it is attempted.
        let (_, theirs) = &pairs[7];
        (&*theirs).write_all(b"x").unwrap();
        assert_eq!(io.reap(), 1);
        assert_eq!(counts(&io), (4, 2));
    }

    /// The attempts of a reap are bounded however many operations are ready.
    #[test]
    fn a_reap_makes_at_most_the_attempt_budget() {
        let io = positional();
        let (ours, mut theirs) = socket_pair(4096);
        theirs.write_all(&[1; 200]).unwrap();
        for n in 0..100 {
            io.recv(ours.as_raw_fd(), buf(1), then(n)).unwrap();
        }
        io.reap();
        assert_eq!(counts(&io).1, 64);
    }

    /// Two operations on one descriptor are one entry of the readiness call, and both are told.
    #[test]
    fn a_receive_and_a_send_on_one_descriptor_share_one_readiness_entry() {
        let io = positional();
        let (ours, mut theirs) = socket_pair(4096);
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
        theirs.write_all(b"hi").unwrap();
        let engine = positional_of(&io);
        let done = poll(&io, 2);
        assert_eq!(done.len(), 2);
        assert!(
            done.iter()
                .all(|(_, d)| d.done.as_ref().unwrap().result.is_ok())
        );
        assert_eq!(
            engine.entries.load(Ordering::Relaxed),
            1,
            "one epoll registration for the two operations"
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
        assert_eq!(engine.attempts.load(Ordering::Relaxed), 0);

        // Repeated idle reaps examine zero entries regardless of N.
        for call in 2..=4 {
            assert_eq!(io.reap(), 0);
            assert_eq!(engine.readiness_calls.load(Ordering::Relaxed), call);
            assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 0);
            assert_eq!(engine.attempts.load(Ordering::Relaxed), 0);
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
        assert_eq!(engine.attempts.load(Ordering::Relaxed), 3);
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
        let io = positional();
        let engine = positional_of(&io);
        let (ours, mut theirs) = socket_pair(4096);

        // 1. Completing write keeps read armed and drops EPOLLOUT interest.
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
        engine.advance_clock(Duration::from_secs(15));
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
        let io = positional();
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
        engine.advance_clock(Duration::from_secs(15));
        assert_eq!(io.reap(), 2);
        assert_eq!(engine.registered_fds.load(Ordering::Relaxed), 50);
        assert_eq!(engine.readiness_entries_examined.load(Ordering::Relaxed), 0);
        let mut expired = pull_all(&io);
        expired.sort_by_key(|(tag, _)| *tag);
        let tags: Vec<u64> = expired.iter().map(|(tag, _)| *tag).collect();
        assert_eq!(tags, vec![11, 37]);
        assert!(
            expired.iter().all(|(_, d)| LimitPassed::is(
                d.done.as_ref().unwrap().result.as_ref().unwrap_err()
            ))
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

    /// Trailing ready descriptors are not starved when earlier ready descriptors exhaust
    /// `attempts_per_poll` mid-batch, across default options, small budgets, and 128 ready fds.
    #[test]
    fn trailing_ready_recv_completes_before_multi_piece_sends_exhausting_attempt_budget() {
        // 1. Default options (`attempts_per_poll = 64`, `pieces_per_turn = 4`): two ready recvs
        //    bracketing 20 ready multi-piece sends so whichever end is last in `epoll_wait` sits
        //    behind the 16 sends that exhaust the 64-attempt budget on Visit 1.
        let io = positional_with(AsyncIoOptions {
            send_piece: 1024,
            ..AsyncIoOptions::default()
        });
        let engine = positional_of(&io);
        let (recv_a_ours, mut recv_a_theirs) = socket_pair(4096);
        recv_a_theirs.write_all(b"head").unwrap();
        let recv_a_tag = 10_000;
        io.recv(recv_a_ours.as_raw_fd(), buf(16), then(recv_a_tag))
            .unwrap();

        let send_pairs: Vec<_> = (0..20).map(|_| socket_pair(65536)).collect();
        for (idx, (ours, _theirs)) in send_pairs.iter().enumerate() {
            io.send(
                ours.as_raw_fd(),
                IoBuf {
                    filled: 20 * 1024,
                    bytes: vec![0xAA; 20 * 1024],
                },
                then(idx as u64),
            )
            .unwrap();
        }

        let (recv_b_ours, mut recv_b_theirs) = socket_pair(4096);
        recv_b_theirs.write_all(b"tail").unwrap();
        let recv_b_tag = 10_001;
        io.recv(recv_b_ours.as_raw_fd(), buf(16), then(recv_b_tag))
            .unwrap();

        // Visit 1: budget (64) exhausts after the first recv + 15.75 sends; the trailing recv
        // remains buffered in `epoll.events`.
        assert_eq!(io.reap(), 1);
        assert_eq!(engine.readiness_calls.load(Ordering::Relaxed), 1);
        assert_eq!(engine.attempts.load(Ordering::Relaxed), 64);

        // Visit 2: drains buffered trailing events without another epoll_wait; the second recv
        // completes before any of the 20 multi-piece sends finish.
        assert_eq!(io.reap(), 1);
        assert_eq!(
            engine.readiness_calls.load(Ordering::Relaxed),
            1,
            "draining buffered batch avoids redundant epoll_wait"
        );
        let mut done = pull_all(&io);
        done.sort_by_key(|(tag, _)| *tag);
        assert_eq!(done.len(), 2);
        assert_eq!(done[0].0, recv_a_tag);
        assert_eq!(&done[0].1.done.as_ref().unwrap().buf.bytes[..4], b"head");
        assert_eq!(done[1].0, recv_b_tag);
        assert_eq!(&done[1].1.done.as_ref().unwrap().buf.bytes[..4], b"tail");
        assert_eq!(io.pending(), 20, "all 20 multi-piece sends still in flight");

        // 2. Small `attempts_per_poll = 4` with 10 ready fds: all 10 finish across 3 visits
        //    from the single buffered epoll_wait batch.
        let io = positional_with(AsyncIoOptions {
            attempts_per_poll: 4,
            pieces_per_turn: 1,
            ..AsyncIoOptions::default()
        });
        let engine = positional_of(&io);
        let pairs: Vec<_> = (0..10).map(|_| socket_pair(4096)).collect();
        for (idx, (ours, theirs)) in pairs.iter().enumerate() {
            (&*theirs).write_all(&[idx as u8]).unwrap();
            io.recv(ours.as_raw_fd(), buf(4), then(idx as u64)).unwrap();
        }
        assert_eq!(io.reap(), 4);
        assert_eq!(io.reap(), 4);
        assert_eq!(io.reap(), 2);
        assert_eq!(engine.readiness_calls.load(Ordering::Relaxed), 1);
        let mut done = pull_all(&io);
        done.sort_by_key(|(tag, _)| *tag);
        let tags: Vec<u64> = done.iter().map(|(tag, _)| *tag).collect();
        assert_eq!(tags, (0..10).collect::<Vec<u64>>());

        // 3. 128 ready fds with default options (`epoll_batch = 64`): two ready recvs bracketing
        //    126 ready multi-piece sends. Both recvs must finish across the two 64-event batches
        //    before any send finishes.
        let io = positional_with(AsyncIoOptions {
            send_piece: 1024,
            ..AsyncIoOptions::default()
        });
        let (first_ours, mut first_theirs) = socket_pair(4096);
        first_theirs.write_all(b"lead").unwrap();
        let lead_tag = 20_000;
        io.recv(first_ours.as_raw_fd(), buf(16), then(lead_tag))
            .unwrap();

        let send_pairs: Vec<_> = (0..126).map(|_| socket_pair(65536)).collect();
        for (idx, (ours, _theirs)) in send_pairs.iter().enumerate() {
            io.send(
                ours.as_raw_fd(),
                IoBuf {
                    filled: 24 * 1024,
                    bytes: vec![0xBB; 24 * 1024],
                },
                then(idx as u64),
            )
            .unwrap();
        }

        let (last_ours, mut last_theirs) = socket_pair(4096);
        last_theirs.write_all(b"tail").unwrap();
        let tail_tag = 20_001;
        io.recv(last_ours.as_raw_fd(), buf(16), then(tail_tag))
            .unwrap();

        let mut completed = Vec::new();
        for _ in 0..8 {
            if io.reap() > 0 {
                completed.extend(pull_all(&io));
            }
            if completed.len() == 2 {
                break;
            }
        }
        completed.sort_by_key(|(tag, _)| *tag);
        assert_eq!(
            completed.len(),
            2,
            "both recvs must complete across buffered 64-event halves before any send finishes"
        );
        assert_eq!(completed[0].0, lead_tag);
        assert_eq!(
            &completed[0].1.done.as_ref().unwrap().buf.bytes[..4],
            b"lead"
        );
        assert_eq!(completed[1].0, tail_tag);
        assert_eq!(
            &completed[1].1.done.as_ref().unwrap().buf.bytes[..4],
            b"tail"
        );
        assert_eq!(io.pending(), 126);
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
        let (_, attempts) = counts(&io);
        assert!(queued > 0 && (queued as usize) < total);
        // The first attempt is the positional write that finds the pipe is a stream; each later one wrote one piece.
        assert_eq!(attempts, 1 + queued as usize / libc::PIPE_BUF);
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

    fn open_request(path: &std::path::Path, write: bool) -> Request {
        Request::Open {
            path: path.to_owned(),
            spec: crate::OpenSpec {
                read: !write,
                write,
                create: Create::Never,
                unix_mode: 0o644,
            },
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

    /// The frames an engine's poll found.
    #[allow(clippy::vec_box)] // the frames come out of the engine boxed
    fn engine_found(engine: &dyn Engine) -> Vec<Box<Done>> {
        let mut found = Vec::new();
        engine.poll(&mut || true, &mut |frame| {
            found.push(Box::new(
                frame
                    .downcast::<Done>()
                    .expect("a Done frame")
                    .into_inner()
                    .1,
            ));
            true
        });
        found
    }

    /// Opening a FIFO never holds the reaping worker; a write open with no reader waits in the line and a cancel
    /// reaches it. The descriptor comes back blocking, as from io_uring.
    #[test]
    fn a_fifo_open_never_holds_the_reap_and_a_cancel_ends_the_open_that_has_no_reader() {
        let (guard, _path) = fifo_path("fifo");
        let engine = crate::positional::Positional::with_piece(MAX_PIECE);
        engine
            .submit(
                open_request(&guard.0, false),
                IoBuf::default().into(),
                open_then(1),
                None,
                &Cell::new(false),
            )
            .unwrap();
        let mut found = engine_found(&engine);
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
            .submit(
                open_request(&guard.0, true),
                IoBuf::default().into(),
                open_then(2),
                None,
                &Cell::new(false),
            )
            .unwrap();
        assert!(engine_found(&engine).is_empty());
        assert!(engine_found(&engine).is_empty());
        engine.cancel(id);
        let error = engine_found(&engine)
            .pop()
            .unwrap()
            .done
            .unwrap()
            .result
            .unwrap_err();
        assert!(Cancelled::is(&error), "{error}");
    }

    fn attempts_of(engine: &crate::positional::Positional) -> usize {
        engine.attempts.load(Ordering::Relaxed)
    }

    /// A write open of a FIFO with no reader is not attempted at every visit, and still opens once a reader is
    /// there.
    #[test]
    fn a_fifo_open_with_no_reader_backs_off() {
        let (guard, _path) = fifo_path("fifo-backoff");
        let engine = crate::positional::Positional::with_piece(MAX_PIECE);
        engine
            .submit(
                open_request(&guard.0, true),
                IoBuf::default().into(),
                open_then(1),
                None,
                &Cell::new(false),
            )
            .unwrap();
        for _ in 0..100 {
            assert!(engine_found(&engine).is_empty());
        }
        let tried = attempts_of(&engine);
        assert!(
            (1..=10).contains(&tried),
            "{tried} attempts in 100 visits of an open that has no reader"
        );
        let reader = {
            use std::os::unix::fs::OpenOptionsExt;
            std::fs::OpenOptions::new()
                .read(true)
                .custom_flags(libc::O_NONBLOCK)
                .open(&guard.0)
                .unwrap()
        };
        // The wait is bounded: the open is attempted again within the longest gap.
        let mut found = Vec::new();
        for _ in 0..=64 {
            found = engine_found(&engine);
            if !found.is_empty() {
                break;
            }
        }
        let write_end = found.pop().expect("the open ended").done.unwrap().result;
        // SAFETY: the engine opened this descriptor for us.
        unsafe { libc::close(write_end.unwrap() as RawFd) };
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
        let engine = crate::positional::Positional::with_piece(MAX_PIECE);
        engine
            .submit(
                open_request(&guard.0, true),
                IoBuf::default().into(),
                open_then(1),
                None,
                &Cell::new(false),
            )
            .unwrap();
        for _ in 0..20 {
            assert!(
                engine_found(&engine).is_empty(),
                "the open waits while the lease is held"
            );
        }
        assert!(attempts_of(&engine) >= 1);
        // SAFETY: as above.
        let released = unsafe { libc::fcntl(holder.as_raw_fd(), libc::F_SETLEASE, libc::F_UNLCK) };
        assert_eq!(released, 0);
        let mut found = Vec::new();
        for _ in 0..=64 {
            found = engine_found(&engine);
            if !found.is_empty() {
                break;
            }
        }
        let opened = found.pop().expect("the open ended").done.unwrap().result;
        // SAFETY: the engine opened this descriptor for us.
        unsafe { libc::close(opened.unwrap() as RawFd) };
    }

    /// A read that is the only operation due takes the visit's whole budget; two share it a few pieces at a time.
    #[test]
    fn a_lone_long_read_moves_more_than_a_turn_in_one_reap_and_two_share() {
        let pieces = 12;
        let data = content(pieces * crate::DEFAULT_PIECE, 5);
        let (_guard, file) = temp_file("long-read", &data);
        let io = positional();
        io.read(file.as_raw_fd(), 0, buf(data.len()), then(1))
            .unwrap();
        assert_eq!(io.reap(), 1, "one visit moved all the pieces");
        assert_eq!(counts(&io).1, pieces);

        let io = positional();
        io.read(file.as_raw_fd(), 0, buf(data.len()), then(1))
            .unwrap();
        io.read(file.as_raw_fd(), 0, buf(data.len()), then(2))
            .unwrap();
        assert_eq!(io.reap(), 0, "neither ran away with the visit");
        assert_eq!(counts(&io).1, 8, "four pieces each");
        assert_eq!(io.reap(), 0);
        assert_eq!(io.reap(), 2);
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
        assert_eq!(counts(&io).1, 4, "four pieces of a quarter each");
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
        assert_eq!(counts(&io).1, 1, "one piece for all of it");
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
        assert_eq!(counts(&io).1, 2, "two pieces of a half each");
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
        assert_eq!(counts(&io).1, 4, "four pieces of a thousand bytes");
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
        assert_eq!(counts(&io).1, 5, "five pieces of 4096 bytes");
        assert_eq!(std::fs::read(&guard.0).unwrap(), data);
    }

    /// A lone read stops at the options' attempts for a visit, and the next visit goes on.
    #[test]
    fn a_visit_makes_at_most_the_attempts_per_poll_of_the_options() {
        let io = positional_with(AsyncIoOptions {
            read_piece: 4096,
            attempts_per_poll: 3,
            ..AsyncIoOptions::default()
        });
        let data = content(8 * 4096, 14);
        let (_guard, file) = temp_file("attempts", &data);
        io.read(file.as_raw_fd(), 0, buf(data.len()), then(1))
            .unwrap();
        assert_eq!(io.reap(), 0);
        assert_eq!(counts(&io).1, 3, "three attempts in the first visit");
        let done = poll(&io, 1).pop().unwrap().1.done.unwrap();
        assert!(done.buf.bytes == data, "the later visits finish it");
    }

    /// Several due reads together stop at the options' attempts for a visit.
    #[test]
    fn the_attempts_per_poll_bound_a_visit_of_several_operations() {
        let io = positional_with(AsyncIoOptions {
            read_piece: 4096,
            attempts_per_poll: 3,
            ..AsyncIoOptions::default()
        });
        let data = content(8 * 4096, 18);
        let (_guard, file) = temp_file("attempts-many", &data);
        for tag in [1, 2] {
            io.read(file.as_raw_fd(), 0, buf(data.len()), then(tag))
                .unwrap();
        }
        assert_eq!(io.reap(), 0);
        assert_eq!(counts(&io).1, 3, "three attempts between both");
    }

    /// A short read due beside a long one ends first, for any pair of attempts and pieces per turn.
    #[test]
    fn a_short_read_ends_before_a_long_one_for_any_attempts_and_turns() {
        for (attempts_per_poll, pieces_per_turn) in [(1, 4), (3, 4), (4, 1), (64, 4)] {
            let io = positional_with(AsyncIoOptions {
                read_piece: 4096,
                attempts_per_poll,
                pieces_per_turn,
                ..AsyncIoOptions::default()
            });
            let data = content(8 * 4096, 19);
            let (_guard, file) = temp_file("order", &data);
            io.read(file.as_raw_fd(), 0, buf(data.len()), then(1))
                .unwrap();
            io.read(file.as_raw_fd(), 0, buf(4096), then(2)).unwrap();
            let first = poll(&io, 1)[0].0;
            assert_eq!(
                first, 2,
                "the short read ends first at {attempts_per_poll} attempts, {pieces_per_turn} pieces"
            );
        }
    }

    /// Two reads due share a visit by the options' pieces per turn.
    #[test]
    fn two_due_reads_take_turns_of_the_pieces_per_turn_of_the_options() {
        let io = positional_with(AsyncIoOptions {
            read_piece: 4096,
            pieces_per_turn: 2,
            ..AsyncIoOptions::default()
        });
        let data = content(8 * 4096, 15);
        let (_guard, file) = temp_file("turns", &data);
        for tag in [1, 2] {
            io.read(file.as_raw_fd(), 0, buf(data.len()), then(tag))
                .unwrap();
        }
        assert_eq!(io.reap(), 0);
        assert_eq!(counts(&io).1, 4, "two pieces each");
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

    /// A cancelled operation due in the same visit is a rival: the live read moves four pieces, not all the budget.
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
        assert_eq!(
            io.reap(),
            1,
            "the read did not take the whole visit: only the cancelled operation ended"
        );
        assert_eq!(counts(&io).1, 5, "four pieces and the cancelled attempt");
        let ended = poll(&io, 2);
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
        ring.offer(Item::One(opcode::Nop::new().build().user_data(0x5757)));
        ring.flush_waiting(&*uring.enter);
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
        assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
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
        assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
        // Dropping the returned continuation runs `Bomb`'s destructor outside the engine.
        let dropped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
            drop(refused);
        }));
        assert!(dropped.is_err(), "the drop of the continuation panicked");
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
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
        assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
    }

    /// A panic under the completion-queue lock (a consumer's, in the test-only direct reap) does not stop the ring
    /// from being reaped: the next reap takes the poisoned lock.
    #[test]
    fn a_panic_under_the_completion_lock_does_not_stop_the_ring_from_being_reaped() {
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
                io.front.reap(
                    &io.engine,
                    &mut |_| panic!("the consumer failed"),
                    &mut |_| false,
                    8,
                )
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
        assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
        // Dropping the returned continuation submits the inner read with clean counts.
        drop(refused);
        assert_eq!(io.pending(), 1);
        assert_eq!(io.unreaped.load(Ordering::Acquire), 1);
        let out = poll(&io, 1);
        assert_eq!(out[0].0, 1);
        assert_eq!(io.pending(), 0);
        assert_eq!(io.unreaped.load(Ordering::Acquire), 0);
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
        ring.offer(Item::One(opcode::Nop::new().build().user_data(0x5757)));
        ring.flush_waiting(&*uring.enter);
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

    /// Ring-table slot reservation never overshoots `MAX_RINGS`, never wastes a slot when
    /// `io_uring_setup` fails, and `poll` cleanly skips any slot reserved but not yet initialized.
    #[test]
    fn ring_table_never_overshoots_max_rings_and_skips_uninitialized_slots() {
        // 1. A failed `io_uring_setup` (entries = 0 -> EINVAL) must not increment `ring_count`.
        let failing_uring = Uring {
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            rings: (0..MAX_RINGS).map(|_| OnceLock::new()).collect(),
            ring_count: AtomicUsize::new(0),
            enter: Box::new(|submitter: &Submitter<'_>| submitter.submit()),
            ring_entries: 0,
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

        // 2. `poll` skips reserved slots whose `OnceLock` is not yet published.
        let engine = Uring::with(
            Box::new(|submitter: &Submitter<'_>| submitter.submit()),
            MAX_PIECE,
        )
        .unwrap();
        engine.ring_count.store(MAX_RINGS - 1, Ordering::Release);
        engine.poll(&mut || true, &mut |_| true);

        // 3. Eight threads racing for the single remaining slot at `MAX_RINGS - 1`:
        // exactly one wins, the other seven are refused, and `ring_count` stays at `MAX_RINGS`.
        const RACERS: usize = 8;
        let ready = AtomicUsize::new(0);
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
        let mut cancel_rx = cancel_q.consumer();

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
                                .recv_with(
                                    silent_fd,
                                    buf(32),
                                    OpOptions::default(),
                                    then(cancel_tag),
                                )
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
        assert_eq!(ring_count, READ_THREADS + SOCK_THREADS);
        // Drain any trailing `IGNORED` CQEs (from `AsyncCancel` or `LinkTimeout` entries whose
        // target operation completed first) and verify no extra operation frames are ever emitted.
        for slot in &uring.rings[..ring_count] {
            let ring = slot.get().expect("initialized ring");
            while ring.in_kernel.load(Ordering::Acquire) > 0 {
                assert!(
                    Instant::now() < deadline,
                    "trailing kernel entry never completed: in_kernel={}",
                    ring.in_kernel.load(Ordering::Acquire)
                );
                uring.poll(&mut || true, &mut |_| {
                    panic!("unexpected extra frame while draining trailing IGNORED completions")
                });
            }
        }
    }

    /// When a producer has reserved a slot in `incoming` and paused before publishing it (so
    /// `incoming.is_empty()` is `false` while `drain_incoming` stops at the unpublished slot and
    /// drains nothing), `flush_waiting` must exit after clearing `needs_flush` instead of
    /// spinning on `incoming.is_empty()`. Once the paused producer publishes and signals
    /// `needs_flush`, both its slot and any slot published behind it drain cleanly.
    #[test]
    fn flush_waiting_exits_without_spinning_when_incoming_has_unpublished_slot() {
        let ring = Ring::new(0, RING_ENTRIES).unwrap();
        let enter: &Enter = &|submitter: &Submitter<'_>| submitter.submit();

        // Simulate producer B reserving slot 1 (paused before publishing: `incoming` is non-empty,
        // `needs_flush` not yet set by B) and producer A reserving + publishing slot 2 and setting
        // `needs_flush = true`.
        assert!(
            ring.incoming
                .offer(Item::One(opcode::Nop::new().build().user_data(1)))
                .is_ok(),
            "unbounded queue"
        );
        ring.offer(Item::One(opcode::Nop::new().build().user_data(2)));
        assert!(!ring.incoming.is_empty());
        assert!(ring.needs_flush.load(Ordering::Acquire));

        // While slot 1 is unpublished, `drain_all` stops at slot 1 without advancing `head`,
        // leaving `incoming.is_empty() == false`. `flush_waiting` must clear `needs_flush` and
        // exit after a single pass rather than spinning.
        let mut drain_calls = 0usize;
        ring.flush_waiting_with(enter, |_queue| {
            drain_calls += 1;
            assert!(
                drain_calls <= 1,
                "flush_waiting spun when incoming had an unpublished reserved slot"
            );
        });
        assert_eq!(drain_calls, 1);
        assert!(!ring.needs_flush.load(Ordering::Acquire));
        assert!(
            !ring.incoming.is_empty(),
            "simulated unpublished slots remain until producer B resumes"
        );

        // Producer B resumes, finishes publishing slot 1, sets `needs_flush`, and flushes: both
        // slot 1 and slot 2 drain and reach the kernel.
        ring.request_flush(enter);
        let queue = ring.sq.try_claim().expect("sq free after flush");
        assert!(ring.incoming.is_empty());
        assert!(queue.backlog.is_empty());
        assert!(!queue.unsubmitted);
        assert!(!ring.needs_flush.load(Ordering::Acquire));
        assert_eq!(ring.in_kernel.load(Ordering::Acquire), 2);
    }

    /// Deterministically proves the Dekker handoff between `Ring::offer` (`needs_flush`) and
    /// `Ring::flush_waiting`: a thread that offers while another thread holds `sq` returns
    /// immediately without waiting, and the `sq` holder drains and submits the offered item on its
    /// post-release re-check.
    #[test]
    fn flush_waiting_handoff_drains_item_offered_while_sq_is_claimed() {
        struct Gate {
            in_enter: AtomicBool,
            release_enter: AtomicBool,
            abort: AtomicBool,
            enter_calls: AtomicUsize,
            noop_calls: AtomicUsize,
            deadline: Instant,
        }
        struct AbortOnDrop<'a>(&'a AtomicBool);
        impl Drop for AbortOnDrop<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Release);
            }
        }

        let ring = Ring::new(0, RING_ENTRIES).unwrap();
        let gate = Arc::new(Gate {
            in_enter: AtomicBool::new(false),
            release_enter: AtomicBool::new(false),
            abort: AtomicBool::new(false),
            enter_calls: AtomicUsize::new(0),
            noop_calls: AtomicUsize::new(0),
            deadline: Instant::now() + Duration::from_secs(10),
        });

        let gate_for_enter = gate.clone();
        let gated_enter: Box<Enter> = Box::new(move |submitter: &Submitter<'_>| {
            let call = gate_for_enter.enter_calls.fetch_add(1, Ordering::AcqRel);
            if call == 0 {
                gate_for_enter.in_enter.store(true, Ordering::Release);
                while !gate_for_enter.release_enter.load(Ordering::Acquire) {
                    assert!(
                        !gate_for_enter.abort.load(Ordering::Acquire),
                        "peer thread aborted"
                    );
                    assert!(
                        Instant::now() < gate_for_enter.deadline,
                        "peer did not finish offering while sq was held"
                    );
                    std::thread::yield_now();
                }
            }
            submitter.submit()
        });
        let gate_for_noop = gate.clone();
        let noop_enter: Box<Enter> = Box::new(move |submitter: &Submitter<'_>| {
            gate_for_noop.noop_calls.fetch_add(1, Ordering::AcqRel);
            submitter.submit()
        });

        std::thread::scope(|scope| {
            let holder = scope.spawn(|| {
                let mut guard = Some(AbortOnDrop(&gate.abort));
                ring.offer(Item::One(opcode::Nop::new().build().user_data(1)));
                ring.flush_waiting(&*gated_enter);
                if let Some(g) = guard.take() {
                    std::mem::forget(g);
                }
            });

            let contender = scope.spawn(|| {
                let mut guard = Some(AbortOnDrop(&gate.abort));
                while !gate.in_enter.load(Ordering::Acquire) {
                    assert!(!gate.abort.load(Ordering::Acquire), "holder thread aborted");
                    assert!(Instant::now() < gate.deadline, "holder never entered sq");
                    std::thread::yield_now();
                }
                ring.offer(Item::One(opcode::Nop::new().build().user_data(2)));
                // Must return immediately while `holder` still owns `sq`.
                ring.flush_waiting(&*noop_enter);
                // Releasing `holder` only after `flush_waiting` returned proves non-blocking
                // contention handling.
                gate.release_enter.store(true, Ordering::Release);
                if let Some(g) = guard.take() {
                    std::mem::forget(g);
                }
            });

            holder.join().unwrap();
            contender.join().unwrap();
        });

        assert_eq!(gate.noop_calls.load(Ordering::Acquire), 0);
        assert_eq!(gate.enter_calls.load(Ordering::Acquire), 2);
        let queue = ring.sq.try_claim().expect("sq free");
        assert!(ring.incoming.is_empty());
        assert!(queue.backlog.is_empty());
        assert!(!queue.unsubmitted);
        assert!(!ring.needs_flush.load(Ordering::Acquire));
        assert_eq!(ring.in_kernel.load(Ordering::Acquire), 2);
    }

    /// Deterministically proves that freeing `in_kernel` room and calling `request_flush` while
    /// another thread holds `sq` causes the `sq` holder to loop after releasing and immediately
    /// push the waiting backlog entry into the kernel.
    #[test]
    fn request_flush_after_freeing_in_kernel_hands_off_backlog_to_sq_holder() {
        struct Gate {
            in_enter: AtomicBool,
            release_enter: AtomicBool,
            abort: AtomicBool,
            enter_calls: AtomicUsize,
            noop_calls: AtomicUsize,
            deadline: Instant,
        }
        struct AbortOnDrop<'a>(&'a AtomicBool);
        impl Drop for AbortOnDrop<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Release);
            }
        }

        let ring = Ring::new(0, 4).unwrap();
        let op_limit = ring.capacity - ring.reserve;
        assert!(op_limit >= 2);
        let direct_enter: &Enter = &|submitter: &Submitter<'_>| submitter.submit();

        // Fill `in_kernel` to `op_limit` (SQ holds 4 entries per submit while CQ holds 8), then
        // leave one operation waiting in `backlog`.
        for i in 0..op_limit {
            ring.offer(Item::One(opcode::Nop::new().build().user_data(i as u64)));
        }
        while ring.in_kernel.load(Ordering::Acquire) < op_limit {
            ring.flush_waiting(direct_enter);
        }
        assert_eq!(ring.in_kernel.load(Ordering::Acquire), op_limit);

        ring.offer(Item::One(
            opcode::Nop::new().build().user_data(op_limit as u64),
        ));
        ring.flush_waiting(direct_enter);
        {
            let queue = ring.sq.try_claim().expect("sq free");
            assert_eq!(queue.backlog.len(), 1);
            assert_eq!(ring.in_kernel.load(Ordering::Acquire), op_limit);
        }

        // Thread 1 claims `sq` via a cancel flush (which enters the kernel while `op_limit` ops
        // are still in kernel, leaving the backlogged op untouched) and pauses inside `enter`.
        // Thread 2 simulates a CQE freeing one `in_kernel` slot, calls `request_flush` (returns
        // immediately), and unblocks Thread 1, which loops and submits the backlogged op.
        let gate = Arc::new(Gate {
            in_enter: AtomicBool::new(false),
            release_enter: AtomicBool::new(false),
            abort: AtomicBool::new(false),
            enter_calls: AtomicUsize::new(0),
            noop_calls: AtomicUsize::new(0),
            deadline: Instant::now() + Duration::from_secs(10),
        });

        let gate_for_enter = gate.clone();
        let gated_enter: Box<Enter> = Box::new(move |submitter: &Submitter<'_>| {
            let call = gate_for_enter.enter_calls.fetch_add(1, Ordering::AcqRel);
            if call == 0 {
                gate_for_enter.in_enter.store(true, Ordering::Release);
                while !gate_for_enter.release_enter.load(Ordering::Acquire) {
                    assert!(
                        !gate_for_enter.abort.load(Ordering::Acquire),
                        "poller thread aborted"
                    );
                    assert!(
                        Instant::now() < gate_for_enter.deadline,
                        "poller never freed kernel room"
                    );
                    std::thread::yield_now();
                }
            }
            submitter.submit()
        });
        let gate_for_noop = gate.clone();
        let noop_enter: Box<Enter> = Box::new(move |submitter: &Submitter<'_>| {
            gate_for_noop.noop_calls.fetch_add(1, Ordering::AcqRel);
            submitter.submit()
        });

        std::thread::scope(|scope| {
            let holder = scope.spawn(|| {
                let mut guard = Some(AbortOnDrop(&gate.abort));
                // Offer an async cancel for an unrelated user_data; it uses the CQ reserve so
                // `flush` calls `gated_enter` while the backlogged op still cannot enter.
                ring.offer(Item::Cancel(u64::MAX - 1));
                ring.flush_waiting(&*gated_enter);
                if let Some(g) = guard.take() {
                    std::mem::forget(g);
                }
            });

            let poller = scope.spawn(|| {
                let mut guard = Some(AbortOnDrop(&gate.abort));
                while !gate.in_enter.load(Ordering::Acquire) {
                    assert!(!gate.abort.load(Ordering::Acquire), "holder thread aborted");
                    assert!(Instant::now() < gate.deadline, "holder never entered sq");
                    std::thread::yield_now();
                }
                // Free two slots (one for the reaped op and one for the cancel) so `op_limit` has
                // room for the waiting backlog operation.
                ring.in_kernel.fetch_sub(2, Ordering::AcqRel);
                ring.request_flush(&*noop_enter);
                gate.release_enter.store(true, Ordering::Release);
                if let Some(g) = guard.take() {
                    std::mem::forget(g);
                }
            });

            holder.join().unwrap();
            poller.join().unwrap();
        });

        assert_eq!(gate.noop_calls.load(Ordering::Acquire), 0);
        assert_eq!(gate.enter_calls.load(Ordering::Acquire), 2);
        let queue = ring.sq.try_claim().expect("sq free");
        assert!(queue.backlog.is_empty());
        assert!(!queue.unsubmitted);
        assert!(!ring.needs_flush.load(Ordering::Acquire));
        assert_eq!(ring.in_kernel.load(Ordering::Acquire), op_limit);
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

    #[test]
    fn parent_dir_for_resolves_nested_bare_relative_and_root_paths() {
        assert_eq!(parent_dir_for(Path::new("/a/b/c")), Path::new("/a/b"));
        assert_eq!(parent_dir_for(Path::new("/a")), Path::new("/"));
        assert_eq!(parent_dir_for(Path::new("dir/file.bin")), Path::new("dir"));
        assert_eq!(parent_dir_for(Path::new("target.bin")), Path::new("."));
        assert_eq!(parent_dir_for(Path::new("./target.bin")), Path::new("."));
        assert_eq!(parent_dir_for(Path::new("/")), Path::new("/"));
        assert_eq!(parent_dir_for(Path::new("")), Path::new("/"));
    }

    #[test]
    fn rename_durable_state_machine_handles_eintr_and_preserves_fsync_error() {
        // 1. Rename failure concludes immediately without advancing to OpenParent.
        let mut phase = DurableRenamePhase::Rename;
        assert!(step_durable_rename(&mut phase, -libc::EINTR).is_none());
        assert!(matches!(phase, DurableRenamePhase::Rename));
        let err = step_durable_rename(&mut phase, -libc::ENOENT)
            .expect("rename error ends op")
            .unwrap_err();
        assert_eq!(err.raw_os_error(), Some(libc::ENOENT));
        assert!(matches!(phase, DurableRenamePhase::Rename));

        // 2. OpenParent error after Rename succeeds concludes without advancing to FsyncParent.
        let mut phase = DurableRenamePhase::Rename;
        assert!(step_durable_rename(&mut phase, 0).is_none());
        assert!(matches!(phase, DurableRenamePhase::OpenParent));
        assert!(step_durable_rename(&mut phase, -libc::EINTR).is_none());
        assert!(matches!(phase, DurableRenamePhase::OpenParent));
        let err = step_durable_rename(&mut phase, -libc::EACCES)
            .expect("open error ends op")
            .unwrap_err();
        assert_eq!(err.raw_os_error(), Some(libc::EACCES));

        // 3. Fsync failure still transitions to CloseParent and preserves the Fsync error even if
        //    Close also fails.
        let mut phase = DurableRenamePhase::FsyncParent { parent_fd: 17 };
        assert!(step_durable_rename(&mut phase, -libc::EINTR).is_none());
        assert!(matches!(
            phase,
            DurableRenamePhase::FsyncParent { parent_fd: 17 }
        ));
        assert!(step_durable_rename(&mut phase, -libc::EIO).is_none());
        assert!(matches!(
            phase,
            DurableRenamePhase::CloseParent { parent_fd: 17, .. }
        ));
        let err = step_durable_rename(&mut phase, -libc::EBADF)
            .expect("close ends op")
            .unwrap_err();
        assert_eq!(err.raw_os_error(), Some(libc::EIO));

        // 4. EINTR on Close is never retried and completes cleanly when Fsync succeeded.
        let mut phase = DurableRenamePhase::CloseParent {
            parent_fd: 17,
            fsync_result: Ok(()),
        };
        assert_eq!(
            step_durable_rename(&mut phase, -libc::EINTR)
                .expect("EINTR on close must not retry")
                .unwrap(),
            0
        );

        // 5. Real non-EINTR error on Close is propagated when Fsync succeeded.
        let mut phase = DurableRenamePhase::CloseParent {
            parent_fd: 17,
            fsync_result: Ok(()),
        };
        let err = step_durable_rename(&mut phase, -libc::EIO)
            .expect("close error ends op")
            .unwrap_err();
        assert_eq!(err.raw_os_error(), Some(libc::EIO));
    }

    /// Drives a `Kind::RenameDurable` operation through `Ring::reap_one` with synthetic `EINTR`
    /// retries and an `EIO` failure on `Fsync`, then flushes the queued `opcode::Close` SQE to
    /// the real kernel to prove `parent_fd` is actually closed and the `Fsync` error is returned.
    #[test]
    fn rename_durable_uring_closes_real_parent_fd_after_fsync_failure() {
        let (scratch_file, _f) = temp_file("durable_uring_close_check", b"x");
        let parent_path = parent_dir_for(&scratch_file.0);
        let parent_c = c_path(parent_path).unwrap();

        // Open a real directory fd that the `CloseParent` SQE must close in the kernel.
        // SAFETY: `parent_c` is a NUL-terminated path to an existing directory.
        let raw_dir_fd = unsafe {
            libc::open(
                parent_c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            )
        };
        assert!(raw_dir_fd >= 0, "failed to open scratch parent directory");

        let ring = Ring::new(0, 8).unwrap();
        let slot = ring.ops.alloc().expect("free slot");
        let op = Op {
            kind: Kind::RenameDurable {
                from: c_path(&scratch_file.0).unwrap(),
                to: c_path(&scratch_file.0).unwrap(),
                parent: parent_c,
                phase: DurableRenamePhase::Rename,
            },
            buf: Buf::Vec(IoBuf::default()),
            moved: 0,
            then: Then::Unit(Box::new(|_| unreachable!("not concluded"))),
            limit: None,
        };
        let (user_data, generation, piece, _initial_item) =
            ring.ops.open(slot, op, |ud, op| op.item(ud, MAX_PIECE));
        assert!(!ring.ops.finish_issue(slot, generation, piece));

        // Drive Rename (-EINTR -> 0), OpenParent (-EINTR -> raw_dir_fd), FsyncParent (-EINTR).
        for result in [-libc::EINTR, 0, -libc::EINTR, raw_dir_fd, -libc::EINTR] {
            assert!(matches!(
                ring.reap_one(user_data, Arrival::Completion(result), MAX_PIECE),
                Reaped::Again
            ));
        }

        // Drain the synthetic intermediate items offered above so only the real Close SQE enters
        // the kernel on the next step.
        {
            let mut queue = ring.sq.try_claim().expect("sq free");
            queue.incoming.drain_all(|_| {});
        }

        // Fsync fails with -EIO: must transition to CloseParent and offer a real Close(raw_dir_fd).
        assert!(matches!(
            ring.reap_one(user_data, Arrival::Completion(-libc::EIO), MAX_PIECE),
            Reaped::Again
        ));

        let submit_and_wait: &Enter = &|submitter: &Submitter<'_>| submitter.submit_and_wait(1);
        ring.flush_waiting(submit_and_wait);

        let (cqe_ud, cqe_res) = {
            // SAFETY: sole consumer of this test ring's completion queue.
            let mut cq = unsafe { ring.uring.completion_shared() };
            let cqe = cq.next().expect("kernel completed Close SQE");
            (cqe.user_data(), cqe.result())
        };
        ring.in_kernel.fetch_sub(1, Ordering::AcqRel);
        assert_eq!(cqe_ud, user_data);
        assert_eq!(cqe_res, 0, "kernel Close SQE must succeed on raw_dir_fd");

        match ring.reap_one(cqe_ud, Arrival::Completion(cqe_res), MAX_PIECE) {
            Reaped::Ended(_op, Outcome::Int(Err(err))) => {
                assert_eq!(err.raw_os_error(), Some(libc::EIO));
            }
            _ => panic!("expected Reaped::Ended with Fsync EIO error"),
        }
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

    fn drive_unit(
        io: &AsyncIo,
        submit: impl FnOnce(Continuation<io::Result<()>>),
    ) -> io::Result<()> {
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
    fn uring_list_drop_closes_only_safe_directory_descriptors() {
        let root = TempDir::new("drop-mid-list");
        let prefix = "y".repeat(175);
        for i in 0..220usize {
            std::fs::write(root.0.join(format!("{prefix}-{i:04}")), b"").unwrap();
        }
        // Allow only the first submit (`OpenAt`) through; subsequent submits (`Nop` for chunk 2)
        // are refused with EBUSY so dropping `AsyncIo` after the first reap exercises `Ring::drop`
        // while `ListDir` is in `ListPhase::Reading`.
        let submits = Arc::new(AtomicUsize::new(0));
        let counter = submits.clone();
        let io = AsyncIo::open_with(
            Box::new(move |submitter: &Submitter<'_>| {
                if counter.fetch_add(1, Ordering::AcqRel) == 0 {
                    submitter.submit()
                } else {
                    Err(io::Error::from_raw_os_error(libc::EBUSY))
                }
            }),
            MAX_PIECE,
        )
        .unwrap();
        io.list(
            &root.0,
            Box::new(|_| unreachable!("dropped before completion")),
        )
        .unwrap();
        // Wait until `OpenAt` completes and `reap` transitions to `Reading` (whose `Nop` is held).
        let deadline = Instant::now() + Duration::from_secs(10);
        while submits.load(Ordering::Acquire) < 2 {
            assert!(Instant::now() < deadline, "OpenAt did not complete");
            io.reap();
        }
        assert_eq!(io.pending(), 1);
        drop(io);

        // Unit check of `close_safe_fd`: closes `Reading` regardless of `not_in_kernel`, closes
        // `StatUnknown`/`Closing` only when `not_in_kernel == true`.
        let open_dir_fd = || {
            let p = c_path(&root.0).unwrap();
            // SAFETY: `p` is a valid NUL-terminated path.
            let fd = unsafe {
                libc::open(
                    p.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
                )
            };
            assert!(fd >= 0);
            fd
        };

        let mut reading_op = Op {
            kind: Kind::ListDir(Box::new(ListState {
                phase: ListPhase::Reading { fd: open_dir_fd() },
                entries: Vec::new(),
                unknown: VecDeque::new(),
                scratch: Vec::new(),
            })),
            buf: IoBuf::default().into(),
            moved: 0,
            then: Then::DirList(Box::new(|_| unreachable!())),
            limit: None,
        };
        reading_op.close_safe_fd(false);
        assert!(matches!(
            reading_op.kind,
            Kind::ListDir(ref s) if matches!(s.phase, ListPhase::Reading { fd: -1 })
        ));

        let stat_fd = open_dir_fd();
        let mut stat_op = Op {
            kind: Kind::ListDir(Box::new(ListState {
                phase: ListPhase::StatUnknown {
                    fd: stat_fd,
                    current_index: 0,
                    current_name: CString::new("a").unwrap(),
                    out: zeroed_statx(),
                    eof: false,
                },
                entries: Vec::new(),
                unknown: VecDeque::new(),
                scratch: Vec::new(),
            })),
            buf: IoBuf::default().into(),
            moved: 0,
            then: Then::DirList(Box::new(|_| unreachable!())),
            limit: None,
        };
        stat_op.close_safe_fd(false);
        assert!(matches!(
            stat_op.kind,
            Kind::ListDir(ref s) if matches!(s.phase, ListPhase::StatUnknown { fd, .. } if fd == stat_fd)
        ));
        stat_op.close_safe_fd(true);
        assert!(matches!(
            stat_op.kind,
            Kind::ListDir(ref s) if matches!(s.phase, ListPhase::StatUnknown { fd: -1, .. })
        ));
    }

    #[test]
    fn list_state_resolves_dt_unknown_via_statx_including_enoent_and_eintr() {
        use std::ffi::OsString;

        let mut state = ListState {
            phase: ListPhase::StatUnknown {
                fd: 99,
                current_index: 0,
                current_name: CString::new("a").unwrap(),
                out: zeroed_statx(),
                eof: true,
            },
            entries: vec![
                DirEntry {
                    name: OsString::from("a"),
                    kind: DirEntryKind::Other,
                },
                DirEntry {
                    name: OsString::from("b"),
                    kind: DirEntryKind::Other,
                },
                DirEntry {
                    name: OsString::from("gone"),
                    kind: DirEntryKind::Other,
                },
            ],
            unknown: VecDeque::from([
                (1, CString::new("b").unwrap()),
                (2, CString::new("gone").unwrap()),
            ]),
            scratch: Vec::new(),
        };

        // EINTR retries the same entry without advancing.
        assert!(state.step(-libc::EINTR).is_none());
        assert!(matches!(
            state.phase,
            ListPhase::StatUnknown {
                current_index: 0,
                ..
            }
        ));

        // Entry 0 resolves as regular file.
        if let ListPhase::StatUnknown { ref mut out, .. } = state.phase {
            out.stx_mask = libc::STATX_TYPE;
            out.stx_mode = libc::S_IFREG as u16;
        }
        assert!(state.step(0).is_none());
        assert_eq!(state.entries[0].kind, DirEntryKind::File);

        // Entry 1 resolves as symlink.
        if let ListPhase::StatUnknown { ref mut out, .. } = state.phase {
            out.stx_mask = libc::STATX_TYPE;
            out.stx_mode = libc::S_IFLNK as u16;
        }
        assert!(state.step(0).is_none());
        assert_eq!(state.entries[1].kind, DirEntryKind::Symlink);

        // Entry 2 vanished (`ENOENT`) -> falls back to `Other` and transitions to `Closing`.
        assert!(state.step(-libc::ENOENT).is_none());
        assert!(matches!(state.phase, ListPhase::Closing { fd: 99, .. }));

        // `Close` completion delivers all three entries (even if `Close` returned `-EINTR`).
        let entries = state.step(-libc::EINTR).unwrap().unwrap();
        assert_eq!(entries.len(), 3);
        assert_eq!(entries[0].kind, DirEntryKind::File);
        assert_eq!(entries[1].kind, DirEntryKind::Symlink);
        assert_eq!(entries[2].kind, DirEntryKind::Other);
    }

    #[test]
    fn ktls_uring_msgbuf_and_reap_one_handle_record_types_ctrunc_missing_and_send_control() {
        use euhedral_core::frames::{Frame, FrameHeader, TypedFrame};

        use super::super::{IoFrame, TlsRecvDone};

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
            assert_eq!((*first).cmsg_level, libc::SOL_TLS);
            assert_eq!((*first).cmsg_type, ktls::unix::TLS_SET_RECORD_TYPE);
            assert_eq!(*libc::CMSG_DATA(first), TlsRecordType::ALERT.0);
        }

        // Full `Ring::ops` + `Ring::reap_one` path when `io_uring_setup` is available.
        let Ok(ring) = Ring::new(0, 16) else {
            return;
        };

        let run_recv_case = |fill_cmsg: &dyn Fn(&mut TlsMsgBuf), cqe_res: i32| -> TlsRecvDone {
            let frame = TypedFrame::new(FrameHeader::new(1), TlsTestFrame::<TlsRecvDone>(None));
            let op = Op {
                kind: Kind::RecvTls {
                    fd: 7,
                    msg: TlsMsgBuf::new(),
                },
                buf: IoBuf {
                    bytes: vec![0xAA; 32],
                    filled: 0,
                }
                .into(),
                moved: 0,
                then: Then::tls_recv_frame(frame),
                limit: None,
            };
            let slot = ring.ops.alloc().expect("alloc RecvTls slot");
            let (user_data, generation, piece, _item) = ring.ops.open(slot, op, |user_data, op| {
                let item = op.item(user_data, MAX_PIECE);
                let Kind::RecvTls { msg, .. } = &mut op.kind else {
                    unreachable!();
                };
                fill_cmsg(msg);
                item
            });
            let _ = ring.ops.finish_issue(slot, generation, piece);
            let Reaped::Ended(done_op, outcome) =
                ring.reap_one(user_data, Arrival::Completion(cqe_res), MAX_PIECE)
            else {
                panic!("expected Reaped::Ended");
            };
            conclude(done_op, outcome)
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
                kind: Kind::SendTlsControl {
                    fd: 7,
                    record_type: TlsRecordType::ALERT,
                    msg: TlsMsgBuf::new(),
                },
                buf: IoBuf {
                    bytes: vec![1, 0],
                    filled: 2,
                }
                .into(),
                moved: 0,
                then: Then::io_frame(frame),
                limit: None,
            };
            let slot = ring.ops.alloc().expect("alloc SendTlsControl slot");
            let (user_data, generation, piece, _item) = ring
                .ops
                .open(slot, op, |user_data, op| op.item(user_data, MAX_PIECE));
            let _ = ring.ops.finish_issue(slot, generation, piece);
            let Reaped::Ended(done_op, outcome) =
                ring.reap_one(user_data, Arrival::Completion(cqe_res), MAX_PIECE)
            else {
                panic!("expected Reaped::Ended");
            };
            let done = conclude(done_op, outcome)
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
}
