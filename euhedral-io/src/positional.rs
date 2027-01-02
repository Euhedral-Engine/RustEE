//! Linux and Android positional fallback transport implementing [`crate::transport::Transport`].
//!
//! Blocking filesystem operations (`pread`, `pwrite`, `open`, `rename`, `fsync`, `ftruncate`,
//! `fstat`, `unlink`, `rmdir`, `mkdir`, `getdents64`) execute directly on lattice workers via
//! [`Transport::execute_blocking_step`], scheduled by `StageGraph` (`StageError::Yield` for pieces
//! and `StageError::RetryAt` for FIFO/lease open backoff).
//!
//! Non-blocking socket (and promoted pipe-stream) operations try one non-blocking syscall first
//! and register in an engine-owned `epoll(7)` instance (`SourceCell<EpollState>`) only when the
//! descriptor reports `EWOULDBLOCK`, `EAGAIN`, or `EINPROGRESS`. Contended submissions return
//! [`SubmitPrimitiveError::Busy`] with all inputs untouched; cross-thread cancellations mark an
//! atomic slot word without any lock or private MPSC queue.
#![allow(unsafe_code)]

use std::cell::Cell;
use std::collections::hash_map::Entry;
use std::collections::{HashMap, VecDeque};
use std::ffi::CString;
use std::fmt;
use std::io;
use std::mem::zeroed;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::ptr::{from_ref, null_mut};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use euhedral_core::generics::{SourceCell, SourceGuard};
use euhedral_data_structures::collections::{ListHead, ListLink, Slab};
use euhedral_graph::{Clock, Gate, Timeline};

use super::ktls::{self, TLS_CMSG_BYTES, TLS_CMSG_WORDS, TlsRecordType};
use super::linux::read_dir_chunk_linux;
use super::transport::{
    BlockingStepResult, CancelBinder, CompletionTarget, DirectCompletion, IoTimeline, PollEmit,
    PrimitiveOp, StepCompletion, StepOutcome, StepResultCell, SubmitPrimitiveError, Transport,
};
use super::udp::{self, UDP_CMSG_BYTES, UDP_CMSG_WORDS, UdpSendMeta};
use super::uring::{c_path, open_flags, socket_address};
use super::{
    AsyncIoOptions, Buf, Cancelled, IoBackend, LimitPassed, MAX_IO_SLICES, MAX_PIECE, OpId,
    VectoredCursor,
};

/// Marks this transport's ids so they never collide with `UringTransport`.
const ID_MARK: u64 = 1 << 62;
/// Atomic cancel-word chunk size.
const CANCEL_CHUNK_LEN: usize = 256;
/// Epoll interest mask for read-side waiters (includes peer half-close).
const MASK_IN: u32 = (libc::EPOLLIN | libc::EPOLLRDHUP) as u32;
/// Epoll interest mask for write-side waiters.
const MASK_OUT: u32 = libc::EPOLLOUT as u32;
/// Epoll error and hang-up flags that wake both readers and writers.
const MASK_ERR_HUP: u32 = (libc::EPOLLERR | libc::EPOLLHUP) as u32;
/// Buffered event direction bit for read-side waiters.
const DIR_READ: u8 = 1 << 0;
/// Buffered event direction bit for write-side waiters.
const DIR_WRITE: u8 = 1 << 1;
/// Maximum bytes written in one call to a blocking pipe after `EPOLLOUT`.
const PIPE_BUF: usize = libc::PIPE_BUF;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

fn pack_epoll_data(fd: RawFd, generation: u32) -> u64 {
    (u64::from(generation) << 32) | u64::from(fd as u32)
}

fn unpack_epoll_data(data: u64) -> (RawFd, u32) {
    let fd = (data as u32) as RawFd;
    let generation = (data >> 32) as u32;
    (fd, generation)
}

fn normalize_event_mask(events: u32) -> u32 {
    if events & MASK_ERR_HUP != 0 {
        MASK_IN | MASK_OUT
    } else {
        let mut mask = 0;
        if events & MASK_IN != 0 {
            mask |= MASK_IN;
        }
        if events & MASK_OUT != 0 {
            mask |= MASK_OUT;
        }
        mask
    }
}

fn event_dirs(normalized_mask: u32) -> u8 {
    let mut dirs = 0;
    if normalized_mask & MASK_IN != 0 {
        dirs |= DIR_READ;
    }
    if normalized_mask & MASK_OUT != 0 {
        dirs |= DIR_WRITE;
    }
    dirs
}

fn last_error() -> io::Error {
    io::Error::last_os_error()
}

fn would_block(error: &io::Error) -> bool {
    let code = error.raw_os_error();
    code == Some(libc::EAGAIN) || code == Some(libc::EWOULDBLOCK)
}

fn interrupted(error: &io::Error) -> bool {
    error.raw_os_error() == Some(libc::EINTR)
}

fn counted(n: isize) -> io::Result<usize> {
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as usize)
    }
}

fn flags_of(fd: RawFd) -> io::Result<i32> {
    // SAFETY: plain `fcntl(F_GETFL)` on the caller's descriptor.
    let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
    if flags < 0 {
        Err(last_error())
    } else {
        Ok(flags)
    }
}

/// Runs `call` with `O_NONBLOCK` set on `fd` and restores the original flags before returning.
fn nonblocking(fd: RawFd, call: impl FnOnce() -> isize) -> io::Result<usize> {
    let flags = flags_of(fd)?;
    if flags & libc::O_NONBLOCK != 0 {
        return counted(call());
    }
    // SAFETY: plain `fcntl(F_SETFL)` on the caller's live descriptor.
    if unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) } < 0 {
        return Err(last_error());
    }
    let result = counted(call());
    // SAFETY: restores the flags read immediately above.
    unsafe { libc::fcntl(fd, libc::F_SETFL, flags) };
    result
}

/// Restores `O_NONBLOCK` flags on a blocking socket made non-blocking for a `connect` handshake.
pub(super) struct Restore {
    fd: RawFd,
    flags: Option<i32>,
}

impl Restore {
    fn restore(&mut self) {
        if let Some(flags) = self.flags.take() {
            // SAFETY: plain `fcntl(F_SETFL)` on the caller's socket while the operation owns it.
            unsafe { libc::fcntl(self.fd, libc::F_SETFL, flags) };
        }
    }
}

impl Drop for Restore {
    fn drop(&mut self) {
        self.restore();
    }
}

/// Owned `epoll(7)` instance with a preallocated event buffer and drain cursor (closed on drop).
struct Epoll {
    fd: OwnedFd,
    events: Vec<libc::epoll_event>,
    events_cursor: usize,
    events_len: usize,
    cursor_dirs: u8,
}

impl Epoll {
    fn new(batch: usize) -> io::Result<Self> {
        // SAFETY: `epoll_create1` takes only flags and returns a new fd or -1.
        let raw = unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) };
        if raw < 0 {
            return Err(last_error());
        }
        // SAFETY: `raw` is a fresh epoll descriptor owned exclusively here.
        let fd = unsafe { OwnedFd::from_raw_fd(raw) };
        let empty = libc::epoll_event { events: 0, u64: 0 };
        Ok(Self {
            fd,
            events: vec![empty; batch],
            events_cursor: 0,
            events_len: 0,
            cursor_dirs: 0,
        })
    }

    fn ctl(&self, op: libc::c_int, fd: RawFd, generation: u32, mask: u32) -> io::Result<()> {
        let mut event = libc::epoll_event {
            events: mask,
            u64: pack_epoll_data(fd, generation),
        };
        // SAFETY: `self.fd` is a live epoll fd and `event` is valid for the call.
        let rc = unsafe { libc::epoll_ctl(self.fd.as_raw_fd(), op, fd, &raw mut event) };
        if rc < 0 { Err(last_error()) } else { Ok(()) }
    }

    fn add(&self, fd: RawFd, generation: u32, mask: u32) -> io::Result<()> {
        self.ctl(libc::EPOLL_CTL_ADD, fd, generation, mask)
    }

    fn modify(&self, fd: RawFd, generation: u32, mask: u32) -> io::Result<()> {
        self.ctl(libc::EPOLL_CTL_MOD, fd, generation, mask)
    }

    /// Registers or updates `fd` in epoll from `registered` to `desired` (`desired != 0`).
    fn apply_interest(
        &self,
        fd: RawFd,
        generation: u32,
        registered: u32,
        desired: u32,
    ) -> io::Result<()> {
        if registered == 0 {
            match self.add(fd, generation, desired) {
                Ok(()) => Ok(()),
                Err(err) if err.raw_os_error() == Some(libc::EEXIST) => {
                    self.modify(fd, generation, desired)
                }
                Err(err) => Err(err),
            }
        } else {
            match self.modify(fd, generation, desired) {
                Ok(()) => Ok(()),
                Err(err) if err.raw_os_error() == Some(libc::ENOENT) => {
                    self.add(fd, generation, desired)
                }
                Err(err) => Err(err),
            }
        }
    }

    fn delete(&self, fd: RawFd) {
        let mut event = libc::epoll_event { events: 0, u64: 0 };
        // SAFETY: `self.fd` is a live epoll fd and `event` is valid for the call.
        unsafe { libc::epoll_ctl(self.fd.as_raw_fd(), libc::EPOLL_CTL_DEL, fd, &raw mut event) };
    }

    fn clear_buffered(&mut self) {
        self.events_cursor = 0;
        self.events_len = 0;
        self.cursor_dirs = 0;
    }

    fn advance_cursor(&mut self) {
        self.events_cursor += 1;
        self.cursor_dirs = if self.events_cursor < self.events_len {
            event_dirs(self.events[self.events_cursor].events)
        } else {
            0
        };
    }

    fn wait_nonblocking(&mut self) -> io::Result<usize> {
        // SAFETY: `self.fd` is a live epoll fd, `self.events` is writable for `len` entries,
        // and timeout `0` never blocks.
        let found = unsafe {
            libc::epoll_wait(
                self.fd.as_raw_fd(),
                self.events.as_mut_ptr(),
                self.events.len() as libc::c_int,
                0,
            )
        };
        if found < 0 {
            self.clear_buffered();
            Err(last_error())
        } else {
            let found = found as usize;
            for ev in &mut self.events[..found] {
                ev.events = normalize_event_mask(ev.events);
            }
            self.events_len = found;
            self.events_cursor = 0;
            self.cursor_dirs = if found > 0 {
                event_dirs(self.events[0].events)
            } else {
                0
            };
            Ok(found)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Dir {
    Read,
    Write,
}

struct FdEntry {
    readers: ListHead,
    writers: ListHead,
    generation: u32,
    registered: u32,
}

impl FdEntry {
    fn new(generation: u32) -> Self {
        Self {
            readers: ListHead::new(),
            writers: ListHead::new(),
            generation,
            registered: 0,
        }
    }

    fn list(&self, dir: Dir) -> &ListHead {
        match dir {
            Dir::Read => &self.readers,
            Dir::Write => &self.writers,
        }
    }

    fn list_mut(&mut self, dir: Dir) -> &mut ListHead {
        match dir {
            Dir::Read => &mut self.readers,
            Dir::Write => &mut self.writers,
        }
    }

    fn desired_mask(&self) -> u32 {
        let mut mask = 0;
        if !self.readers.is_empty() {
            mask |= MASK_IN;
        }
        if !self.writers.is_empty() {
            mask |= MASK_OUT;
        }
        mask
    }
}

/// One non-blocking socket or promoted pipe-stream operation waiting in `EpollState`.
enum WaiterKind {
    Send {
        fd: RawFd,
        buf_offset: usize,
        len: usize,
    },
    SendVectored {
        fd: RawFd,
        buf_offset: usize,
        len: usize,
    },
    Recv {
        fd: RawFd,
    },
    Accept {
        fd: RawFd,
    },
    Connect {
        fd: RawFd,
        _restore: Restore,
    },
    SendTo {
        fd: RawFd,
        addr: Box<libc::sockaddr_storage>,
        len: libc::socklen_t,
    },
    SendUdp {
        fd: RawFd,
        meta: UdpSendMeta,
    },
    RecvUdp {
        fd: RawFd,
    },
    RecvTls {
        fd: RawFd,
    },
    SendTlsControl {
        fd: RawFd,
        record_type: TlsRecordType,
    },
    StreamRead {
        fd: RawFd,
        buf_offset: usize,
        len: usize,
    },
    StreamWrite {
        fd: RawFd,
        buf_offset: usize,
        len: usize,
    },
}

impl WaiterKind {
    fn fd_and_dir(&self) -> (RawFd, Dir) {
        match self {
            Self::Recv { fd }
            | Self::Accept { fd }
            | Self::RecvUdp { fd }
            | Self::RecvTls { fd }
            | Self::StreamRead { fd, .. } => (*fd, Dir::Read),
            Self::Send { fd, .. }
            | Self::SendVectored { fd, .. }
            | Self::Connect { fd, .. }
            | Self::SendTo { fd, .. }
            | Self::SendUdp { fd, .. }
            | Self::SendTlsControl { fd, .. }
            | Self::StreamWrite { fd, .. } => (*fd, Dir::Write),
        }
    }

    fn moved_before(&self) -> usize {
        match self {
            Self::Send { buf_offset, .. }
            | Self::SendVectored { buf_offset, .. }
            | Self::StreamRead { buf_offset, .. }
            | Self::StreamWrite { buf_offset, .. } => *buf_offset,
            _ => 0,
        }
    }
}

enum WaiterTarget {
    Direct(DirectCompletion),
    Stepped {
        slot: Arc<StepResultCell>,
        gate: Gate,
    },
}

struct Waiter {
    slot: u32,
    token: u64,
    kind: WaiterKind,
    buf: Buf,
    target: WaiterTarget,
    deadline: Option<Instant>,
    fd: RawFd,
    dir: Dir,
    in_epoll: bool,
    link: ListLink,
}

struct ReadyCompletion {
    buf: Buf,
    result: io::Result<StepOutcome>,
    target: WaiterTarget,
}

impl ReadyCompletion {
    fn deliver(self, sink: &mut dyn PollEmit) {
        match self.target {
            WaiterTarget::Direct(direct) => direct.finish(self.buf, self.result, sink),
            WaiterTarget::Stepped { slot, gate } => {
                slot.write(StepCompletion {
                    buf: Some(self.buf),
                    result: self.result,
                });
                gate.release();
            }
        }
    }
}

// A single readable descriptor can complete many waiters.
const MAX_RETAINED_COMPLETIONS: usize = 256;

thread_local! {
    static COMPLETION_SCRATCH: Cell<Vec<ReadyCompletion>> = const { Cell::new(Vec::new()) };
}

struct CompletionBatch {
    reusable: Vec<ReadyCompletion>,
    overflow: Vec<ReadyCompletion>,
}

impl CompletionBatch {
    fn new() -> Self {
        Self {
            reusable: COMPLETION_SCRATCH.try_with(Cell::take).unwrap_or_default(),
            overflow: Vec::new(),
        }
    }

    fn len(&self) -> usize {
        self.reusable.len() + self.overflow.len()
    }

    fn push(&mut self, item: ReadyCompletion) {
        // An oversized batch must not grow or displace the reusable allocation.
        if self.reusable.len() < MAX_RETAINED_COMPLETIONS {
            self.reusable.push(item);
        } else {
            self.overflow.push(item);
        }
    }
}

enum Attempt {
    Done(io::Result<StepOutcome>),
    Pending,
}

/// Plain state guarded by `SourceCell<Box<EpollState>>`.
struct EpollState {
    epoll: Epoll,
    waiters: Slab<Waiter>,
    fd_table: HashMap<RawFd, FdEntry>,
    spare_fd_entries: Vec<FdEntry>,
    non_epollable: Vec<usize>,
    ready: VecDeque<ReadyCompletion>,
    next_fd_gen: u32,
    next_token: u64,
    timed_count: usize,
    earliest_deadline: Option<Instant>,
}

impl EpollState {
    fn new(epoll: Epoll, max_ops: usize) -> io::Result<Self> {
        let batch = epoll.events.len();
        let mut waiters = Slab::new();
        waiters.reserve(max_ops).map_err(io::Error::other)?;
        Ok(Self {
            epoll,
            waiters,
            fd_table: HashMap::new(),
            spare_fd_entries: Vec::with_capacity(batch),
            non_epollable: Vec::new(),
            ready: VecDeque::new(),
            next_fd_gen: 1,
            next_token: 2,
            timed_count: 0,
            earliest_deadline: None,
        })
    }

    fn alloc_fd_gen(next: &mut u32) -> u32 {
        let generation = *next;
        *next = next.wrapping_add(1);
        if *next == 0 {
            *next = 1;
        }
        generation
    }

    fn alloc_token(&mut self) -> u64 {
        let mut token = self.next_token;
        self.next_token = self.next_token.wrapping_add(2);
        if token == 0 {
            token = 2;
            self.next_token = 4;
        }
        token
    }

    /// Attaches an unlinked waiter `slot` to `fd_table[fd]` and updates epoll immediately.
    /// If `epoll_ctl` rejects `fd` (for example `EPERM` on a regular file), moves every waiter
    /// on `fd` into `non_epollable` so its own syscall still completes cleanly.
    fn attach_epoll(&mut self, slot: usize, fd: RawFd, dir: Dir) {
        let active_fds = self.fd_table.len();
        let generation = match self.fd_table.entry(fd) {
            Entry::Occupied(occupied) => {
                let entry = occupied.into_mut();
                let list = entry.list_mut(dir);
                let pushed = list.push_back(&mut self.waiters, slot, |w| &mut w.link);
                debug_assert!(pushed, "pushing unlinked waiter slot");
                entry.generation
            }
            Entry::Vacant(vacant) => {
                let generation = Self::alloc_fd_gen(&mut self.next_fd_gen);
                let mut entry = if let Some(mut spare) = self.spare_fd_entries.pop() {
                    spare.generation = generation;
                    spare.registered = 0;
                    spare
                } else {
                    // Reserve the return slot as the registered descriptor high-water mark grows.
                    self.spare_fd_entries.reserve(active_fds + 1);
                    FdEntry::new(generation)
                };
                let list = entry.list_mut(dir);
                let pushed = list.push_back(&mut self.waiters, slot, |w| &mut w.link);
                debug_assert!(pushed, "pushing unlinked waiter slot");
                vacant.insert(entry);
                generation
            }
        };
        if let Some(w) = self.waiters.get_mut(slot) {
            w.in_epoll = true;
        }
        let (registered, desired) = {
            let entry = self
                .fd_table
                .get(&fd)
                .expect("just inserted fd_table entry");
            (entry.registered, entry.desired_mask())
        };
        if desired != registered {
            match self
                .epoll
                .apply_interest(fd, generation, registered, desired)
            {
                Ok(()) => {
                    if let Some(entry) = self.fd_table.get_mut(&fd) {
                        entry.registered = desired;
                    }
                }
                Err(_) => {
                    self.drain_non_epollable_fd(fd);
                }
            }
        }
    }

    /// Removes a waiter `slot` from `fd_table` (updating or deleting its epoll registration
    /// immediately) or from `non_epollable`, then removes and returns the [`Waiter`].
    fn remove_waiter(&mut self, slot: usize) -> Option<Waiter> {
        let (fd, dir, in_epoll, has_deadline) = {
            let w = self.waiters.get(slot)?;
            (w.fd, w.dir, w.in_epoll, w.deadline.is_some())
        };
        if in_epoll {
            if let Some(entry) = self.fd_table.get_mut(&fd) {
                let list = entry.list_mut(dir);
                let unlinked = list.unlink(&mut self.waiters, slot, |w| &mut w.link);
                debug_assert!(unlinked, "unlinking waiter from fd_table");
            }
            self.sync_fd_after_unlink(fd);
        } else {
            self.non_epollable.retain(|&s| s != slot);
        }
        if has_deadline {
            self.timed_count = self.timed_count.saturating_sub(1);
            if self.timed_count == 0 {
                self.earliest_deadline = None;
            }
        }
        self.waiters.remove(slot)
    }

    fn sync_fd_after_unlink(&mut self, fd: RawFd) {
        let Some((registered, desired, generation)) = self
            .fd_table
            .get(&fd)
            .map(|e| (e.registered, e.desired_mask(), e.generation))
        else {
            return;
        };
        if desired == 0 {
            if registered != 0 {
                self.epoll.delete(fd);
            }
            if let Some(entry) = self.fd_table.remove(&fd) {
                self.spare_fd_entries.push(entry);
            }
            return;
        }
        if desired == registered {
            return;
        }
        match self
            .epoll
            .apply_interest(fd, generation, registered, desired)
        {
            Ok(()) => {
                if let Some(entry) = self.fd_table.get_mut(&fd) {
                    entry.registered = desired;
                }
            }
            Err(_) => {
                self.drain_non_epollable_fd(fd);
            }
        }
    }

    fn drain_non_epollable_fd(&mut self, fd: RawFd) {
        let Some(mut entry) = self.fd_table.remove(&fd) else {
            return;
        };
        if entry.registered != 0 {
            self.epoll.delete(fd);
        }
        for list in [&mut entry.readers, &mut entry.writers] {
            while let Some(slot) = list.pop_front(&mut self.waiters, |w| &mut w.link) {
                if let Some(w) = self.waiters.get_mut(slot) {
                    w.in_epoll = false;
                }
                self.non_epollable.push(slot);
            }
        }
        self.spare_fd_entries.push(entry);
    }

    /// Advances `epoll.events_cursor` past stale or empty buffered events.
    fn peek_buffered_ready(&mut self) -> Option<(RawFd, u32, Dir)> {
        while self.epoll.events_cursor < self.epoll.events_len {
            let idx = self.epoll.events_cursor;
            let (fd, generation) = unpack_epoll_data(self.epoll.events[idx].u64);
            let Some(entry) = self.fd_table.get(&fd) else {
                self.epoll.advance_cursor();
                continue;
            };
            if entry.generation != generation {
                self.epoll.advance_cursor();
                continue;
            }
            if self.epoll.cursor_dirs & DIR_READ != 0 {
                if entry.readers.front().is_some() {
                    return Some((fd, generation, Dir::Read));
                }
                self.epoll.cursor_dirs &= !DIR_READ;
            }
            if self.epoll.cursor_dirs & DIR_WRITE != 0 {
                if entry.writers.front().is_some() {
                    return Some((fd, generation, Dir::Write));
                }
                self.epoll.cursor_dirs &= !DIR_WRITE;
            }
            self.epoll.advance_cursor();
        }
        None
    }

    fn clear_buffered_dir(&mut self, dir: Dir) {
        match dir {
            Dir::Read => self.epoll.cursor_dirs &= !DIR_READ,
            Dir::Write => self.epoll.cursor_dirs &= !DIR_WRITE,
        }
        if self.epoll.cursor_dirs == 0 {
            self.epoll.advance_cursor();
        }
    }
}

/// Thin Linux/Android `epoll(7)` + blocking-step [`Transport`] for the positional backend.
///
/// Thread safe: submissions, cancellations, and partition polls may run concurrently from any
/// worker without locks or blocking.
pub(crate) struct EpollTransport {
    id: u64,
    state: SourceCell<Box<EpollState>>,
    cancel_words: Box<[OnceLock<Box<[AtomicU64]>>]>,
    cancel_pending: AtomicBool,
    busy_seen: AtomicBool,
    poll_saturated: AtomicBool,
    abandoned: AtomicBool,
    registered_sockets: AtomicUsize,
    ready_count: AtomicUsize,
    timeline: Arc<IoTimeline>,
    clock: Clock,
    max_piece: usize,
    max_ops: usize,
    #[cfg(test)]
    pub(super) readiness_calls: AtomicUsize,
    #[cfg(test)]
    pub(super) entries: AtomicUsize,
    #[cfg(test)]
    pub(super) readiness_entries_examined: AtomicUsize,
    #[cfg(test)]
    pub(super) registered_fds: AtomicUsize,
    #[cfg(test)]
    pub(super) blocking_steps: AtomicUsize,
}

impl fmt::Debug for EpollTransport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EpollTransport")
            .field("id", &self.id)
            .field(
                "registered_sockets",
                &self.registered_sockets.load(Ordering::Relaxed),
            )
            .field("max_piece", &self.max_piece)
            .finish_non_exhaustive()
    }
}

impl EpollTransport {
    /// Creates an `EpollTransport` configured from validated `options`.
    pub(crate) fn new(options: &AsyncIoOptions) -> io::Result<Self> {
        Self::with_piece_and_options(MAX_PIECE, options)
    }

    pub(crate) fn with_piece_and_options(
        max_piece: usize,
        options: &AsyncIoOptions,
    ) -> io::Result<Self> {
        let epoll = Epoll::new(options.epoll_events)?;
        let max_ops = (options.max_ops_per_slab as usize).max(64);
        let num_chunks = max_ops.div_ceil(CANCEL_CHUNK_LEN);
        let cancel_words = (0..num_chunks)
            .map(|_| OnceLock::new())
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Ok(Self {
            id: ID_MARK | NEXT_ID.fetch_add(1, Ordering::Relaxed),
            state: SourceCell::new(Box::new(EpollState::new(epoll, max_ops)?)),
            cancel_words,
            cancel_pending: AtomicBool::new(false),
            busy_seen: AtomicBool::new(false),
            poll_saturated: AtomicBool::new(false),
            abandoned: AtomicBool::new(false),
            registered_sockets: AtomicUsize::new(0),
            ready_count: AtomicUsize::new(0),
            timeline: Arc::new(IoTimeline::new("io-epoll")),
            clock: options.clock.clone(),
            max_piece: max_piece.clamp(1, MAX_PIECE),
            max_ops,
            #[cfg(test)]
            readiness_calls: AtomicUsize::new(0),
            #[cfg(test)]
            entries: AtomicUsize::new(0),
            #[cfg(test)]
            readiness_entries_examined: AtomicUsize::new(0),
            #[cfg(test)]
            registered_fds: AtomicUsize::new(0),
            #[cfg(test)]
            blocking_steps: AtomicUsize::new(0),
        })
    }

    /// Upper clamp on bytes moved per piece (lowered in tests to force short transfers).
    pub(crate) fn max_piece(&self) -> usize {
        self.max_piece
    }

    fn cancel_word(&self, slot: u32) -> Option<&AtomicU64> {
        let idx = slot as usize;
        if idx >= self.max_ops {
            return None;
        }
        let chunk = self.cancel_words.get(idx / CANCEL_CHUNK_LEN)?.get()?;
        chunk.get(idx % CANCEL_CHUNK_LEN)
    }

    fn cancel_word_or_init(&self, slot: u32) -> &AtomicU64 {
        let idx = slot as usize;
        let chunk = self.cancel_words[idx / CANCEL_CHUNK_LEN].get_or_init(|| {
            (0..CANCEL_CHUNK_LEN)
                .map(|_| AtomicU64::new(0))
                .collect::<Vec<_>>()
                .into_boxed_slice()
        });
        &chunk[idx % CANCEL_CHUNK_LEN]
    }

    fn is_slot_cancelled(&self, slot: u32) -> bool {
        self.cancel_word(slot)
            .is_some_and(|w| (w.load(Ordering::Acquire) & 1) != 0)
    }

    fn clear_cancel_word(&self, slot: u32) {
        if let Some(word) = self.cancel_word(slot) {
            word.store(0, Ordering::Release);
        }
    }

    fn sync_counts(&self, state: &EpollState) {
        self.registered_sockets
            .store(state.fd_table.len(), Ordering::Release);
        self.ready_count.store(
            state.ready.len() + state.non_epollable.len(),
            Ordering::Release,
        );
        #[cfg(test)]
        self.registered_fds
            .store(state.fd_table.len(), Ordering::Relaxed);
    }

    /// Releases `guard` with `SeqCst` ordering, then runs Dekker-paired post-release checks:
    /// drains any forced `abandon_all()` that raced the holder and advances `timeline` when a
    /// contender observed `Busy` while `state` was held. Returns `true` if abandoned.
    fn exit_state(&self, guard: SourceGuard<'_, Box<EpollState>>, advance_busy: bool) -> bool {
        guard.release_seq_cst();
        if self.abandoned.load(Ordering::SeqCst) {
            self.abandon_all();
            return true;
        }
        if advance_busy && self.busy_seen.swap(false, Ordering::SeqCst) {
            self.timeline.advance(1);
        }
        false
    }

    /// Empties all userspace waiters and buffered completions, returning owned values so the
    /// caller can drop them after releasing the `SourceCell` guard.
    fn take_all_state(&self, state: &mut EpollState) -> (Slab<Waiter>, VecDeque<ReadyCompletion>) {
        for &fd in state.fd_table.keys() {
            state.epoll.delete(fd);
        }
        state.fd_table.clear();
        state.spare_fd_entries.clear();
        state.non_epollable.clear();
        state.epoll.clear_buffered();
        state.timed_count = 0;
        state.earliest_deadline = None;
        let waiters = std::mem::take(&mut state.waiters);
        let ready = std::mem::take(&mut state.ready);
        self.cancel_pending.store(false, Ordering::Release);
        self.sync_counts(state);
        (waiters, ready)
    }

    /// Attempts one non-blocking socket/stream syscall for `kind` on `buf`.
    fn attempt_waiter(&self, kind: &WaiterKind, buf: &mut Buf) -> Attempt {
        match kind {
            WaiterKind::Send {
                fd,
                buf_offset,
                len,
            } => {
                let rest = &buf.write_bytes()[*buf_offset..];
                let n = rest.len().min(*len).min(self.max_piece);
                if n == 0 {
                    return Attempt::Done(Ok(StepOutcome::Bytes(0)));
                }
                // SAFETY: `rest` is live readable memory of at least `n` bytes.
                let rc = unsafe {
                    libc::send(
                        *fd,
                        rest.as_ptr().cast(),
                        n,
                        libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL,
                    )
                };
                match counted(rc) {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(err)),
                    Ok(moved) => Attempt::Done(Ok(StepOutcome::Bytes(moved))),
                }
            }
            WaiterKind::SendVectored {
                fd,
                buf_offset,
                len,
            } => {
                let Buf::Vectored(vbuf) = buf else {
                    unreachable!("SendVectored always carries Buf::Vectored");
                };
                let total = vbuf.total_bytes();
                if *buf_offset >= total {
                    return Attempt::Done(Ok(StepOutcome::Bytes(0)));
                }
                let mut cursor = VectoredCursor::default();
                if *buf_offset > 0 {
                    cursor.advance(vbuf, *buf_offset);
                }
                let window = (*len).min(self.max_piece);
                let mut iovecs = [libc::iovec {
                    iov_base: null_mut(),
                    iov_len: 0,
                }; MAX_IO_SLICES];
                let mut count = 0usize;
                cursor.for_each_window_slice(vbuf, window, |seg| {
                    iovecs[count] = libc::iovec {
                        iov_base: seg.as_ptr().cast_mut().cast(),
                        iov_len: seg.len(),
                    };
                    count += 1;
                });
                debug_assert!(count > 0, "vectored send window covers at least 1 byte");
                // SAFETY: `libc::msghdr` is a C POD struct; all zeros is valid.
                let mut hdr: libc::msghdr = unsafe { zeroed() };
                hdr.msg_iov = iovecs.as_mut_ptr();
                hdr.msg_iovlen = count as _;
                // SAFETY: `hdr.msg_iov` references `count` live readable slices in `vbuf`.
                let rc = unsafe {
                    libc::sendmsg(*fd, &raw const hdr, libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL)
                };
                match counted(rc) {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(err)),
                    Ok(moved) => Attempt::Done(Ok(StepOutcome::Bytes(moved))),
                }
            }
            WaiterKind::Recv { fd } => {
                let bytes = buf.bytes_mut();
                let len = bytes.len().min(self.max_piece);
                // SAFETY: `bytes` is live writable memory of at least `len` bytes.
                let rc =
                    unsafe { libc::recv(*fd, bytes.as_mut_ptr().cast(), len, libc::MSG_DONTWAIT) };
                match counted(rc) {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(err)),
                    Ok(n) => Attempt::Done(Ok(StepOutcome::Bytes(n))),
                }
            }
            WaiterKind::Accept { fd } => {
                // SAFETY: null peer address pointers are permitted by `accept4(2)`.
                let accepted = nonblocking(*fd, || unsafe {
                    libc::accept4(*fd, null_mut(), null_mut(), libc::SOCK_CLOEXEC) as isize
                });
                match accepted {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(err)),
                    Ok(client_fd) => Attempt::Done(Ok(StepOutcome::Handle(client_fd))),
                }
            }
            WaiterKind::Connect { fd, .. } => Attempt::Done(connect_check(*fd)),
            WaiterKind::SendTo { fd, addr, len } => {
                let bytes = buf.write_bytes();
                // SAFETY: `bytes` is live readable memory and `addr` holds `*len` bytes.
                let rc = unsafe {
                    libc::sendto(
                        *fd,
                        bytes.as_ptr().cast(),
                        bytes.len(),
                        libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL,
                        from_ref(&**addr).cast(),
                        *len,
                    )
                };
                match counted(rc) {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(err)),
                    Ok(n) => Attempt::Done(Ok(StepOutcome::Bytes(n))),
                }
            }
            WaiterKind::SendUdp { fd, meta } => {
                let bytes = buf.write_bytes();
                let (mut addr, addr_len) = udp::unix::sockaddr_from_addr(meta.peer);
                let mut iovec = libc::iovec {
                    iov_base: bytes.as_ptr().cast_mut().cast(),
                    iov_len: bytes.len(),
                };
                let mut cmsg = [0u64; UDP_CMSG_WORDS];
                // SAFETY: `libc::msghdr` is a C POD struct; all zeros is valid.
                let mut hdr: libc::msghdr = unsafe { zeroed() };
                hdr.msg_name = std::ptr::from_mut(&mut addr).cast();
                hdr.msg_namelen = addr_len;
                hdr.msg_iov = std::ptr::from_mut(&mut iovec);
                hdr.msg_iovlen = 1 as _;
                udp::unix::encode_send_cmsgs(&mut hdr, &mut cmsg, meta);
                // SAFETY: `hdr` references stack-local `addr`, `iovec`, `cmsg`, and live `bytes`.
                let rc = unsafe {
                    libc::sendmsg(*fd, &raw const hdr, libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL)
                };
                match counted(rc) {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(udp::unix::map_send_error(
                        err,
                        meta.gso_stride.is_some(),
                    ))),
                    Ok(n) => Attempt::Done(Ok(StepOutcome::Bytes(n))),
                }
            }
            WaiterKind::RecvUdp { fd } => {
                let bytes = buf.bytes_mut();
                // SAFETY: `sockaddr_storage` and `msghdr` are C POD structs.
                let mut addr: libc::sockaddr_storage = unsafe { zeroed() };
                let mut iovec = libc::iovec {
                    iov_base: bytes.as_mut_ptr().cast(),
                    iov_len: bytes.len(),
                };
                let mut cmsg = [0u64; UDP_CMSG_WORDS];
                // SAFETY: as above.
                let mut hdr: libc::msghdr = unsafe { zeroed() };
                hdr.msg_name = std::ptr::from_mut(&mut addr).cast();
                hdr.msg_namelen = size_of::<libc::sockaddr_storage>() as libc::socklen_t;
                hdr.msg_iov = std::ptr::from_mut(&mut iovec);
                hdr.msg_iovlen = 1 as _;
                hdr.msg_control = cmsg.as_mut_ptr().cast();
                hdr.msg_controllen = UDP_CMSG_BYTES as _;
                // SAFETY: `hdr` references live writable buffers for non-blocking `recvmsg`.
                let rc = unsafe { libc::recvmsg(*fd, &raw mut hdr, libc::MSG_DONTWAIT) };
                match counted(rc) {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(err)),
                    Ok(n) => Attempt::Done(
                        udp::unix::decode_recv_msg(&addr, &hdr, n).map(StepOutcome::UdpRecv),
                    ),
                }
            }
            WaiterKind::RecvTls { fd } => {
                let bytes = buf.bytes_mut();
                let mut iovec = libc::iovec {
                    iov_base: bytes.as_mut_ptr().cast(),
                    iov_len: bytes.len(),
                };
                let mut cmsg = [0u64; TLS_CMSG_WORDS];
                // SAFETY: `msghdr` is a C POD struct; all zeros is valid.
                let mut hdr: libc::msghdr = unsafe { zeroed() };
                hdr.msg_iov = std::ptr::from_mut(&mut iovec);
                hdr.msg_iovlen = 1 as _;
                hdr.msg_control = cmsg.as_mut_ptr().cast();
                hdr.msg_controllen = TLS_CMSG_BYTES as _;
                // SAFETY: `hdr` references live writable buffers for non-blocking `recvmsg`.
                let rc = unsafe { libc::recvmsg(*fd, &raw mut hdr, libc::MSG_DONTWAIT) };
                match counted(rc) {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(err)),
                    Ok(n) => Attempt::Done(
                        ktls::unix::decode_tls_recv_msg(&hdr, n)
                            .map(|(n, rt)| StepOutcome::TlsRecv(n, rt)),
                    ),
                }
            }
            WaiterKind::SendTlsControl { fd, record_type } => {
                let bytes = buf.write_bytes();
                let mut iovec = libc::iovec {
                    iov_base: bytes.as_ptr().cast_mut().cast(),
                    iov_len: bytes.len(),
                };
                let mut cmsg = [0u64; TLS_CMSG_WORDS];
                // SAFETY: `msghdr` is a C POD struct; all zeros is valid.
                let mut hdr: libc::msghdr = unsafe { zeroed() };
                hdr.msg_iov = std::ptr::from_mut(&mut iovec);
                hdr.msg_iovlen = 1 as _;
                ktls::unix::encode_tls_set_record_type(&mut hdr, &mut cmsg, *record_type);
                // SAFETY: `hdr` references stack-local `iovec`, `cmsg`, and live `bytes`.
                let rc = unsafe {
                    libc::sendmsg(*fd, &raw const hdr, libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL)
                };
                match counted(rc) {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(err)),
                    Ok(0) if !bytes.is_empty() => {
                        Attempt::Done(Err(io::Error::from(io::ErrorKind::WriteZero)))
                    }
                    Ok(n) => Attempt::Done(Ok(StepOutcome::Bytes(n))),
                }
            }
            WaiterKind::StreamRead {
                fd,
                buf_offset,
                len,
            } => {
                let rest = &mut buf.bytes_mut()[*buf_offset..];
                let n = rest.len().min(*len).min(self.max_piece);
                let ptr = rest.as_mut_ptr().cast();
                // SAFETY: `rest` is live writable memory of at least `n` bytes.
                let rc = nonblocking(*fd, || unsafe { libc::read(*fd, ptr, n) });
                match rc {
                    Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                    Err(err) => Attempt::Done(Err(err)),
                    Ok(moved) => Attempt::Done(Ok(StepOutcome::Bytes(moved))),
                }
            }
            WaiterKind::StreamWrite {
                fd,
                buf_offset,
                len,
            } => {
                let rest = &buf.write_bytes()[*buf_offset..];
                let mut n = rest.len().min(*len).min(self.max_piece);
                match flags_of(*fd) {
                    Ok(flags) => {
                        if flags & libc::O_NONBLOCK == 0 {
                            n = n.min(PIPE_BUF);
                        }
                        // SAFETY: `rest` is live readable memory of at least `n` bytes.
                        let rc = counted(unsafe { libc::write(*fd, rest.as_ptr().cast(), n) });
                        match rc {
                            Err(err) if would_block(&err) || interrupted(&err) => Attempt::Pending,
                            Err(err) => Attempt::Done(Err(err)),
                            Ok(moved) => Attempt::Done(Ok(StepOutcome::Bytes(moved))),
                        }
                    }
                    Err(err) => Attempt::Done(Err(err)),
                }
            }
        }
    }

    fn drain_cancelled(
        &self,
        state: &mut EpollState,
        completions: &mut CompletionBatch,
        limit: u64,
    ) {
        let mut to_cancel = Vec::new();
        for (slot, waiter) in state.waiters.iter() {
            if self.is_slot_cancelled(waiter.slot) {
                to_cancel.push(slot);
            }
        }
        for slot in to_cancel {
            if let Some(waiter) = state.remove_waiter(slot) {
                self.clear_cancel_word(waiter.slot);
                let moved = waiter.kind.moved_before();
                let item = ReadyCompletion {
                    buf: waiter.buf,
                    result: Err(Cancelled::error(moved)),
                    target: waiter.target,
                };
                if (completions.len() as u64) < limit {
                    completions.push(item);
                } else {
                    state.ready.push_back(item);
                }
            }
        }
    }

    fn expire_deadlines(
        &self,
        state: &mut EpollState,
        now: Instant,
        completions: &mut CompletionBatch,
        limit: u64,
    ) {
        let mut expired = Vec::new();
        let mut next_earliest: Option<Instant> = None;
        for (slot, waiter) in state.waiters.iter() {
            if let Some(dl) = waiter.deadline {
                if now >= dl {
                    expired.push(slot);
                } else {
                    next_earliest = Some(next_earliest.map_or(dl, |cur| cur.min(dl)));
                }
            }
        }
        state.earliest_deadline = next_earliest;
        for slot in expired {
            if let Some(waiter) = state.remove_waiter(slot) {
                self.clear_cancel_word(waiter.slot);
                let moved = waiter.kind.moved_before();
                let item = ReadyCompletion {
                    buf: waiter.buf,
                    result: Err(LimitPassed::error(moved)),
                    target: waiter.target,
                };
                if (completions.len() as u64) < limit {
                    completions.push(item);
                } else {
                    state.ready.push_back(item);
                }
            }
        }
    }
}

fn connect_start(fd: RawFd, to: std::net::SocketAddr) -> Result<Option<Restore>, io::Error> {
    let flags = flags_of(fd)?;
    let blocking = flags & libc::O_NONBLOCK == 0;
    let mut restore = Restore {
        fd,
        flags: blocking.then_some(flags),
    };
    if blocking {
        // SAFETY: plain `fcntl(F_SETFL)` on the caller's socket.
        if unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) } < 0 {
            restore.flags = None;
            return Err(last_error());
        }
    }
    let (addr, len) = socket_address(to);
    // SAFETY: `addr` holds `len` bytes of a valid socket address.
    let rc = unsafe { libc::connect(fd, from_ref(&*addr).cast(), len) };
    if rc == 0 {
        return Ok(None);
    }
    let error = last_error();
    if error.raw_os_error() == Some(libc::EINPROGRESS) || interrupted(&error) {
        Ok(Some(restore))
    } else {
        Err(error)
    }
}

fn connect_check(fd: RawFd) -> io::Result<StepOutcome> {
    let mut code: libc::c_int = 0;
    let mut size = size_of::<libc::c_int>() as libc::socklen_t;
    // SAFETY: `code` and `size` are valid writable storage for `getsockopt(SO_ERROR)`.
    let rc = unsafe {
        libc::getsockopt(
            fd,
            libc::SOL_SOCKET,
            libc::SO_ERROR,
            (&raw mut code).cast(),
            &raw mut size,
        )
    };
    if rc < 0 {
        Err(last_error())
    } else if code != 0 {
        Err(io::Error::from_raw_os_error(code))
    } else {
        Ok(StepOutcome::Unit)
    }
}

fn is_regular(path: &CString) -> bool {
    // SAFETY: `libc::stat` is a C POD struct; all zeros is valid.
    let mut stat: libc::stat = unsafe { zeroed() };
    // SAFETY: `path` is NUL-terminated and `stat` is valid writable storage.
    unsafe {
        libc::stat(path.as_ptr(), &raw mut stat) == 0
            && stat.st_mode & libc::S_IFMT == libc::S_IFREG
    }
}

fn is_fifo(path: &CString) -> bool {
    // SAFETY: `libc::stat` is a C POD struct; all zeros is valid.
    let mut stat: libc::stat = unsafe { zeroed() };
    // SAFETY: `path` is NUL-terminated and `stat` is valid writable storage.
    unsafe {
        libc::stat(path.as_ptr(), &raw mut stat) == 0
            && stat.st_mode & libc::S_IFMT == libc::S_IFIFO
    }
}

/// Non-blocking `open(2)` that never holds a worker on a FIFO or leased file, then clears
/// `O_NONBLOCK` unless the caller asked for it.
fn open_blocking(path: &CString, flags: i32, mode: libc::mode_t) -> BlockingStepResult {
    // SAFETY: `path` is a live NUL-terminated string.
    let fd = unsafe {
        libc::open(
            path.as_ptr(),
            flags | libc::O_CLOEXEC | libc::O_NONBLOCK,
            libc::c_uint::from(mode),
        )
    };
    if fd < 0 {
        let error = last_error();
        if flags & libc::O_NONBLOCK != 0 {
            return BlockingStepResult::Error(error);
        }
        if error.raw_os_error() == Some(libc::ENXIO) && is_fifo(path) {
            return BlockingStepResult::WouldBlock;
        }
        if would_block(&error) && is_regular(path) {
            return BlockingStepResult::WouldBlock;
        }
        return BlockingStepResult::Error(error);
    }
    if flags & libc::O_NONBLOCK == 0 {
        // SAFETY: `fd` was just opened by `open(2)` and belongs exclusively to this call.
        let failed = unsafe {
            let current = libc::fcntl(fd, libc::F_GETFL);
            current < 0 || libc::fcntl(fd, libc::F_SETFL, current & !libc::O_NONBLOCK) < 0
        };
        if failed {
            let error = last_error();
            // SAFETY: `fd` belongs exclusively here and is closed once on failure.
            unsafe { libc::close(fd) };
            return BlockingStepResult::Error(error);
        }
    }
    BlockingStepResult::Done(StepOutcome::Handle(fd as usize))
}

impl Transport for EpollTransport {
    fn backend(&self) -> IoBackend {
        IoBackend::Positional
    }

    fn timelines(&self) -> Vec<Arc<dyn Timeline>> {
        vec![self.timeline.clone()]
    }

    fn uses_blocking_fs(&self) -> bool {
        true
    }

    fn has_aux_pending(&self) -> bool {
        self.cancel_pending.load(Ordering::Acquire)
            || self.ready_count.load(Ordering::Acquire) > 0
            || self.busy_seen.load(Ordering::Acquire)
    }

    fn poll_has_more(&self, _reaped: usize) -> bool {
        self.poll_saturated.load(Ordering::Acquire)
    }

    fn try_submit_primitive<'a>(
        &self,
        op: PrimitiveOp,
        mut buf: Buf,
        limit: Option<Duration>,
        binder: Option<CancelBinder>,
        target: CompletionTarget<'a>,
    ) -> Result<OpId, SubmitPrimitiveError<'a>> {
        if self.abandoned.load(Ordering::Acquire) {
            return Err(SubmitPrimitiveError::Io {
                error: io::Error::new(io::ErrorKind::BrokenPipe, "engine closed"),
                op,
                buf,
                target,
            });
        }
        if matches!(target, CompletionTarget::Host { .. }) {
            return Err(SubmitPrimitiveError::Io {
                error: io::Error::new(
                    io::ErrorKind::Unsupported,
                    "epoll transport does not accept host completion targets",
                ),
                op,
                buf,
                target,
            });
        }
        // Validate op kind before entering state so unsupported ops fail deterministically even
        // under contention and before committing a slot or minting a Stepped gate.
        let is_connect = matches!(op, PrimitiveOp::Connect { .. });
        let is_stream_write = matches!(op, PrimitiveOp::WritePiece { .. });
        let supported = matches!(
            op,
            PrimitiveOp::SendPiece { .. }
                | PrimitiveOp::SendVectoredPiece { .. }
                | PrimitiveOp::Recv { .. }
                | PrimitiveOp::Accept { .. }
                | PrimitiveOp::Connect { .. }
                | PrimitiveOp::SendTo { .. }
                | PrimitiveOp::SendUdp { .. }
                | PrimitiveOp::RecvUdp { .. }
                | PrimitiveOp::RecvTls { .. }
                | PrimitiveOp::SendTlsControl { .. }
                | PrimitiveOp::ReadPiece { .. }
                | PrimitiveOp::WritePiece { .. }
        );
        if !supported {
            return Err(SubmitPrimitiveError::Io {
                error: io::Error::new(
                    io::ErrorKind::Unsupported,
                    "operation is not a non-blocking socket primitive on epoll transport",
                ),
                op,
                buf,
                target,
            });
        }
        let Some(mut guard) = self.state.try_enter() else {
            self.busy_seen.store(true, Ordering::SeqCst);
            return Err(SubmitPrimitiveError::Busy { op, buf, target });
        };
        if self.abandoned.load(Ordering::Acquire) {
            self.exit_state(guard, false);
            return Err(SubmitPrimitiveError::Io {
                error: io::Error::new(io::ErrorKind::BrokenPipe, "engine closed"),
                op,
                buf,
                target,
            });
        }
        let state = &mut **guard;

        let slot = state.waiters.next_index();
        if slot >= state.waiters.capacity() {
            self.exit_state(guard, true);
            return Err(SubmitPrimitiveError::Busy { op, buf, target });
        }
        let token = self.alloc_token_and_word(state, slot as u32);
        let tid = OpId::new(self.id, slot as u32, token);

        // Bind transport OpId strictly before running the syscall or publishing the waiter.
        let raced_cancel = binder.is_some_and(|b| b.bind(tid));

        // Committed: mint any Stepped gate only after every Busy/Io refusal check passed.
        let waiter_target = match target {
            CompletionTarget::Direct(direct) => WaiterTarget::Direct(direct),
            CompletionTarget::Stepped { slot, gate } => WaiterTarget::Stepped {
                slot,
                gate: gate.take(),
            },
            CompletionTarget::Host { .. } => unreachable!("host target rejected above"),
        };

        let moved_before = match &op {
            PrimitiveOp::SendPiece { buf_offset, .. }
            | PrimitiveOp::SendVectoredPiece { buf_offset, .. }
            | PrimitiveOp::ReadPiece { buf_offset, .. }
            | PrimitiveOp::WritePiece { buf_offset, .. } => *buf_offset,
            _ => 0,
        };

        if raced_cancel {
            self.clear_cancel_word(slot as u32);
            state.ready.push_back(ReadyCompletion {
                buf,
                result: Err(Cancelled::error(moved_before)),
                target: waiter_target,
            });
            self.sync_counts(state);
            self.exit_state(guard, true);
            return Ok(tid);
        }

        if let Some(d) = limit
            && d.is_zero()
        {
            self.clear_cancel_word(slot as u32);
            state.ready.push_back(ReadyCompletion {
                buf,
                result: Err(LimitPassed::error(moved_before)),
                target: waiter_target,
            });
            self.sync_counts(state);
            self.exit_state(guard, true);
            return Ok(tid);
        }

        let deadline = limit.map(|d| self.clock.now() + d);

        let kind = if is_connect {
            let PrimitiveOp::Connect { sock, to } = op else {
                unreachable!();
            };
            match connect_start(sock as RawFd, to) {
                Ok(None) => {
                    self.clear_cancel_word(slot as u32);
                    state.ready.push_back(ReadyCompletion {
                        buf,
                        result: Ok(StepOutcome::Unit),
                        target: waiter_target,
                    });
                    self.sync_counts(state);
                    self.exit_state(guard, true);
                    return Ok(tid);
                }
                Ok(Some(restore)) => WaiterKind::Connect {
                    fd: sock as RawFd,
                    _restore: restore,
                },
                Err(err) => {
                    self.clear_cancel_word(slot as u32);
                    state.ready.push_back(ReadyCompletion {
                        buf,
                        result: Err(err),
                        target: waiter_target,
                    });
                    self.sync_counts(state);
                    self.exit_state(guard, true);
                    return Ok(tid);
                }
            }
        } else {
            let kind = match op {
                PrimitiveOp::SendPiece {
                    sock,
                    buf_offset,
                    len,
                } => WaiterKind::Send {
                    fd: sock as RawFd,
                    buf_offset,
                    len,
                },
                PrimitiveOp::SendVectoredPiece {
                    sock,
                    buf_offset,
                    len,
                } => WaiterKind::SendVectored {
                    fd: sock as RawFd,
                    buf_offset,
                    len,
                },
                PrimitiveOp::Recv { sock } => WaiterKind::Recv { fd: sock as RawFd },
                PrimitiveOp::Accept { listener } => WaiterKind::Accept {
                    fd: listener as RawFd,
                },
                PrimitiveOp::SendTo { sock, to } => {
                    let (addr, len) = socket_address(to);
                    WaiterKind::SendTo {
                        fd: sock as RawFd,
                        addr,
                        len,
                    }
                }
                PrimitiveOp::SendUdp { sock, meta } => WaiterKind::SendUdp {
                    fd: sock as RawFd,
                    meta,
                },
                PrimitiveOp::RecvUdp { sock } => WaiterKind::RecvUdp { fd: sock as RawFd },
                PrimitiveOp::RecvTls { sock } => WaiterKind::RecvTls { fd: sock as RawFd },
                PrimitiveOp::SendTlsControl { sock, record_type } => WaiterKind::SendTlsControl {
                    fd: sock as RawFd,
                    record_type,
                },
                PrimitiveOp::ReadPiece {
                    file,
                    buf_offset,
                    len,
                    ..
                } => WaiterKind::StreamRead {
                    fd: file as RawFd,
                    buf_offset,
                    len,
                },
                PrimitiveOp::WritePiece {
                    file,
                    buf_offset,
                    len,
                    ..
                } => WaiterKind::StreamWrite {
                    fd: file as RawFd,
                    buf_offset,
                    len,
                },
                _ => unreachable!("unsupported op filtered above"),
            };

            // Never call `write(2)` on a blocking pipe before epoll reports `EPOLLOUT`.
            if !is_stream_write {
                if let Attempt::Done(result) = self.attempt_waiter(&kind, &mut buf) {
                    self.clear_cancel_word(slot as u32);
                    state.ready.push_back(ReadyCompletion {
                        buf,
                        result,
                        target: waiter_target,
                    });
                    self.sync_counts(state);
                    self.exit_state(guard, true);
                    return Ok(tid);
                }
            } else if let Err(err) = flags_of(kind.fd_and_dir().0) {
                self.clear_cancel_word(slot as u32);
                state.ready.push_back(ReadyCompletion {
                    buf,
                    result: Err(err),
                    target: waiter_target,
                });
                self.sync_counts(state);
                self.exit_state(guard, true);
                return Ok(tid);
            }
            kind
        };

        // Check if cancellation raced during the immediate syscall attempt.
        if self.is_slot_cancelled(slot as u32) {
            drop(kind);
            self.clear_cancel_word(slot as u32);
            state.ready.push_back(ReadyCompletion {
                buf,
                result: Err(Cancelled::error(moved_before)),
                target: waiter_target,
            });
            self.sync_counts(state);
            self.exit_state(guard, true);
            return Ok(tid);
        }

        let (fd, dir) = kind.fd_and_dir();
        let inserted = state.waiters.insert(Waiter {
            slot: slot as u32,
            token,
            kind,
            buf,
            target: waiter_target,
            deadline,
            fd,
            dir,
            in_epoll: false,
            link: ListLink::new(),
        });
        let inserted = match inserted {
            Ok(inserted) => inserted,
            Err(waiter) => {
                self.clear_cancel_word(waiter.slot);
                state.ready.push_back(ReadyCompletion {
                    buf: waiter.buf,
                    result: Err(io::Error::other("epoll waiter capacity exhausted")),
                    target: waiter.target,
                });
                self.sync_counts(state);
                self.exit_state(guard, true);
                return Ok(tid);
            }
        };
        debug_assert_eq!(inserted, slot, "waiter inserted at precomputed next_index");

        if let Some(dl) = deadline {
            state.timed_count += 1;
            state.earliest_deadline = Some(state.earliest_deadline.map_or(dl, |cur| cur.min(dl)));
        }
        state.attach_epoll(inserted, fd, dir);
        self.sync_counts(state);
        self.exit_state(guard, true);
        Ok(tid)
    }

    fn cancel(&self, id: OpId) {
        if id.engine() != self.id || id.token() == 0 || (id.token() & 1) != 0 {
            return;
        }
        let slot = id.lane();
        let Some(word) = self.cancel_word(slot) else {
            return;
        };
        let expected = id.token();
        if word
            .compare_exchange(expected, expected | 1, Ordering::SeqCst, Ordering::Acquire)
            .is_err()
        {
            return;
        }
        if let Some(mut guard) = self.state.try_enter() {
            let state = &mut **guard;
            if state
                .waiters
                .get(slot as usize)
                .is_some_and(|w| w.token == expected)
                && let Some(waiter) = state.remove_waiter(slot as usize)
            {
                self.clear_cancel_word(slot);
                let moved = waiter.kind.moved_before();
                state.ready.push_back(ReadyCompletion {
                    buf: waiter.buf,
                    result: Err(Cancelled::error(moved)),
                    target: waiter.target,
                });
                self.sync_counts(state);
            }
            self.exit_state(guard, true);
        } else {
            self.cancel_pending.store(true, Ordering::SeqCst);
        }
    }

    fn poll_partition(&self, _partition: usize, limit: u64, sink: &mut dyn PollEmit) -> usize {
        if limit == 0 {
            return 0;
        }
        if self.abandoned.load(Ordering::Acquire) {
            self.abandon_all();
            return 0;
        }
        if self.registered_sockets.load(Ordering::Acquire) == 0
            && self.ready_count.load(Ordering::Acquire) == 0
            && !self.cancel_pending.load(Ordering::Acquire)
        {
            if self.busy_seen.swap(false, Ordering::SeqCst) {
                self.timeline.advance(1);
            }
            return 0;
        }
        let Some(mut guard) = self.state.try_enter() else {
            return 0;
        };
        let state = &mut **guard;
        let mut completions = CompletionBatch::new();

        // 1. Drain already-completed operations (immediate syscalls or uncontended cancels).
        while (completions.len() as u64) < limit {
            let Some(item) = state.ready.pop_front() else {
                break;
            };
            completions.push(item);
        }

        // 2. Drain any cancellations that arrived while `EpollState` was contended.
        if self.cancel_pending.swap(false, Ordering::SeqCst) {
            self.drain_cancelled(state, &mut completions, limit);
        }

        // 3. Expire bounded deadlines (O(1) when none are due).
        if let Some(earliest) = state.earliest_deadline {
            let now = self.clock.now();
            if now >= earliest {
                self.expire_deadlines(state, now, &mut completions, limit);
            }
        }

        // 4. Step any non-epollable fds (`EPERM` fallback) without touching `epoll_wait`.
        if !state.non_epollable.is_empty() && (completions.len() as u64) < limit {
            let slots = std::mem::take(&mut state.non_epollable);
            let mut still_pending = Vec::new();
            for slot in slots {
                if (completions.len() as u64) >= limit {
                    still_pending.push(slot);
                    continue;
                }
                let Some(waiter) = state.waiters.get_mut(slot) else {
                    continue;
                };
                match self.attempt_waiter(&waiter.kind, &mut waiter.buf) {
                    Attempt::Done(result) => {
                        if let Some(done) = state.remove_waiter(slot) {
                            self.clear_cancel_word(done.slot);
                            completions.push(ReadyCompletion {
                                buf: done.buf,
                                result,
                                target: done.target,
                            });
                        }
                    }
                    Attempt::Pending => still_pending.push(slot),
                }
            }
            state.non_epollable.extend(still_pending);
        }

        // 5. Poll `epoll_wait(..., 0)` only when sockets are registered and budget remains.
        let mut epoll_saturated = false;
        if state.fd_table.is_empty() {
            state.epoll.clear_buffered();
        } else if (completions.len() as u64) < limit {
            let mut fallback_slots = Vec::new();
            if state.peek_buffered_ready().is_none() {
                #[cfg(test)]
                {
                    self.readiness_calls.fetch_add(1, Ordering::Relaxed);
                    self.entries.store(state.fd_table.len(), Ordering::Relaxed);
                }
                match state.epoll.wait_nonblocking() {
                    Ok(found) => {
                        epoll_saturated = found == state.epoll.events.len();
                    }
                    Err(err) if interrupted(&err) => {}
                    Err(_) => {
                        for entry in state.fd_table.values() {
                            for head in [entry.readers.front(), entry.writers.front()] {
                                let mut cursor = head;
                                while let Some(slot) = cursor {
                                    if fallback_slots.len() as u64 >= limit {
                                        break;
                                    }
                                    fallback_slots.push(slot);
                                    cursor = state.waiters.get(slot).and_then(|w| w.link.next());
                                }
                            }
                        }
                    }
                }
            }

            for slot in fallback_slots {
                if (completions.len() as u64) >= limit {
                    break;
                }
                #[cfg(test)]
                self.readiness_entries_examined
                    .fetch_add(1, Ordering::Relaxed);
                let Some(waiter) = state.waiters.get_mut(slot) else {
                    continue;
                };
                if let Attempt::Done(result) = self.attempt_waiter(&waiter.kind, &mut waiter.buf)
                    && let Some(done) = state.remove_waiter(slot)
                {
                    self.clear_cancel_word(done.slot);
                    completions.push(ReadyCompletion {
                        buf: done.buf,
                        result,
                        target: done.target,
                    });
                }
            }

            while (completions.len() as u64) < limit {
                let Some((fd, generation, dir)) = state.peek_buffered_ready() else {
                    break;
                };
                let mut idle = false;
                while (completions.len() as u64) < limit {
                    let slot = match state.fd_table.get(&fd) {
                        Some(entry) if entry.generation == generation => {
                            let Some(slot) = entry.list(dir).front() else {
                                break;
                            };
                            slot
                        }
                        _ => break,
                    };
                    #[cfg(test)]
                    self.readiness_entries_examined
                        .fetch_add(1, Ordering::Relaxed);

                    let waiter = state
                        .waiters
                        .get_mut(slot)
                        .expect("linked waiter slot exists");
                    let outcome = if self.is_slot_cancelled(waiter.slot) {
                        Attempt::Done(Err(Cancelled::error(waiter.kind.moved_before())))
                    } else if waiter.deadline.is_some_and(|dl| self.clock.now() >= dl) {
                        Attempt::Done(Err(LimitPassed::error(waiter.kind.moved_before())))
                    } else {
                        self.attempt_waiter(&waiter.kind, &mut waiter.buf)
                    };
                    match outcome {
                        Attempt::Done(result) => {
                            let done = state
                                .remove_waiter(slot)
                                .expect("completed waiter slot exists");
                            self.clear_cancel_word(done.slot);
                            completions.push(ReadyCompletion {
                                buf: done.buf,
                                result,
                                target: done.target,
                            });
                        }
                        Attempt::Pending => {
                            if let Some(entry) = state.fd_table.get_mut(&fd) {
                                let list = entry.list_mut(dir);
                                list.move_to_back(&mut state.waiters, slot, |w| &mut w.link);
                            }
                            idle = true;
                            break;
                        }
                    }
                }
                if idle || (completions.len() as u64) < limit {
                    state.clear_buffered_dir(dir);
                }
            }
        }

        let has_more =
            epoll_saturated || !state.ready.is_empty() || state.peek_buffered_ready().is_some();
        self.poll_saturated.store(has_more, Ordering::Release);
        self.sync_counts(state);
        if self.exit_state(guard, false) {
            drop(completions);
            return 0;
        }

        let reaped = completions.len();
        let mut batch = completions
            .reusable
            .drain(..)
            .chain(completions.overflow.drain(..));
        let last = batch.next_back();
        for item in batch {
            item.deliver(sink);
        }
        let _ = COMPLETION_SCRATCH.try_with(|scratch| {
            let spare = scratch.take();
            scratch.set(if spare.capacity() > completions.reusable.capacity() {
                spare
            } else {
                completions.reusable
            });
        });
        if let Some(item) = last {
            item.deliver(sink);
        }
        let saw_busy = self.busy_seen.swap(false, Ordering::SeqCst);
        if reaped > 0 {
            self.timeline.advance(reaped as u64);
        } else if saw_busy {
            self.timeline.advance(1);
        }
        reaped
    }

    fn execute_blocking_step(&self, op: &PrimitiveOp, buf: Option<&mut Buf>) -> BlockingStepResult {
        #[cfg(test)]
        self.blocking_steps.fetch_add(1, Ordering::Relaxed);

        match op {
            PrimitiveOp::ReadPiece {
                file,
                offset,
                buf_offset,
                len,
            } => {
                let buf = buf.expect("ReadPiece carries a buffer");
                let rest = &mut buf.bytes_mut()[*buf_offset..];
                let n = rest.len().min(*len).min(self.max_piece);
                // SAFETY: `rest` is live writable memory of at least `n` bytes.
                let rc = unsafe {
                    libc::pread(
                        *file as RawFd,
                        rest.as_mut_ptr().cast(),
                        n,
                        *offset as libc::off_t,
                    )
                };
                match counted(rc) {
                    Ok(moved) => BlockingStepResult::Done(StepOutcome::Bytes(moved)),
                    Err(err) => BlockingStepResult::Error(err),
                }
            }
            PrimitiveOp::WritePiece {
                file,
                offset,
                buf_offset,
                len,
            } => {
                let buf = buf.expect("WritePiece carries a buffer");
                let rest = &buf.write_bytes()[*buf_offset..];
                let n = rest.len().min(*len).min(self.max_piece);
                // SAFETY: `rest` is live readable memory of at least `n` bytes.
                let rc = unsafe {
                    libc::pwrite(
                        *file as RawFd,
                        rest.as_ptr().cast(),
                        n,
                        *offset as libc::off_t,
                    )
                };
                match counted(rc) {
                    Ok(moved) => BlockingStepResult::Done(StepOutcome::Bytes(moved)),
                    Err(err) => BlockingStepResult::Error(err),
                }
            }
            PrimitiveOp::Open { path, spec } => match c_path(path) {
                Ok(cstr) => open_blocking(&cstr, open_flags(*spec), spec.unix_mode as libc::mode_t),
                Err(err) => BlockingStepResult::Error(err),
            },
            PrimitiveOp::OpenRaw { path, flags, mode } => match c_path(path) {
                Ok(cstr) => open_blocking(&cstr, *flags, *mode as libc::mode_t),
                Err(err) => BlockingStepResult::Error(err),
            },
            PrimitiveOp::OpenParentDir { path } | PrimitiveOp::OpenDir { path } => {
                match c_path(path) {
                    Ok(cstr) => {
                        // SAFETY: `cstr` is a live NUL-terminated path.
                        let fd = unsafe {
                            libc::open(
                                cstr.as_ptr(),
                                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
                            )
                        };
                        if fd < 0 {
                            BlockingStepResult::Error(last_error())
                        } else {
                            BlockingStepResult::Done(StepOutcome::Handle(fd as usize))
                        }
                    }
                    Err(err) => BlockingStepResult::Error(err),
                }
            }
            PrimitiveOp::Rename { from, to } => match (c_path(from), c_path(to)) {
                (Ok(from_c), Ok(to_c)) => {
                    // SAFETY: both paths are live NUL-terminated strings.
                    if unsafe { libc::rename(from_c.as_ptr(), to_c.as_ptr()) } < 0 {
                        BlockingStepResult::Error(last_error())
                    } else {
                        BlockingStepResult::Done(StepOutcome::Unit)
                    }
                }
                (Err(err), _) | (_, Err(err)) => BlockingStepResult::Error(err),
            },
            PrimitiveOp::SyncDir { dir_fd } => {
                // SAFETY: `dir_fd` is an open directory descriptor owned by this operation.
                if unsafe { libc::fsync(*dir_fd as RawFd) } < 0 {
                    BlockingStepResult::Error(last_error())
                } else {
                    BlockingStepResult::Done(StepOutcome::Unit)
                }
            }
            PrimitiveOp::CloseFd { fd } => {
                // SAFETY: `fd` is owned by the staged workflow cleanup path. On Linux `close(2)`
                // releases the descriptor even on `EINTR` and must not be retried.
                if unsafe { libc::close(*fd as RawFd) } < 0 {
                    let err = last_error();
                    if interrupted(&err) {
                        BlockingStepResult::Done(StepOutcome::Unit)
                    } else {
                        BlockingStepResult::Error(err)
                    }
                } else {
                    BlockingStepResult::Done(StepOutcome::Unit)
                }
            }
            PrimitiveOp::Mkdir { path, unix_mode } => match c_path(path) {
                Ok(cstr) => {
                    // SAFETY: `cstr` is a live NUL-terminated path.
                    if unsafe { libc::mkdir(cstr.as_ptr(), *unix_mode as libc::mode_t) } < 0 {
                        BlockingStepResult::Error(last_error())
                    } else {
                        BlockingStepResult::Done(StepOutcome::Unit)
                    }
                }
                Err(err) => BlockingStepResult::Error(err),
            },
            PrimitiveOp::ReadDirChunk { dir_fd } => match read_dir_chunk_linux(*dir_fd as RawFd) {
                Ok(outcome) => BlockingStepResult::Done(outcome),
                Err(err) => BlockingStepResult::Error(err),
            },
            PrimitiveOp::Ftruncate { file, len } => {
                // SAFETY: `file` is the caller's open fd and `len <= i64::MAX` was validated.
                if unsafe { libc::ftruncate64(*file as RawFd, *len as libc::off64_t) } < 0 {
                    BlockingStepResult::Error(last_error())
                } else {
                    BlockingStepResult::Done(StepOutcome::Unit)
                }
            }
            PrimitiveOp::FileLen { file } => {
                // SAFETY: `libc::stat` is plain integers; all zeros is valid.
                let mut stat: libc::stat = unsafe { zeroed() };
                // SAFETY: `stat` is valid writable storage for `fstat(2)`.
                if unsafe { libc::fstat(*file as RawFd, &raw mut stat) } < 0 {
                    BlockingStepResult::Error(last_error())
                } else {
                    match u64::try_from(stat.st_size) {
                        Ok(size) => BlockingStepResult::Done(StepOutcome::Len(size)),
                        Err(_) => {
                            BlockingStepResult::Error(io::Error::from_raw_os_error(libc::EOVERFLOW))
                        }
                    }
                }
            }
            PrimitiveOp::SyncFile { file, data_only } => {
                // SAFETY: `file` is the caller's open descriptor.
                let rc = unsafe {
                    if *data_only {
                        libc::fdatasync(*file as RawFd)
                    } else {
                        libc::fsync(*file as RawFd)
                    }
                };
                if rc < 0 {
                    BlockingStepResult::Error(last_error())
                } else {
                    BlockingStepResult::Done(StepOutcome::Unit)
                }
            }
            PrimitiveOp::Rmdir { path } => match c_path(path) {
                Ok(cstr) => {
                    // SAFETY: `cstr` is a live NUL-terminated path.
                    if unsafe { libc::rmdir(cstr.as_ptr()) } < 0 {
                        BlockingStepResult::Error(last_error())
                    } else {
                        BlockingStepResult::Done(StepOutcome::Unit)
                    }
                }
                Err(err) => BlockingStepResult::Error(err),
            },
            PrimitiveOp::Unlink { path } => match c_path(path) {
                Ok(cstr) => {
                    // SAFETY: `cstr` is a live NUL-terminated path.
                    if unsafe { libc::unlink(cstr.as_ptr()) } < 0 {
                        BlockingStepResult::Error(last_error())
                    } else {
                        BlockingStepResult::Done(StepOutcome::Unit)
                    }
                }
                Err(err) => BlockingStepResult::Error(err),
            },
            _ => BlockingStepResult::Error(io::Error::new(
                io::ErrorKind::Unsupported,
                "operation is not a blocking step on epoll transport",
            )),
        }
    }

    fn abandon_all(&self) {
        self.abandoned.store(true, Ordering::SeqCst);
        if let Some(mut guard) = self.state.try_enter() {
            let dropped = self.take_all_state(&mut guard);
            guard.release_seq_cst();
            drop(dropped);
        }
    }
}

impl EpollTransport {
    fn alloc_token_and_word(&self, state: &mut EpollState, slot: u32) -> u64 {
        let token = state.alloc_token();
        let word = self.cancel_word_or_init(slot);
        word.store(token, Ordering::Release);
        token
    }
}

#[cfg(test)]
#[path = "../tests/unit/positional.rs"]
mod tests;
