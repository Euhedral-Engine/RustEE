//! The positional backend of [`AsyncIo`], for Linux and Android where io_uring is refused.
//!
//! It owns no thread and waits for nothing. A submission only queues the operation; the work is done by the
//! reap frame that the `AsyncIo` pushes into the lattice, inside [`Engine::poll`]: each operation takes one
//! step per visit (one piece of a read or write, one non-blocking attempt of a socket call, or the whole of an
//! open, a rename or a length), and the operations that did not end go to the back of their line.
//!
//! Operations that wait for a descriptor (sockets, accept, pipes and the like) are registered in an
//! `epoll(7)` instance owned by this engine (one registration per distinct descriptor, with the union of
//! read and write interest across its waiting operations). Each visit makes at most one non-blocking
//! `epoll_wait(2)` call with a zero timeout and examines only the operations whose descriptors report ready
//! (`O(ready)` per reap; idle reaps examine zero waiting operations). Deadlines and open retries sit in
//! indexed min-heaps checked in `O(1)` when nothing is due. A visit makes at most
//! [`AsyncIoOptions::attempts_per_poll`] attempts, so nothing waits and idle waiting operations cost only
//! that single `epoll_wait(2)` call.
//!
//! Everything here is plain state of the one poll that is inside (`SourceCell`); only the queue of messages
//! from the submitting and canceling threads is shared.
#![allow(unsafe_code)]

use std::cell::Cell;
use std::collections::hash_map::Entry;
use std::collections::{HashMap, VecDeque};
use std::ffi::CString;
use std::io;
use std::mem::{replace, zeroed};
use std::os::fd::{AsRawFd, FromRawFd, IntoRawFd, OwnedFd, RawFd};
use std::ptr::{from_ref, null_mut};
#[cfg(test)]
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use euhedral_core::frames::FrameBox;
use euhedral_core::generics::SourceCell;
use euhedral_data_structures::collections::{IndexedHeap, ListHead, ListLink, Slab};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};

use super::ktls::{self, TLS_CMSG_BYTES, TLS_CMSG_WORDS, TlsRecordType};
use super::linux::{
    CreateDirAllStack, GETDENTS_BUF_LEN, dir_entry_kind_from_mode, getdents64_chunk,
    parse_getdents64,
};
use super::udp::{self, UDP_CMSG_BYTES, UDP_CMSG_WORDS, UdpRecvMeta, UdpSendMeta};
use super::uring::{c_path, open_flags, parent_dir_for, socket_address};
use super::{
    AsyncIoOptions, Buf, Cancelled, DirEntry, DirEntryKind, Engine, IoBackend, LimitPassed,
    MAX_IO_SLICES, MAX_PIECE, OpId, Request, SubmitRefused, Then, VectoredCursor,
    conclude as conclude_io, conclude_dir_list, conclude_tls_recv, conclude_udp_recv,
};

/// Slots per chunk of the queue of messages.
const INCOMING_CHUNK: usize = 256;
/// The most visits an open that cannot proceed yet (a FIFO with no reader, a leased file) lets pass between two
/// of its attempts. The wait doubles from one visit up to this.
const OPEN_RETRY_VISITS_MAX: u32 = 64;
/// Marks this engine's ids, so that an id of the io_uring engine is never taken for one of this.
const ID_MARK: u64 = 1 << 62;
/// Minimum preallocated `epoll_wait(2)` event batch size.
const EPOLL_BATCH_MIN: usize = 64;
/// Maximum preallocated `epoll_wait(2)` event batch size.
const EPOLL_BATCH_MAX: usize = 4096;

/// Epoll interest mask for read-side waiting operations (includes peer half-close).
const MASK_IN: u32 = (libc::EPOLLIN | libc::EPOLLRDHUP) as u32;
/// Epoll interest mask for write-side waiting operations.
const MASK_OUT: u32 = libc::EPOLLOUT as u32;
/// Epoll error and hang-up flags that wake both readers and writers.
const MASK_ERR_HUP: u32 = (libc::EPOLLERR | libc::EPOLLHUP) as u32;
/// Buffered event direction bit for read-side waiters.
const DIR_READ: u8 = 1 << 0;
/// Buffered event direction bit for write-side waiters.
const DIR_WRITE: u8 = 1 << 1;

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

fn clear_event_dir(ev: &mut libc::epoll_event, dir: Dir) {
    let mask = ev.events;
    ev.events = match dir {
        Dir::Read => mask & !MASK_IN,
        Dir::Write => mask & !MASK_OUT,
    };
}

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

/// The positional engine.
pub(super) struct Positional {
    id: u64,
    /// The next operation's token.
    next: AtomicU64,
    incoming: Producer<Message, Multi>,
    state: SourceCell<Box<State>>,
    /// The most bytes one step of a read, write or send moves; a test lowers it to force short ones.
    max_piece: usize,
    /// The most bytes one step of a write moves ([`AsyncIoOptions::write_piece`]).
    write_piece: usize,
    /// The most attempts one poll makes ([`AsyncIoOptions::attempts_per_poll`]).
    attempts_per_poll: usize,
    /// The most pieces of one read or write a poll moves in a row while other operations are also due
    /// ([`AsyncIoOptions::pieces_per_turn`]).
    pieces_per_turn: usize,
    /// How many `epoll_wait(2)` readiness calls the visits made (tests).
    #[cfg(test)]
    pub(super) readiness_calls: AtomicUsize,
    /// The distinct descriptors registered in epoll at the last readiness call (tests).
    #[cfg(test)]
    pub(super) entries: AtomicUsize,
    /// How many waiting operations the readiness step examined across visits (tests).
    #[cfg(test)]
    pub(super) readiness_entries_examined: AtomicUsize,
    /// Distinct descriptors currently registered in epoll at the end of the last visit (tests).
    #[cfg(test)]
    pub(super) registered_fds: AtomicUsize,
    /// How many attempts (steps) the visits made (tests).
    #[cfg(test)]
    pub(super) attempts: AtomicUsize,
    /// Synthetic monotonic offset added to `Instant::now()` for deterministic deadline tests.
    #[cfg(test)]
    clock_advance_ns: AtomicU64,
}

/// Owned `epoll(7)` instance with a preallocated event buffer and drain cursor (closed on drop).
struct Epoll {
    fd: OwnedFd,
    events: Vec<libc::epoll_event>,
    /// Index of the next unstepped buffered event in `events[..events_len]`.
    events_cursor: usize,
    /// Number of valid events returned by the last `epoll_wait(2)` call.
    events_len: usize,
    /// Direction bits (`DIR_READ` / `DIR_WRITE`) not yet stepped on `events[events_cursor]`.
    cursor_dirs: u8,
}

impl Epoll {
    fn new(batch: usize) -> io::Result<Self> {
        // SAFETY: `epoll_create1` takes only flags and returns a new descriptor or -1.
        let raw = unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) };
        if raw < 0 {
            return Err(last_error());
        }
        // SAFETY: `raw` is a fresh epoll descriptor just returned by `epoll_create1`, owned here alone.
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
        // SAFETY: `self.fd` is a live epoll descriptor and `event` is valid for the call.
        let rc = unsafe { libc::epoll_ctl(self.fd.as_raw_fd(), op, fd, &raw mut event) };
        if rc < 0 { Err(last_error()) } else { Ok(()) }
    }

    fn add(&self, fd: RawFd, generation: u32, mask: u32) -> io::Result<()> {
        self.ctl(libc::EPOLL_CTL_ADD, fd, generation, mask)
    }

    fn modify(&self, fd: RawFd, generation: u32, mask: u32) -> io::Result<()> {
        self.ctl(libc::EPOLL_CTL_MOD, fd, generation, mask)
    }

    /// Registers or updates `fd` in epoll from `registered` to `desired` (`desired != 0`), handling
    /// `EEXIST` on `ADD` and `ENOENT` on `MOD` across descriptor reuse.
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

    /// Removes `fd` from the epoll interest list; `EBADF` and `ENOENT` are expected if the descriptor was
    /// already closed and auto-removed by the kernel.
    fn delete(&self, fd: RawFd) {
        let mut event = libc::epoll_event { events: 0, u64: 0 };
        // SAFETY: `self.fd` is a live epoll descriptor and `event` is valid for the call.
        unsafe { libc::epoll_ctl(self.fd.as_raw_fd(), libc::EPOLL_CTL_DEL, fd, &raw mut event) };
    }

    fn clear_buffered(&mut self) {
        self.events_cursor = 0;
        self.events_len = 0;
        self.cursor_dirs = 0;
    }

    fn has_buffered(&self) -> bool {
        self.events_cursor < self.events_len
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
        // SAFETY: `self.fd` is a live epoll descriptor, `self.events` is a valid buffer of
        // `self.events.len()` entries, and a zero timeout never waits.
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

/// Direction a waiting operation listens for on its descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Dir {
    Read,
    Write,
}

/// Which queue or wait structure owns an operation right now.
#[derive(Clone, Copy, PartialEq, Eq)]
enum OpState {
    /// Queued in `State::due` (ready to be stepped on the current or next visit).
    Due,
    /// Waiting in `State::fd_table[fd]` (`readers` or `writers`).
    Waiting { fd: RawFd, dir: Dir },
    /// Backing off in `State::backoffs` (an `Open` waiting for a FIFO reader or lease break).
    Backoff,
}

/// Per-descriptor readiness state and waiting operations.
struct FdEntry {
    readers: ListHead,
    writers: ListHead,
    /// Monotonic generation packed into `epoll_event.u64` to reject stale buffered events across
    /// descriptor completion, cancellation, or reuse.
    generation: u32,
    /// Epoll event mask currently registered with the kernel (0 when not yet registered).
    registered: u32,
    /// Whether this descriptor is already queued in `State::dirty_fds`.
    dirty: bool,
}

impl FdEntry {
    fn new(generation: u32) -> Self {
        Self {
            readers: ListHead::new(),
            writers: ListHead::new(),
            generation,
            registered: 0,
            dirty: false,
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

/// Dense slab of live operations with `O(1)` token lookup and intrusive list helpers.
struct OpSlab {
    slots: Slab<Op>,
    by_token: HashMap<u64, usize>,
}

impl OpSlab {
    fn new() -> Self {
        Self {
            slots: Slab::new(),
            by_token: HashMap::new(),
        }
    }

    fn insert(&mut self, op: Op) -> usize {
        let token = op.token;
        let slot = self.slots.insert(op);
        self.by_token.insert(token, slot);
        slot
    }

    fn remove(&mut self, slot: usize) -> Op {
        let op = self.slots.remove(slot).expect("removing an occupied slot");
        debug_assert!(!op.link.is_linked());
        self.by_token.remove(&op.token);
        op
    }

    fn slot_of_token(&self, token: u64) -> Option<usize> {
        self.by_token.get(&token).copied()
    }

    fn get(&self, slot: usize) -> &Op {
        self.slots.get(slot).expect("occupied operation slot")
    }

    fn get_mut(&mut self, slot: usize) -> &mut Op {
        self.slots.get_mut(slot).expect("occupied operation slot")
    }

    fn push_back(&mut self, list: &mut ListHead, slot: usize) {
        let pushed = list.push_back(&mut self.slots, slot, |op| &mut op.link);
        debug_assert!(pushed, "pushing an unlinked occupied slot");
    }

    fn push_front(&mut self, list: &mut ListHead, slot: usize) {
        let pushed = list.push_front(&mut self.slots, slot, |op| &mut op.link);
        debug_assert!(pushed, "pushing an unlinked occupied slot");
    }

    fn pop_front(&mut self, list: &mut ListHead) -> Option<usize> {
        list.pop_front(&mut self.slots, |op| &mut op.link)
    }

    fn unlink(&mut self, list: &mut ListHead, slot: usize) {
        let unlinked = list.unlink(&mut self.slots, slot, |op| &mut op.link);
        debug_assert!(unlinked, "unlinking a slot belonging to the list");
    }

    fn move_to_back(&mut self, list: &mut ListHead, slot: usize) {
        let moved = list.move_to_back(&mut self.slots, slot, |op| &mut op.link);
        debug_assert!(moved, "moving a slot belonging to the list");
    }
}

/// What only the poll that is inside touches.
struct State {
    incoming: Consumer<Message, Single>,
    epoll: Epoll,
    slab: OpSlab,
    /// Operations ready to be stepped without waiting on `epoll` (file I/O, opens, renames, file lengths,
    /// new connects, canceled/expired operations, and non-epollable descriptors).
    due: ListHead,
    /// Active epoll descriptors and their waiting operations.
    fd_table: HashMap<RawFd, FdEntry>,
    /// Descriptors whose desired epoll mask changed and need `epoll_ctl` before the next wait.
    dirty_fds: Vec<RawFd>,
    /// Earliest-deadline heap for live operations with `limit: Some(_)`.
    deadlines: IndexedHeap<Instant>,
    /// Next-retry visit heap for `Open` operations that are backing off.
    backoffs: IndexedHeap<u64>,
    /// Reusable buffer of waiting operation slots used only when `epoll_wait(2)` returns an error.
    ready_slots: Vec<usize>,
    /// Monotonic generation assigned to each new `FdEntry` registration (never 0).
    next_fd_gen: u32,
    /// Monotonic count of poll visits, used to schedule open backoff wakeups and guard pass-2 stepping.
    visit: u64,
    /// Alternates turns between `due` and ready waiting operations across visits so neither can starve
    /// the other when `attempts_per_poll` is smaller than `pieces_per_turn`.
    prefer_due: bool,
}

impl State {
    fn new(incoming: Consumer<Message, Single>, epoll: Epoll, ready_cap: usize) -> Self {
        Self {
            incoming,
            epoll,
            slab: OpSlab::new(),
            due: ListHead::new(),
            fd_table: HashMap::new(),
            dirty_fds: Vec::new(),
            deadlines: IndexedHeap::new(),
            backoffs: IndexedHeap::new(),
            ready_slots: Vec::with_capacity(ready_cap),
            next_fd_gen: 1,
            visit: 0,
            prefer_due: true,
        }
    }

    fn alloc_fd_gen(next: &mut u32) -> u32 {
        let generation = *next;
        *next = next.wrapping_add(1);
        if *next == 0 {
            *next = 1;
        }
        generation
    }

    fn remove_deadline(&mut self, slot: usize) {
        self.deadlines.remove(slot);
    }

    fn remove_backoff(&mut self, slot: usize) {
        self.backoffs.remove(slot);
    }

    /// Attaches an unlinked operation `slot` to `fd_table[fd]` and marks `fd` dirty for `epoll_ctl`.
    fn attach_waiting(&mut self, slot: usize, fd: RawFd, dir: Dir) {
        self.slab.get_mut(slot).state = OpState::Waiting { fd, dir };
        let entry = match self.fd_table.entry(fd) {
            Entry::Occupied(occupied) => occupied.into_mut(),
            Entry::Vacant(vacant) => {
                let generation = Self::alloc_fd_gen(&mut self.next_fd_gen);
                vacant.insert(FdEntry::new(generation))
            }
        };
        let list = entry.list_mut(dir);
        self.slab.push_back(list, slot);
        if !entry.dirty {
            entry.dirty = true;
            self.dirty_fds.push(fd);
        }
    }

    /// Detaches a waiting operation `slot` from `fd_table[fd]` and marks `fd` dirty (deferred sync).
    fn detach_waiting_deferred(&mut self, slot: usize, fd: RawFd, dir: Dir) {
        let entry = self
            .fd_table
            .get_mut(&fd)
            .expect("waiting op has an fd_table entry");
        let list = entry.list_mut(dir);
        self.slab.unlink(list, slot);
        if !entry.dirty {
            entry.dirty = true;
            self.dirty_fds.push(fd);
        }
    }

    /// Moves any live operation (`Waiting` or `Backoff`) into `due`; leaves an already-`Due` op in place.
    fn promote_to_due(&mut self, slot: usize) {
        match self.slab.get(slot).state {
            OpState::Due => {}
            OpState::Waiting { fd, dir } => {
                self.detach_waiting_deferred(slot, fd, dir);
                self.slab.get_mut(slot).state = OpState::Due;
                self.slab.push_back(&mut self.due, slot);
            }
            OpState::Backoff => {
                self.remove_backoff(slot);
                self.slab.get_mut(slot).state = OpState::Due;
                self.slab.push_back(&mut self.due, slot);
            }
        }
    }

    /// Accepts a newly submitted operation from `incoming` into `slab` and places it in `Waiting` or `Due`.
    fn ingest_submit(&mut self, op: Op, now: Instant) {
        let limit = op.limit;
        let expired = limit.is_some_and(|at| now >= at);
        let wait = if op.cancelled || expired {
            None
        } else {
            op.wait_spec()
        };
        let slot = self.slab.insert(op);
        if let Some(at) = limit
            && !expired
        {
            let pushed = self.deadlines.push(slot, at);
            debug_assert!(pushed.is_ok(), "fresh slot already in deadlines heap");
        }
        if let Some((fd, dir)) = wait {
            self.attach_waiting(slot, fd, dir);
        } else {
            self.slab.get_mut(slot).state = OpState::Due;
            self.slab.push_back(&mut self.due, slot);
        }
    }

    /// Applies a cancellation token in `O(1)`.
    fn ingest_cancel(&mut self, token: u64) {
        let Some(slot) = self.slab.slot_of_token(token) else {
            return;
        };
        self.slab.get_mut(slot).cancelled = true;
        self.promote_to_due(slot);
    }

    /// Moves every operation whose deadline has passed into `due` (`O(1)` when none are due).
    fn expire_deadlines(&mut self, now: Instant) {
        while let Some((_, &at)) = self.deadlines.peek() {
            if at > now {
                break;
            }
            let Some((slot, _)) = self.deadlines.pop() else {
                break;
            };
            self.promote_to_due(slot);
        }
    }

    /// Moves every backing-off `Open` whose retry visit has arrived into `due` (`O(1)` when none are due).
    fn wake_backoffs(&mut self) {
        while let Some((_, &wake_visit)) = self.backoffs.peek() {
            if wake_visit > self.visit {
                break;
            }
            let Some((slot, _)) = self.backoffs.pop() else {
                break;
            };
            if self.slab.get(slot).state == OpState::Backoff {
                self.slab.get_mut(slot).state = OpState::Due;
                self.slab.push_back(&mut self.due, slot);
            }
        }
    }

    /// Drains all waiting ops on a descriptor that epoll rejected (e.g. `EPERM` on a regular file or `EBADF`)
    /// into `due`, marking them `non_epollable` so their own syscalls run and report the OS outcome.
    fn drain_non_epollable_fd(&mut self, fd: RawFd) {
        let Some(mut entry) = self.fd_table.remove(&fd) else {
            return;
        };
        if entry.registered != 0 {
            self.epoll.delete(fd);
        }
        for list in [&mut entry.readers, &mut entry.writers] {
            while let Some(slot) = self.slab.pop_front(list) {
                let op = self.slab.get_mut(slot);
                op.non_epollable = true;
                op.state = OpState::Due;
                self.slab.push_back(&mut self.due, slot);
            }
        }
    }

    /// Applies pending `epoll_ctl` additions, modifications, and removals for all dirty descriptors.
    fn sync_epoll(&mut self) {
        while let Some(fd) = self.dirty_fds.pop() {
            let Some(entry) = self.fd_table.get_mut(&fd) else {
                continue;
            };
            if !entry.dirty {
                continue;
            }
            entry.dirty = false;
            let desired = entry.desired_mask();
            let registered = entry.registered;
            let generation = entry.generation;
            if desired == 0 {
                if registered != 0 {
                    self.epoll.delete(fd);
                }
                self.fd_table.remove(&fd);
                continue;
            }
            if desired == registered {
                continue;
            }
            match self
                .epoll
                .apply_interest(fd, generation, registered, desired)
            {
                Ok(()) => {
                    entry.registered = desired;
                }
                Err(_) => {
                    // `EPERM` (regular file / non-epollable fd), `EBADF`, or resource limit: let each
                    // operation run its own syscall directly instead of waiting in epoll.
                    self.drain_non_epollable_fd(fd);
                }
            }
        }
    }

    /// Immediately updates or removes `fd` from `epoll` after a waiting operation completes, before its
    /// continuation runs and the caller may close or reuse the descriptor.
    fn sync_fd_after_completion(&mut self, fd: RawFd) {
        let Some(entry) = self.fd_table.get_mut(&fd) else {
            return;
        };
        let desired = entry.desired_mask();
        let registered = entry.registered;
        let generation = entry.generation;
        if desired == 0 {
            if registered != 0 {
                self.epoll.delete(fd);
            }
            self.fd_table.remove(&fd);
            return;
        }
        if desired == registered {
            entry.dirty = false;
            return;
        }
        match self
            .epoll
            .apply_interest(fd, generation, registered, desired)
        {
            Ok(()) => {
                entry.registered = desired;
                entry.dirty = false;
            }
            Err(_) => {
                // Keep `entry.registered` unchanged so the live kernel epoll registration is not
                // leaked, and defer retry or draining to the next `sync_epoll`.
                if !entry.dirty {
                    entry.dirty = true;
                    self.dirty_fds.push(fd);
                }
            }
        }
    }

    /// Advances `epoll.events_cursor` past any stale or unmatched buffered events, returning the
    /// next live `(slot, event_idx, dir)` without consuming its direction bit.
    fn peek_buffered_ready(&mut self) -> Option<(usize, usize, Dir)> {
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
                if let Some(slot) = entry.readers.front() {
                    return Some((slot, idx, Dir::Read));
                }
                self.epoll.cursor_dirs &= !DIR_READ;
            }
            if self.epoll.cursor_dirs & DIR_WRITE != 0 {
                if let Some(slot) = entry.writers.front() {
                    return Some((slot, idx, Dir::Write));
                }
                self.epoll.cursor_dirs &= !DIR_WRITE;
            }
            self.epoll.advance_cursor();
        }
        None
    }

    /// Consumes the next live `(slot, event_idx, dir)` from the buffered `epoll_wait` batch.
    fn take_buffered_ready(&mut self) -> Option<(usize, usize, Dir)> {
        let (slot, idx, dir) = self.peek_buffered_ready()?;
        match dir {
            Dir::Read => self.epoll.cursor_dirs &= !DIR_READ,
            Dir::Write => self.epoll.cursor_dirs &= !DIR_WRITE,
        }
        if self.epoll.cursor_dirs == 0 {
            self.epoll.advance_cursor();
        }
        Some((slot, idx, dir))
    }

    /// Finds the next unstepped extra waiter on a ready descriptor from `pass1_start..events_len`
    /// in round-robin order across descriptors, returning `None` when none remain for this visit.
    fn take_pass2_ready(
        &self,
        pass1_start: usize,
        pass2_idx: &mut usize,
        pass2_write: &mut bool,
    ) -> Option<(usize, usize, Dir)> {
        let span = self.epoll.events_len.saturating_sub(pass1_start);
        if span == 0 {
            return None;
        }
        for _ in 0..(span * 2) {
            let idx = *pass2_idx;
            let dir = if *pass2_write { Dir::Write } else { Dir::Read };
            if *pass2_write {
                *pass2_write = false;
                *pass2_idx = if idx + 1 < self.epoll.events_len {
                    idx + 1
                } else {
                    pass1_start
                };
            } else {
                *pass2_write = true;
            }
            let ev = self.epoll.events[idx];
            let wanted = match dir {
                Dir::Read => MASK_IN,
                Dir::Write => MASK_OUT,
            };
            if ev.events & wanted == 0 {
                continue;
            }
            let (fd, generation) = unpack_epoll_data(ev.u64);
            let Some(entry) = self.fd_table.get(&fd) else {
                continue;
            };
            if entry.generation != generation {
                continue;
            }
            let Some(slot) = entry.list(dir).front() else {
                continue;
            };
            if self.slab.get(slot).last_visit == self.visit {
                continue;
            }
            return Some((slot, idx, dir));
        }
        None
    }

    /// Reports whether more than one operation is due in this visit, so a lone due operation can
    /// run for `attempts_per_poll` while two or more share `pieces_per_turn`.
    fn has_multiple_due(&self, due_remaining: usize) -> bool {
        if due_remaining >= 2 {
            return true;
        }
        if !self.ready_slots.is_empty() {
            return due_remaining + self.ready_slots.len() >= 2;
        }
        if self.epoll.events_cursor > 0 && self.epoll.events_cursor < self.epoll.events_len {
            return true;
        }
        let mut count = due_remaining;
        let mut idx = self.epoll.events_cursor;
        let mut dirs = self.epoll.cursor_dirs;
        while idx < self.epoll.events_len {
            let ev = self.epoll.events[idx];
            let (fd, generation) = unpack_epoll_data(ev.u64);
            if let Some(entry) = self.fd_table.get(&fd)
                && entry.generation == generation
            {
                if dirs & DIR_READ != 0 {
                    count += entry.readers.len();
                }
                if dirs & DIR_WRITE != 0 {
                    count += entry.writers.len();
                }
                if count >= 2 {
                    return true;
                }
            }
            idx += 1;
            if idx < self.epoll.events_len {
                dirs = event_dirs(self.epoll.events[idx].events);
            }
        }
        false
    }

    /// Fallback when `epoll_wait(2)` itself returns a non-`EINTR` error: collects up to `cap` waiting
    /// operations so their own syscalls can report any underlying error.
    fn collect_all_waiting_fallback(&mut self, cap: usize) {
        self.ready_slots.clear();
        for entry in self.fd_table.values() {
            for head in [entry.readers.front(), entry.writers.front()] {
                let mut cursor = head;
                while let Some(slot) = cursor {
                    if self.ready_slots.len() >= cap {
                        return;
                    }
                    self.ready_slots.push(slot);
                    cursor = self.slab.get(slot).link.next();
                }
            }
        }
    }
}

enum Message {
    Submit(Box<Op>),
    Cancel(u64),
}

enum CreateDirAllPhase {
    Mkdir,
    Stat,
}

struct PosCreateDirAll {
    stack: CreateDirAllStack,
    phase: CreateDirAllPhase,
}

enum PosListPhase {
    Opening {
        path: CString,
    },
    Reading {
        dir: OwnedFd,
        entries: Vec<DirEntry>,
        unknown: VecDeque<(usize, CString)>,
        scratch: Vec<u8>,
        eof: bool,
    },
    Closed,
}

enum Kind {
    Read {
        fd: RawFd,
        offset: u64,
        piece: usize,
    },
    Write {
        fd: RawFd,
        offset: u64,
    },
    Send {
        fd: RawFd,
        piece: usize,
    },
    SendVectored {
        fd: RawFd,
        piece: usize,
        cursor: VectoredCursor,
    },
    Recv {
        fd: RawFd,
    },
    Accept {
        fd: RawFd,
    },
    Open {
        path: CString,
        flags: i32,
        mode: libc::mode_t,
    },
    Rename {
        from: CString,
        to: CString,
    },
    RenameDurable {
        from: CString,
        to: CString,
        parent: CString,
        phase: DurableRenamePhase,
    },
    FileLen {
        fd: RawFd,
    },
    SyncData {
        fd: RawFd,
    },
    SyncAll {
        fd: RawFd,
    },
    Truncate {
        fd: RawFd,
        len: u64,
    },
    Unlink {
        path: CString,
    },
    CreateDir {
        path: CString,
    },
    CreateDirAll(Box<PosCreateDirAll>),
    ListDir(Box<PosListPhase>),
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
    Connect {
        fd: RawFd,
        addr: Box<libc::sockaddr_storage>,
        len: libc::socklen_t,
        state: Connecting,
    },
}

/// Phase of a [`Kind::RenameDurable`] operation.
///
/// Holding the opened parent directory as an [`OwnedFd`] ensures that dropping `AsyncIo` after
/// `open` succeeds closes the descriptor instead of leaking it.
enum DurableRenamePhase {
    Rename,
    OpenParent,
    FsyncParent {
        parent_fd: OwnedFd,
    },
    CloseParent {
        parent_fd: OwnedFd,
        fsync_result: io::Result<()>,
    },
}

/// Where a connect is.
enum Connecting {
    /// Not started.
    New,
    /// The handshake is under way.
    Under(Restore),
}

/// The flags of a socket the engine made non-blocking, put back when the operation ends (explicitly, or when it is
/// dropped with the connect still under way). Nothing to put back for a socket that was non-blocking already.
pub(super) struct Restore {
    fd: RawFd,
    flags: Option<i32>,
}

impl Restore {
    #[cfg(test)]
    pub(super) fn new(fd: RawFd, flags: Option<i32>) -> Self {
        Self { fd, flags }
    }

    fn restore(&mut self) {
        if let Some(flags) = self.flags.take() {
            // SAFETY: a plain `fcntl` of the caller's socket, which stays open until the continuation runs.
            unsafe { libc::fcntl(self.fd, libc::F_SETFL, flags) };
        }
    }
}

impl Drop for Restore {
    fn drop(&mut self) {
        self.restore();
    }
}

struct Op {
    token: u64,
    kind: Kind,
    buf: Buf,
    /// Bytes moved so far (reads, writes and sends go in pieces).
    moved: usize,
    then: Then,
    /// The time limit, as an instant.
    limit: Option<Instant>,
    cancelled: bool,
    /// A read or write that found its descriptor is not seekable (a pipe, a terminal): it goes on as a stream,
    /// waiting for readiness and calling `read` and `write`.
    stream: bool,
    /// Descriptor rejected by `epoll_ctl` (e.g. `EPERM` on a regular file or `EBADF`): stepped directly from
    /// `due` without retrying epoll registration.
    non_epollable: bool,
    /// Current wait/queue state of this operation.
    state: OpState,
    /// Intrusive links inside the list named by `state` (`due`, `fd_table[fd].readers`, or `writers`).
    link: ListLink,
    /// The next backoff gap (in visits) for an `Open` that cannot proceed yet (doubling to
    /// [`OPEN_RETRY_VISITS_MAX`]).
    next_skip: u32,
    /// Last `State::visit` in which this operation was stepped, preventing pass 2 from stepping
    /// an operation twice in the same visit.
    last_visit: u64,
}

/// Outcome of stepping one waiting operation in [`Positional::step_waiting_op`].
enum WaitStep {
    /// The operation completed or made progress; the visit may continue.
    Progressed,
    /// The descriptor returned `EAGAIN`/`EINTR`; avoid retrying more waiters on the same direction
    /// during this visit.
    Idle,
    /// The visit must stop (`budget == 0`, `!room()`, or `!offer(...)`).
    Stop,
}

/// Completed payload of a positional operation.
enum Outcome {
    Int(io::Result<usize>),
    DirList(io::Result<Vec<DirEntry>>),
    UdpRecv(io::Result<UdpRecvMeta>),
    TlsRecv(io::Result<(usize, TlsRecordType)>),
}

/// What one step of an operation came to.
enum Step {
    Done(Outcome),
    /// Moved forward, and has more to do.
    Again,
    /// Could not move: the descriptor is not ready, or the open has no peer yet.
    Idle,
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
    let fills = matches!(kind, Kind::Read { .. } | Kind::Recv { .. });
    if matches!(kind, Kind::Write { .. }) {
        buf.set_owned_filled(moved);
    }
    // Drop `kind` before running the continuation so any open directory descriptor is closed first.
    drop(kind);
    match outcome {
        Outcome::Int(result) => conclude_io(buf, then, fills, result),
        Outcome::DirList(result) => conclude_dir_list(then, result),
        Outcome::UdpRecv(result) => conclude_udp_recv(buf, then, result),
        Outcome::TlsRecv(result) => conclude_tls_recv(buf, then, result),
    }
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

/// What a call that returned `n` came to.
fn counted(n: isize) -> Result<usize, io::Error> {
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as usize)
    }
}

/// The most a write to a blocking stream moves in one call: readiness promises that much room on a pipe.
const PIPE_BUF: usize = libc::PIPE_BUF;

/// The descriptor's flags, read fresh: they belong to the open file description, so another holder may change them
/// at any time and nothing is cached.
fn flags_of(fd: RawFd) -> io::Result<i32> {
    // SAFETY: a plain `fcntl` of the caller's descriptor.
    let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
    if flags < 0 {
        Err(last_error())
    } else {
        Ok(flags)
    }
}

/// Runs `call` (a system call that returns a count or a negative number) with `fd` non-blocking, and puts the
/// flags back right after, on every path. The flags are read just before the call. The error number is taken
/// before the flags are put back. The flags belong to the open file description, so another holder of it (a
/// listener shared with a blocking accepter) may see `EAGAIN` during the call.
fn nonblocking(fd: RawFd, call: impl FnOnce() -> isize) -> io::Result<usize> {
    let flags = flags_of(fd)?;
    if flags & libc::O_NONBLOCK != 0 {
        return counted(call());
    }
    // SAFETY: as in `flags_of`.
    if unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) } < 0 {
        return Err(last_error());
    }
    let result = counted(call());
    // SAFETY: as above.
    unsafe { libc::fcntl(fd, libc::F_SETFL, flags) };
    result
}

impl Op {
    /// The descriptor and direction this operation waits for before being attempted, if any.
    fn wait_spec(&self) -> Option<(RawFd, Dir)> {
        if self.non_epollable {
            return None;
        }
        match &self.kind {
            Kind::Read { fd, .. } if self.stream => Some((*fd, Dir::Read)),
            Kind::Write { fd, .. } if self.stream => Some((*fd, Dir::Write)),
            Kind::Recv { fd }
            | Kind::RecvUdp { fd }
            | Kind::RecvTls { fd }
            | Kind::Accept { fd } => Some((*fd, Dir::Read)),
            Kind::Send { fd, .. }
            | Kind::SendVectored { fd, .. }
            | Kind::SendTo { fd, .. }
            | Kind::SendUdp { fd, .. }
            | Kind::SendTlsControl { fd, .. } => Some((*fd, Dir::Write)),
            Kind::Connect {
                fd,
                state: Connecting::Under(_),
                ..
            } => Some((*fd, Dir::Write)),
            _ => None,
        }
    }

    /// One step: ends early for a cancel or a passed limit, else does the operation's next piece or attempt.
    fn step(&mut self, now: Instant, max_piece: usize, write_piece: usize) -> Step {
        if self.cancelled {
            return Step::Done(Outcome::Int(Err(Cancelled::error(self.moved))));
        }
        if self.limit.is_some_and(|at| now >= at) {
            return Step::Done(Outcome::Int(Err(LimitPassed::error(self.moved))));
        }
        let piece = max_piece.min(write_piece);
        match &mut self.kind {
            Kind::Read {
                fd,
                offset,
                piece: whole,
            } => {
                let rest = &mut self.buf.bytes_mut()[self.moved..];
                let len = rest.len().min(max_piece.min(*whole));
                let ptr = rest.as_mut_ptr().cast();
                let n = if self.stream {
                    // SAFETY: `rest` is a live, writable region of at least `len` bytes, and nothing else
                    // touches it while the operation is here.
                    nonblocking(*fd, || unsafe { libc::read(*fd, ptr, len) })
                } else {
                    let at = offset.wrapping_add(self.moved as u64) as libc::off_t;
                    // SAFETY: as above.
                    counted(unsafe { libc::pread(*fd, ptr, len, at) })
                };
                match n {
                    Err(error) if error.raw_os_error() == Some(libc::ESPIPE) => {
                        self.stream = true;
                        Step::Idle
                    }
                    Err(error) if interrupted(&error) || (self.stream && would_block(&error)) => {
                        Step::Idle
                    }
                    Err(error) => Step::Done(Outcome::Int(Err(error))),
                    Ok(0) if self.moved == 0 => Step::Done(Outcome::Int(Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "the read is at or past the end of the file",
                    )))),
                    Ok(0) => Step::Done(Outcome::Int(Ok(self.moved))),
                    Ok(n) => {
                        self.moved += n;
                        if self.moved < self.buf.len() {
                            Step::Again
                        } else {
                            Step::Done(Outcome::Int(Ok(self.moved)))
                        }
                    }
                }
            }
            Kind::Write { fd, offset } => {
                let rest = &self.buf.write_bytes()[self.moved..];
                let mut len = rest.len().min(piece);
                let ptr = rest.as_ptr().cast();
                let n = if self.stream {
                    // The flag is never toggled for a write (the descriptor may be a shared stdout): a blocking
                    // descriptor gets at most what readiness promised room for, a non-blocking one the whole piece.
                    match flags_of(*fd) {
                        Ok(flags) => {
                            if flags & libc::O_NONBLOCK == 0 {
                                len = len.min(PIPE_BUF);
                            }
                            // SAFETY: `rest` is a live, readable region of at least `len` bytes.
                            counted(unsafe { libc::write(*fd, ptr, len) })
                        }
                        Err(error) => Err(error),
                    }
                } else {
                    let at = offset.wrapping_add(self.moved as u64) as libc::off_t;
                    // SAFETY: `rest` is a live, readable region of at least `len` bytes.
                    counted(unsafe { libc::pwrite(*fd, ptr, len, at) })
                };
                match n {
                    Err(error) if error.raw_os_error() == Some(libc::ESPIPE) => {
                        self.stream = true;
                        Step::Idle
                    }
                    Err(error) if interrupted(&error) || (self.stream && would_block(&error)) => {
                        Step::Idle
                    }
                    Err(error) => Step::Done(Outcome::Int(Err(error))),
                    Ok(0) => {
                        Step::Done(Outcome::Int(Err(io::Error::from(io::ErrorKind::WriteZero))))
                    }
                    Ok(n) => {
                        self.moved += n;
                        if self.moved < self.buf.write_len() {
                            Step::Again
                        } else {
                            Step::Done(Outcome::Int(Ok(self.moved)))
                        }
                    }
                }
            }
            Kind::Send { fd, piece: whole } => {
                let rest = &self.buf.write_bytes()[self.moved..];
                if rest.is_empty() {
                    return Step::Done(Outcome::Int(Ok(self.moved)));
                }
                let len = rest.len().min(max_piece.min(*whole));
                // SAFETY: `rest` is a live, readable region of at least `len` bytes.
                let n = unsafe {
                    libc::send(
                        *fd,
                        rest.as_ptr().cast(),
                        len,
                        libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL,
                    )
                };
                match counted(n) {
                    Err(error) if would_block(&error) || interrupted(&error) => Step::Idle,
                    Err(error) => Step::Done(Outcome::Int(Err(error))),
                    Ok(0) => {
                        Step::Done(Outcome::Int(Err(io::Error::from(io::ErrorKind::WriteZero))))
                    }
                    Ok(n) => {
                        self.moved += n;
                        if self.moved < self.buf.write_len() {
                            Step::Again
                        } else {
                            Step::Done(Outcome::Int(Ok(self.moved)))
                        }
                    }
                }
            }
            Kind::SendVectored {
                fd,
                piece: whole,
                cursor,
            } => {
                let Buf::Vectored(vbuf) = &self.buf else {
                    unreachable!("Kind::SendVectored always carries Buf::Vectored");
                };
                let total = vbuf.total_bytes();
                if self.moved >= total {
                    return Step::Done(Outcome::Int(Ok(self.moved)));
                }
                let window = max_piece.min(*whole);
                let mut iovecs = [libc::iovec {
                    iov_base: null_mut(),
                    iov_len: 0,
                }; MAX_IO_SLICES];
                let mut count = 0usize;
                cursor.for_each_window_segment(vbuf, window, |ptr, len| {
                    iovecs[count] = libc::iovec {
                        iov_base: ptr.cast_mut().cast(),
                        iov_len: len,
                    };
                    count += 1;
                });
                debug_assert!(count > 0, "vectored send window must cover at least 1 byte");
                // SAFETY: `libc::msghdr` is a C struct of pointers and integers; all zeros is valid.
                let mut hdr: libc::msghdr = unsafe { zeroed() };
                hdr.msg_iov = iovecs.as_mut_ptr();
                hdr.msg_iovlen = count as _;
                // SAFETY: `hdr.msg_iov` points to `count` valid `iovec` entries referencing live
                // readable slices inside `vbuf` for the duration of this non-blocking `sendmsg`.
                let n = unsafe {
                    libc::sendmsg(*fd, &raw const hdr, libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL)
                };
                match counted(n) {
                    Err(error) if would_block(&error) || interrupted(&error) => Step::Idle,
                    Err(error) => Step::Done(Outcome::Int(Err(error))),
                    Ok(0) => {
                        Step::Done(Outcome::Int(Err(io::Error::from(io::ErrorKind::WriteZero))))
                    }
                    Ok(n) => {
                        self.moved += n;
                        if self.moved < total {
                            cursor.advance(vbuf, n);
                            Step::Again
                        } else {
                            Step::Done(Outcome::Int(Ok(self.moved)))
                        }
                    }
                }
            }
            Kind::Recv { fd } => {
                let bytes = self.buf.bytes_mut();
                let len = bytes.len().min(max_piece);
                // SAFETY: `bytes` is a live, writable region of at least `len` bytes.
                let n =
                    unsafe { libc::recv(*fd, bytes.as_mut_ptr().cast(), len, libc::MSG_DONTWAIT) };
                match counted(n) {
                    Err(error) if would_block(&error) || interrupted(&error) => Step::Idle,
                    Err(error) => Step::Done(Outcome::Int(Err(error))),
                    Ok(n) => Step::Done(Outcome::Int(Ok(n))),
                }
            }
            Kind::Accept { fd } => {
                // SAFETY: null address buffers are allowed; the call reads no memory of ours.
                let accepted = nonblocking(*fd, || unsafe {
                    libc::accept4(*fd, null_mut(), null_mut(), libc::SOCK_CLOEXEC) as isize
                });
                match accepted {
                    Err(error) if would_block(&error) || interrupted(&error) => Step::Idle,
                    Err(error) => Step::Done(Outcome::Int(Err(error))),
                    Ok(fd) => Step::Done(Outcome::Int(Ok(fd))),
                }
            }
            Kind::Open { path, flags, mode } => open_step(path, *flags, *mode),
            Kind::Rename { from, to } => {
                // SAFETY: both paths are NUL-terminated strings that live through the call.
                let done = unsafe { libc::rename(from.as_ptr(), to.as_ptr()) };
                Step::Done(Outcome::Int(counted(done as isize)))
            }
            Kind::RenameDurable {
                from,
                to,
                parent,
                phase,
            } => rename_durable_step(from, to, parent, phase),
            Kind::FileLen { fd } => {
                // SAFETY: `stat` is plain integers: all zeros is a valid value.
                let mut stat: libc::stat = unsafe { zeroed() };
                // SAFETY: `stat` is a valid `stat` for the call to write.
                if unsafe { libc::fstat(*fd, &raw mut stat) } < 0 {
                    return Step::Done(Outcome::Int(Err(last_error())));
                }
                Step::Done(Outcome::Int(
                    usize::try_from(stat.st_size)
                        .map_err(|_| io::Error::from_raw_os_error(libc::EOVERFLOW)),
                ))
            }
            Kind::SyncData { fd } => {
                // SAFETY: `fd` is the caller's open file descriptor.
                let done = unsafe { libc::fdatasync(*fd) };
                match counted(done as isize) {
                    Err(error) if interrupted(&error) => Step::Idle,
                    other => Step::Done(Outcome::Int(other)),
                }
            }
            Kind::SyncAll { fd } => {
                // SAFETY: `fd` is the caller's open file descriptor.
                let done = unsafe { libc::fsync(*fd) };
                match counted(done as isize) {
                    Err(error) if interrupted(&error) => Step::Idle,
                    other => Step::Done(Outcome::Int(other)),
                }
            }
            Kind::Truncate { fd, len } => {
                // SAFETY: `fd` is the caller's open file descriptor and `len <= i64::MAX as u64`
                // was validated at entry.
                let done = unsafe { libc::ftruncate64(*fd, *len as libc::off64_t) };
                match counted(done as isize) {
                    Err(error) if interrupted(&error) => Step::Idle,
                    other => Step::Done(Outcome::Int(other)),
                }
            }
            Kind::Unlink { path } => {
                // SAFETY: `path` is a NUL-terminated string that lives through the call.
                let done = unsafe { libc::unlink(path.as_ptr()) };
                Step::Done(Outcome::Int(counted(done as isize)))
            }
            Kind::CreateDir { path } => create_dir_step(path),
            Kind::CreateDirAll(state) => create_dir_all_step(state),
            Kind::ListDir(phase) => list_dir_step(phase),
            Kind::SendTo { fd, addr, len } => {
                let bytes = self.buf.write_bytes();
                // SAFETY: `bytes` is a live, readable region; `addr` holds `len` bytes of address.
                let n = unsafe {
                    libc::sendto(
                        *fd,
                        bytes.as_ptr().cast(),
                        bytes.len(),
                        libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL,
                        from_ref(&**addr).cast(),
                        *len,
                    )
                };
                match counted(n) {
                    Err(error) if would_block(&error) || interrupted(&error) => Step::Idle,
                    Err(error) => Step::Done(Outcome::Int(Err(error))),
                    Ok(n) => Step::Done(Outcome::Int(Ok(n))),
                }
            }
            Kind::SendUdp { fd, meta } => {
                let bytes = self.buf.write_bytes();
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
                // SAFETY: `hdr` references stack-local `addr`, `iovec`, `cmsg`, and live `bytes`
                // for the duration of this non-blocking `sendmsg` call.
                let n = unsafe {
                    libc::sendmsg(*fd, &raw const hdr, libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL)
                };
                match counted(n) {
                    Err(error) if would_block(&error) || interrupted(&error) => Step::Idle,
                    Err(error) => {
                        let mapped = udp::unix::map_send_error(error, meta.gso_stride.is_some());
                        Step::Done(Outcome::Int(Err(mapped)))
                    }
                    Ok(n) => Step::Done(Outcome::Int(Ok(n))),
                }
            }
            Kind::RecvUdp { fd } => {
                let bytes = self.buf.bytes_mut();
                // SAFETY: `libc::sockaddr_storage` and `libc::msghdr` are C POD structs.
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
                // SAFETY: `hdr` references live writable buffers for this non-blocking `recvmsg`.
                let n = unsafe { libc::recvmsg(*fd, &raw mut hdr, libc::MSG_DONTWAIT) };
                match counted(n) {
                    Err(error) if would_block(&error) || interrupted(&error) => Step::Idle,
                    Err(error) => Step::Done(Outcome::UdpRecv(Err(error))),
                    Ok(n) => {
                        let decoded = udp::unix::decode_recv_msg(&addr, &hdr, n);
                        Step::Done(Outcome::UdpRecv(decoded))
                    }
                }
            }
            Kind::RecvTls { fd } => {
                let bytes = self.buf.bytes_mut();
                let mut iovec = libc::iovec {
                    iov_base: bytes.as_mut_ptr().cast(),
                    iov_len: bytes.len(),
                };
                let mut cmsg = [0u64; TLS_CMSG_WORDS];
                // SAFETY: `libc::msghdr` is a C POD struct; all zeros is valid.
                let mut hdr: libc::msghdr = unsafe { zeroed() };
                hdr.msg_iov = std::ptr::from_mut(&mut iovec);
                hdr.msg_iovlen = 1 as _;
                hdr.msg_control = cmsg.as_mut_ptr().cast();
                hdr.msg_controllen = TLS_CMSG_BYTES as _;
                // SAFETY: `hdr` references live writable buffers for this non-blocking `recvmsg`.
                let n = unsafe { libc::recvmsg(*fd, &raw mut hdr, libc::MSG_DONTWAIT) };
                match counted(n) {
                    Err(error) if would_block(&error) || interrupted(&error) => Step::Idle,
                    Err(error) => Step::Done(Outcome::TlsRecv(Err(error))),
                    Ok(n) => {
                        let decoded = ktls::unix::decode_tls_recv_msg(&hdr, n);
                        Step::Done(Outcome::TlsRecv(decoded))
                    }
                }
            }
            Kind::SendTlsControl { fd, record_type } => {
                let bytes = self.buf.write_bytes();
                let mut iovec = libc::iovec {
                    iov_base: bytes.as_ptr().cast_mut().cast(),
                    iov_len: bytes.len(),
                };
                let mut cmsg = [0u64; TLS_CMSG_WORDS];
                // SAFETY: `libc::msghdr` is a C POD struct; all zeros is valid.
                let mut hdr: libc::msghdr = unsafe { zeroed() };
                hdr.msg_iov = std::ptr::from_mut(&mut iovec);
                hdr.msg_iovlen = 1 as _;
                ktls::unix::encode_tls_set_record_type(&mut hdr, &mut cmsg, *record_type);
                // SAFETY: `hdr` references stack-local `iovec`, `cmsg`, and live `bytes` for this
                // non-blocking `sendmsg`.
                let n = unsafe {
                    libc::sendmsg(*fd, &raw const hdr, libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL)
                };
                match counted(n) {
                    Err(error) if would_block(&error) || interrupted(&error) => Step::Idle,
                    Err(error) => Step::Done(Outcome::Int(Err(error))),
                    Ok(0) => {
                        Step::Done(Outcome::Int(Err(io::Error::from(io::ErrorKind::WriteZero))))
                    }
                    Ok(n) => Step::Done(Outcome::Int(Ok(n))),
                }
            }
            Kind::Connect {
                fd,
                addr,
                len,
                state,
            } => match state {
                Connecting::New => connect_start(*fd, addr, *len, state),
                Connecting::Under(_) => connect_check(*fd),
            },
        }
    }

    /// Called when the operation ends, whatever ended it: puts back what a connect changed.
    fn release(&mut self) {
        if let Kind::Connect {
            state: Connecting::Under(restore),
            ..
        } = &mut self.kind
        {
            restore.restore();
        }
    }
}

/// One step of a [`Kind::RenameDurable`] operation (1 syscall attempt per step).
fn rename_durable_step(
    from: &CString,
    to: &CString,
    parent: &CString,
    phase: &mut DurableRenamePhase,
) -> Step {
    match phase {
        DurableRenamePhase::Rename => {
            // SAFETY: both paths are NUL-terminated strings that live through the call.
            if unsafe { libc::rename(from.as_ptr(), to.as_ptr()) } < 0 {
                let error = last_error();
                if interrupted(&error) {
                    return Step::Idle;
                }
                return Step::Done(Outcome::Int(Err(error)));
            }
            *phase = DurableRenamePhase::OpenParent;
            Step::Again
        }
        DurableRenamePhase::OpenParent => {
            // SAFETY: `parent` is a NUL-terminated string that lives through the call.
            let fd = unsafe {
                libc::open(
                    parent.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
                )
            };
            if fd < 0 {
                let error = last_error();
                if interrupted(&error) {
                    return Step::Idle;
                }
                return Step::Done(Outcome::Int(Err(error)));
            }
            // SAFETY: `fd` was just opened by `libc::open` and belongs exclusively to this op.
            let parent_fd = unsafe { OwnedFd::from_raw_fd(fd) };
            *phase = DurableRenamePhase::FsyncParent { parent_fd };
            Step::Again
        }
        DurableRenamePhase::FsyncParent { parent_fd } => {
            // SAFETY: `parent_fd` is an open directory descriptor owned by this op.
            let fsync_result = if unsafe { libc::fsync(parent_fd.as_raw_fd()) } < 0 {
                let error = last_error();
                if interrupted(&error) {
                    return Step::Idle;
                }
                Err(error)
            } else {
                Ok(())
            };
            let DurableRenamePhase::FsyncParent { parent_fd } =
                replace(phase, DurableRenamePhase::Rename)
            else {
                unreachable!("matched FsyncParent");
            };
            *phase = DurableRenamePhase::CloseParent {
                parent_fd,
                fsync_result,
            };
            Step::Again
        }
        DurableRenamePhase::CloseParent { .. } => {
            let DurableRenamePhase::CloseParent {
                parent_fd,
                fsync_result,
            } = replace(phase, DurableRenamePhase::Rename)
            else {
                unreachable!("matched CloseParent");
            };
            let raw = parent_fd.into_raw_fd();
            // SAFETY: `raw` was exclusively owned by `parent_fd` and is closed once here. On
            // Linux `close(2)` releases the descriptor even on `EINTR` and must not be retried.
            let close_result = if unsafe { libc::close(raw) } < 0 {
                let error = last_error();
                if interrupted(&error) {
                    Ok(())
                } else {
                    Err(error)
                }
            } else {
                Ok(())
            };
            Step::Done(Outcome::Int(fsync_result.and(close_result).map(|()| 0)))
        }
    }
}

/// The step of an open. The file is opened non-blocking so that a FIFO or a device cannot hold the worker, and
/// made blocking again as the caller would get it from io_uring, unless the caller asked for `O_NONBLOCK`.
fn open_step(path: &CString, flags: i32, mode: libc::mode_t) -> Step {
    // SAFETY: `path` is a NUL-terminated string that lives through the call.
    let fd = unsafe {
        libc::open(
            path.as_ptr(),
            flags | libc::O_CLOEXEC | libc::O_NONBLOCK,
            libc::c_uint::from(mode),
        )
    };
    if fd < 0 {
        let error = last_error();
        if error.raw_os_error() == Some(libc::ENXIO) && is_fifo(path) {
            // A FIFO opened for writing has no reader yet, and nothing tells when one appears: try again at a
            // later visit, with growing gaps.
            return Step::Idle;
        }
        // A file leased to another process: the lease holder is told, and a blocking open waits for the lease to
        // break (or the holder to let go) where the non-blocking one this makes is refused at once. The caller
        // who asked for `O_NONBLOCK` gets the refusal.
        if flags & libc::O_NONBLOCK == 0 && would_block(&error) && is_regular(path) {
            return Step::Idle;
        }
        if interrupted(&error) {
            return Step::Idle;
        }
        return Step::Done(Outcome::Int(Err(error)));
    }
    if flags & libc::O_NONBLOCK == 0 {
        // SAFETY: plain `fcntl` calls of the descriptor just opened.
        let set = unsafe {
            let current = libc::fcntl(fd, libc::F_GETFL);
            current < 0 || libc::fcntl(fd, libc::F_SETFL, current & !libc::O_NONBLOCK) < 0
        };
        if set {
            let error = last_error();
            // SAFETY: `fd` was just opened and nothing else owns it.
            unsafe { libc::close(fd) };
            return Step::Done(Outcome::Int(Err(error)));
        }
    }
    Step::Done(Outcome::Int(Ok(fd as usize)))
}

/// One step of `create_dir` on the positional engine (1 attempt).
fn create_dir_step(path: &CString) -> Step {
    // SAFETY: `path` is a NUL-terminated string that lives through the call.
    let rc = unsafe { libc::mkdir(path.as_ptr(), 0o777) };
    if rc == 0 {
        return Step::Done(Outcome::Int(Ok(0)));
    }
    let error = last_error();
    if interrupted(&error) {
        Step::Idle
    } else {
        Step::Done(Outcome::Int(Err(error)))
    }
}

/// One step of `create_dir_all` on the positional engine (1 `mkdir` or `stat` attempt).
fn create_dir_all_step(state: &mut PosCreateDirAll) -> Step {
    match state.phase {
        CreateDirAllPhase::Mkdir => {
            // SAFETY: `current_cstr` is a NUL-terminated string that lives through the call.
            let rc = unsafe { libc::mkdir(state.stack.current_cstr().as_ptr(), 0o777) };
            if rc == 0 {
                return if state.stack.pop() {
                    Step::Done(Outcome::Int(Ok(0)))
                } else {
                    Step::Again
                };
            }
            let error = last_error();
            match error.raw_os_error() {
                Some(libc::EINTR) => Step::Idle,
                Some(libc::EEXIST | libc::EISDIR) => {
                    state.phase = CreateDirAllPhase::Stat;
                    Step::Again
                }
                Some(libc::ENOENT) => {
                    if state.stack.push_parent() {
                        Step::Again
                    } else {
                        Step::Done(Outcome::Int(Err(error)))
                    }
                }
                _ => Step::Done(Outcome::Int(Err(error))),
            }
        }
        CreateDirAllPhase::Stat => {
            // SAFETY: `stat` is plain integers; all zeros is a valid value.
            let mut stat: libc::stat = unsafe { zeroed() };
            // SAFETY: `current_cstr` is NUL-terminated and `stat` is valid for writing.
            let rc = unsafe { libc::stat(state.stack.current_cstr().as_ptr(), &raw mut stat) };
            if rc < 0 {
                let error = last_error();
                if interrupted(&error) {
                    return Step::Idle;
                }
                let code = if state.stack.is_final() {
                    libc::EEXIST
                } else {
                    libc::ENOTDIR
                };
                return Step::Done(Outcome::Int(Err(io::Error::from_raw_os_error(code))));
            }
            if dir_entry_kind_from_mode(stat.st_mode) == DirEntryKind::Dir {
                state.phase = CreateDirAllPhase::Mkdir;
                if state.stack.pop() {
                    Step::Done(Outcome::Int(Ok(0)))
                } else {
                    Step::Again
                }
            } else {
                let code = if state.stack.is_final() {
                    libc::EEXIST
                } else {
                    libc::ENOTDIR
                };
                Step::Done(Outcome::Int(Err(io::Error::from_raw_os_error(code))))
            }
        }
    }
}

/// One step of `list` on the positional engine (1 `open`, `getdents64`, or `fstatat` attempt).
fn list_dir_step(phase: &mut PosListPhase) -> Step {
    match phase {
        PosListPhase::Opening { path } => {
            // SAFETY: `path` is a NUL-terminated string that lives through the call.
            let fd = unsafe {
                libc::open(
                    path.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
                )
            };
            if fd < 0 {
                let error = last_error();
                return if interrupted(&error) {
                    Step::Idle
                } else {
                    Step::Done(Outcome::DirList(Err(error)))
                };
            }
            // SAFETY: `fd` was just opened by `open(2)` and nothing else owns it.
            let dir = unsafe { OwnedFd::from_raw_fd(fd) };
            *phase = PosListPhase::Reading {
                dir,
                entries: Vec::new(),
                unknown: VecDeque::new(),
                scratch: vec![0u8; GETDENTS_BUF_LEN],
                eof: false,
            };
            Step::Again
        }
        PosListPhase::Reading {
            dir,
            entries,
            unknown,
            scratch,
            eof,
        } => {
            if let Some((index, name)) = unknown.pop_front() {
                // SAFETY: `stat` is plain integers; all zeros is a valid value.
                let mut stat: libc::stat = unsafe { zeroed() };
                // SAFETY: `dir` is our live directory fd, `name` is NUL-terminated, and `stat` is
                // valid for writing.
                let rc = unsafe {
                    libc::fstatat(
                        dir.as_raw_fd(),
                        name.as_ptr(),
                        &raw mut stat,
                        libc::AT_SYMLINK_NOFOLLOW,
                    )
                };
                if rc == 0 {
                    entries[index].kind = dir_entry_kind_from_mode(stat.st_mode);
                } else {
                    let error = last_error();
                    if interrupted(&error) {
                        unknown.push_front((index, name));
                        return Step::Idle;
                    }
                    if error.raw_os_error() == Some(libc::ENOENT) {
                        entries[index].kind = DirEntryKind::Other;
                    } else {
                        *phase = PosListPhase::Closed;
                        return Step::Done(Outcome::DirList(Err(error)));
                    }
                }
                if unknown.is_empty() && *eof {
                    let out = std::mem::take(entries);
                    *phase = PosListPhase::Closed;
                    return Step::Done(Outcome::DirList(Ok(out)));
                }
                return Step::Again;
            }
            match getdents64_chunk(dir.as_raw_fd(), scratch) {
                Err(error) if interrupted(&error) => Step::Idle,
                Err(error) => {
                    *phase = PosListPhase::Closed;
                    Step::Done(Outcome::DirList(Err(error)))
                }
                Ok(0) => {
                    *eof = true;
                    let out = std::mem::take(entries);
                    *phase = PosListPhase::Closed;
                    Step::Done(Outcome::DirList(Ok(out)))
                }
                Ok(n) => {
                    if let Err(error) = parse_getdents64(&scratch[..n], entries, unknown) {
                        *phase = PosListPhase::Closed;
                        return Step::Done(Outcome::DirList(Err(error)));
                    }
                    Step::Again
                }
            }
        }
        PosListPhase::Closed => unreachable!("closed list op was stepped again"),
    }
}

fn is_regular(path: &CString) -> bool {
    // SAFETY: `stat` is plain integers: all zeros is a valid value.
    let mut stat: libc::stat = unsafe { zeroed() };
    // SAFETY: `path` is a NUL-terminated string; `stat` is valid for the call to write.
    unsafe {
        libc::stat(path.as_ptr(), &raw mut stat) == 0
            && stat.st_mode & libc::S_IFMT == libc::S_IFREG
    }
}

fn is_fifo(path: &CString) -> bool {
    // SAFETY: `stat` is plain integers: all zeros is a valid value.
    let mut stat: libc::stat = unsafe { zeroed() };
    // SAFETY: `path` is a NUL-terminated string; `stat` is valid for the call to write.
    unsafe {
        libc::stat(path.as_ptr(), &raw mut stat) == 0
            && stat.st_mode & libc::S_IFMT == libc::S_IFIFO
    }
}

/// The first step of a connect: makes the socket non-blocking for the handshake and starts it.
fn connect_start(
    fd: RawFd,
    addr: &libc::sockaddr_storage,
    len: libc::socklen_t,
    state: &mut Connecting,
) -> Step {
    // SAFETY: a plain `fcntl` of the caller's socket.
    let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
    if flags < 0 {
        return Step::Done(Outcome::Int(Err(last_error())));
    }
    let blocking = flags & libc::O_NONBLOCK == 0;
    let mut restore = Restore {
        fd,
        flags: blocking.then_some(flags),
    };
    if blocking {
        // SAFETY: as above.
        if unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) } < 0 {
            restore.flags = None;
            return Step::Done(Outcome::Int(Err(last_error())));
        }
    }
    // SAFETY: `addr` holds `len` bytes of address.
    let done = unsafe { libc::connect(fd, from_ref(addr).cast(), len) };
    if done == 0 {
        return Step::Done(Outcome::Int(Ok(0)));
    }
    let error = last_error();
    if error.raw_os_error() == Some(libc::EINPROGRESS) || interrupted(&error) {
        *state = Connecting::Under(restore);
        Step::Idle
    } else {
        Step::Done(Outcome::Int(Err(error)))
    }
}

/// A later step of a connect, once `epoll_wait(2)` said the socket has something: how the handshake ended.
fn connect_check(fd: RawFd) -> Step {
    let mut code: libc::c_int = 0;
    let mut size = size_of::<libc::c_int>() as libc::socklen_t;
    // SAFETY: `code` and `size` are valid for the call to write.
    let got = unsafe {
        libc::getsockopt(
            fd,
            libc::SOL_SOCKET,
            libc::SO_ERROR,
            (&raw mut code).cast(),
            &raw mut size,
        )
    };
    if got < 0 {
        Step::Done(Outcome::Int(Err(last_error())))
    } else if code != 0 {
        Step::Done(Outcome::Int(Err(io::Error::from_raw_os_error(code))))
    } else {
        Step::Done(Outcome::Int(Ok(0)))
    }
}

fn kind(request: Request) -> io::Result<Kind> {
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
        },
        Request::Recv { sock } => Kind::Recv { fd: sock as RawFd },
        Request::Accept { listener } => Kind::Accept {
            fd: listener as RawFd,
        },
        Request::OpenAt { path, flags, mode } => Kind::Open {
            path: c_path(&path)?,
            flags,
            mode: mode as libc::mode_t,
        },
        Request::Open { path, spec } => Kind::Open {
            path: c_path(&path)?,
            flags: open_flags(spec),
            mode: spec.unix_mode as libc::mode_t,
        },
        Request::Rename { from, to } => Kind::Rename {
            from: c_path(&from)?,
            to: c_path(&to)?,
        },
        Request::RenameDurable { from, to } => Kind::RenameDurable {
            from: c_path(&from)?,
            parent: c_path(parent_dir_for(&to))?,
            to: c_path(&to)?,
            phase: DurableRenamePhase::Rename,
        },
        Request::FileLen { file } => Kind::FileLen { fd: file as RawFd },
        Request::SyncData { file } => Kind::SyncData { fd: file as RawFd },
        Request::SyncAll { file } => Kind::SyncAll { fd: file as RawFd },
        Request::Truncate { file, len } => Kind::Truncate {
            fd: file as RawFd,
            len,
        },
        Request::Unlink { path } => Kind::Unlink {
            path: c_path(&path)?,
        },
        Request::ListDir { path } => Kind::ListDir(Box::new(PosListPhase::Opening {
            path: c_path(&path)?,
        })),
        Request::CreateDir { path } => Kind::CreateDir {
            path: c_path(&path)?,
        },
        Request::CreateDirAll { path } => Kind::CreateDirAll(Box::new(PosCreateDirAll {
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
        },
        Request::RecvUdp { sock } => Kind::RecvUdp { fd: sock as RawFd },
        Request::RecvTls { sock } => Kind::RecvTls { fd: sock as RawFd },
        Request::SendTlsControl { sock, record_type } => Kind::SendTlsControl {
            fd: sock as RawFd,
            record_type,
        },
        Request::Connect { sock, to } => {
            let (addr, len) = socket_address(to);
            Kind::Connect {
                fd: sock as RawFd,
                addr,
                len,
                state: Connecting::New,
            }
        }
    })
}

impl Positional {
    pub(super) fn new(options: &AsyncIoOptions) -> io::Result<Self> {
        Self::with_settings(MAX_PIECE, options)
    }

    /// An engine whose read, write and send steps move at most `max_piece` bytes (tests force short ones).
    #[cfg(test)]
    pub(super) fn with_piece(max_piece: usize) -> Self {
        Self::with_settings(max_piece, &AsyncIoOptions::default())
            .expect("epoll_create1 succeeded in test")
    }

    /// Advances the engine's synthetic clock offset for deterministic deadline tests.
    #[cfg(test)]
    pub(super) fn advance_clock(&self, delta: Duration) {
        let add = u64::try_from(delta.as_nanos()).expect("test clock delta fits in u64 ns");
        self.clock_advance_ns.fetch_add(add, Ordering::Relaxed);
    }

    /// An engine with `max_piece` and the settings of `options` (already checked).
    fn with_settings(max_piece: usize, options: &AsyncIoOptions) -> io::Result<Self> {
        let epoll_batch = options
            .attempts_per_poll
            .clamp(EPOLL_BATCH_MIN, EPOLL_BATCH_MAX);
        let epoll = Epoll::new(epoll_batch)?;
        let queue: MpscQueue<Message> = MpscQueue::with_pool(INCOMING_CHUNK, 2);
        Ok(Self {
            id: ID_MARK | NEXT_ID.fetch_add(1, Ordering::Relaxed),
            next: AtomicU64::new(1),
            incoming: queue.producer(),
            state: SourceCell::new(Box::new(State::new(queue.consumer(), epoll, epoll_batch))),
            max_piece: max_piece.clamp(1, MAX_PIECE),
            write_piece: options.write_piece,
            attempts_per_poll: options.attempts_per_poll,
            pieces_per_turn: options.pieces_per_turn,
            #[cfg(test)]
            readiness_calls: AtomicUsize::new(0),
            #[cfg(test)]
            entries: AtomicUsize::new(0),
            #[cfg(test)]
            readiness_entries_examined: AtomicUsize::new(0),
            #[cfg(test)]
            registered_fds: AtomicUsize::new(0),
            #[cfg(test)]
            attempts: AtomicUsize::new(0),
            #[cfg(test)]
            clock_advance_ns: AtomicU64::new(0),
        })
    }

    #[cfg(not(test))]
    fn now(&self) -> Instant {
        Instant::now()
    }

    #[cfg(test)]
    fn now(&self) -> Instant {
        Instant::now() + Duration::from_nanos(self.clock_advance_ns.load(Ordering::Relaxed))
    }

    fn send(&self, message: Message) {
        // The queue is unbounded: an offer is never refused.
        let queued = self.incoming.offer(message);
        assert!(queued.is_ok(), "the unbounded queue refused a message");
    }

    /// Steps one operation taken from `state.due` (already unlinked from `state.due`).
    /// Returns `false` when the visit must stop (`budget == 0`, `!room()`, or `!offer(...)`).
    fn step_due_op(
        &self,
        state: &mut State,
        slot: usize,
        turns: usize,
        budget: &mut usize,
        room: &mut dyn FnMut() -> bool,
        offer: &mut dyn FnMut(FrameBox) -> bool,
    ) -> bool {
        let mut turn = 0;
        loop {
            if *budget == 0 || !room() {
                if turn == 0 {
                    state.slab.push_front(&mut state.due, slot);
                } else {
                    state.slab.push_back(&mut state.due, slot);
                }
                return false;
            }
            *budget -= 1;
            turn += 1;
            state.slab.get_mut(slot).last_visit = state.visit;
            #[cfg(test)]
            self.attempts.fetch_add(1, Ordering::Relaxed);
            let now = self.now();
            let step = state
                .slab
                .get_mut(slot)
                .step(now, self.max_piece, self.write_piece);
            match step {
                Step::Done(outcome) => {
                    state.remove_deadline(slot);
                    let mut op = state.slab.remove(slot);
                    op.release();
                    return offer(conclude(op, outcome));
                }
                Step::Again if turn < turns && !state.slab.get(slot).stream => continue,
                Step::Again | Step::Idle => {
                    let op = state.slab.get(slot);
                    if let Some((fd, dir)) = op.wait_spec() {
                        state.attach_waiting(slot, fd, dir);
                    } else if matches!(op.kind, Kind::Open { .. }) {
                        let op_mut = state.slab.get_mut(slot);
                        let wait = op_mut.next_skip;
                        op_mut.next_skip = (op_mut.next_skip * 2).min(OPEN_RETRY_VISITS_MAX);
                        op_mut.state = OpState::Backoff;
                        let wake_visit = state.visit.saturating_add(u64::from(wait) + 1);
                        let pushed = state.backoffs.push(slot, wake_visit);
                        debug_assert!(pushed.is_ok(), "op already in backoffs heap");
                    } else {
                        state.slab.push_back(&mut state.due, slot);
                    }
                    return true;
                }
            }
        }
    }

    /// Steps one ready waiting operation (still linked in `state.fd_table[fd]`).
    fn step_waiting_op(
        &self,
        state: &mut State,
        slot: usize,
        turns: usize,
        budget: &mut usize,
        room: &mut dyn FnMut() -> bool,
        offer: &mut dyn FnMut(FrameBox) -> bool,
    ) -> WaitStep {
        let OpState::Waiting { fd, dir } = state.slab.get(slot).state else {
            return WaitStep::Progressed;
        };
        let mut turn = 0;
        loop {
            if *budget == 0 || !room() {
                if turn > 0 {
                    let list = state
                        .fd_table
                        .get_mut(&fd)
                        .expect("waiting op has an fd_table entry")
                        .list_mut(dir);
                    state.slab.move_to_back(list, slot);
                }
                return WaitStep::Stop;
            }
            *budget -= 1;
            turn += 1;
            state.slab.get_mut(slot).last_visit = state.visit;
            #[cfg(test)]
            self.attempts.fetch_add(1, Ordering::Relaxed);
            let now = self.now();
            let step = state
                .slab
                .get_mut(slot)
                .step(now, self.max_piece, self.write_piece);
            match step {
                Step::Done(outcome) => {
                    let list = state
                        .fd_table
                        .get_mut(&fd)
                        .expect("waiting op has an fd_table entry")
                        .list_mut(dir);
                    state.slab.unlink(list, slot);
                    state.sync_fd_after_completion(fd);
                    state.remove_deadline(slot);
                    let mut op = state.slab.remove(slot);
                    op.release();
                    return if offer(conclude(op, outcome)) {
                        WaitStep::Progressed
                    } else {
                        WaitStep::Stop
                    };
                }
                Step::Again if turn < turns && !state.slab.get(slot).stream => continue,
                Step::Again => {
                    let list = state
                        .fd_table
                        .get_mut(&fd)
                        .expect("waiting op has an fd_table entry")
                        .list_mut(dir);
                    state.slab.move_to_back(list, slot);
                    return WaitStep::Progressed;
                }
                Step::Idle => {
                    let list = state
                        .fd_table
                        .get_mut(&fd)
                        .expect("waiting op has an fd_table entry")
                        .list_mut(dir);
                    state.slab.move_to_back(list, slot);
                    return WaitStep::Idle;
                }
            }
        }
    }
}

impl Engine for Positional {
    fn submit(
        &self,
        request: Request,
        buf: Buf,
        then: Then,
        limit: Option<Duration>,
        taken: &Cell<bool>,
    ) -> Result<OpId, SubmitRefused> {
        let kind = match kind(request) {
            Ok(kind) => kind,
            Err(error) => return Err(SubmitRefused { error, buf, then }),
        };
        let token = self.next.fetch_add(1, Ordering::Relaxed);
        self.send(Message::Submit(Box::new(Op {
            token,
            kind,
            buf,
            moved: 0,
            then,
            limit: limit.and_then(|limit| self.now().checked_add(limit)),
            cancelled: false,
            stream: false,
            non_epollable: false,
            state: OpState::Due,
            link: ListLink::new(),
            next_skip: 1,
            last_visit: 0,
        })));
        taken.set(true);
        Ok(OpId::new(self.id, 0, token))
    }

    fn cancel(&self, id: OpId) {
        if id.engine() == self.id {
            self.send(Message::Cancel(id.token()));
        }
    }

    fn poll(&self, room: &mut dyn FnMut() -> bool, offer: &mut dyn FnMut(FrameBox) -> bool) {
        let Some(mut guard) = self.state.try_enter() else {
            return;
        };
        let state = &mut **guard;
        state.visit = state.visit.saturating_add(1);
        let now = self.now();

        // Phase 1: ingest submissions and cancellations.
        while let Some(message) = state.incoming.poll() {
            match message {
                Message::Submit(op) => state.ingest_submit(*op, now),
                Message::Cancel(token) => state.ingest_cancel(token),
            }
        }

        // Phase 2: promote expired deadlines and due open retries in O(expired + due_retries).
        state.expire_deadlines(now);
        state.wake_backoffs();

        // Phase 3: flush descriptor interest changes into epoll before querying readiness.
        state.sync_epoll();

        // Phase 4: drain buffered epoll events across visits; only call epoll_wait once the
        // buffered batch has no remaining live waiters.
        state.ready_slots.clear();
        let mut fallback_idx = 0;
        if state.fd_table.is_empty() {
            state.epoll.clear_buffered();
        } else if state.peek_buffered_ready().is_none() {
            #[cfg(test)]
            {
                self.readiness_calls.fetch_add(1, Ordering::Relaxed);
                self.entries.store(state.fd_table.len(), Ordering::Relaxed);
            }
            match state.epoll.wait_nonblocking() {
                Ok(_) => {}
                Err(error) if interrupted(&error) => {}
                Err(_) => {
                    // The epoll call itself failed: let waiting operations run their own syscalls.
                    state.collect_all_waiting_fallback(self.attempts_per_poll);
                }
            }
        }

        // Phase 5: step each due operation at most one turn, interleaving `due` and ready waiting ops.
        let mut due_remaining = state.due.len();
        let turns = if state.has_multiple_due(due_remaining) {
            self.pieces_per_turn
        } else {
            self.attempts_per_poll
        };
        let mut budget = self.attempts_per_poll;
        let pass1_start = state.epoll.events_cursor;
        let mut pass1_saw_extra = false;
        let mut pass2_active = false;
        let mut pass2_idx = pass1_start;
        let mut pass2_write = false;

        loop {
            if budget == 0 || !room() {
                break;
            }
            let has_waiting = fallback_idx < state.ready_slots.len()
                || state.peek_buffered_ready().is_some()
                || pass2_active
                || (pass1_saw_extra && !state.epoll.has_buffered());
            if due_remaining == 0 && !has_waiting {
                break;
            }
            if due_remaining > 0 && (state.prefer_due || !has_waiting) {
                state.prefer_due = false;
                due_remaining -= 1;
                let Some(slot) = state.slab.pop_front(&mut state.due) else {
                    break;
                };
                if !self.step_due_op(state, slot, turns, &mut budget, room, offer) {
                    break;
                }
            } else {
                state.prefer_due = true;
                if fallback_idx < state.ready_slots.len() {
                    let slot = state.ready_slots[fallback_idx];
                    fallback_idx += 1;
                    #[cfg(test)]
                    self.readiness_entries_examined
                        .fetch_add(1, Ordering::Relaxed);
                    if matches!(
                        self.step_waiting_op(state, slot, turns, &mut budget, room, offer),
                        WaitStep::Stop
                    ) {
                        break;
                    }
                } else if let Some((slot, ev_idx, dir)) = state.take_buffered_ready() {
                    #[cfg(test)]
                    self.readiness_entries_examined
                        .fetch_add(1, Ordering::Relaxed);
                    match self.step_waiting_op(state, slot, turns, &mut budget, room, offer) {
                        WaitStep::Stop => break,
                        WaitStep::Idle => {
                            clear_event_dir(&mut state.epoll.events[ev_idx], dir);
                        }
                        WaitStep::Progressed => {
                            let (fd, generation) =
                                unpack_epoll_data(state.epoll.events[ev_idx].u64);
                            if let Some(entry) = state.fd_table.get(&fd)
                                && entry.generation == generation
                                && let Some(next_head) = entry.list(dir).front()
                                && state.slab.get(next_head).last_visit != state.visit
                            {
                                pass1_saw_extra = true;
                            }
                        }
                    }
                } else {
                    if !pass2_active {
                        if !pass1_saw_extra {
                            continue;
                        }
                        pass2_active = true;
                        pass2_idx = pass1_start;
                        pass2_write = false;
                    }
                    let Some((slot, ev_idx, dir)) =
                        state.take_pass2_ready(pass1_start, &mut pass2_idx, &mut pass2_write)
                    else {
                        pass2_active = false;
                        pass1_saw_extra = false;
                        continue;
                    };
                    #[cfg(test)]
                    self.readiness_entries_examined
                        .fetch_add(1, Ordering::Relaxed);
                    match self.step_waiting_op(state, slot, turns, &mut budget, room, offer) {
                        WaitStep::Stop => break,
                        WaitStep::Idle => {
                            clear_event_dir(&mut state.epoll.events[ev_idx], dir);
                        }
                        WaitStep::Progressed => {}
                    }
                }
            }
        }

        #[cfg(test)]
        self.registered_fds
            .store(state.fd_table.len(), Ordering::Relaxed);
    }

    fn backend(&self) -> IoBackend {
        IoBackend::Positional
    }
}

#[cfg(test)]
#[path = "../tests/unit/positional.rs"]
mod tests;
