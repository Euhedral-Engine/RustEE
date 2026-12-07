//! The slab of operation records, and the state word of each slot.
//!
//! A slot's word says in one atomic what a lock over a table said before: its state, whether the
//! operation was asked to end and why, whether a cancel of its call is under way (the pin), the
//! route it took, and the generation of its issue. Every change of the word is a compare-and-set, so
//! a thread that loses to another re-reads and decides again; nothing waits.
//!
//! The records themselves sit in chunks that are never moved or freed while the slab lives, so a
//! packet that carries a record's address can always be mapped to its slot ([`Slab::slot_at`]) and
//! read safely. This module holds the pure state machine: it makes no system call, so the tests run
//! under Miri.

use std::cell::UnsafeCell;
use std::mem::size_of;
use std::ptr::{null_mut, slice_from_raw_parts_mut};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicU64, Ordering};

use euhedral_data_structures::queues::{Consumer, MpmcQueue, Multi, Producer};

/// A slot's state; see the module docs of the engine.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum State {
    Idle = 0,
    Issuing = 1,
    InFlight = 2,
    Busy = 3,
}

impl State {
    fn from_bits(bits: u64) -> Self {
        match bits & 3 {
            0 => Self::Idle,
            1 => Self::Issuing,
            2 => Self::InFlight,
            _ => Self::Busy,
        }
    }
}

/// Why an operation ends before its call did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum End {
    Cancelled = 1,
    TimedOut = 2,
}

/// How the operation reaches the kernel.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum RouteTag {
    Port = 0,
    Ring = 1,
    Pool = 2,
}

const STATE_MASK: u64 = 0b11;
const END_SHIFT: u32 = 2;
const END_MASK: u64 = 0b11 << END_SHIFT;
const PIN: u64 = 1 << 4;
const CANCELLABLE: u64 = 1 << 5;
const ROUTE_SHIFT: u32 = 6;
const ROUTE_MASK: u64 = 0b11 << ROUTE_SHIFT;
const RING_SHIFT: u32 = 8;
const RING_MASK: u64 = 0xff << RING_SHIFT;
const ARRIVED: u64 = 1 << 16;
const GENERATION_SHIFT: u32 = 32;

/// A slot's state word: generation (32 bits), arrived (1), ring index (8), route (2),
/// cancellable (1), pin (1), end (2), state (2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Word(u64);

impl Word {
    pub(super) fn state(self) -> State {
        State::from_bits(self.0)
    }

    /// Why the operation was asked to end, if it was.
    pub(super) fn end(self) -> Option<End> {
        match (self.0 & END_MASK) >> END_SHIFT {
            1 => Some(End::Cancelled),
            2 => Some(End::TimedOut),
            _ => None,
        }
    }

    /// A cancel of the call is being made: the slot is not taken, and so not reused, until it ends.
    pub(super) fn pinned(self) -> bool {
        self.0 & PIN != 0
    }

    /// The call can be cancelled (a socket operation on the port).
    pub(super) fn cancellable(self) -> bool {
        self.0 & CANCELLABLE != 0
    }

    pub(super) fn route(self) -> RouteTag {
        match (self.0 & ROUTE_MASK) >> ROUTE_SHIFT {
            0 => RouteTag::Port,
            1 => RouteTag::Ring,
            _ => RouteTag::Pool,
        }
    }

    /// The index of the ring a ring operation was routed through.
    pub(super) fn ring(self) -> usize {
        ((self.0 & RING_MASK) >> RING_SHIFT) as usize
    }

    /// Whether an IOCP packet arrived while the slot was `Issuing` or `PIN`-guarded.
    pub(super) fn arrived(self) -> bool {
        self.0 & ARRIVED != 0
    }

    pub(super) fn generation(self) -> u32 {
        (self.0 >> GENERATION_SHIFT) as u32
    }

    fn with_state(self, state: State) -> Self {
        Self((self.0 & !STATE_MASK) | state as u64)
    }

    fn next_generation(self) -> Self {
        let generation = self.generation().wrapping_add(1);
        Self((self.0 & u64::from(u32::MAX)) | (u64::from(generation) << GENERATION_SHIFT))
    }
}

/// Outcome of recording an IOCP packet on a slot that may be `Issuing` or `PIN`-guarded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum RecordArrived {
    /// Stored `bytes` and set `ARRIVED` atomically while `Issuing` or `PIN` held the slot.
    Recorded,
    /// Slot is already `InFlight` with no `PIN` or `ARRIVED`; caller may take it now.
    ReadyNow,
    /// `ARRIVED` was already set for this slot (duplicate packet).
    AlreadySet,
    /// Slot is `Idle`, `Busy`, or not on `RouteTag::Port`.
    Stray,
}

/// What a thread that asks an operation to end finds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Asked {
    /// The operation ended, or was asked already: nothing was done.
    Nothing,
    /// The reason was recorded; the call is made to end when it is armed or taken again.
    Recorded,
    /// The reason was recorded and the call is in flight: the caller cancels it, then calls
    /// [`SlotCell::unpin`].
    Cancel,
}

/// A slot: its record, its state word and the serial of its operation. `rec` is first, so a
/// record's address is its slot's.
#[repr(C)]
pub(super) struct SlotCell<T> {
    rec: UnsafeCell<T>,
    word: AtomicU64,
    /// Names the operation in the slot: it stays the same through the operation's pieces (the
    /// generation changes at each), and is new for each operation.
    serial: AtomicU64,
    /// Transfer byte count saved when an IOCP packet arrives while `Issuing` or `PIN` is set.
    arrived_bytes: AtomicU32,
}

// SAFETY: the record is touched by one thread at a time, as the word says: the issuer while
// `Issuing`, the thread that took it while `Busy`, and the kernel (through raw pointers) while
// `InFlight`; the canceller of a pinned slot reads it, which no one writes while the pin is up.
unsafe impl<T: Send> Sync for SlotCell<T> {}

impl<T: Default> SlotCell<T> {
    fn new() -> Self {
        Self {
            rec: UnsafeCell::new(T::default()),
            word: AtomicU64::new(Word(0).with_state(State::Idle).0),
            serial: AtomicU64::new(0),
            arrived_bytes: AtomicU32::new(0),
        }
    }
}

impl<T> SlotCell<T> {
    /// The record. What may be done with it depends on the word.
    pub(super) fn rec(&self) -> *mut T {
        self.rec.get()
    }

    pub(super) fn load(&self) -> Word {
        Word(self.word.load(Ordering::Acquire))
    }

    pub(super) fn serial(&self) -> u64 {
        self.serial.load(Ordering::Acquire)
    }

    fn swap(&self, seen: Word, new: Word) -> bool {
        self.word
            .compare_exchange(seen.0, new.0, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
    }

    /// The idle slot, which the caller owns (it came from [`Slab::alloc`]), begins an operation:
    /// the generation is new. Returns it.
    pub(super) fn open(
        &self,
        state: State,
        route: RouteTag,
        ring: usize,
        cancellable: bool,
        serial: u64,
    ) -> u32 {
        let old = self.load();
        debug_assert_eq!(old.state(), State::Idle);
        let mut word = old.next_generation().with_state(state).0 & !(END_MASK | PIN | ARRIVED);
        word &= !(CANCELLABLE | ROUTE_MASK | RING_MASK);
        word |= (route as u64) << ROUTE_SHIFT;
        word |= (ring as u64 & 0xff) << RING_SHIFT;
        if cancellable {
            word |= CANCELLABLE;
        }
        // The serial is published before the word: a reader that sees the word sees it.
        self.serial.store(serial, Ordering::Release);
        self.word.store(word, Ordering::Release);
        Word(word).generation()
    }

    /// The holder of a `Busy` slot issues its next piece: a new generation in `state`. Not if it
    /// was asked to end meanwhile: that is the reason, and the slot stays as it was.
    #[cfg(test)]
    pub(super) fn reissue(&self, state: State) -> Result<u32, End> {
        loop {
            let seen = self.load();
            debug_assert_eq!(seen.state(), State::Busy);
            if let Some(why) = seen.end() {
                return Err(why);
            }
            let new = seen.next_generation().with_state(state);
            if self.swap(seen, new) {
                return Ok(new.generation());
            }
        }
    }

    /// The holder moves the slot to `state`. Going in flight after being asked to end meanwhile (a
    /// cancel or a limit while its call was being made) pins the slot if its call can be cancelled:
    /// returns `true`, and the caller cancels the call, then calls [`unpin`](Self::unpin).
    pub(super) fn arm(&self, state: State) -> bool {
        loop {
            let seen = self.load();
            let mut new = seen.with_state(state);
            let pin = state == State::InFlight && seen.end().is_some() && seen.cancellable();
            if pin {
                new.0 |= PIN;
            }
            if self.swap(seen, new) {
                return pin;
            }
        }
    }

    /// Aborts an `Issuing` slot after a synchronous OS submission error, moving it to `Busy` and
    /// clearing `ARRIVED`. Returns `true` if a packet had already recorded `ARRIVED`.
    pub(super) fn abort_issuing(&self) -> bool {
        loop {
            let seen = self.load();
            debug_assert_eq!(seen.state(), State::Issuing);
            let new = Word(seen.0 & !ARRIVED).with_state(State::Busy);
            if self.swap(seen, new) {
                return seen.arrived();
            }
        }
    }

    /// Records a port completion packet that arrived while `Issuing` or `PIN` prevented taking the
    /// slot immediately. Only the single poller inside `SourceCell<Poller>` calls this.
    pub(super) fn record_arrived(&self, bytes: u32) -> RecordArrived {
        loop {
            let seen = self.load();
            if seen.route() != RouteTag::Port {
                return RecordArrived::Stray;
            }
            match seen.state() {
                State::Issuing => {
                    if seen.arrived() {
                        return RecordArrived::AlreadySet;
                    }
                    self.arrived_bytes.store(bytes, Ordering::Release);
                    if self.swap(seen, Word(seen.0 | ARRIVED)) {
                        return RecordArrived::Recorded;
                    }
                }
                State::InFlight if seen.pinned() => {
                    if seen.arrived() {
                        return RecordArrived::AlreadySet;
                    }
                    self.arrived_bytes.store(bytes, Ordering::Release);
                    if self.swap(seen, Word(seen.0 | ARRIVED)) {
                        return RecordArrived::Recorded;
                    }
                }
                State::InFlight => {
                    return if seen.arrived() {
                        RecordArrived::AlreadySet
                    } else {
                        RecordArrived::ReadyNow
                    };
                }
                State::Idle | State::Busy => return RecordArrived::Stray,
            }
        }
    }

    /// Takes an `InFlight | ARRIVED` slot (`Busy`, clearing `ARRIVED`) when `decide` accepts it.
    pub(super) fn take_arrived<R>(
        &self,
        mut decide: impl FnMut(Word, u32) -> Result<(), R>,
    ) -> Result<(Word, u32), R> {
        loop {
            let seen = self.load();
            let bytes = self.arrived_bytes.load(Ordering::Acquire);
            decide(seen, bytes)?;
            let new = Word(seen.0 & !ARRIVED).with_state(State::Busy);
            if self.swap(seen, new) {
                return Ok((seen, bytes));
            }
        }
    }

    /// Clears `ARRIVED` on a slot whose deferred packet was stale; returns `true` if cleared.
    pub(super) fn clear_arrived(&self) -> bool {
        (self.word.fetch_and(!ARRIVED, Ordering::AcqRel) & ARRIVED) != 0
    }

    /// The cancel is made: the slot can be taken.
    pub(super) fn unpin(&self) {
        self.word.fetch_and(!PIN, Ordering::AcqRel);
    }

    /// The holder is done with the slot. The word goes idle before the slot is offered again.
    pub(super) fn release(&self) {
        let seen = self.load();
        debug_assert_eq!(seen.state(), State::Busy);
        let idle = Word(seen.0 & !(END_MASK | PIN | ARRIVED | STATE_MASK));
        self.word.store(idle.0, Ordering::Release);
    }

    /// Asks the operation `serial` to end, for `why`, from any thread.
    pub(super) fn ask_to_end(&self, serial: u64, why: End) -> Asked {
        loop {
            let seen = self.load();
            if seen.state() == State::Idle || seen.end().is_some() {
                return Asked::Nothing;
            }
            // The serial belongs to the operation of `seen` if the word did not change meanwhile:
            // the slot goes idle before it is begun again, and a begin writes the serial first.
            let found = self.serial();
            if self.load() != seen {
                continue;
            }
            if found != serial {
                return Asked::Nothing;
            }
            let pin = seen.state() == State::InFlight && seen.cancellable();
            let mut new = Word(seen.0 | ((why as u64) << END_SHIFT));
            if pin {
                new.0 |= PIN;
            }
            if self.swap(seen, new) {
                return if pin { Asked::Cancel } else { Asked::Recorded };
            }
        }
    }

    /// Takes the slot (`Busy`) if `decide` says so of its word; returns the word it was taken
    /// from. `decide` runs again when the word changed under it, and may read what the word says
    /// is stable (the record of an `InFlight` slot of the port, which only the caller takes).
    pub(super) fn take<R>(&self, mut decide: impl FnMut(Word) -> Result<(), R>) -> Result<Word, R> {
        loop {
            let seen = self.load();
            decide(seen)?;
            if self.swap(seen, seen.with_state(State::Busy)) {
                return Ok(seen);
            }
        }
    }
}

/// Slots in the first chunk (the chunks double up to [`LARGEST_CHUNK`]).
const FIRST_CHUNK: u32 = 64;
const LARGEST_CHUNK: u32 = 4096;
/// Chunks that double: 64, 128, ..., 4096.
const GROWING_CHUNKS: u32 = 7;
/// The slots of the growing chunks.
const GROWN: u32 = FIRST_CHUNK * ((1 << GROWING_CHUNKS) - 1);

/// The first slot of chunk `chunk` and its size.
fn chunk_span(chunk: usize) -> (u32, u32) {
    let chunk = chunk as u32;
    if chunk < GROWING_CHUNKS {
        (FIRST_CHUNK * ((1 << chunk) - 1), FIRST_CHUNK << chunk)
    } else {
        (
            GROWN + (chunk - GROWING_CHUNKS) * LARGEST_CHUNK,
            LARGEST_CHUNK,
        )
    }
}

/// The chunk of `slot`, and its place in the chunk.
fn locate(slot: u32) -> (usize, usize) {
    let chunk = if slot < GROWN {
        (slot / FIRST_CHUNK + 1).ilog2() as usize
    } else {
        (GROWING_CHUNKS + (slot - GROWN) / LARGEST_CHUNK) as usize
    };
    let (start, _) = chunk_span(chunk);
    (chunk, (slot - start) as usize)
}

/// One installed chunk's address span `[base, end)` and its first slot index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ChunkRange {
    base: usize,
    end: usize,
    start: u32,
}

/// Immutable, address-sorted snapshot of installed chunk spans, linked to earlier snapshots so
/// [`Slab::drop`] frees every published snapshot without hazard pointers.
struct IndexNode {
    ranges: Box<[ChunkRange]>,
    prev: *mut IndexNode,
}

/// Per-chunk pointer and index-publication flag.
struct ChunkEntry<T> {
    ptr: AtomicPtr<SlotCell<T>>,
    /// `true` once `ptr`'s [`ChunkRange`] has been published into [`Slab::index`].
    indexed: AtomicBool,
}

/// Binary-searches `ranges` (strictly sorted, disjoint `[base, end)` spans) for `address`.
/// Returns `(slot, probes)` where `probes` is the number of range comparisons performed.
fn lookup_range(ranges: &[ChunkRange], address: usize, size: usize) -> (Option<u32>, usize) {
    let mut lo = 0;
    let mut hi = ranges.len();
    let mut probes = 0;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        probes += 1;
        if ranges[mid].base <= address {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 {
        return (None, probes);
    }
    let range = ranges[lo - 1];
    if address < range.end {
        let offset = address - range.base;
        if offset.is_multiple_of(size) {
            return (Some(range.start + (offset / size) as u32), probes);
        }
    }
    (None, probes)
}

/// The records of operations, by slot.
pub(super) struct Slab<T> {
    chunks: Box<[ChunkEntry<T>]>,
    /// Head of the immutable sorted chunk-range snapshot chain for `O(log chunks)` [`Self::slot_at`].
    index: AtomicPtr<IndexNode>,
    /// Slots made so far.
    made: AtomicU32,
    max: u32,
    freed: Producer<u32, Multi>,
    free: Consumer<u32, Multi>,
}

// SAFETY: the chunks are only reached through `SlotCell`s, which are `Sync` for `T: Send`, and
// `index` points to immutable `IndexNode` snapshots freed only in `Slab::drop`.
unsafe impl<T: Send> Sync for Slab<T> {}
// SAFETY: as above; the raw chunk pointers and `IndexNode` chain own their allocations.
unsafe impl<T: Send> Send for Slab<T> {}

impl<T: Default> Slab<T> {
    /// A slab of at most `max` slots.
    pub(super) fn new(max: u32) -> Self {
        let (last, _) = locate(max.saturating_sub(1));
        let queue: MpmcQueue<u32> = MpmcQueue::with_pool(256, 2);
        Self {
            chunks: (0..=last)
                .map(|_| ChunkEntry {
                    ptr: AtomicPtr::new(null_mut()),
                    indexed: AtomicBool::new(false),
                })
                .collect(),
            index: AtomicPtr::new(null_mut()),
            made: AtomicU32::new(0),
            max,
            freed: queue.producer(),
            free: queue.consumer(),
        }
    }

    /// A slot no one holds, or `None` if all `max` are in use. Its word is idle.
    pub(super) fn alloc(&self) -> Option<u32> {
        if let Some(slot) = self.free.poll() {
            return Some(slot);
        }
        let slot = self
            .made
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                (n < self.max).then_some(n + 1)
            })
            .ok()?;
        self.install(locate(slot).0);
        Some(slot)
    }

    /// Makes chunk `chunk` if it does not exist and publishes its address span into the sorted
    /// index before returning: whoever loses a chunk allocation race drops its own.
    fn install(&self, chunk: usize) {
        let entry = &self.chunks[chunk];
        if entry.indexed.load(Ordering::Acquire) {
            return;
        }
        let mut ptr = entry.ptr.load(Ordering::Acquire);
        if ptr.is_null() {
            let (_, len) = chunk_span(chunk);
            let cells: Box<[SlotCell<T>]> = (0..len).map(|_| SlotCell::new()).collect();
            let candidate = Box::into_raw(cells).cast::<SlotCell<T>>();
            match entry.ptr.compare_exchange(
                null_mut(),
                candidate,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => ptr = candidate,
                Err(existing) => {
                    // SAFETY: made just above with `len` cells and shared with no one.
                    drop(unsafe {
                        Box::from_raw(slice_from_raw_parts_mut(candidate, len as usize))
                    });
                    ptr = existing;
                }
            }
        }
        self.publish_range(chunk, ptr.addr());
        entry.indexed.store(true, Ordering::Release);
    }

    /// Inserts chunk `chunk`'s `[base, end)` span into the sorted snapshot chain if absent.
    fn publish_range(&self, chunk: usize, base: usize) {
        let (start, len) = chunk_span(chunk);
        let end = base + size_of::<SlotCell<T>>() * len as usize;
        let range = ChunkRange { base, end, start };
        let mut head = self.index.load(Ordering::Acquire);
        loop {
            let old_ranges: &[ChunkRange] = if head.is_null() {
                &[]
            } else {
                // SAFETY: `head` was published via `Box::into_raw`, is immutable after
                // publication, and is freed only in `Slab::drop`.
                unsafe { &(*head).ranges }
            };
            let Err(pos) = old_ranges.binary_search_by_key(&base, |r| r.base) else {
                return;
            };
            let mut next = Vec::with_capacity(old_ranges.len() + 1);
            next.extend_from_slice(&old_ranges[..pos]);
            next.push(range);
            next.extend_from_slice(&old_ranges[pos..]);
            let node = Box::into_raw(Box::new(IndexNode {
                ranges: next.into_boxed_slice(),
                prev: head,
            }));
            match self
                .index
                .compare_exchange(head, node, Ordering::AcqRel, Ordering::Acquire)
            {
                Ok(_) => return,
                Err(current) => {
                    // SAFETY: `node` was allocated just above and never published.
                    drop(unsafe { Box::from_raw(node) });
                    head = current;
                }
            }
        }
    }
}

impl<T> Slab<T> {
    /// The slot is free again; its word is idle.
    pub(super) fn free(&self, slot: u32) {
        let queued = self.freed.offer(slot);
        debug_assert!(queued.is_ok(), "the unbounded queue refused a slot");
    }

    /// Counts a slot as made without making its chunk, as a thread that was paused between the
    /// two does.
    #[cfg(test)]
    pub(super) fn reserve_without_chunk(&self) {
        self.made.fetch_add(1, Ordering::AcqRel);
    }

    /// Slots made so far (some may not be readable yet).
    pub(super) fn made(&self) -> u32 {
        self.made.load(Ordering::Acquire).min(self.max)
    }

    /// The cell of `slot`, if it was made.
    pub(super) fn cell(&self, slot: u32) -> Option<&SlotCell<T>> {
        if slot >= self.max {
            return None;
        }
        let (chunk, at) = locate(slot);
        let base = self.chunks[chunk].ptr.load(Ordering::Acquire);
        if base.is_null() {
            return None;
        }
        // SAFETY: the chunk has `chunk_span(chunk).1` cells and `at` is inside it; the chunk is
        // never freed while the slab lives.
        Some(unsafe { &*base.add(at) })
    }

    /// The slot whose record is at `address`, if one is (`O(log chunks)` binary search over the
    /// installed chunk spans; never dereferences `address`).
    pub(super) fn slot_at(&self, address: usize) -> Option<u32> {
        let node = self.index.load(Ordering::Acquire);
        if node.is_null() {
            return None;
        }
        // SAFETY: `node` was published via `Box::into_raw`, is immutable after publication, and
        // is freed only in `Slab::drop`.
        let ranges = unsafe { &(*node).ranges };
        lookup_range(ranges, address, size_of::<SlotCell<T>>()).0
    }

    /// Same as [`Self::slot_at`], also returning `(probes, indexed_chunks)` for complexity tests.
    #[cfg(test)]
    fn slot_at_counted(&self, address: usize) -> (Option<u32>, usize, usize) {
        let node = self.index.load(Ordering::Acquire);
        if node.is_null() {
            return (None, 0, 0);
        }
        // SAFETY: `node` was published via `Box::into_raw`, is immutable after publication, and
        // is freed only in `Slab::drop`.
        let ranges = unsafe { &(*node).ranges };
        let (slot, probes) = lookup_range(ranges, address, size_of::<SlotCell<T>>());
        (slot, probes, ranges.len())
    }

    /// Returns a copy of the currently published sorted chunk spans for unit tests.
    #[cfg(test)]
    fn published_ranges(&self) -> Vec<ChunkRange> {
        let node = self.index.load(Ordering::Acquire);
        if node.is_null() {
            return Vec::new();
        }
        // SAFETY: `node` was published via `Box::into_raw`, is immutable after publication, and
        // is freed only in `Slab::drop`.
        unsafe { (*node).ranges.to_vec() }
    }
}

impl<T> Drop for Slab<T> {
    fn drop(&mut self) {
        let mut node = *self.index.get_mut();
        while !node.is_null() {
            // SAFETY: every node in the `prev` chain was allocated with `Box::into_raw` and is
            // never freed until `Slab::drop`, where `&mut self` guarantees exclusivity.
            let boxed = unsafe { Box::from_raw(node) };
            node = boxed.prev;
        }
        for (chunk, entry) in self.chunks.iter().enumerate() {
            let base = entry.ptr.load(Ordering::Acquire);
            if base.is_null() {
                continue;
            }
            let (_, len) = chunk_span(chunk);
            // SAFETY: the chunk has `len` cells and nothing else refers to them (`&mut self`).
            let cells = unsafe { std::slice::from_raw_parts(base, len as usize) };
            // An operation in flight leaks: the kernel may still write into its buffers.
            if cells.iter().all(|cell| cell.load().state() == State::Idle) {
                // SAFETY: made by `Box::into_raw` of a slice of `len` cells, all idle.
                drop(unsafe { Box::from_raw(slice_from_raw_parts_mut(base, len as usize)) });
            }
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/win/slab.rs"]
mod tests;
