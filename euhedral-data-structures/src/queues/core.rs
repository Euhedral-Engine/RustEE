//! The chunked ring-buffer queue behind every queue flavour (`BaseConcurrentQueue` upstream).
//!
//! Elements live in power-of-two ring chunks. Counters advance by [`INCREMENT`] per element and wrap
//! onto a chunk through `chunk_mask`. A producer may write up to `epoch`; when the ring is full an
//! unbounded queue links a fresh chunk by publishing a `LINK` slot, and the consumer follows it.
//!
//! Every method is `unsafe` because it relies on a role contract that the handles in `queue.rs`
//! enforce: one single-producer (`sp_*`) caller at a time, one single-consumer (`sc_*`) caller at a time.

use super::chunk::{Chunk, ChunkPool, FULL, LINK, SlotStorage, TaggedSlot};
use super::queue::Sink;
use super::queue_utils::{INCREMENT, MAX_SIZE, RESIZING, SHIFT, round_chunk_size};
use crate::atomics::CachePadded;
use std::cell::UnsafeCell;
use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering};

/// State only the consumer writes; producers read `head` to learn how much room there is.
struct ConsumerState<T, S: SlotStorage<T> = TaggedSlot<T>> {
    head: AtomicU64,
    head_chunk: UnsafeCell<*mut Chunk<T, S>>,
}

/// State only the producer (or, for multiple producers, the one resizing) writes.
struct ProducerState<T, S: SlotStorage<T> = TaggedSlot<T>> {
    epoch: AtomicU64,
    tail_chunk: AtomicPtr<Chunk<T, S>>,
}

/// Fixed at construction and read by every operation.
struct Config {
    chunk_len: usize,
    chunk_mask: u64,
    /// How far past `head` a producer may write, in counter units.
    window: u64,
    bounded: bool,
    capacity: u64,
    /// The most a multi-consumer drain takes per hold of the consumer lock.
    max_consume_batch: u64,
}

/// Written only occasionally: the pool at chunk boundaries, the role flags when a handle is made, and
/// the statistics. Kept off the hot lines so that traffic never invalidates them.
pub(crate) struct Shared<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pool: ChunkPool<T, S>,
    chunks_allocated: AtomicUsize,
    pub(crate) producer_taken: AtomicBool,
    pub(crate) consumer_taken: AtomicBool,
}

/// The queue's state, padded the way upstream pads it.
///
/// Upstream stacks base classes to put each hot group between 128-byte runs of dead `long`s:
///
/// ```text
/// TailPad(128) | tail | MidPad1(128) | head, headQueue | MidPad2(120) | tailEpoch, tailQueue | StartPad(128)
/// ```
///
/// followed by its read-only configuration and, for multiple consumers, the consumer flag with padding
/// of its own. Here `CachePadded` gives each group a 128-byte aligned block to itself, and `repr(C)`
/// keeps them in upstream's order, so a producer, a consumer and a resizing thread never contend for a
/// line they do not both need:
///
/// | block | here                            | upstream                        |
/// |-------|---------------------------------|---------------------------------|
/// | before | the `Arc` header, alone in its block | `TailPad`                       |
/// | 1     | `tail`                          | `tail` between `TailPad`/`MidPad1` |
/// | 2     | `consumer`: `head`, head chunk  | `head`, `headQueue` + `MidPad2` |
/// | 3     | `producer`: `epoch`, tail chunk | `tailEpoch`, `tailQueue` + `StartPad` |
/// | 4     | `config`, read by every operation | `chunkMask`, `bounded`, ...     |
/// | 5     | `shared`: pool, statistics, role flags | the allocator, which is its own padded queue upstream |
/// | 6     | `mc_lock`                       | `mcFlag` + the `MultiConsumer` padding |
#[repr(C)]
pub(crate) struct Core<T, S: SlotStorage<T> = TaggedSlot<T>> {
    tail: CachePadded<AtomicU64>,
    consumer: CachePadded<ConsumerState<T, S>>,
    producer: CachePadded<ProducerState<T, S>>,
    config: CachePadded<Config>,
    pub(crate) shared: CachePadded<Shared<T, S>>,
    /// Zero, or the token of the thread currently acting as the consumer of a multi-consumer queue.
    mc_lock: CachePadded<AtomicU64>,
}

unsafe impl<T: Send, S: SlotStorage<T>> Send for Core<T, S> {}
unsafe impl<T: Send, S: SlotStorage<T>> Sync for Core<T, S> {}

impl<T, S: SlotStorage<T>> Core<T, S> {
    /// An unbounded queue whose chunks hold `round_chunk_size(chunk_size)` ring slots.
    pub(crate) fn new(chunk_size: usize, max_pooled_chunks: usize) -> Self {
        let chunk_len = round_chunk_size(chunk_size.max(2) as u64) as usize;
        let window = ((chunk_len as u64) - 1) << SHIFT;
        Self::build(chunk_len, window, false, u64::MAX, max_pooled_chunks)
    }

    /// A queue that holds exactly `capacity` elements and never allocates another chunk.
    pub(crate) fn bounded(capacity: usize) -> Self {
        assert!(capacity > 0, "capacity must be positive");
        assert!(
            (capacity as u64) < MAX_SIZE,
            "capacity must be below {MAX_SIZE}"
        );
        // One spare slot lets a full ring be told apart from an empty one.
        let chunk_len = round_chunk_size(capacity as u64 + 1) as usize;
        Self::build(
            chunk_len,
            (capacity as u64) << SHIFT,
            true,
            capacity as u64,
            0,
        )
    }

    fn build(
        chunk_len: usize,
        window: u64,
        bounded: bool,
        capacity: u64,
        max_pooled_chunks: usize,
    ) -> Self {
        let first = Box::into_raw(Chunk::new(chunk_len));
        Self {
            tail: CachePadded::new(AtomicU64::new(0)),
            consumer: CachePadded::new(ConsumerState {
                head: AtomicU64::new(0),
                head_chunk: UnsafeCell::new(first),
            }),
            producer: CachePadded::new(ProducerState {
                epoch: AtomicU64::new(window),
                tail_chunk: AtomicPtr::new(first),
            }),
            shared: CachePadded::new(Shared {
                pool: ChunkPool::new(max_pooled_chunks),
                chunks_allocated: AtomicUsize::new(0),
                producer_taken: AtomicBool::new(false),
                consumer_taken: AtomicBool::new(false),
            }),
            config: CachePadded::new(Config {
                chunk_len,
                chunk_mask: ((chunk_len as u64) - 1) << SHIFT,
                window,
                bounded,
                capacity,
                max_consume_batch: u64::MAX,
            }),
            mc_lock: CachePadded::new(AtomicU64::new(0)),
        }
    }

    #[inline]
    pub(crate) fn capacity(&self) -> u64 {
        self.config.capacity
    }

    pub(crate) fn max_pooled_chunks(&self) -> usize {
        self.shared.pool.max()
    }

    pub(crate) fn pooled_chunks(&self) -> usize {
        self.shared.pool.len()
    }

    pub(crate) fn chunks_allocated(&self) -> usize {
        self.shared.chunks_allocated.load(Ordering::Relaxed)
    }

    #[inline]
    pub(crate) fn max_consume_batch(&self) -> u64 {
        self.config.max_consume_batch
    }

    /// Sets the batch cap while the queue is still unshared.
    pub(crate) fn set_max_consume_batch(&mut self, batch: u64) {
        self.config.max_consume_batch = batch;
    }

    // ----- Consumer lock (multiple consumers) -----

    /// Becomes the active consumer unless another one is, without waiting.
    #[inline]
    pub(crate) fn try_lock_consumers(&self) -> Option<ConsumerLock<'_>> {
        let token = thread_token();
        self.mc_lock
            .compare_exchange(0, token, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
            // Lazily: building the guard eagerly would drop it, and so unlock, when the attempt failed.
            .then(|| ConsumerLock {
                cell: &self.mc_lock,
            })
    }

    /// Becomes the active consumer, waiting for the current one to finish.
    ///
    /// # Panics
    ///
    /// Panics if the calling thread is already the active consumer, since it would wait for itself.
    pub(crate) fn lock_consumers(&self) -> ConsumerLock<'_> {
        loop {
            if let Some(lock) = self.try_lock_consumers() {
                return lock;
            }
            assert!(
                self.mc_lock.load(Ordering::Relaxed) != thread_token(),
                "clear called from inside a consumer callback of the same queue"
            );
            #[allow(clippy::disallowed_methods, reason = "LIFECYCLE(D2)")]
            std::hint::spin_loop();
        }
    }

    /// Reserved positions, which can include slots a producer has claimed but not yet published.
    #[inline]
    pub(crate) fn size_long(&self) -> u64 {
        // `head` first: it only grows, so a later `tail` is never behind it.
        let head = self.consumer.head.load(Ordering::Acquire);
        let tail = self.tail.load(Ordering::Acquire);
        tail.saturating_sub(head) >> SHIFT
    }

    /// The ring slot a counter position maps to.
    #[inline]
    fn index(&self, position: u64) -> usize {
        ((position & self.config.chunk_mask) >> SHIFT) as usize
    }

    /// Returns a reference to the slot at `position` in `chunk` without bounds checking.
    ///
    /// # Safety
    ///
    /// `chunk` must belong to this `Core` so `chunk.slots.len() == self.config.chunk_len`.
    #[inline]
    unsafe fn slot_at<'a>(&self, chunk: &'a Chunk<T, S>, position: u64) -> &'a S {
        let idx = self.index(position);
        debug_assert!(idx < chunk.slots.len());
        // SAFETY: `self.config.chunk_mask == ((chunk_len - 1) << SHIFT)` with `chunk_len` a power
        // of two, so `idx = ((position & chunk_mask) >> SHIFT) < chunk_len == chunk.slots.len()`.
        unsafe { chunk.slots.get_unchecked(idx) }
    }

    fn allocate_chunk(&self) -> *mut Chunk<T, S> {
        let chunk = self.shared.pool.pop().unwrap_or_else(|| {
            self.shared.chunks_allocated.fetch_add(1, Ordering::Relaxed);
            Chunk::new(self.config.chunk_len)
        });
        Box::into_raw(chunk)
    }

    /// Hands a fully consumed chunk to the pool, or frees it.
    ///
    /// # Safety
    ///
    /// `chunk` must be a chunk of this queue whose slots are all `EMPTY` and whose `next` is null, and
    /// the caller must not touch it afterwards: a producer may reuse it at once.
    unsafe fn release_chunk(&self, chunk: *mut Chunk<T, S>) {
        self.shared.pool.push(unsafe { Box::from_raw(chunk) });
    }

    /// Ends `old` at the slot for `position` and continues in `next`.
    ///
    /// # Safety
    ///
    /// The caller must own that slot, which is free, and `next` must be a fresh chunk.
    unsafe fn link(&self, old: *mut Chunk<T, S>, next: *mut Chunk<T, S>, position: u64) {
        let old = unsafe { &*old };
        // Published by the release store on the slot just below.
        old.next.store(next, Ordering::Relaxed);
        unsafe { self.slot_at(old, position).link() };
    }

    // ----- Single producer -----

    /// Appends `item`, or hands it back if a bounded queue is full.
    ///
    /// # Safety
    ///
    /// At most one thread may call the `sp_*` methods at a time, and none may call the `mp_*` ones.
    #[inline]
    pub(crate) unsafe fn sp_offer(&self, item: T) -> Result<(), T> {
        let tail = self.tail.load(Ordering::Relaxed);
        while self.producer.epoch.load(Ordering::Relaxed) <= tail {
            if !unsafe { self.sp_make_room(tail) } {
                return Err(item);
            }
        }
        let chunk = unsafe { &*self.producer.tail_chunk.load(Ordering::Relaxed) };
        unsafe { self.slot_at(chunk, tail).publish(item) };
        self.tail.store(tail + INCREMENT, Ordering::Release);
        Ok(())
    }

    /// Moves items from the front of `items` until the queue is full, returning how many.
    ///
    /// # Safety
    ///
    /// As for [`sp_offer`](Self::sp_offer).
    pub(crate) unsafe fn sp_fill(&self, items: &mut Vec<T>) -> usize {
        if items.is_empty() {
            return 0;
        }
        let mut drain = VecPrefixDrain::new(items);
        while drain.remaining() > 0 {
            let tail = self.tail.load(Ordering::Relaxed);
            let epoch = self.producer.epoch.load(Ordering::Relaxed);
            if epoch <= tail {
                if !unsafe { self.sp_make_room(tail) } {
                    break;
                }
                continue;
            }

            let count = (((epoch - tail) >> SHIFT) as usize).min(drain.remaining());
            let chunk = unsafe { &*self.producer.tail_chunk.load(Ordering::Relaxed) };
            let mut position = tail;
            for _ in 0..count {
                // SAFETY: `count <= drain.remaining()`, so the cursor stays below `original_len`.
                let item = unsafe { drain.take_next() };
                unsafe { self.slot_at(chunk, position).publish(item) };
                position += INCREMENT;
            }
            self.tail.store(position, Ordering::Release);
        }
        drain.taken()
    }

    /// The producer has caught up with `epoch`. Raises it if the consumer freed room, otherwise starts
    /// a new chunk; returns false only for a full bounded queue.
    unsafe fn sp_make_room(&self, tail: u64) -> bool {
        let head = self.consumer.head.load(Ordering::Acquire);
        if head + self.config.window > tail {
            self.producer
                .epoch
                .store(head + self.config.window, Ordering::Relaxed);
            return true;
        }
        if self.config.bounded {
            return false;
        }

        let old = self.producer.tail_chunk.load(Ordering::Relaxed);
        let next = self.allocate_chunk();
        unsafe { self.link(old, next, tail) };
        self.producer.tail_chunk.store(next, Ordering::Relaxed);
        self.producer
            .epoch
            .store(tail + self.config.window, Ordering::Relaxed);
        true
    }

    // ----- Multiple producers -----

    /// Appends `item`, or hands it back if a bounded queue is full.
    ///
    /// # Safety
    ///
    /// The `mp_*` methods may run on any number of threads at once, but never on a queue that is also
    /// used through the `sp_*` methods.
    #[inline]
    pub(crate) unsafe fn mp_offer(&self, item: T) -> Result<(), T> {
        match unsafe { self.mp_reserve(INCREMENT) } {
            Reservation::Reserved { chunk, tail, .. } => {
                unsafe { self.slot_at(&*chunk, tail).publish(item) };
                Ok(())
            }
            Reservation::Full => Err(item),
        }
    }

    /// Moves items from the front of `items` until the queue is full, returning how many.
    ///
    /// # Safety
    ///
    /// As for [`mp_offer`](Self::mp_offer).
    pub(crate) unsafe fn mp_fill(&self, items: &mut Vec<T>) -> usize {
        if items.is_empty() {
            return 0;
        }
        let mut drain = VecPrefixDrain::new(items);
        while drain.remaining() > 0 {
            let wanted = (drain.remaining().min((u64::MAX >> SHIFT) as usize) as u64) << SHIFT;
            match unsafe { self.mp_reserve(wanted) } {
                Reservation::Full => break,
                Reservation::Reserved { chunk, tail, count } => {
                    let count = (count >> SHIFT) as usize;
                    // Write through the chunk the reservation came from, not whatever the tail chunk
                    // is by now: another producer may already have moved on to a newer one.
                    let chunk = unsafe { &*chunk };
                    for i in 0..count {
                        // SAFETY: `mp_reserve` never reserves more than `wanted`, so
                        // `count <= drain.remaining()`.
                        let item = unsafe { drain.take_next() };
                        let position = tail + (i as u64) * INCREMENT;
                        unsafe { self.slot_at(chunk, position).publish(item) };
                    }
                }
            }
        }
        drain.taken()
    }

    /// Claims between one slot and `wanted` counter units of room at the tail, never more than the
    /// current epoch allows. Starts a new chunk when the ring is full and the queue is unbounded; that
    /// producer claims the first slot of the new chunk.
    #[inline]
    unsafe fn mp_reserve(&self, wanted: u64) -> Reservation<T, S> {
        loop {
            let tail = self.tail.load(Ordering::Acquire);
            if tail & RESIZING != 0 {
                // Another producer is installing a chunk and will clear the flag in a moment.
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                std::hint::spin_loop();
                continue;
            }
            let epoch = self.producer.epoch.load(Ordering::Acquire);
            // Java reads the tail chunk plain. The acquire load of `tail` above pairs with the release a resizing
            // producer ends with, which follows its store of the chunk, so this load sees that chunk or a newer one;
            // the compare-and-set of `tail` below fails if the chunk changed since.
            let chunk = self.producer.tail_chunk.load(Ordering::Relaxed);

            let mut limit = epoch;
            if epoch <= tail {
                // Out of room for this epoch: see whether the consumer has freed some.
                let head = self.consumer.head.load(Ordering::Acquire);
                let next_epoch = head + self.config.window;
                if next_epoch <= tail {
                    if self.config.bounded {
                        return Reservation::Full;
                    }
                    if self
                        .tail
                        .compare_exchange(
                            tail,
                            tail | RESIZING,
                            Ordering::AcqRel,
                            Ordering::Relaxed,
                        )
                        .is_ok()
                    {
                        return unsafe { self.mp_resize(chunk, tail) };
                    }
                    continue;
                }
                if self
                    .producer
                    .epoch
                    .compare_exchange(epoch, next_epoch, Ordering::AcqRel, Ordering::Relaxed)
                    .is_err()
                {
                    continue;
                }
                limit = next_epoch;
            }

            let count = wanted.min(limit - tail);
            if self
                .tail
                .compare_exchange(tail, tail + count, Ordering::AcqRel, Ordering::Relaxed)
                .is_ok()
            {
                return Reservation::Reserved { chunk, tail, count };
            }
        }
    }

    /// Installs a new tail chunk. The caller has set the resizing flag in the tail, which keeps every
    /// other producer out, and `old` is the tail chunk: the tail has not moved since it was read.
    #[cold]
    #[inline(never)]
    unsafe fn mp_resize(&self, old: *mut Chunk<T, S>, tail: u64) -> Reservation<T, S> {
        let next = self.allocate_chunk();
        self.producer.tail_chunk.store(next, Ordering::Relaxed);
        self.producer
            .epoch
            .store(tail + self.config.window, Ordering::Relaxed);
        unsafe { self.link(old, next, tail) };
        // Clears the flag and takes the first slot of `next` for this producer. The release makes the
        // new chunk, epoch and link visible to the producers waiting on the flag.
        self.tail.fetch_add(RESIZING, Ordering::Release);
        Reservation::Reserved {
            chunk: next,
            tail,
            count: INCREMENT,
        }
    }

    // ----- Single consumer -----

    /// Removes and returns the oldest published element.
    ///
    /// # Safety
    ///
    /// At most one thread may call the `sc_*` methods at a time, and the references they return must
    /// not be used after the next `sc_*` call.
    #[inline]
    pub(crate) unsafe fn sc_poll(&self) -> Option<T> {
        let head = self.consumer.head.load(Ordering::Relaxed);
        let slot = unsafe { self.sc_slot(head) }?;
        let item = unsafe { slot.take() };
        self.consumer
            .head
            .store(head + INCREMENT, Ordering::Release);
        Some(item)
    }

    /// The oldest published element, left in place.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    pub(crate) unsafe fn sc_peek(&self) -> Option<&T> {
        let head = self.consumer.head.load(Ordering::Relaxed);
        let slot = unsafe { self.sc_slot(head) }?;
        Some(unsafe { slot.peek() })
    }

    /// Hands up to `limit` elements to `consume`, stopping before the first one `stop` accepts.
    ///
    /// The head is published when this returns or unwinds, so a panicking callback leaves the queue
    /// consistent: the element it was given is gone, the rest are still queued.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    pub(crate) unsafe fn sc_drain(
        &self,
        consume: &mut impl FnMut(T),
        stop: &mut impl FnMut(&T) -> bool,
        limit: u64,
    ) -> u64 {
        let mut commit = HeadCommit {
            cell: &self.consumer.head,
            head: self.consumer.head.load(Ordering::Relaxed),
        };
        let mut total = 0;
        while total < limit {
            let Some(slot) = (unsafe { self.sc_slot(commit.head) }) else {
                break;
            };
            if stop(unsafe { slot.peek() }) {
                break;
            }
            let item = unsafe { slot.take() };
            commit.head += INCREMENT;
            total += 1;
            consume(item);
        }
        total
    }

    /// Moves up to `limit` elements into `sink`, stopping at the first one it rejects.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    pub(crate) unsafe fn sc_transfer(
        &self,
        sink: &mut impl Sink<T>,
        inspect: &mut impl FnMut(&T),
        limit: u64,
    ) -> u64 {
        let mut commit = HeadCommit {
            cell: &self.consumer.head,
            head: self.consumer.head.load(Ordering::Relaxed),
        };
        let mut total = 0;
        while total < limit {
            let Some(slot) = (unsafe { self.sc_slot(commit.head) }) else {
                break;
            };
            inspect(unsafe { slot.peek() });
            let item = unsafe { slot.take() };
            // Advance before pushing, so a sink that panics has consumed the element and nothing else.
            commit.head += INCREMENT;
            match sink.push(item) {
                Ok(()) => total += 1,
                Err(item) => {
                    // Nothing else touches this slot while the head stays put: return the element to it.
                    unsafe { slot.publish(item) };
                    commit.head -= INCREMENT;
                    break;
                }
            }
        }
        total
    }

    /// The slot at `head` if it holds a published element, retiring finished chunks on the way.
    #[inline]
    unsafe fn sc_slot(&self, head: u64) -> Option<&S> {
        loop {
            let chunk_ptr = unsafe { *self.consumer.head_chunk.get() };
            let chunk = unsafe { &*chunk_ptr };
            let slot = unsafe { self.slot_at(chunk, head) };
            match slot.state() {
                FULL => return Some(slot),
                LINK => unsafe { self.sc_advance_chunk(chunk_ptr, head) },
                // EMPTY: nothing has been published here yet.
                _ => return None,
            }
        }
    }

    /// Follows a `LINK` slot to the next chunk and retires the finished chunk.
    ///
    /// # Safety
    ///
    /// `chunk_ptr` must be the current `head_chunk`, its slot at `head` must be `LINK`, and the
    /// caller must be the sole consumer.
    #[cold]
    #[inline(never)]
    unsafe fn sc_advance_chunk(&self, chunk_ptr: *mut Chunk<T, S>, head: u64) {
        let next = {
            let chunk = unsafe { &*chunk_ptr };
            // `next` was stored before the slot was published as LINK.
            let next = chunk.next.load(Ordering::Acquire);
            unsafe { self.slot_at(chunk, head).clear_link() };
            chunk.next.store(std::ptr::null_mut(), Ordering::Relaxed);
            next
        };
        unsafe { *self.consumer.head_chunk.get() = next };
        unsafe { self.release_chunk(chunk_ptr) };
    }
}

/// Held while a multi-consumer queue's consumer operation runs; released on drop, including by unwind.
pub(crate) struct ConsumerLock<'a> {
    cell: &'a AtomicU64,
}

impl Drop for ConsumerLock<'_> {
    #[inline]
    fn drop(&mut self) {
        self.cell.store(0, Ordering::Release);
    }
}

/// A non-zero number unique to the calling thread.
fn thread_token() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    thread_local! {
        static TOKEN: u64 = NEXT.fetch_add(1, Ordering::Relaxed);
    }
    TOKEN.with(|token| *token)
}

/// What a producer got from [`Core::mp_reserve`].
enum Reservation<T, S: SlotStorage<T>> {
    /// `count` counter units starting at `tail`, all in `chunk`.
    Reserved {
        chunk: *mut Chunk<T, S>,
        tail: u64,
        count: u64,
    },
    /// A bounded queue is full.
    Full,
}

/// Moves a contiguous prefix out of a `Vec<T>` without shifting on every chunk, compacting any
/// remaining suffix once on drop.
///
/// Clearing `items.len` to `0` at construction guarantees that an unwind never double-drops
/// elements already moved into the queue (`0..taken`). On drop (normal return or unwind), the
/// unconsumed suffix `taken..original_len` is shifted down to `0..remaining` in a single
/// `ptr::copy` and `items.len` is restored to `remaining`.
struct VecPrefixDrain<'a, T> {
    items: &'a mut Vec<T>,
    taken: usize,
    original_len: usize,
}

impl<'a, T> VecPrefixDrain<'a, T> {
    fn new(items: &'a mut Vec<T>) -> Self {
        let original_len = items.len();
        // SAFETY: `0 <= items.capacity()`, and setting length to 0 does not drop or invalidate the
        // `original_len` initialized elements still in `items`'s buffer. `VecPrefixDrain` holds
        // `&'a mut Vec<T>` exclusively and restores the exact unconsumed suffix in `Drop`.
        unsafe { items.set_len(0) };
        Self {
            items,
            taken: 0,
            original_len,
        }
    }

    fn remaining(&self) -> usize {
        self.original_len - self.taken
    }

    fn taken(&self) -> usize {
        self.taken
    }

    /// Moves out the next unconsumed element at `taken` and advances the cursor.
    ///
    /// # Safety
    ///
    /// The caller must ensure `self.taken < self.original_len`.
    unsafe fn take_next(&mut self) -> T {
        debug_assert!(self.taken < self.original_len);
        let index = self.taken;
        self.taken = index + 1;
        // SAFETY:
        // - `index < self.original_len <= self.items.capacity()`, so `as_ptr().add(index)` is
        //   within `self.items`'s allocation (or a valid aligned dangling pointer for ZSTs).
        // - `index..self.original_len` are initialized elements not yet moved out.
        // - Advancing `self.taken` transfers ownership of `index` to the caller so `Drop` will
        //   neither copy nor drop it.
        unsafe { ptr::read(self.items.as_ptr().add(index)) }
    }
}

impl<T> Drop for VecPrefixDrain<'_, T> {
    fn drop(&mut self) {
        let remaining = self.original_len - self.taken;
        if remaining > 0 && self.taken > 0 {
            let base = self.items.as_mut_ptr();
            // SAFETY:
            // - `0..self.taken` were moved out via `ptr::read` and are no longer owned by `items`.
            // - `self.taken..self.original_len` holds `remaining` initialized elements inside
            //   `self.items`'s allocation (`self.original_len <= self.items.capacity()`).
            // - `ptr::copy` permits overlapping source (`base + taken`) and destination (`base`)
            //   and is valid for zero-sized types.
            unsafe {
                ptr::copy(base.add(self.taken), base, remaining);
            }
        }
        // SAFETY:
        // - Indices `0..remaining` now hold the exact `remaining` initialized, unconsumed elements
        //   (untouched when `self.taken == 0`, or shifted from `self.taken..self.original_len`
        //   above).
        // - `remaining <= self.original_len <= self.items.capacity()`.
        unsafe {
            self.items.set_len(remaining);
        }
    }
}

/// Publishes the consumer's head when a drain finishes or unwinds.
struct HeadCommit<'a> {
    cell: &'a AtomicU64,
    head: u64,
}

impl Drop for HeadCommit<'_> {
    #[inline]
    fn drop(&mut self) {
        self.cell.store(self.head, Ordering::Release);
    }
}

impl<T, S: SlotStorage<T>> Drop for Core<T, S> {
    fn drop(&mut self) {
        // Only the chain from the head chunk is live; the chunk drop drops any elements still in it.
        let mut chunk = *self.consumer.head_chunk.get_mut();
        while !chunk.is_null() {
            let boxed = unsafe { Box::from_raw(chunk) };
            chunk = boxed.next.load(Ordering::Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::{Cell, RefCell};
    use std::mem::{align_of, offset_of, size_of};
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::rc::Rc;
    use std::sync::Arc;

    #[derive(Debug)]
    struct DropTracked {
        id: usize,
        drops: Rc<RefCell<Vec<usize>>>,
    }

    impl DropTracked {
        fn new(id: usize, drops: &Rc<RefCell<Vec<usize>>>) -> Self {
            Self {
                id,
                drops: Rc::clone(drops),
            }
        }
    }

    impl Drop for DropTracked {
        fn drop(&mut self) {
            self.drops.borrow_mut().push(self.id);
        }
    }

    thread_local! {
        static ZST_DROPS: Cell<usize> = const { Cell::new(0) };
    }

    struct ZstTracked;

    impl Drop for ZstTracked {
        fn drop(&mut self) {
            ZST_DROPS.with(|count| count.set(count.get() + 1));
        }
    }

    fn drain_all_sc<T>(core: &Core<T>) -> Vec<T> {
        let mut out = Vec::new();
        while let Some(item) = unsafe { core.sc_poll() } {
            out.push(item);
        }
        out
    }

    #[test]
    fn the_groups_follow_upstreams_order_each_alone_in_its_own_128_byte_block() {
        // tail | head | epoch | config | shared | consumer lock, as upstream stacks them.
        let offsets = [
            offset_of!(Core<u64>, tail),
            offset_of!(Core<u64>, consumer),
            offset_of!(Core<u64>, producer),
            offset_of!(Core<u64>, config),
            offset_of!(Core<u64>, shared),
            offset_of!(Core<u64>, mc_lock),
        ];

        assert_eq!(offsets, [0, 128, 256, 384, 512, 640]);
        assert_eq!(size_of::<Core<u64>>(), 768);
    }

    #[test]
    fn each_groups_data_fits_inside_its_block_so_dead_space_separates_it_from_the_next() {
        // What follows each group's data, up to the next group, is padding.
        assert!(size_of::<AtomicU64>() <= 128);
        assert!(size_of::<ConsumerState<u64>>() <= 128);
        assert!(size_of::<ProducerState<u64>>() <= 128);
        assert!(size_of::<Config>() <= 128);
        assert!(size_of::<Shared<u64>>() <= 128);
    }

    #[test]
    fn the_queue_is_aligned_so_the_arc_header_sits_in_a_block_of_its_own() {
        assert_eq!(align_of::<Core<u64>>(), 128);
        assert_eq!(size_of::<Core<u64>>() % 128, 0);
        // `ArcInner` puts its two counters in front of the value; the value's 128-byte alignment
        // pushes it to the next block, so the counters share a line with nothing hot.
        let shared = Arc::new(Core::<u64>::new(8, 0));
        assert_eq!(Arc::as_ptr(&shared) as usize % 128, 0);
    }

    #[test]
    fn partitions_do_not_share_a_core() {
        let a = Arc::new(Core::<u64>::new(8, 0));
        let b = Arc::new(Core::<u64>::new(8, 0));
        let (a, b) = (Arc::as_ptr(&a) as usize, Arc::as_ptr(&b) as usize);

        assert!(a.abs_diff(b) >= size_of::<Core<u64>>());
    }

    #[test]
    fn sp_fill_moves_multi_chunk_batches_in_order_and_drops_each_item_once() {
        let drops = Rc::new(RefCell::new(Vec::new()));
        // Chunk size 4 holds 3 items per chunk (1 spare slot), so 25 items span > 8 chunks.
        let core = Core::<DropTracked>::new(4, 0);
        let mut items: Vec<DropTracked> = (0..25).map(|id| DropTracked::new(id, &drops)).collect();
        let cap = items.capacity();

        // SAFETY: sole producer and consumer in this test.
        let moved = unsafe { core.sp_fill(&mut items) };
        assert_eq!(moved, 25);
        assert!(items.is_empty());
        assert_eq!(items.capacity(), cap);
        assert!(drops.borrow().is_empty());

        let taken = drain_all_sc(&core);
        let ids: Vec<usize> = taken.iter().map(|t| t.id).collect();
        assert_eq!(ids, (0..25).collect::<Vec<_>>());
        drop(taken);
        assert_eq!(*drops.borrow(), (0..25).collect::<Vec<_>>());
    }

    #[test]
    fn mp_fill_moves_multi_chunk_batches_in_order_and_drops_each_item_once() {
        let drops = Rc::new(RefCell::new(Vec::new()));
        let core = Core::<DropTracked>::new(4, 0);
        let mut items: Vec<DropTracked> = (0..25).map(|id| DropTracked::new(id, &drops)).collect();

        // SAFETY: only `mp_*` producer calls and single-thread consumer in this test.
        let moved = unsafe { core.mp_fill(&mut items) };
        assert_eq!(moved, 25);
        assert!(items.is_empty());
        assert!(drops.borrow().is_empty());

        let taken = drain_all_sc(&core);
        let ids: Vec<usize> = taken.iter().map(|t| t.id).collect();
        assert_eq!(ids, (0..25).collect::<Vec<_>>());
        drop(taken);
        assert_eq!(*drops.borrow(), (0..25).collect::<Vec<_>>());
    }

    #[test]
    fn sp_fill_and_mp_fill_retain_unconsumed_suffix_in_order_on_bounded_partial_fill() {
        for use_mp in [false, true] {
            let drops = Rc::new(RefCell::new(Vec::new()));
            let core = Core::<DropTracked>::bounded(5);
            let mut items: Vec<DropTracked> =
                (0..12).map(|id| DropTracked::new(id, &drops)).collect();

            // First fill takes 5, leaving [5..12] in order.
            let moved = if use_mp {
                unsafe { core.mp_fill(&mut items) }
            } else {
                unsafe { core.sp_fill(&mut items) }
            };
            assert_eq!(moved, 5);
            assert_eq!(
                items.iter().map(|t| t.id).collect::<Vec<_>>(),
                (5..12).collect::<Vec<_>>()
            );
            assert!(drops.borrow().is_empty());

            // Second fill while full takes 0 and leaves [5..12] untouched.
            let moved_full = if use_mp {
                unsafe { core.mp_fill(&mut items) }
            } else {
                unsafe { core.sp_fill(&mut items) }
            };
            assert_eq!(moved_full, 0);
            assert_eq!(
                items.iter().map(|t| t.id).collect::<Vec<_>>(),
                (5..12).collect::<Vec<_>>()
            );

            // Drain 3, then fill 3 more, leaving [8..12].
            let mut popped = Vec::new();
            for _ in 0..3 {
                popped.push(unsafe { core.sc_poll() }.unwrap().id);
            }
            assert_eq!(popped, vec![0, 1, 2]);
            let moved_next = if use_mp {
                unsafe { core.mp_fill(&mut items) }
            } else {
                unsafe { core.sp_fill(&mut items) }
            };
            assert_eq!(moved_next, 3);
            assert_eq!(
                items.iter().map(|t| t.id).collect::<Vec<_>>(),
                vec![8, 9, 10, 11]
            );

            // Drop remaining items in vec and remaining items in queue: all 12 drop exactly once.
            drop(items);
            drop(core);
            let mut seen = drops.borrow().clone();
            seen.sort_unstable();
            assert_eq!(seen, (0..12).collect::<Vec<_>>());
        }
    }

    #[test]
    fn sp_fill_and_mp_fill_handle_empty_and_zero_sized_types_including_drop() {
        assert_eq!(size_of::<ZstTracked>(), 0);

        // Empty Vec (including unallocated).
        let core_sp = Core::<u32>::new(4, 0);
        let core_mp = Core::<u32>::new(4, 0);
        let mut empty = Vec::<u32>::new();
        assert_eq!(unsafe { core_sp.sp_fill(&mut empty) }, 0);
        assert_eq!(unsafe { core_mp.mp_fill(&mut empty) }, 0);
        assert!(empty.is_empty());

        // Unit `()` across multiple chunks and bounded partial fill.
        let unit_unbounded = Core::<()>::new(4, 0);
        let mut units = vec![(); 17];
        assert_eq!(unsafe { unit_unbounded.sp_fill(&mut units) }, 17);
        assert!(units.is_empty());
        assert_eq!(drain_all_sc(&unit_unbounded).len(), 17);

        let unit_bounded = Core::<()>::bounded(3);
        let mut units = vec![(); 8];
        assert_eq!(unsafe { unit_bounded.mp_fill(&mut units) }, 3);
        assert_eq!(units.len(), 5);
        assert_eq!(drain_all_sc(&unit_bounded).len(), 3);

        // Drop-tracking ZST: every element dropped exactly once on partial fill.
        for use_mp in [false, true] {
            ZST_DROPS.with(|count| count.set(0));
            let core = Core::<ZstTracked>::bounded(4);
            let mut items: Vec<ZstTracked> = (0..10).map(|_| ZstTracked).collect();
            let moved = if use_mp {
                unsafe { core.mp_fill(&mut items) }
            } else {
                unsafe { core.sp_fill(&mut items) }
            };
            assert_eq!(moved, 4);
            assert_eq!(items.len(), 6);
            assert_eq!(ZST_DROPS.with(Cell::get), 0);
            drop(items);
            assert_eq!(ZST_DROPS.with(Cell::get), 6);
            drop(core);
            assert_eq!(ZST_DROPS.with(Cell::get), 10);
        }
    }

    #[test]
    fn vec_prefix_drain_compacts_remaining_suffix_on_panic_unwind_without_double_drop() {
        let drops = Rc::new(RefCell::new(Vec::new()));
        let mut items: Vec<DropTracked> = (0..6).map(|id| DropTracked::new(id, &drops)).collect();
        let mut moved_out = Vec::new();

        let result = catch_unwind(AssertUnwindSafe(|| {
            let mut drain = VecPrefixDrain::new(&mut items);
            // Move out the first 2 elements, then unwind before finishing.
            moved_out.push(unsafe { drain.take_next() });
            moved_out.push(unsafe { drain.take_next() });
            panic!("simulated mid-fill unwind");
        }));
        assert!(result.is_err());

        // `moved_out` owns [0, 1]; `items` was compacted to [2, 3, 4, 5]; nothing dropped yet.
        assert_eq!(
            moved_out.iter().map(|t| t.id).collect::<Vec<_>>(),
            vec![0, 1]
        );
        assert_eq!(
            items.iter().map(|t| t.id).collect::<Vec<_>>(),
            vec![2, 3, 4, 5]
        );
        assert!(drops.borrow().is_empty());

        drop(moved_out);
        assert_eq!(*drops.borrow(), vec![0, 1]);
        drop(items);
        assert_eq!(*drops.borrow(), vec![0, 1, 2, 3, 4, 5]);
    }
}
