//! The chunked ring-buffer queue behind every queue flavour (`BaseConcurrentQueue` upstream).
//!
//! Elements live in power-of-two ring chunks. Counters advance by [`INCREMENT`] per element and wrap
//! onto a chunk through `chunk_mask`. A producer may write up to `epoch`; when the ring is full an
//! unbounded queue links a fresh chunk by publishing a `LINK` slot, and the consumer follows it.
//!
//! Every method is `unsafe` because it relies on a role contract that the handles in `queue.rs`
//! enforce: one single-producer (`sp_*`) caller at a time, one single-consumer (`sc_*`) caller at a time.

use super::chunk::{Chunk, ChunkPool, FULL, LINK, SlotStorage, TaggedSlot};
use super::consumer_claim::{ConsumerLock, QueueClaim};
use super::core_config::Config;
use super::queue::Sink;
use super::queue_utils::{
    INCREMENT, MAX_SIZE, RESIZING, SHIFT, mp_fill_count, mp_fill_wanted, mp_min_count, mp_room,
    mp_used, sp_batch_count, sp_credit_exhausted, sp_next_ticket, sp_room,
};
use super::role_access::{RoleFlag, RoleFlags};
use super::sp_access::{ChunkEntry, QueueWord};
use super::vec_prefix::VecPrefixDrain;
use crate::atomics::CachePadded;
use crate::box_lease;
use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicPtr, AtomicUsize, Ordering};

const _: () = {
    assert!(size_of::<RoleFlag>() == size_of::<AtomicBool>());
    assert!(align_of::<RoleFlag>() == align_of::<AtomicBool>());
    assert!(size_of::<RoleFlags>() == size_of::<[AtomicBool; 2]>());
    assert!(align_of::<RoleFlags>() == align_of::<AtomicBool>());
    assert!(size_of::<ChunkEntry>() == size_of::<AtomicBool>());
    assert!(align_of::<ChunkEntry>() == align_of::<AtomicBool>());
    assert!(size_of::<QueueWord>() == size_of::<AtomicI64>());
    assert!(align_of::<QueueWord>() == align_of::<AtomicI64>());
};

/// State only the consumer writes; producers read `head` to learn how much room there is.
struct ConsumerState<T, S: SlotStorage<T> = TaggedSlot<T>> {
    head: QueueWord,
    head_chunk: UnsafeCell<*mut Chunk<T, S>>,
}

/// State only the producer (or, for multiple producers, the one resizing) writes.
struct ProducerState<T, S: SlotStorage<T> = TaggedSlot<T>> {
    epoch: QueueWord,
    tail_chunk: AtomicPtr<Chunk<T, S>>,
    /// Only the single producer accesses this between links and entry acquisitions.
    waiting_for_entry: UnsafeCell<bool>,
}

/// Written only occasionally: the pool at chunk boundaries, the role flags when a handle is made, and
/// the statistics. Kept off the hot lines so that traffic never invalidates them.
pub(crate) struct Shared<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pool: ChunkPool<T, S>,
    chunks_allocated: AtomicUsize,
    pub(super) roles: RoleFlags,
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
    tail: CachePadded<QueueWord>,
    consumer: CachePadded<ConsumerState<T, S>>,
    producer: CachePadded<ProducerState<T, S>>,
    config: CachePadded<Config>,
    pub(crate) shared: CachePadded<Shared<T, S>>,
    /// Whether a consumer currently holds this multi-consumer queue.
    mc_lock: CachePadded<QueueClaim>,
}

unsafe impl<T: Send, S: SlotStorage<T>> Send for Core<T, S> {}
unsafe impl<T: Send, S: SlotStorage<T>> Sync for Core<T, S> {}

impl<T, S: SlotStorage<T>> Core<T, S> {
    /// An unbounded queue whose chunks hold `round_chunk_size(chunk_size)` ring slots.
    pub(super) fn new(
        chunk_size: usize,
        max_pooled_chunks: usize,
        producer_held: bool,
        consumer_held: bool,
    ) -> Self {
        Self::build(
            Config::new(chunk_size),
            max_pooled_chunks,
            (producer_held, consumer_held),
        )
    }

    /// A queue that holds exactly `capacity` elements and never allocates another chunk.
    pub(super) fn bounded(capacity: usize, producer_held: bool, consumer_held: bool) -> Self {
        assert!(capacity > 0, "capacity must be positive");
        assert!(
            (capacity as u64) < MAX_SIZE,
            "capacity must be below {MAX_SIZE}"
        );
        Self::build(Config::bounded(capacity), 0, (producer_held, consumer_held))
    }

    fn build(
        config: Config,
        max_pooled_chunks: usize,
        (producer_held, consumer_held): (bool, bool),
    ) -> Self {
        let roles = RoleFlags::new(producer_held, consumer_held).0;
        let first = Chunk::new(config.ring().len());
        let pool = ChunkPool::new(max_pooled_chunks);
        let first = Box::into_raw(first);
        let (tail, head, epoch) = QueueWord::new_tickets(&config);
        Self {
            tail: CachePadded::new(tail),
            consumer: CachePadded::new(ConsumerState {
                head,
                head_chunk: UnsafeCell::new(first),
            }),
            producer: CachePadded::new(ProducerState {
                epoch,
                tail_chunk: AtomicPtr::new(first),
                waiting_for_entry: UnsafeCell::new(false),
            }),
            shared: CachePadded::new(Shared {
                pool,
                chunks_allocated: AtomicUsize::new(0),
                roles,
            }),
            config: CachePadded::new(config),
            mc_lock: CachePadded::new(QueueClaim::new()),
        }
    }

    #[inline]
    pub(crate) fn capacity(&self) -> u64 {
        self.config.capacity()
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
        self.config.max_consume_batch()
    }

    /// Sets the batch cap while the queue is still unshared.
    pub(crate) fn set_max_consume_batch(&mut self, batch: u64) {
        self.config.set_max_consume_batch(batch);
    }

    // ----- Consumer lock (multiple consumers) -----

    /// Becomes the active consumer unless another one is, without waiting.
    #[inline]
    pub(crate) fn try_lock_consumers(&self) -> Option<ConsumerLock<'_>> {
        self.mc_lock.try_lock()
    }

    pub(super) fn consumer_claim(&self) -> &QueueClaim {
        &self.mc_lock
    }

    /// The element count at rest within the counter range, or an estimate during concurrent changes.
    #[inline]
    pub(crate) fn size_long(&self) -> u64 {
        // Head first, so a later tail sample includes prior reservations.
        let head = self.consumer.head.load(Ordering::Acquire);
        let tail = self.tail.load(Ordering::Acquire);
        let distance = tail.wrapping_sub(head);
        if distance >= 0 {
            return (distance as u64) >> SHIFT;
        }

        // A single producer can publish one window before it advances tail. A consumer that
        // already took those slots can observe a small negative distance.
        if self.config.is_bounded() || distance >= -self.config.window() {
            return 0;
        }
        (distance as u64) >> SHIFT
    }

    /// The ring slot a counter position maps to.
    #[inline]
    fn index(&self, position: i64) -> usize {
        self.config.ring().index(position)
    }

    /// Returns a reference to the slot at `position` in `chunk` without bounds checking.
    ///
    /// # Safety
    ///
    /// `chunk` must belong to this `Core` so `chunk.slots.len() == self.config.ring().len()`.
    #[inline]
    unsafe fn slot_at<'a>(&self, chunk: &'a Chunk<T, S>, position: i64) -> &'a S {
        let idx = self.index(position);
        debug_assert!(idx < chunk.slots.len());
        // SAFETY: RingLayout::index proves the bound for the layout used to allocate this chunk.
        unsafe { chunk.slots.get_unchecked(idx) }
    }

    fn allocate_chunk<const CONSUMER_ENTERED: bool>(&self) -> *mut Chunk<T, S> {
        let chunk = if let Some(chunk) = self.shared.pool.pop() {
            if !CONSUMER_ENTERED {
                chunk.consumer_entered.reset();
            }
            chunk
        } else {
            self.shared.chunks_allocated.fetch_add(1, Ordering::Relaxed);
            Chunk::with_consumer_entry(self.config.ring().len(), CONSUMER_ENTERED)
        };
        box_lease::into_raw(chunk).0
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
    unsafe fn link(&self, old: *mut Chunk<T, S>, next: *mut Chunk<T, S>, position: i64) {
        let old = unsafe { &*old };
        // Published by the release store on the slot just below.
        old.next.stage(next);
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
        let tail = self.tail.sp_load_tail();
        if sp_credit_exhausted(self.producer.epoch.sp_load_epoch(), tail)
            && unsafe { self.sp_make_room(tail) }.is_none()
        {
            return Err(item);
        }
        let chunk = unsafe { &*self.producer.tail_chunk.load(Ordering::Relaxed) };
        unsafe { self.slot_at(chunk, tail).publish(item) };
        self.tail.sp_publish_tail(sp_next_ticket(tail));
        Ok(())
    }

    /// Moves items from the front of `items` until the queue is full, returning how many.
    ///
    /// # Safety
    ///
    /// As for [`sp_offer`](Self::sp_offer).
    #[inline]
    pub(crate) unsafe fn sp_fill(&self, items: &mut Vec<T>) -> usize {
        if items.is_empty() {
            return 0;
        }
        let mut drain = VecPrefixDrain::new(items);
        while drain.remaining() > 0 {
            let tail = self.tail.sp_load_tail();
            let mut room = sp_room(self.producer.epoch.sp_load_epoch(), tail);
            if room <= 0 {
                let Some(epoch) = (unsafe { self.sp_make_room(tail) }) else {
                    break;
                };
                room = sp_room(epoch, tail);
            }

            let count = sp_batch_count(room, drain.remaining());
            let chunk = unsafe { &*self.producer.tail_chunk.load(Ordering::Relaxed) };
            let mut position = tail;
            // SAFETY: The batch count is bounded by the remaining input and producer credit.
            unsafe {
                drain.take_batch(count, |_, item| {
                    self.slot_at(chunk, position).publish(item);
                    position = sp_next_ticket(position);
                });
            }
            self.tail.sp_publish_tail(position);
        }
        let taken = drain.taken();
        drain.close();
        taken
    }

    /// Grants room for the next offer and returns the new epoch.
    ///
    /// # Safety
    ///
    /// The sole producer has exhausted the current chunk's epoch at `tail`.
    unsafe fn sp_make_room(&self, tail: i64) -> Option<i64> {
        if self.config.is_bounded() {
            // SAFETY: a bounded queue stays in its initial chunk.
            return unsafe { self.sp_refresh_credit(tail) };
        }

        // SAFETY: this queue has one active producer, which owns this entry cache.
        let waiting_for_entry = unsafe { &mut *self.producer.waiting_for_entry.get() };
        if *waiting_for_entry {
            let chunk = self.producer.tail_chunk.load(Ordering::Relaxed);
            // SAFETY: this producer cannot retire the tail chunk before linking its successor.
            // Entry orders the following head sample after this activation's boundary store.
            unsafe { &*chunk }
                .consumer_entered
                .observe(waiting_for_entry);
        }
        // SAFETY: a clear cache means the initial chunk or an acquired entry.
        if !*waiting_for_entry && let Some(epoch) = unsafe { self.sp_refresh_credit(tail) } {
            return Some(epoch);
        }

        let old = self.producer.tail_chunk.load(Ordering::Relaxed);
        let next = self.allocate_chunk::<false>();
        ChunkEntry::wait_for_entry(waiting_for_entry);
        unsafe { self.link(old, next, tail) };
        self.producer.tail_chunk.store(next, Ordering::Relaxed);
        Some(self.producer.epoch.grant_window(tail, self.config.window()))
    }

    /// # Safety
    ///
    /// The sole producer has exhausted the epoch at `tail` and established entry into this chunk.
    #[inline]
    unsafe fn sp_refresh_credit(&self, tail: i64) -> Option<i64> {
        self.consumer
            .head
            .refresh(&self.producer.epoch, tail, self.config.window())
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
        match unsafe { self.mp_reserve::<true>(INCREMENT) } {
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
    #[inline]
    pub(crate) unsafe fn mp_fill(&self, items: &mut Vec<T>) -> usize {
        if items.is_empty() {
            return 0;
        }
        let mut drain = VecPrefixDrain::new(items);
        while drain.remaining() > 0 {
            let wanted = mp_fill_wanted(drain.remaining());
            match unsafe { self.mp_reserve::<false>(wanted) } {
                Reservation::Full => break,
                Reservation::Reserved { chunk, tail, count } => {
                    let count = mp_fill_count(count);
                    // Write through the chunk the reservation came from, not whatever the tail chunk
                    // is by now: another producer may already have moved on to a newer one.
                    let chunk = unsafe { &*chunk };
                    // SAFETY: The reservation is no larger than the remaining input.
                    unsafe {
                        drain.take_batch(count, |i, item| {
                            let position = tail.wrapping_add((i as i64) << SHIFT);
                            self.slot_at(chunk, position).publish(item);
                        });
                    }
                }
            }
        }
        let taken = drain.taken();
        drain.close();
        taken
    }

    /// Claims between one slot and `wanted` counter units of room at the tail, never more than the
    /// current epoch allows. Starts a new chunk when the ring is full and the queue is unbounded; that
    /// producer claims the first slot of the new chunk.
    #[inline]
    unsafe fn mp_reserve<const SINGLE: bool>(&self, wanted: i64) -> Reservation<T, S> {
        loop {
            let tail = self.tail.mp_observe();
            if tail & RESIZING != 0 {
                // Another producer is installing a chunk and will clear the flag in a moment.
                #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                std::hint::spin_loop();
                continue;
            }
            let epoch = self.producer.epoch.mp_observe();
            // Acquiring tail sees its chunk publication. Claim CAS checks that the sampled ticket still owns it.
            let chunk = self.producer.tail_chunk.load(Ordering::Relaxed);

            let mut limit = epoch;
            // Each published tail carries the epoch that authorized it.
            if epoch == tail {
                let head = self.consumer.head.mp_observe();
                let used = mp_used(tail, head);
                if used >= self.config.window() as u64 {
                    if self.config.is_bounded() {
                        if !self.tail.mp_bounded_full(used, self.config.window()) {
                            // Another producer advanced tail before the consumer passed this sample.
                            continue;
                        }
                        return Reservation::Full;
                    }
                    if self.tail.mp_freeze(tail).is_ok() {
                        let chunk = unsafe { self.mp_resize(chunk, tail) };
                        return Reservation::Reserved {
                            chunk,
                            tail,
                            count: INCREMENT,
                        };
                    }
                    continue;
                }
                let (next_epoch, refresh) =
                    self.producer
                        .epoch
                        .mp_renew_epoch(epoch, head, self.config.window());
                if refresh.is_err() {
                    continue;
                }
                limit = next_epoch;
            }

            let count = if SINGLE {
                INCREMENT
            } else {
                let room = mp_room(limit, tail);
                if room <= 0 {
                    continue;
                }
                mp_min_count(wanted, room)
            };
            if self.tail.mp_claim::<SINGLE>(tail, count).is_ok() {
                return Reservation::Reserved { chunk, tail, count };
            }
        }
    }

    /// Installs a new tail chunk after the caller sets the resizing flag for `tail`.
    /// Producers that observe the flag wait. `old` must be the chunk for the frozen tail.
    #[cold]
    #[inline(never)]
    unsafe fn mp_resize(&self, old: *mut Chunk<T, S>, tail: i64) -> *mut Chunk<T, S> {
        let next = self.allocate_chunk::<true>();
        self.producer.tail_chunk.store(next, Ordering::Relaxed);
        self.producer
            .epoch
            .mp_install_epoch(tail, self.config.window());
        unsafe { self.link(old, next, tail) };
        // Clears the flag and takes the first slot of `next` for this producer. The release makes the
        // new chunk, epoch and link visible to the producers waiting on the flag.
        self.tail.mp_finish_resize();
        next
    }

    // ----- Single consumer -----

    /// Removes and returns the first item if its slot is published.
    ///
    /// # Safety
    ///
    /// At most one thread may call the `sc_*` methods at a time, and the references they return must
    /// not be used after the next `sc_*` call.
    #[inline]
    pub(crate) unsafe fn sc_poll(&self) -> Option<T> {
        let head = self.consumer.head.sc_load_head();
        let slot = unsafe { self.sc_slot(head) }?;
        let item = unsafe { slot.take() };
        self.consumer
            .head
            .sc_publish_head(QueueWord::sc_advance::<false>(head));
        Some(item)
    }

    /// Borrows the first item if its slot is published.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    pub(crate) unsafe fn sc_peek(&self) -> Option<&T> {
        let head = self.consumer.head.sc_load_head();
        let slot = unsafe { self.sc_slot(head) }?;
        Some(unsafe { slot.peek() })
    }

    /// Hands up to `limit` elements to `consume`, stopping at an unavailable slot or before the
    /// first item `stop` accepts.
    ///
    /// The head is published at chunk boundaries and on return or unwind. If the consume callback
    /// panics, the element it was given is consumed and the rest stay queued.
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
            head: self.consumer.head.sc_load_head(),
        };
        let mut total = 0;
        while QueueWord::sc_continue(total, limit) {
            let Some(slot) = (unsafe { self.sc_slot(commit.head) }) else {
                break;
            };
            if stop(unsafe { slot.peek() }) {
                break;
            }
            let item = unsafe { slot.take() };
            commit.head = QueueWord::sc_advance::<true>(commit.head);
            total = QueueWord::sc_accept(total);
            consume(item);
        }
        total
    }

    /// Moves up to `limit` elements into `sink`, stopping at an unavailable slot or a refusal.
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
            head: self.consumer.head.sc_load_head(),
        };
        let mut total = 0;
        while QueueWord::sc_continue(total, limit) {
            let Some(slot) = (unsafe { self.sc_slot(commit.head) }) else {
                break;
            };
            inspect(unsafe { slot.peek() });
            let item = unsafe { slot.take() };
            // Advance before pushing, so a sink that panics has consumed the element and nothing else.
            commit.head = QueueWord::sc_advance::<true>(commit.head);
            match sink.push(item) {
                Ok(()) => total = QueueWord::sc_accept(total),
                Err(item) => {
                    // Nothing else touches this slot while the head stays put: return the element to it.
                    unsafe { slot.publish(item) };
                    commit.head = QueueWord::sc_restore(commit.head);
                    break;
                }
            }
        }
        total
    }

    /// The slot at `head` if it holds a published element, retiring finished chunks on the way.
    #[inline]
    unsafe fn sc_slot(&self, head: i64) -> Option<&S> {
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
    unsafe fn sc_advance_chunk(&self, chunk_ptr: *mut Chunk<T, S>, head: i64) {
        let next = {
            let chunk = unsafe { &*chunk_ptr };
            // `next` was stored before the slot was published as LINK.
            let next = chunk.next.follow();
            unsafe { self.slot_at(chunk, head).clear_link() };
            chunk.next.clear();
            next
        };
        unsafe { *self.consumer.head_chunk.get() = next };
        self.consumer.head.publish_boundary(head);
        // SAFETY: the sole consumer now holds the successor as its head chunk.
        unsafe { &*next }.consumer_entered.publish();
        unsafe { self.release_chunk(chunk_ptr) };
    }
}

impl Drop for ConsumerLock<'_> {
    #[inline]
    fn drop(&mut self) {
        self.release();
    }
}

/// What a producer got from [`Core::mp_reserve`].
enum Reservation<T, S: SlotStorage<T>> {
    /// `count` counter units starting at `tail`, all in `chunk`.
    Reserved {
        chunk: *mut Chunk<T, S>,
        tail: i64,
        count: i64,
    },
    /// A bounded queue is full.
    Full,
}

/// Publishes the consumer's head when a drain finishes or unwinds.
struct HeadCommit<'a> {
    cell: &'a QueueWord,
    head: i64,
}

impl Drop for HeadCommit<'_> {
    #[inline]
    fn drop(&mut self) {
        self.cell.sc_publish_head(self.head);
    }
}

impl<T, S: SlotStorage<T>> Drop for Core<T, S> {
    fn drop(&mut self) {
        // The chain starts at the head chunk. Each chunk contains its own destructor panics.
        let mut chunk = *self.consumer.head_chunk.get_mut();
        while !chunk.is_null() {
            let boxed = unsafe { Box::from_raw(chunk) };
            chunk = boxed.next.load(Ordering::Relaxed);
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/queues/core.rs"]
mod tests;
