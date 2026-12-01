//! Ring-buffer chunks, their slots, and the pool that recycles them.

use crate::atomics::CachePadded;
use crate::sync::loom as shim;
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::ptr;
use std::sync::atomic::{AtomicPtr, AtomicU8, Ordering};

/// Nothing published. A consumer that sees this stops.
pub(crate) const EMPTY: u8 = 0;
/// `value` is initialized and owned by whoever consumes the slot.
pub(crate) const FULL: u8 = 1;
/// Upstream's sentinel: the chunk ends here and `Chunk::next` continues at the same index.
pub(crate) const LINK: u8 = 2;

/// Sentinel pointer stored in a [`PointerSlot`] to mark a `LINK` transition to `Chunk::next`.
///
/// Uses strict provenance (`without_provenance_mut(1)`); any valid [`CompactPointer`] is non-null
/// and at least 2-byte aligned, so it can never collide with `null_mut()` (`EMPTY`) or `LINK_PTR`.
const LINK_PTR: *mut u8 = ptr::without_provenance_mut(1);

/// A pointer-sized owned type that can be stored directly inside a single-word (8-byte on 64-bit)
/// [`PointerSlot`].
///
/// # Safety
///
/// Implementors must guarantee all of the following:
/// - `Self` has the exact same in-memory representation (size, alignment, and bit pattern) as the
///   `*mut u8` returned by [`into_raw`](Self::into_raw) (for example, a `#[repr(transparent)]`
///   wrapper around `NonNull<U>`).
/// - [`into_raw`](Self::into_raw) returns a non-null pointer whose address is at least 2-byte
///   aligned (`raw.addr() & 1 == 0`), so it never collides with `null` (`EMPTY`) or `1` (`LINK`),
///   and preserves full provenance for the owned allocation.
/// - [`from_raw`](Self::from_raw) reconstructs `Self` from a pointer previously returned by
///   [`into_raw`](Self::into_raw) without losing provenance.
pub unsafe trait CompactPointer: Sized {
    /// Consumes `self` and returns its non-null, at-least-2-byte-aligned raw pointer.
    fn into_raw(self) -> *mut u8;

    /// Reconstructs `Self` from a raw pointer previously produced by [`into_raw`](Self::into_raw).
    ///
    /// # Safety
    ///
    /// `ptr` must have come from [`into_raw`](Self::into_raw) and not yet been reclaimed.
    unsafe fn from_raw(ptr: *mut u8) -> Self;
}

mod sealed {
    pub trait Sealed {}
}

/// Slot representation used by ring-buffer chunks.
///
/// [`TaggedSlot<T>`] works for any `T` using a separate state byte and value cell.
/// [`PointerSlot<T>`] packs state and value into a single pointer-sized atomic for
/// [`CompactPointer`] types.
pub trait SlotStorage<T>: sealed::Sealed + Sized {
    #[doc(hidden)]
    fn new_empty() -> Self;

    #[doc(hidden)]
    fn state(&self) -> u8;

    /// # Safety
    ///
    /// The caller must own this slot: it reserved the position and the slot is `EMPTY`.
    #[doc(hidden)]
    unsafe fn publish(&self, value: T);

    /// # Safety
    ///
    /// The caller must own this slot, as for `publish`, and has already stored `Chunk::next`.
    #[doc(hidden)]
    unsafe fn link(&self);

    /// # Safety
    ///
    /// The slot must be `FULL` and the caller the sole consumer.
    #[doc(hidden)]
    unsafe fn peek(&self) -> &T;

    /// # Safety
    ///
    /// The slot must be `FULL` and the caller the sole consumer.
    #[doc(hidden)]
    unsafe fn take(&self) -> T;

    /// # Safety
    ///
    /// The caller must be the sole consumer and the slot must be `LINK`.
    #[doc(hidden)]
    unsafe fn clear_link(&self);

    /// Drops the stored value if the slot is `FULL`, leaving it `EMPTY`.
    ///
    /// # Safety
    ///
    /// The caller must have exclusive ownership of the slot (such as in `Chunk::drop`).
    #[doc(hidden)]
    unsafe fn drop_if_full(&mut self);
}

/// Default ring-buffer slot for arbitrary `T`: a separate state byte plus an uninitialized value
/// cell.
///
/// A producer writes `value` and then release-stores `FULL`; a consumer acquire-loads the state
/// before reading `value`.
pub struct TaggedSlot<T> {
    state: AtomicU8,
    value: UnsafeCell<MaybeUninit<T>>,
}

impl<T> sealed::Sealed for TaggedSlot<T> {}

impl<T> SlotStorage<T> for TaggedSlot<T> {
    #[inline]
    fn new_empty() -> Self {
        Self {
            state: AtomicU8::new(EMPTY),
            value: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    #[inline]
    fn state(&self) -> u8 {
        self.state.load(Ordering::Acquire)
    }

    #[inline]
    unsafe fn publish(&self, value: T) {
        unsafe { (*self.value.get()).write(value) };
        self.state.store(FULL, Ordering::Release);
    }

    #[inline]
    unsafe fn link(&self) {
        self.state.store(LINK, Ordering::Release);
    }

    #[inline]
    unsafe fn peek(&self) -> &T {
        unsafe { (*self.value.get()).assume_init_ref() }
    }

    #[inline]
    unsafe fn take(&self) -> T {
        let value = unsafe { (*self.value.get()).assume_init_read() };
        // Producers reuse the slot only after they acquire a head that the consumer has release-stored
        // after this, so a relaxed store is enough.
        self.state.store(EMPTY, Ordering::Relaxed);
        value
    }

    #[inline]
    unsafe fn clear_link(&self) {
        self.state.store(EMPTY, Ordering::Relaxed);
    }

    #[inline]
    unsafe fn drop_if_full(&mut self) {
        if *self.state.get_mut() == FULL {
            *self.state.get_mut() = EMPTY;
            // SAFETY: slot state was `FULL`, so `value` is initialized and owned by this slot.
            unsafe { self.value.get_mut().assume_init_drop() };
        }
    }
}

/// Single-word ring-buffer slot for [`CompactPointer`] types.
///
/// Packs slot state and value into one `AtomicPtr<u8>`:
/// - `null` = `EMPTY`
/// - `ptr::without_provenance_mut(1)` = `LINK`
/// - any non-null, 2-byte-aligned pointer = `FULL`
///
/// Publishing is a single release store, and eight slots fit in a 64-byte cache line on 64-bit
/// targets.
#[repr(transparent)]
pub struct PointerSlot<T: CompactPointer> {
    ptr: AtomicPtr<u8>,
    _marker: PhantomData<T>,
}

impl<T: CompactPointer> sealed::Sealed for PointerSlot<T> {}

impl<T: CompactPointer> SlotStorage<T> for PointerSlot<T> {
    #[inline]
    fn new_empty() -> Self {
        Self {
            ptr: AtomicPtr::new(ptr::null_mut()),
            _marker: PhantomData,
        }
    }

    #[inline]
    fn state(&self) -> u8 {
        let raw = self.ptr.load(Ordering::Acquire);
        if raw.is_null() {
            EMPTY
        } else if raw == LINK_PTR {
            LINK
        } else {
            FULL
        }
    }

    #[inline]
    unsafe fn publish(&self, value: T) {
        let raw = value.into_raw();
        debug_assert!(
            !raw.is_null() && raw != LINK_PTR && (raw.addr() & 1) == 0,
            "CompactPointer::into_raw must return a non-null, 2-byte-aligned pointer"
        );
        self.ptr.store(raw, Ordering::Release);
    }

    #[inline]
    unsafe fn link(&self) {
        self.ptr.store(LINK_PTR, Ordering::Release);
    }

    #[inline]
    unsafe fn peek(&self) -> &T {
        // SAFETY:
        // - The slot is `FULL` and the caller is the sole consumer; producers cannot overwrite
        //   this slot until `head` advances after `take`.
        // - `AtomicPtr<u8>` has the same in-memory layout as `*mut u8`, and `CompactPointer`
        //   guarantees `T` has the exact same layout and bit representation as the stored pointer.
        unsafe { &*self.ptr.as_ptr().cast::<T>() }
    }

    #[inline]
    unsafe fn take(&self) -> T {
        let raw = self.ptr.load(Ordering::Relaxed);
        // Producers reuse the slot only after they acquire a head that the consumer has release-stored
        // after this, so a relaxed store is enough.
        self.ptr.store(ptr::null_mut(), Ordering::Relaxed);
        // SAFETY: the slot was `FULL`, so `raw` came from `T::into_raw` and has not been reclaimed.
        unsafe { T::from_raw(raw) }
    }

    #[inline]
    unsafe fn clear_link(&self) {
        self.ptr.store(ptr::null_mut(), Ordering::Relaxed);
    }

    #[inline]
    unsafe fn drop_if_full(&mut self) {
        let raw = *self.ptr.get_mut();
        if !raw.is_null() && raw != LINK_PTR {
            *self.ptr.get_mut() = ptr::null_mut();
            // SAFETY: `raw` is neither null (`EMPTY`) nor `LINK_PTR` (`LINK`), so it came from
            // `T::into_raw` and is owned by this slot.
            drop(unsafe { T::from_raw(raw) });
        }
    }
}

pub(crate) struct Chunk<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(crate) slots: Box<[S]>,
    /// The chunk that continues this one; set before the `LINK` slot is published.
    pub(crate) next: AtomicPtr<Chunk<T, S>>,
    _marker: PhantomData<T>,
}

impl<T, S: SlotStorage<T>> Chunk<T, S> {
    pub(crate) fn new(len: usize) -> Box<Self> {
        Box::new(Self {
            slots: (0..len).map(|_| S::new_empty()).collect(),
            next: AtomicPtr::new(ptr::null_mut()),
            _marker: PhantomData,
        })
    }
}

impl<T, S: SlotStorage<T>> Drop for Chunk<T, S> {
    fn drop(&mut self) {
        for slot in self.slots.iter_mut() {
            // SAFETY: `Chunk::drop` holds `&mut self`, giving exclusive ownership of every slot.
            unsafe { slot.drop_if_full() };
        }
    }
}

/// Retired chunks waiting to be reused: a wait-free single-producer single-consumer ring of chunk pointers
/// (`ChunkAllocator` upstream).
///
/// The consumer of the queue retires chunks into it ([`push`](Self::push)) and the producer that grows the queue takes
/// them out ([`pop`](Self::pop)); each side is one thread at a time (a multi-consumer queue serializes its consumers,
/// and a multi-producer queue lets one resizing producer at a time allocate), and the hand-over between threads
/// carries the ring's indexes with it. Neither side waits or takes a lock: a full ring frees the chunk, an empty one
/// allocates a fresh chunk.
///
/// The internal ring capacity is rounded up to a power of two so indexing uses a bitmask instead of
/// integer division, while `max` remains the logical occupancy cap.
pub(crate) struct ChunkPool<T, S: SlotStorage<T> = TaggedSlot<T>> {
    max: usize,
    ring_mask: usize,
    /// The ring, in an allocation of its own (as upstream's allocator is its own queue), so that its padded indexes
    /// do not widen the queue's shared block.
    ring: Box<Ring<T, S>>,
}

struct Ring<T, S: SlotStorage<T>> {
    /// The next cell [`pop`](Self::pop) takes. Written by the allocating side only.
    head: CachePadded<shim::AtomicUsize>,
    /// The next cell [`push`](Self::push) fills. Written by the freeing side only.
    tail: CachePadded<shim::AtomicUsize>,
    cells: Box<[shim::AtomicPtr<Chunk<T, S>>]>,
}

impl<T, S: SlotStorage<T>> ChunkPool<T, S> {
    pub(crate) fn new(max: usize) -> Self {
        let ring_len = if max == 0 {
            0
        } else {
            max.checked_next_power_of_two()
                .expect("max pooled chunks exceeds power-of-two capacity")
        };
        Self {
            max,
            ring_mask: ring_len.saturating_sub(1),
            ring: Box::new(Ring {
                head: CachePadded::new(shim::AtomicUsize::new(0)),
                tail: CachePadded::new(shim::AtomicUsize::new(0)),
                cells: (0..ring_len)
                    .map(|_| shim::AtomicPtr::new(ptr::null_mut()))
                    .collect(),
            }),
        }
    }

    #[inline]
    pub(crate) fn max(&self) -> usize {
        self.max
    }

    /// A retired chunk, if one is waiting. The allocating side only.
    #[inline]
    pub(crate) fn pop(&self) -> Option<Box<Chunk<T, S>>> {
        if self.max == 0 {
            return None;
        }
        let head = self.ring.head.load(Ordering::Relaxed);
        if head == self.ring.tail.load(Ordering::Acquire) {
            return None;
        }
        let chunk = self.ring.cells[head & self.ring_mask].load(Ordering::Relaxed);
        self.ring
            .head
            .store(head.wrapping_add(1), Ordering::Release);
        // SAFETY: the cell held a pointer from `Box::into_raw` in `push`, which this side alone takes out.
        Some(unsafe { Box::from_raw(chunk) })
    }

    /// Keeps `chunk` for reuse if there is room, otherwise drops it. All of the chunk's slots must be `EMPTY` and
    /// its `next` null. The freeing side only.
    #[inline]
    pub(crate) fn push(&self, chunk: Box<Chunk<T, S>>) {
        if self.max == 0 {
            return;
        }
        let tail = self.ring.tail.load(Ordering::Relaxed);
        if tail.wrapping_sub(self.ring.head.load(Ordering::Acquire)) >= self.max {
            return;
        }
        self.ring.cells[tail & self.ring_mask].store(Box::into_raw(chunk), Ordering::Relaxed);
        self.ring
            .tail
            .store(tail.wrapping_add(1), Ordering::Release);
    }

    /// Chunks currently idle in the pool.
    pub(crate) fn len(&self) -> usize {
        let tail = self.ring.tail.load(Ordering::Acquire);
        tail.wrapping_sub(self.ring.head.load(Ordering::Acquire))
            .min(self.max)
    }
}

impl<T, S: SlotStorage<T>> Drop for ChunkPool<T, S> {
    fn drop(&mut self) {
        let ring = &mut *self.ring;
        let (head, tail) = (
            ring.head.load(Ordering::Relaxed),
            ring.tail.load(Ordering::Relaxed),
        );
        let mut at = head;
        while at != tail {
            let chunk = ring.cells[at & self.ring_mask].load(Ordering::Relaxed);
            // SAFETY: each cell between head and tail holds a pointer from `Box::into_raw` in `push`.
            drop(unsafe { Box::from_raw(chunk) });
            at = at.wrapping_add(1);
        }
    }
}

unsafe impl<T: Send, S: SlotStorage<T>> Send for ChunkPool<T, S> {}
unsafe impl<T: Send, S: SlotStorage<T>> Sync for ChunkPool<T, S> {}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::thread;

    fn marked(len: usize, mark: usize) -> Box<Chunk<u32>> {
        let chunk = Chunk::<u32>::new(len);
        chunk
            .next
            .store(std::ptr::null_mut(), std::sync::atomic::Ordering::Relaxed);
        // The slot count stands for the mark.
        assert_eq!(chunk.slots.len(), len);
        let _ = mark;
        chunk
    }

    #[test]
    fn a_pool_hands_chunks_back_in_the_order_it_took_them_and_drops_what_does_not_fit() {
        let pool = ChunkPool::<u32>::new(2);
        assert!(pool.pop().is_none());
        pool.push(marked(4, 1));
        pool.push(marked(8, 2));
        pool.push(marked(16, 3));
        assert_eq!(pool.len(), 2, "the third did not fit");
        assert_eq!(pool.pop().unwrap().slots.len(), 4);
        pool.push(marked(32, 4));
        assert_eq!(pool.pop().unwrap().slots.len(), 8);
        assert_eq!(pool.pop().unwrap().slots.len(), 32);
        assert!(pool.pop().is_none());
        assert_eq!(pool.len(), 0);
    }

    #[test]
    fn a_pool_of_none_keeps_nothing() {
        let pool = ChunkPool::<u32>::new(0);
        pool.push(marked(4, 0));
        assert!(pool.pop().is_none());
        assert_eq!(pool.len(), 0);
    }

    #[test]
    fn chunks_left_in_a_pool_are_freed_with_it() {
        let pool = ChunkPool::<Arc<()>>::new(4);
        let live = Arc::new(());
        let chunk = Chunk::<Arc<()>>::new(2);
        // SAFETY: the chunk is ours and nothing else reads the slot.
        unsafe { chunk.slots[0].publish(live.clone()) };
        // A chunk keeps a published value only until it is dropped.
        pool.push(chunk);
        assert_eq!(Arc::strong_count(&live), 2);
        drop(pool);
        assert_eq!(Arc::strong_count(&live), 1);
    }

    #[test]
    #[allow(clippy::disallowed_methods)] // The test's two threads stand for the queue's consumer and its resizing producer.
    fn one_thread_frees_while_another_allocates_and_every_chunk_is_used_once() {
        const CHUNKS: usize = if cfg!(miri) { 40 } else { 20_000 };
        let pool = Arc::new(ChunkPool::<u32>::new(4));
        let freeing = {
            let pool = pool.clone();
            thread::spawn(move || {
                for len in 2..CHUNKS + 2 {
                    pool.push(marked(len, len));
                }
            })
        };
        let mut last = 0;
        let mut taken = 0;
        while !freeing.is_finished() || pool.len() > 0 {
            if let Some(chunk) = pool.pop() {
                assert!(
                    chunk.slots.len() > last,
                    "chunks come back in order, none twice"
                );
                last = chunk.slots.len();
                taken += 1;
            } else if cfg!(miri) {
                thread::yield_now();
            }
        }
        freeing.join().unwrap();
        assert!(taken > 0);
    }

    #[repr(transparent)]
    struct AlignedItem(ptr::NonNull<AlignedInner>);

    struct AlignedInner {
        id: u64,
        drops: Arc<std::sync::atomic::AtomicUsize>,
    }

    impl AlignedItem {
        fn new(id: u64, drops: Arc<std::sync::atomic::AtomicUsize>) -> Self {
            let ptr = Box::into_raw(Box::new(AlignedInner { id, drops }));
            // SAFETY: `Box::into_raw` is non-null and aligned to `align_of::<AlignedInner>() >= 8`.
            Self(unsafe { ptr::NonNull::new_unchecked(ptr) })
        }

        fn id(&self) -> u64 {
            // SAFETY: `self.0` points to a live `AlignedInner` owned by `self`.
            unsafe { self.0.as_ref().id }
        }
    }

    impl Drop for AlignedItem {
        fn drop(&mut self) {
            // SAFETY: `self.0` was allocated with `Box::into_raw` and is dropped once.
            let inner = unsafe { Box::from_raw(self.0.as_ptr()) };
            inner.drops.fetch_add(1, Ordering::AcqRel);
        }
    }

    // SAFETY: `AlignedItem` is `#[repr(transparent)]` over `NonNull<AlignedInner>`, where
    // `align_of::<AlignedInner>() >= 8 >= 2`.
    unsafe impl CompactPointer for AlignedItem {
        fn into_raw(self) -> *mut u8 {
            let this = std::mem::ManuallyDrop::new(self);
            this.0.as_ptr().cast::<u8>()
        }

        unsafe fn from_raw(ptr: *mut u8) -> Self {
            // SAFETY: caller guarantees `ptr` came from `AlignedItem::into_raw`.
            Self(unsafe { ptr::NonNull::new_unchecked(ptr.cast::<AlignedInner>()) })
        }
    }

    #[test]
    fn pointer_slot_is_8_bytes_and_handles_empty_link_full_transitions_and_drop() {
        use std::mem::size_of;
        use std::sync::atomic::AtomicUsize;

        assert_eq!(size_of::<PointerSlot<AlignedItem>>(), size_of::<usize>());
        #[cfg(target_pointer_width = "64")]
        assert_eq!(size_of::<PointerSlot<AlignedItem>>(), 8);

        let drops = Arc::new(AtomicUsize::new(0));
        let slot = PointerSlot::<AlignedItem>::new_empty();
        assert_eq!(slot.state(), EMPTY);

        // EMPTY -> FULL -> peek -> take -> EMPTY
        unsafe { slot.publish(AlignedItem::new(42, drops.clone())) };
        assert_eq!(slot.state(), FULL);
        assert_eq!(unsafe { slot.peek().id() }, 42);
        let taken = unsafe { slot.take() };
        assert_eq!(slot.state(), EMPTY);
        assert_eq!(taken.id(), 42);
        assert_eq!(drops.load(Ordering::Acquire), 0);
        drop(taken);
        assert_eq!(drops.load(Ordering::Acquire), 1);

        // EMPTY -> LINK -> clear_link -> EMPTY
        unsafe { slot.link() };
        assert_eq!(slot.state(), LINK);
        unsafe { slot.clear_link() };
        assert_eq!(slot.state(), EMPTY);

        // Chunk::drop drops FULL slots and ignores EMPTY and LINK slots.
        let chunk = Chunk::<AlignedItem, PointerSlot<AlignedItem>>::new(4);
        unsafe {
            chunk.slots[0].publish(AlignedItem::new(1, drops.clone()));
            chunk.slots[1].link();
            // slot 2 stays EMPTY
            chunk.slots[3].publish(AlignedItem::new(3, drops.clone()));
        }
        assert_eq!(drops.load(Ordering::Acquire), 1);
        drop(chunk);
        assert_eq!(drops.load(Ordering::Acquire), 3);
    }

    #[test]
    fn pointer_queues_preserve_order_across_chunks_and_drop_remaining() {
        use crate::queues::{PartitionedPointerMpscQueue, PointerMpscQueue};
        use std::sync::atomic::AtomicUsize;

        let drops = Arc::new(AtomicUsize::new(0));
        let queue = PointerMpscQueue::<AlignedItem>::with_pool(4, 2);
        let producer = queue.producer();
        let mut consumer = queue.consumer();

        for id in 0..14_u64 {
            assert!(producer.offer(AlignedItem::new(id, drops.clone())).is_ok());
        }
        assert_eq!(consumer.peek().unwrap().id(), 0);
        for expected in 0..10_u64 {
            let item = consumer.poll().expect("item queued");
            assert_eq!(item.id(), expected);
            drop(item);
        }
        assert_eq!(drops.load(Ordering::Acquire), 10);
        // Drop the queue with 4 items still queued across chunk boundaries.
        drop(consumer);
        drop(producer);
        drop(queue);
        assert_eq!(drops.load(Ordering::Acquire), 14);

        let pqueue = PartitionedPointerMpscQueue::<AlignedItem>::with_pool(3, 4, 2);
        let pprod = pqueue.producer();
        let mut pcons = pqueue.consumer();
        for id in 0..9_u64 {
            let part = (id as usize) % 3;
            assert!(
                pprod
                    .offer_to(part, AlignedItem::new(id, drops.clone()))
                    .is_ok()
            );
        }
        assert_eq!(pcons.peek_partition(1).unwrap().id(), 1);
        let mut seen = Vec::new();
        pcons.drain_all(|item| seen.push(item.id()));
        seen.sort_unstable();
        assert_eq!(seen, (0..9).collect::<Vec<_>>());
        assert_eq!(drops.load(Ordering::Acquire), 23);
    }

    #[test]
    fn chunk_pool_pow2_ring_wraparound_preserves_non_pow2_logical_max() {
        use std::collections::VecDeque;

        // Logical max = 3 rounds internal ring length to 4 (mask = 3).
        let pool = ChunkPool::<u32>::new(3);
        assert_eq!(pool.max(), 3);
        assert_eq!(pool.ring_mask, 3);
        assert_eq!(pool.ring.cells.len(), 4);

        let mut expected = VecDeque::new();
        // Fill to logical max; 4th push must be dropped even though the ring has 4 physical cells.
        for id in 1..=3 {
            pool.push(marked(id, id));
            expected.push_back(id);
        }
        pool.push(marked(999, 999));
        assert_eq!(pool.len(), 3);

        // Pop 2 and push 3 (2 accepted + 1 dropped) repeatedly to wrap past the 4-cell boundary.
        let mut next_push = 5;
        for _ in 0..6 {
            for _ in 0..2 {
                assert_eq!(
                    pool.pop().unwrap().slots.len(),
                    expected.pop_front().unwrap()
                );
            }
            assert_eq!(pool.len(), 1);

            for _ in 0..2 {
                pool.push(marked(next_push, next_push));
                expected.push_back(next_push);
                next_push += 1;
            }
            // Third push exceeds logical max 3 and is dropped.
            pool.push(marked(999, 999));
            assert_eq!(pool.len(), 3);
        }

        // Remaining 3 chunks come back in strict FIFO order matching the oracle.
        while let Some(want) = expected.pop_front() {
            assert_eq!(pool.pop().unwrap().slots.len(), want);
        }
        assert!(pool.pop().is_none());
        assert_eq!(pool.len(), 0);

        // Push 2 across a wrapped head/tail and drop the pool to exercise Drop across wraparound.
        pool.push(marked(101, 101));
        pool.push(marked(102, 102));
        assert_eq!(pool.len(), 2);
        drop(pool);
    }
}

#[cfg(all(loom, test))]
mod loom_tests {
    use super::*;
    use loom::cell::UnsafeCell as LoomCell;
    use loom::sync::Arc;
    use loom::thread;

    /// One loom-tracked word per chunk, written by the freeing side before it retires the chunk and read by the
    /// allocating side after it takes the chunk out: a ring that did not pass the writes on shows up as a data race.
    struct Witness {
        words: Vec<LoomCell<u32>>,
        addresses: Vec<usize>,
    }

    // SAFETY: a word is written before its chunk is retired and read after the chunk is taken out, which is the
    // ordering under test.
    unsafe impl Sync for Witness {}
    unsafe impl Send for Witness {}

    // The freeing side retires two chunks into a ring of one while the allocating side takes: a chunk taken is a
    // chunk retired, no chunk comes out twice, one that finds the ring full is freed, and the retiring side's writes
    // are visible to the taker.
    #[test]
    fn loom_one_freeing_side_and_one_allocating_side_lose_and_duplicate_nothing() {
        loom::model(|| {
            let pool = Arc::new(ChunkPool::<u32>::new(1));
            let chunks = [Chunk::<u32>::new(1), Chunk::<u32>::new(1)];
            let witness = Arc::new(Witness {
                addresses: chunks
                    .iter()
                    .map(|c| &**c as *const Chunk<u32> as usize)
                    .collect(),
                words: (0..2).map(|_| LoomCell::new(0)).collect(),
            });
            let freeing = {
                let (pool, witness) = (pool.clone(), witness.clone());
                thread::spawn(move || {
                    for (i, chunk) in chunks.into_iter().enumerate() {
                        witness.words[i].with_mut(|w| unsafe { *w = 7 + i as u32 });
                        pool.push(chunk);
                    }
                })
            };
            let allocating = {
                let (pool, witness) = (pool.clone(), witness.clone());
                thread::spawn(move || {
                    let mut taken = Vec::new();
                    for _ in 0..2 {
                        if let Some(chunk) = pool.pop() {
                            let address = &*chunk as *const Chunk<u32> as usize;
                            let i = witness
                                .addresses
                                .iter()
                                .position(|&a| a == address)
                                .unwrap();
                            let seen = witness.words[i].with(|w| unsafe { *w });
                            assert_eq!(seen, 7 + i as u32, "the retiring side's write is visible");
                            taken.push(i);
                        }
                        thread::yield_now();
                    }
                    taken
                })
            };
            freeing.join().unwrap();
            let taken = allocating.join().unwrap();
            let mut distinct = taken.clone();
            distinct.sort_unstable();
            distinct.dedup();
            assert_eq!(distinct.len(), taken.len(), "no chunk comes out twice");
            assert!(
                taken.len() + pool.len() <= 2,
                "a chunk is taken, kept or freed"
            );
        });
    }
}
