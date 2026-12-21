//! Ring-buffer chunks, their slots, and the pool that recycles them.

#[cfg(not(loom))]
mod access;
#[cfg(loom)]
mod loom_access;

#[cfg(not(loom))]
use access::{Cell, Cursor};
#[cfg(loom)]
use loom_access::{Cell, Cursor};

mod reuse;

use crate::atomics::CachePadded;
use crate::box_lease;
use crate::cleanup::run_quietly;
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::ptr;
#[cfg(not(loom))]
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, Ordering};

use reuse::{cell_index, has_room, observed_count, ring_length};

pub(crate) use super::queue_utils::{EMPTY, FULL, LINK};
use super::queue_utils::{LINK_ADDRESS, compact_slot_state};

#[cfg(not(loom))]
const _: () = assert!(size_of::<Cursor>() == size_of::<AtomicUsize>());
#[cfg(not(loom))]
const _: () = assert!(align_of::<Cursor>() == align_of::<AtomicUsize>());
#[cfg(not(loom))]
const _: () = assert!(size_of::<Cell<()>>() == size_of::<AtomicPtr<()>>());
#[cfg(not(loom))]
const _: () = assert!(align_of::<Cell<()>>() == align_of::<AtomicPtr<()>>());

/// Sentinel pointer stored in a [`PointerSlot`] to mark a `LINK` transition to `Chunk::next`.
///
/// Uses strict provenance (`without_provenance_mut(1)`); any valid [`CompactPointer`] is non-null
/// and at least 2-byte aligned, so it can never collide with `null_mut()` (`EMPTY`) or `LINK_PTR`.
const LINK_PTR: *mut u8 = ptr::without_provenance_mut(LINK_ADDRESS);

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

pub(super) mod sealed {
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

    /// Drops the stored value if the slot is `FULL`, leaving it `EMPTY` and containing a destructor
    /// panic.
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
            run_quietly(|| unsafe { self.value.get_mut().assume_init_drop() });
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
        compact_slot_state(self.ptr.load(Ordering::Acquire).addr())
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
            run_quietly(|| drop(unsafe { T::from_raw(raw) }));
        }
    }
}

pub(crate) struct Chunk<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(crate) slots: Box<[S]>,
    /// The chunk that continues this one; set before the `LINK` slot is published.
    pub(crate) next: AtomicPtr<Chunk<T, S>>,
    /// False while a single-producer successor awaits consumer entry.
    pub(crate) consumer_entered: AtomicBool,
    _marker: PhantomData<T>,
}

impl<T, S: SlotStorage<T>> Chunk<T, S> {
    pub(crate) fn new(len: usize) -> Box<Self> {
        Self::with_consumer_entry(len, true)
    }

    pub(crate) fn with_consumer_entry(len: usize, entered: bool) -> Box<Self> {
        Box::new(Self {
            slots: (0..len).map(|_| S::new_empty()).collect(),
            next: AtomicPtr::new(ptr::null_mut()),
            consumer_entered: AtomicBool::new(entered),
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
    head: CachePadded<Cursor>,
    /// The next cell [`push`](Self::push) fills. Written by the freeing side only.
    tail: CachePadded<Cursor>,
    cells: Box<[Cell<Chunk<T, S>>]>,
}

impl<T, S: SlotStorage<T>> ChunkPool<T, S> {
    pub(crate) fn new(max: usize) -> Self {
        let ring_len = ring_length(max).expect("max pooled chunks exceeds power-of-two capacity");
        Self {
            max,
            ring_mask: ring_len.saturating_sub(1),
            ring: Box::new(Ring {
                head: CachePadded::new(Cursor::new(0)),
                tail: CachePadded::new(Cursor::new(0)),
                cells: (0..ring_len).map(|_| Cell::new()).collect(),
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
        let chunk = self.ring.cells[cell_index(head, self.ring_mask)].read();
        self.ring
            .head
            .store(head.wrapping_add(1), Ordering::Release);
        // SAFETY: the cell held a pointer from `Box::into_raw` in `push`, which this side alone takes out.
        Some(unsafe { Cell::recover(chunk) })
    }

    /// Keeps `chunk` for reuse if there is room, otherwise drops it. All of the chunk's slots must be `EMPTY` and
    /// its `next` null. The freeing side only.
    #[inline]
    pub(crate) fn push(&self, chunk: Box<Chunk<T, S>>) {
        if self.max == 0 {
            return;
        }
        let tail = self.ring.tail.load(Ordering::Relaxed);
        if !has_room(self.max, tail, self.ring.head.load(Ordering::Acquire)) {
            return;
        }
        let cell = &self.ring.cells[cell_index(tail, self.ring_mask)];
        let (raw, _, _) = box_lease::into_raw(chunk);
        cell.stage(raw);
        self.ring
            .tail
            .store(tail.wrapping_add(1), Ordering::Release);
    }

    /// Idle chunks at rest, or a bounded estimate during concurrent reuse.
    pub(crate) fn len(&self) -> usize {
        let tail = self.ring.tail.load(Ordering::Acquire);
        self.len_from_tail_sample(tail)
    }

    fn len_from_tail_sample(&self, tail: usize) -> usize {
        let head = self.ring.head.load(Ordering::Acquire);
        if let Some(count) = observed_count(self.max, tail, head) {
            return count;
        }

        // A pop may have passed the sampled tail. Use one more tail observation.
        observed_count(self.max, self.ring.tail.load(Ordering::Acquire), head).unwrap_or(0)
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
            let chunk = ring.cells[cell_index(at, self.ring_mask)].read();
            // SAFETY: each cell between head and tail holds a pointer from `Box::into_raw` in `push`.
            drop(unsafe { Cell::recover(chunk) });
            at = at.wrapping_add(1);
        }
    }
}

unsafe impl<T: Send, S: SlotStorage<T>> Send for ChunkPool<T, S> {}
unsafe impl<T: Send, S: SlotStorage<T>> Sync for ChunkPool<T, S> {}

#[cfg(test)]
#[path = "../../tests/unit/queues/chunk.rs"]
mod tests;

#[cfg(all(loom, test))]
#[path = "../../tests/unit/queues/chunk_loom.rs"]
mod loom_tests;
