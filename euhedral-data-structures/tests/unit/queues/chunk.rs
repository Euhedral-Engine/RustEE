use super::*;
use std::cell::Cell;
use std::sync::Arc;

#[repr(transparent)]
struct AlignedItem {
    ptr: ptr::NonNull<AlignedInner>,
}

struct AlignedInner {
    id: Cell<u64>,
    drops: Arc<std::sync::atomic::AtomicUsize>,
    panics: bool,
}

impl AlignedItem {
    fn new(id: u64, drops: Arc<std::sync::atomic::AtomicUsize>) -> Self {
        Self::with_drop(id, drops, false)
    }

    fn with_drop(id: u64, drops: Arc<std::sync::atomic::AtomicUsize>, panics: bool) -> Self {
        let ptr = Box::into_raw(Box::new(AlignedInner {
            id: Cell::new(id),
            drops,
            panics,
        }));
        // SAFETY: `Box::into_raw` is non-null and aligned to `align_of::<AlignedInner>() >= 8`.
        Self {
            ptr: unsafe { ptr::NonNull::new_unchecked(ptr) },
        }
    }

    fn id(&self) -> u64 {
        // SAFETY: `self.ptr` points to a live `AlignedInner` owned by `self`.
        unsafe { self.ptr.as_ref().id.get() }
    }

    fn update_id(&self, id: u64) {
        // SAFETY: The shared reference reaches the `Cell` inside the live pointee.
        unsafe { self.ptr.as_ref().id.set(id) }
    }
}

impl Drop for AlignedItem {
    fn drop(&mut self) {
        // SAFETY: `self.ptr` was allocated with `Box::into_raw` and is dropped once.
        let inner = unsafe { Box::from_raw(self.ptr.as_ptr()) };
        inner.drops.fetch_add(1, Ordering::AcqRel);
        assert!(!inner.panics, "pointer item destructor panicked");
    }
}

// SAFETY: `AlignedItem` is transparent over an owned `NonNull<AlignedInner>` with at least
// two-byte alignment. A shared reference reads the separate allocation and preserves the
// pointer word and ownership. Both conversions preserve provenance and the observable item,
// including the current ID, and return normally.
unsafe impl CompactPointer for AlignedItem {
    fn into_raw(self) -> *mut u8 {
        let this = std::mem::ManuallyDrop::new(self);
        this.ptr.as_ptr().cast::<u8>()
    }

    unsafe fn from_raw(ptr: *mut u8) -> Self {
        // SAFETY: caller guarantees `ptr` came from `AlignedItem::into_raw`.
        Self {
            ptr: unsafe { ptr::NonNull::new_unchecked(ptr.cast::<AlignedInner>()) },
        }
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
    let item = AlignedItem::new(42, drops.clone());
    let owned = item.ptr;
    unsafe { slot.publish(item) };
    assert_eq!(slot.state(), FULL);
    let peeked = unsafe { slot.peek() };
    assert_eq!(peeked.ptr, owned);
    assert_eq!(peeked.id(), 42);
    peeked.update_id(43);
    let peeked_again = unsafe { slot.peek() };
    assert_eq!(peeked_again.ptr, owned);
    assert_eq!(peeked_again.id(), 43);
    let taken = unsafe { slot.take() };
    assert_eq!(slot.state(), EMPTY);
    assert_eq!(taken.ptr, owned);
    assert_eq!(taken.id(), 43);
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
fn a_compact_slot_drops_the_repeatedly_peeked_owner_once_after_a_panic() {
    let drops = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let mut slot = PointerSlot::<AlignedItem>::new_empty();
    let item = AlignedItem::with_drop(42, Arc::clone(&drops), true);
    let owned = item.ptr;
    unsafe { slot.publish(item) };
    assert_eq!(slot.state(), FULL);

    let first = unsafe { slot.peek() };
    assert_eq!(first.ptr, owned);
    first.update_id(43);

    let second = unsafe { slot.peek() };
    assert_eq!(second.ptr, owned);
    assert_eq!(second.id(), 43);
    assert_eq!(drops.load(Ordering::Acquire), 0);

    unsafe { slot.drop_if_full() };
    assert_eq!(slot.state(), EMPTY);
    assert_eq!(drops.load(Ordering::Acquire), 1);
    unsafe { slot.drop_if_full() };
    assert_eq!(drops.load(Ordering::Acquire), 1);

    let next = AlignedItem::new(44, Arc::clone(&drops));
    let next_owned = next.ptr;
    unsafe { slot.publish(next) };
    assert_eq!(slot.state(), FULL);
    let taken = unsafe { slot.take() };
    assert_eq!(taken.ptr, next_owned);
    assert_eq!(taken.id(), 44);
    assert_eq!(slot.state(), EMPTY);
    drop(taken);
    assert_eq!(drops.load(Ordering::Acquire), 2);
}

#[test]
fn pointer_queue_drop_destroys_remaining_items_after_panics_in_multiple_chunks() {
    use crate::queues::PointerMpscQueue;
    use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};
    use std::sync::atomic::AtomicUsize;

    for during_unwind in [false, true] {
        let drops = Arc::new(AtomicUsize::new(0));
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            let queue = PointerMpscQueue::<AlignedItem>::with_pool(4, 2);
            let producer = queue.producer();
            for id in 0..8 {
                let item = AlignedItem::with_drop(id, drops.clone(), id == 0 || id == 5);
                assert!(producer.offer(item).is_ok());
            }
            if during_unwind {
                panic_any(9_u8);
            }
        }));
        if during_unwind {
            assert_eq!(outcome.unwrap_err().downcast_ref::<u8>(), Some(&9));
        } else {
            assert!(outcome.is_ok());
        }
        assert_eq!(drops.load(Ordering::Acquire), 8);
    }
}

#[test]
fn terminal_custody_preserves_the_original_chunk_layout() {
    use std::marker::PhantomData;
    use std::mem::offset_of;

    struct NativeChunk<T, S: SlotStorage<T>> {
        slots: Box<[S]>,
        next: ChunkNext<Chunk<T, S>>,
        consumer_entered: ChunkEntry,
        _marker: PhantomData<T>,
    }

    fn assert_layout<T, S: SlotStorage<T>>() {
        let actual = (
            size_of::<Chunk<T, S>>(),
            align_of::<Chunk<T, S>>(),
            offset_of!(Chunk<T, S>, slots),
            offset_of!(Chunk<T, S>, next),
            offset_of!(Chunk<T, S>, consumer_entered),
        );
        let baseline = (
            size_of::<NativeChunk<T, S>>(),
            align_of::<NativeChunk<T, S>>(),
            offset_of!(NativeChunk<T, S>, slots),
            offset_of!(NativeChunk<T, S>, next),
            offset_of!(NativeChunk<T, S>, consumer_entered),
        );
        assert_eq!(actual, baseline);
        eprintln!("chunk size, alignment, slot, next, and entry offsets: {actual:?}");
    }

    fn retain_send<T: Send>() {}

    assert_layout::<u64, TaggedSlot<u64>>();
    assert_layout::<AlignedItem, PointerSlot<AlignedItem>>();
    retain_send::<NativeChunk<u64, TaggedSlot<u64>>>();
    retain_send::<Chunk<u64, TaggedSlot<u64>>>();
}

#[test]
fn a_one_item_bounded_pointer_queue_drops_the_peeked_front_once() {
    use crate::queues::PointerSpscQueue;
    use std::sync::atomic::AtomicUsize;

    let (queue, mut producer, mut consumer) =
        PointerSpscQueue::<AlignedItem>::bounded_with_handles(1);
    let count = Arc::new(AtomicUsize::new(0));
    assert!(producer.offer(AlignedItem::new(0, count.clone())).is_ok());
    assert_eq!(consumer.peek().expect("front").id(), 0);
    drop(consumer);
    drop(producer);
    assert_eq!(count.load(Ordering::Acquire), 0);
    drop(queue);
    assert_eq!(count.load(Ordering::Acquire), 1);
}

#[test]
fn growing_pointer_queues_handle_repeated_peek_across_link_boundaries() {
    use crate::queues::{PointerMpmcQueue, PointerMpscQueue, PointerSpscQueue};
    use std::sync::atomic::AtomicUsize;

    // 1. Growing PointerSpscQueue: repeated peek across LINK boundaries, poll, re-checkout, drain_to, drop.
    {
        let counts: Vec<_> = (0..16).map(|_| Arc::new(AtomicUsize::new(0))).collect();
        let (queue, mut producer, mut consumer) =
            PointerSpscQueue::<AlignedItem>::with_pool_and_handles(4, 2);
        for (id, drops) in counts.iter().enumerate() {
            assert!(
                producer
                    .offer(AlignedItem::new(id as u64, drops.clone()))
                    .is_ok()
            );
        }
        for expected in 0..3u64 {
            assert_eq!(consumer.poll().expect("item").id(), expected);
        }
        assert_eq!(consumer.peek().expect("after link").id(), 3);
        assert_eq!(consumer.peek().expect("repeated peek").id(), 3);
        assert_eq!(consumer.drain(|_| panic!("limit 0"), 0), 0);
        assert_eq!(consumer.peek().expect("still 3").id(), 3);
        assert_eq!(consumer.poll().expect("item 3").id(), 3);
        assert_eq!(consumer.poll().expect("item 4").id(), 4);
        assert_eq!(consumer.poll().expect("item 5").id(), 5);

        assert_eq!(consumer.peek().expect("second link").id(), 6);
        assert_eq!(consumer.peek().expect("repeated 6").id(), 6);
        drop(consumer);
        let mut consumer = queue.try_consumer().expect("re-acquired");
        assert_eq!(consumer.peek().expect("after re-checkout").id(), 6);
        let mut sink = Vec::new();
        assert_eq!(consumer.drain_to(&mut sink, 3), 3);
        assert_eq!(
            sink.iter().map(AlignedItem::id).collect::<Vec<_>>(),
            [6, 7, 8]
        );
        drop(sink);

        assert_eq!(consumer.peek().expect("third link").id(), 9);
        assert_eq!(consumer.peek().expect("repeated 9").id(), 9);
        drop(consumer);
        drop(producer);
        drop(queue);
        for count in &counts {
            assert_eq!(count.load(Ordering::Acquire), 1);
        }
    }

    // 2. Growing PointerMpscQueue: repeated peek across LINK boundaries, poll, re-checkout, drain_to, drop.
    {
        let counts: Vec<_> = (0..16).map(|_| Arc::new(AtomicUsize::new(0))).collect();
        let (queue, producer, mut consumer) =
            PointerMpscQueue::<AlignedItem>::with_pool_and_handles(4, 2);
        for (id, drops) in counts.iter().enumerate() {
            assert!(
                producer
                    .offer(AlignedItem::new(id as u64, drops.clone()))
                    .is_ok()
            );
        }
        for expected in 0..3u64 {
            assert_eq!(consumer.poll().expect("item").id(), expected);
        }
        assert_eq!(consumer.peek().expect("after link").id(), 3);
        assert_eq!(consumer.peek().expect("repeated peek").id(), 3);
        assert_eq!(consumer.drain(|_| panic!("limit 0"), 0), 0);
        assert_eq!(consumer.peek().expect("still 3").id(), 3);
        assert_eq!(consumer.poll().expect("item 3").id(), 3);
        assert_eq!(consumer.poll().expect("item 4").id(), 4);
        assert_eq!(consumer.poll().expect("item 5").id(), 5);

        assert_eq!(consumer.peek().expect("second link").id(), 6);
        assert_eq!(consumer.peek().expect("repeated 6").id(), 6);
        drop(consumer);
        let mut consumer = queue.try_consumer().expect("re-acquired");
        assert_eq!(consumer.peek().expect("after re-checkout").id(), 6);
        let mut sink = Vec::new();
        assert_eq!(consumer.drain_to(&mut sink, 3), 3);
        assert_eq!(
            sink.iter().map(AlignedItem::id).collect::<Vec<_>>(),
            [6, 7, 8]
        );
        drop(sink);

        assert_eq!(consumer.peek().expect("third link").id(), 9);
        assert_eq!(consumer.peek().expect("repeated 9").id(), 9);
        drop(consumer);
        drop(producer);
        drop(queue);
        for count in &counts {
            assert_eq!(count.load(Ordering::Acquire), 1);
        }
    }

    // 3. Growing PointerMpmcQueue: repeated peek_with across LINK boundaries + poll + drop count.
    {
        let counts: Vec<_> = (0..10).map(|_| Arc::new(AtomicUsize::new(0))).collect();
        let (_queue, producer, consumer) =
            PointerMpmcQueue::<AlignedItem>::with_pool_and_handles(4, 2);
        for (id, drops) in counts.iter().enumerate() {
            assert!(
                producer
                    .offer(AlignedItem::new(id as u64, drops.clone()))
                    .is_ok()
            );
        }
        for expected in 0..10u64 {
            assert_eq!(consumer.peek_with::<u64>(AlignedItem::id), Some(expected));
            assert_eq!(consumer.peek_with::<u64>(AlignedItem::id), Some(expected));
            assert_eq!(consumer.poll().expect("item").id(), expected);
        }
        assert_eq!(consumer.peek_with::<u64>(AlignedItem::id), None);
        for count in &counts {
            assert_eq!(count.load(Ordering::Acquire), 1);
        }
    }
}

#[test]
fn dropping_a_wrapped_pointer_ring_releases_both_sides_once() {
    use crate::queues::PointerSpscQueue;
    use crate::queues::queue_utils::RingLayout;
    use std::sync::atomic::AtomicUsize;

    let (queue, mut producer, mut consumer) =
        PointerSpscQueue::<AlignedItem>::bounded_with_handles(2);
    let ring = RingLayout::new(queue.capacity() + 1);
    for id in 0..ring.len() - 1 {
        let item = AlignedItem::new(id as u64, Arc::new(AtomicUsize::new(0)));
        assert!(producer.offer(item).is_ok());
        drop(consumer.poll().expect("advance to the last slot"));
    }

    let counts = [Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0))];
    for (id, drops) in counts.iter().enumerate() {
        assert!(
            producer
                .offer(AlignedItem::new(id as u64, drops.clone()))
                .is_ok()
        );
    }
    assert_eq!(consumer.peek().expect("last slot").id(), 0);
    drop(consumer);
    drop(producer);
    for count in &counts {
        assert_eq!(count.load(Ordering::Acquire), 0);
    }
    drop(queue);
    for count in &counts {
        assert_eq!(count.load(Ordering::Acquire), 1);
    }
}
