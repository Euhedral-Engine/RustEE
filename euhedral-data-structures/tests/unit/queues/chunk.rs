use super::*;
use std::cell::Cell;
use std::sync::Arc;
use std::thread;

fn marked(len: usize, mark: usize) -> Box<Chunk<u32>> {
    let chunk = Chunk::<u32>::new(len);
    chunk.next.clear();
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
fn an_idle_chunk_sample_accounts_for_a_pop_past_its_first_tail_sample() {
    for initial in [0, usize::MAX] {
        let pool = ChunkPool::<u32>::new(4);
        pool.ring.head.store(initial, Ordering::Relaxed);
        pool.ring.tail.store(initial, Ordering::Relaxed);
        let sampled_tail = pool.ring.tail.load(Ordering::Acquire);

        pool.push(marked(4, 1));
        assert_eq!(pool.pop().expect("the sole retired chunk").slots.len(), 4);

        assert_eq!(pool.ring.len_from_tail_sample(pool.max, sampled_tail), 0);
        assert_eq!(pool.len(), 0);
    }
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
fn peek_poll_and_drain_stop_at_an_unpublished_front_and_resume_in_order() {
    use crate::queues::queue_utils::INCREMENT;
    use crate::queues::{Consumer, Multi, Queue, Role, Single};
    use std::sync::atomic::AtomicUsize;

    enum First {
        Peek,
        Poll,
        Drain,
        PeekAfterPublication,
    }

    fn check<C: Role, S: SlotStorage<AlignedItem>>(
        peek: impl Fn(&mut Consumer<AlignedItem, C, S>) -> Option<u64>,
        poll: impl Fn(&mut Consumer<AlignedItem, C, S>) -> Option<AlignedItem>,
        drain: impl Fn(&mut Consumer<AlignedItem, C, S>, &mut Vec<u64>) -> u64,
    ) {
        for with_prefix in [false, true] {
            for (_, first, mut consumer) in [
                Queue::<AlignedItem, Multi, C, S>::bounded_with_handles(3),
                // A single usable slot puts each item in a separate chunk.
                Queue::new_with_handles(2),
            ] {
                let drops = Arc::new(AtomicUsize::new(0));
                let item = |id| AlignedItem::new(id, drops.clone());
                let second = first.clone();
                let mut received = Vec::new();
                if with_prefix {
                    assert!(first.offer(item(0)).is_ok());
                }
                first.publish_after(item(1), || {
                    assert!(second.offer(item(2)).is_ok());
                    if with_prefix {
                        assert_eq!(drain(&mut consumer, &mut received), 1);
                        assert_eq!(received, [0]);
                        received.clear();
                    }
                    assert_eq!(peek(&mut consumer), None);
                    assert!(poll(&mut consumer).is_none());
                    assert_eq!(drain(&mut consumer, &mut received), 0);
                    assert!(received.is_empty());
                });

                assert_eq!(peek(&mut consumer), Some(1));
                assert_eq!(peek(&mut consumer), Some(1));
                assert_eq!(drops.load(Ordering::Relaxed), usize::from(with_prefix));
                if with_prefix {
                    assert_eq!(drain(&mut consumer, &mut received), 2);
                    assert_eq!(received, [1, 2]);
                } else {
                    assert_eq!(poll(&mut consumer).unwrap().id(), 1);
                    assert_eq!(peek(&mut consumer), Some(2));
                    assert_eq!(poll(&mut consumer).unwrap().id(), 2);
                }
                assert_eq!(peek(&mut consumer), None);
                assert!(poll(&mut consumer).is_none());
                assert_eq!(drops.load(Ordering::Relaxed), usize::from(with_prefix) + 2);
            }
        }

        for pool in [0, 1] {
            for first in [
                First::Peek,
                First::Poll,
                First::Drain,
                First::PeekAfterPublication,
            ] {
                let (_, producer, mut consumer) =
                    Queue::<AlignedItem, Multi, C, S>::with_pool_and_handles(2, pool);
                let drops = Arc::new(AtomicUsize::new(0));
                let item = |id| AlignedItem::new(id, drops.clone());
                // SAFETY: This thread owns every handle and samples only between consumer calls.
                let assert_front =
                    |head, state| unsafe { producer.assert_linked_front(head, state) };
                let mut received = Vec::new();

                // Reserving the second item forces a link before the first item leaves the queue.
                assert!(producer.offer(item(0)).is_ok());
                producer.publish_after(item(1), || {
                    assert_eq!(poll(&mut consumer).unwrap().id(), 0);
                    assert_front(INCREMENT, LINK);
                    match first {
                        First::Peek => assert_eq!(peek(&mut consumer), None),
                        First::Poll => assert!(poll(&mut consumer).is_none()),
                        First::Drain => {
                            assert_eq!(drain(&mut consumer, &mut received), 0);
                            assert!(received.is_empty());
                        }
                        First::PeekAfterPublication => return,
                    }
                    assert_front(INCREMENT, EMPTY);
                });

                assert_eq!(peek(&mut consumer), Some(1));
                assert_front(INCREMENT, FULL);
                assert_eq!(peek(&mut consumer), Some(1));
                assert_eq!(drops.load(Ordering::Relaxed), 1);
                if matches!(first, First::Drain) {
                    assert_eq!(drain(&mut consumer, &mut received), 1);
                    assert_eq!(received, [1]);
                } else {
                    assert_eq!(poll(&mut consumer).unwrap().id(), 1);
                }
                assert_front(2 * INCREMENT, EMPTY);
                assert!(poll(&mut consumer).is_none());
                assert_eq!(drops.load(Ordering::Relaxed), 2);
            }
        }
    }

    fn both_consumer_roles<S: SlotStorage<AlignedItem>>() {
        check::<Single, S>(
            |c| c.peek().map(AlignedItem::id),
            |c| c.poll(),
            |c, out| c.drain(|item| out.push(item.id()), 3),
        );
        check::<Multi, S>(
            |c| c.peek_with(AlignedItem::id),
            |c| c.poll(),
            |c, out| c.drain(|item| out.push(item.id()), 3),
        );
    }

    both_consumer_roles::<TaggedSlot<AlignedItem>>();
    both_consumer_roles::<PointerSlot<AlignedItem>>();
}

#[test]
fn pointer_queues_preserve_order_across_chunks_and_drop_remaining() {
    use crate::queues::{PartitionedPointerMpscQueue, PointerMpscQueue};
    use std::sync::atomic::AtomicUsize;

    let drops = Arc::new(AtomicUsize::new(0));
    let (queue, producer, mut consumer) =
        PointerMpscQueue::<AlignedItem>::with_pool_and_handles(4, 2);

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

    let (_, pprod, mut pcons) =
        PartitionedPointerMpscQueue::<AlignedItem>::with_pool_and_handles(3, 4, 2);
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

#[test]
fn an_unpublished_recycler_tail_keeps_the_staged_allocation_hidden() {
    let pool = ChunkPool::<u32>::new(1);
    let chunk = Chunk::new(4);
    let address = ptr::from_ref(chunk.as_ref());
    let (raw, _, _) = crate::box_lease::into_raw(chunk);
    pool.ring.cells[0].stage(raw);

    assert!(pool.pop().is_none());
    pool.ring.tail.store(1, Ordering::Release);
    let returned = pool
        .pop()
        .expect("the released tail exposes the first cell");
    assert_eq!(ptr::from_ref(returned.as_ref()), address);
    assert!(pool.pop().is_none());
}

#[test]
fn tagged_slots_transfer_only_send_items_and_do_not_share_their_payloads() {
    struct ImplementsBound;

    trait AmbiguousIfSend<Marker> {
        fn probe() {}
    }

    impl<T> AmbiguousIfSend<()> for T {}
    impl<T: Send> AmbiguousIfSend<ImplementsBound> for T {}

    trait AmbiguousIfSync<Marker> {
        fn probe() {}
    }

    impl<T> AmbiguousIfSync<()> for T {}
    impl<T: Sync> AmbiguousIfSync<ImplementsBound> for T {}

    fn require_send<T: Send>() {}

    require_send::<TaggedSlot<u64>>();
    require_send::<TaggedSlot<Cell<u64>>>();
    let _ = <TaggedSlot<*mut ()> as AmbiguousIfSend<_>>::probe;
    let _ = <TaggedSlot<u64> as AmbiguousIfSync<_>>::probe;
    let _ = <TaggedSlot<Cell<u64>> as AmbiguousIfSync<_>>::probe;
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
fn bounded_pointer_queue_drops_the_last_slot_and_each_wrapped_item_once() {
    use crate::queues::PointerSpscQueue;
    use crate::queues::queue_utils::{RingLayout, sp_next_ticket};
    use std::sync::atomic::AtomicUsize;

    for capacity in [2, 4] {
        let (queue, mut producer, mut consumer) =
            PointerSpscQueue::<AlignedItem>::bounded_with_handles(capacity);
        let ring = RingLayout::new(queue.capacity() + 1);
        let mut head = 0;
        let mut first_slot = None;
        for id in 0..ring.len() - 1 {
            let item = AlignedItem::new(id as u64, Arc::new(AtomicUsize::new(0)));
            assert!(producer.offer(item).is_ok());
            if id == 0 {
                first_slot = Some(ptr::from_ref(consumer.peek().expect("first slot")).addr());
            }
            assert_eq!(consumer.poll().expect("offered item").id(), id as u64);
            head = sp_next_ticket(head);
        }
        assert_eq!(ring.index(head), ring.len() - 1);
        assert_eq!(ring.index(sp_next_ticket(head)), 0);
        let counts: Vec<_> = (0..capacity)
            .map(|_| Arc::new(AtomicUsize::new(0)))
            .collect();
        for (id, drops) in counts.iter().enumerate() {
            assert!(
                producer
                    .offer(AlignedItem::new(id as u64, drops.clone()))
                    .is_ok()
            );
        }
        let front = consumer.peek().expect("last slot");
        let slot_size = size_of::<PointerSlot<AlignedItem>>();
        assert_eq!(
            ptr::from_ref(front).addr(),
            first_slot.expect("slot zero") + (ring.len() - 1) * slot_size
        );
        assert_eq!(front.id(), 0);
        assert_eq!(consumer.peek().expect("same front").id(), 0);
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
