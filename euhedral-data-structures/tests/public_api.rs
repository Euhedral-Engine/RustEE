#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "public-API test fixtures synchronize peer threads with gates"
)]

use euhedral_data_structures::atomics::atomic_double::AtomicDouble;
use euhedral_data_structures::atomics::closable_count::ClosableCount;
use euhedral_data_structures::atomics::padded_atomic_double::PaddedAtomicDouble;
use euhedral_data_structures::atomics::padded_atomic_double_array::PaddedAtomicDoubleArray;
use euhedral_data_structures::atomics::padded_atomic_long::PaddedAtomicLong;
use euhedral_data_structures::atomics::padded_atomic_long_array::PaddedAtomicLongArray;
use euhedral_data_structures::atomics::padded_double_adder::PaddedDoubleAdder;
use euhedral_data_structures::atomics::padded_long_adder::PaddedLongAdder;
use euhedral_data_structures::atomics::padding::CachePadded;
use euhedral_data_structures::collections::index_pool::IndexPool;
use euhedral_data_structures::collections::indexed_heap::IndexedHeap;
use euhedral_data_structures::collections::intrusive_list::{
    ListHead, ListIter, ListLink, SlotStore,
};
use euhedral_data_structures::collections::slab::Slab;
use euhedral_data_structures::collections::u32_slot_map::U32SlotMap;
use euhedral_data_structures::pool::free_index_stack::FreeIndexStack;
use euhedral_data_structures::pool::size_class_pool::SizeClassPool;
use euhedral_data_structures::queues::PartitionedMpmcQueue;
use euhedral_data_structures::queues::plain_queue::PlainQueue;
use euhedral_data_structures::sync::claim_cell::ClaimCell;
use euhedral_data_structures::sync::completion_hook::CompletionHook;
use euhedral_data_structures::sync::mailbox::Mailbox;
use euhedral_data_structures::sync::owned::Owned;
use euhedral_data_structures::sync::waiters::Waiters;
use std::cell::Cell;
use std::marker::PhantomPinned;
use std::panic::{AssertUnwindSafe, RefUnwindSafe, UnwindSafe, catch_unwind};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc::sync_channel;
use std::thread;
use std::time::{Duration, Instant};

const HANG_GUARD: Duration = Duration::from_secs(10);

fn wait_until(what: &str, mut cond: impl FnMut() -> bool) {
    let deadline = Instant::now() + HANG_GUARD;
    while !cond() {
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        thread::yield_now();
    }
}

#[test]
fn waiters_park_until_returns_immediately_when_already_done() {
    let waiters = Waiters::new();
    let mut calls = 0usize;
    waiters.park_until(|| {
        calls += 1;
        true
    });
    assert_eq!(calls, 1);
    assert!(format!("{waiters:?}").contains("Waiters"));
}

#[test]
fn waiters_park_until_wakes_multiple_threads_on_wake_all() {
    const THREADS: usize = 3;
    let waiters = Arc::new(Waiters::default());
    let registered = Arc::new(AtomicUsize::new(0));
    let ready = Arc::new(AtomicBool::new(false));
    let woken = Arc::new(AtomicUsize::new(0));

    thread::scope(|scope| {
        for _ in 0..THREADS {
            let waiters = Arc::clone(&waiters);
            let registered = Arc::clone(&registered);
            let ready = Arc::clone(&ready);
            let woken = Arc::clone(&woken);
            scope.spawn(move || {
                let mut checks = 0usize;
                waiters.park_until(|| {
                    checks += 1;
                    // Second check happens immediately after registration in the waiter list.
                    if checks == 2 {
                        registered.fetch_add(1, Ordering::Release);
                    }
                    ready.load(Ordering::Acquire)
                });
                woken.fetch_add(1, Ordering::Release);
            });
        }

        wait_until("all waiter threads to register", || {
            registered.load(Ordering::Acquire) == THREADS
        });
        assert_eq!(woken.load(Ordering::Acquire), 0);
        ready.store(true, Ordering::Release);
        waiters.wake_all();
        wait_until("all waiter threads to wake", || {
            woken.load(Ordering::Acquire) == THREADS
        });
    });
}

#[test]
fn waiters_park_until_deadline_handles_woken_expired_and_already_done() {
    let waiters = Arc::new(Waiters::new());

    // Already done returns true even with an expired deadline.
    assert!(waiters.park_until_deadline(Instant::now(), || true));
    // Expired deadline with false condition returns false immediately.
    assert!(!waiters.park_until_deadline(Instant::now(), || false));

    // Woken before deadline returns true.
    let registered = Arc::new(AtomicBool::new(false));
    let ready = Arc::new(AtomicBool::new(false));
    let result = Arc::new(AtomicBool::new(false));

    thread::scope(|scope| {
        let waiters_t = Arc::clone(&waiters);
        let registered_t = Arc::clone(&registered);
        let ready_t = Arc::clone(&ready);
        let result_t = Arc::clone(&result);
        scope.spawn(move || {
            let mut checks = 0usize;
            let ok = waiters_t.park_until_deadline(Instant::now() + HANG_GUARD, || {
                checks += 1;
                if checks == 2 {
                    registered_t.store(true, Ordering::Release);
                }
                ready_t.load(Ordering::Acquire)
            });
            result_t.store(ok, Ordering::Release);
        });

        wait_until("deadline waiter to register", || {
            registered.load(Ordering::Acquire)
        });
        ready.store(true, Ordering::Release);
        waiters.wake_all();
    });
    assert!(result.load(Ordering::Acquire));
}

#[test]
fn waiters_removes_thread_on_unwind() {
    let waiters = Waiters::new();
    let mut checks = 0usize;
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        waiters.park_until(|| {
            checks += 1;
            if checks == 2 {
                panic!("unwind after registering");
            }
            false
        });
    }));
    assert!(panicked.is_err());
    // Must not leave a stale waiter or fail subsequent wake/wait operations.
    waiters.wake_all();
    assert!(waiters.park_until_deadline(Instant::now(), || true));
}

#[cfg(debug_assertions)]
#[test]
fn hot_scope_count_lifecycle_locks_counts_only_current_thread_and_restores_hook() {
    use euhedral_data_structures::sync::lifecycle::{HotScope, LifecycleMutex, LifecycleRwLock};

    static OUTER_HITS: AtomicUsize = AtomicUsize::new(0);
    fn outer_hook(_at: &'static std::panic::Location<'static>) {
        OUTER_HITS.fetch_add(1, Ordering::SeqCst);
    }

    OUTER_HITS.store(0, Ordering::SeqCst);
    let _outer = HotScope::install_violation_hook(outer_hook);

    let mutex = LifecycleMutex::new(1u32);
    let rw = LifecycleRwLock::new(2u32);

    assert_eq!(HotScope::count_lifecycle_locks(|| {}), 0);
    let count = HotScope::count_lifecycle_locks(|| {
        let _a = mutex.lock();
        drop(_a);
        let _b = mutex.try_lock();
        drop(_b);
        let _c = rw.read();
        drop(_c);
        let _d = rw.write();
        drop(_d);
        let _cold = HotScope::leave();
        let _e = mutex.lock();
    });
    assert_eq!(count, 4);
    assert_eq!(OUTER_HITS.load(Ordering::SeqCst), 0);

    // Violations on another thread are forwarded to the outer hook, not counted on the watcher.
    let peer_go = Arc::new(AtomicBool::new(false));
    let peer_done = Arc::new(AtomicBool::new(false));
    let watched = thread::scope(|scope| {
        let peer_go_t = Arc::clone(&peer_go);
        let peer_done_t = Arc::clone(&peer_done);
        let peer = scope.spawn(move || {
            let other_lock = LifecycleMutex::new(0u32);
            wait_until("watcher inside count_lifecycle_locks", || {
                peer_go_t.load(Ordering::Acquire)
            });
            let was_hot = HotScope::active();
            let _hot = HotScope::enter();
            let _g = other_lock.lock();
            peer_done_t.store(true, Ordering::Release);
            was_hot
        });

        let watched = HotScope::count_lifecycle_locks(|| {
            peer_go.store(true, Ordering::Release);
            wait_until("peer thread to trigger violation", || {
                peer_done.load(Ordering::Acquire)
            });
        });
        assert!(!peer.join().unwrap());
        watched
    });
    assert_eq!(watched, 0);
    assert_eq!(OUTER_HITS.load(Ordering::SeqCst), 1);

    // Unwinding from body still restores the outer hook.
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        let _ = HotScope::count_lifecycle_locks(|| {
            let _g = mutex.lock();
            panic!("unwind inside count_lifecycle_locks");
        });
    }));
    assert!(unwound.is_err());

    {
        let _hot = HotScope::enter();
        let _g = mutex.lock();
    }
    assert_eq!(OUTER_HITS.load(Ordering::SeqCst), 2);
}

#[test]
fn mailbox_public_api_transfers_and_drops_values() {
    let mailbox = Mailbox::<u64>::default();
    assert!(mailbox.is_empty_seq_cst());
    assert!(format!("{mailbox:?}").contains("Mailbox"));
    mailbox.replace(10);
    assert!(!mailbox.is_empty_seq_cst());
    mailbox.replace_seq_cst(20);
    assert_eq!(mailbox.take(), Some(20));
    assert_eq!(mailbox.take(), None);
    assert!(mailbox.is_empty_seq_cst());
}

#[test]
fn newly_public_submodules_and_atomic_double_get_and_add_release() {
    let atomic = AtomicDouble::new(1.5);
    assert_eq!(atomic.get_and_add_release(2.25), 1.5);
    assert_eq!(atomic.get_acquire(), 3.75);

    let _count = ClosableCount::new();
    let _pad_d = PaddedAtomicDouble::new(0.0);
    let _pad_da = PaddedAtomicDoubleArray::new(2);
    let _pad_l = PaddedAtomicLong::new(0);
    let _pad_la = PaddedAtomicLongArray::new(2);
    let _adder_d = PaddedDoubleAdder::new();
    let _adder_l = PaddedLongAdder::new();
    let _padded = CachePadded::new(7u64);

    let mut idx_pool = IndexPool::new(2);
    let slot = idx_pool.acquire().unwrap();
    assert!(idx_pool.release(slot));

    let mut heap = IndexedHeap::<u32>::with_capacity(2);
    assert_eq!(heap.push(0, 5), Ok(()));
    assert_eq!(heap.pop(), Some((0, 5)));

    let mut slab = Slab::with_capacity(2);
    let id = slab.insert(ListLink::new()).expect("reserved slot");
    let mut head = ListHead::new();
    assert!(head.push_back(&mut slab, id, |link| link));
    assert_eq!(head.pop_front(&mut slab, |link| link), Some(id));

    let mut map = U32SlotMap::with_max_entries(2).unwrap();
    assert_eq!(map.insert(1, 0), Ok(None));
    assert_eq!(map.get(1), Some(0));

    let free = FreeIndexStack::new_full(2).unwrap();
    let idx = free.pop().unwrap();
    assert!(free.push(idx));

    let classes = SizeClassPool::<2>::with_max_entries(4).unwrap();
    assert_eq!(classes.push(0, 99), Ok(()));
    assert_eq!(classes.pop(0), Some(99));

    let mut plain = PlainQueue::new(4);
    plain.offer(11u32).unwrap();
    assert_eq!(plain.poll(), Some(11));

    let claim = ClaimCell::new(5u32);
    assert_eq!(*claim.try_claim().unwrap(), 5);
    let hook = CompletionHook::new();
    hook.fire();
    let _owned = Owned::new(1u8);
    let _link = euhedral_data_structures::sync::take_all::Link::<u8>::new();
    let _ = std::any::type_name::<euhedral_data_structures::sync::take_all::Sealed>();
}

#[test]
fn owned_access_follows_an_ordered_handoff() {
    let cell = Owned::new(Vec::new());
    let (ready, receive) = sync_channel(1);

    thread::scope(|scope| {
        let writer = &cell;
        scope.spawn(move || {
            // SAFETY: this is the first access, and the receiver cannot read until the send.
            unsafe { writer.write(|value| value.extend([1, 2, 3])) };
            ready.send(()).unwrap();
        });
        receive.recv().unwrap();
        // SAFETY: receipt happens after the writer's access and there are no other writers.
        unsafe { cell.read(|value| assert_eq!(value, &[1, 2, 3])) };
    });
}

#[test]
fn owned_copy_access_follows_handoffs_in_both_directions() {
    let cell = Owned::new(0u64);
    // SAFETY: this is the first access, before the child is spawned.
    unsafe { cell.set(73) };

    thread::scope(|scope| {
        scope
            .spawn(|| {
                // SAFETY: the parent wrote before spawning and waits for this child to join.
                unsafe {
                    assert_eq!(cell.get(), 73);
                    cell.set(42);
                }
            })
            .join()
            .expect("child owner completes the handoff");
    });

    // SAFETY: the child's write happens before the successful join.
    assert_eq!(unsafe { cell.get() }, 42);
}

#[test]
fn owned_drops_its_value_once_after_a_callback_unwinds() {
    struct DropCount<'a>(&'a AtomicUsize);

    impl Drop for DropCount<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    let drops = AtomicUsize::new(0);
    let cell = Owned::new(DropCount(&drops));

    let unwound = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: this is the only access to the cell.
        unsafe { cell.write(|_| panic!("the writer unwinds")) };
    }));
    assert!(unwound.is_err());
    assert_eq!(drops.load(Ordering::Relaxed), 0);

    drop(cell);
    assert_eq!(drops.load(Ordering::Relaxed), 1);
}

mod consumer_auto_traits {
    use euhedral_data_structures::queues::{
        CompactPointer, Consumer, Multi, PartitionedConsumer, PartitionedPointerSpscQueue,
        PartitionedProducer, PartitionedSpscQueue, PointerSlot, PointerSpscQueue, Producer, Single,
        SlotStorage, SpscQueue, TaggedSlot,
    };

    fn send<T: Send>() {}
    fn share<T: Clone + Send + Sync>() {}
    fn sync<T: Sync>() {}
    fn unpin<T: Unpin>() {}

    fn generic_thread_traits<T: Send, S: SlotStorage<T>>() {
        send::<Consumer<T, Single, S>>();
        sync::<Consumer<T, Single, S>>();
        send::<PartitionedConsumer<T, Single, S>>();
        sync::<PartitionedConsumer<T, Single, S>>();
        send::<Producer<T, Single, S>>();
        send::<PartitionedProducer<T, Single, S>>();
        share::<Producer<T, Multi, S>>();
        share::<Consumer<T, Multi, S>>();
        share::<PartitionedProducer<T, Multi, S>>();
        share::<PartitionedConsumer<T, Multi, S>>();
    }

    fn generic_unpin<T, S: SlotStorage<T>>() {
        unpin::<Consumer<T, Single, S>>();
        unpin::<PartitionedConsumer<T, Single, S>>();
    }

    fn tagged_aliases<T: Send>() {
        send::<SpscQueue<T>>();
        sync::<SpscQueue<T>>();
        unpin::<SpscQueue<T>>();
        send::<PartitionedSpscQueue<T>>();
        sync::<PartitionedSpscQueue<T>>();
        unpin::<PartitionedSpscQueue<T>>();
    }

    #[allow(
        dead_code,
        reason = "the generic promise covers every Send compact payload"
    )]
    fn compact_aliases<T: CompactPointer + Send>() {
        generic_thread_traits::<T, PointerSlot<T>>();
        generic_unpin::<T, PointerSlot<T>>();
        send::<PointerSpscQueue<T>>();
        sync::<PointerSpscQueue<T>>();
        unpin::<PointerSpscQueue<T>>();
        send::<PartitionedPointerSpscQueue<T>>();
        sync::<PartitionedPointerSpscQueue<T>>();
        unpin::<PartitionedPointerSpscQueue<T>>();
    }

    #[test]
    fn consumer_auto_traits_do_not_require_bounds_on_erased_custody() {
        generic_thread_traits::<u64, TaggedSlot<u64>>();
        generic_unpin::<u64, TaggedSlot<u64>>();
        tagged_aliases::<u64>();
    }
}

#[test]
fn a_generic_caller_uses_one_slot_type_for_two_queue_parameters() {
    use euhedral_data_structures::queues::{Multi, Queue, SlotStorage, TaggedSlot};

    trait Extension {
        fn publish_reserved() -> u64;
    }

    impl<T> Extension for TaggedSlot<T> {
        fn publish_reserved() -> u64 {
            7
        }
    }

    fn round_trip<T, U, S: SlotStorage<T> + SlotStorage<U>>(left: T, right: U) -> (T, U) {
        let first = Queue::<T, Multi, Multi, S>::new(4);
        let second = Queue::<U, Multi, Multi, S>::new(4);
        assert!(first.producer().offer(left).is_ok());
        assert!(second.producer().offer(right).is_ok());
        (
            first.consumer().poll().unwrap(),
            second.consumer().poll().unwrap(),
        )
    }

    fn downstream<T, S: SlotStorage<T> + Extension>() -> u64 {
        S::publish_reserved()
    }

    let left = downstream::<u64, TaggedSlot<u64>>();
    assert_eq!(round_trip::<u64, u64, TaggedSlot<u64>>(left, 13), (7, 13));
}

#[test]
fn partitioned_consumer_peek_accepts_single_return_type_and_non_copy_closures() {
    let queue = PartitionedMpmcQueue::<u32>::with_partitions(3, 4);
    let producer = queue.producer();
    let consumer = queue.consumer();

    let empty_prefix = String::from("unused");
    assert_eq!(
        consumer.peek_with::<usize>(move |item| empty_prefix.len() + *item as usize),
        None
    );
    let empty_part = String::from("unused");
    assert_eq!(
        consumer.peek_partition_with::<usize>(1, move |item| empty_part.len() + *item as usize),
        None
    );
    assert_eq!(consumer.peek_partition_with::<u32>(9, |item| *item), None);

    producer.offer_to(2, 40).unwrap();
    assert_eq!(consumer.peek_with::<u32>(|item| *item), Some(40));
    assert_eq!(
        consumer.peek_partition_with::<u32>(2, |item| *item),
        Some(40)
    );

    // Non-Copy owned capture survives empty earlier partitions and runs once on partition 2.
    let owned_scan = vec![1u32, 2, 3];
    let scanned = consumer.peek_with::<usize>(move |item| {
        let mut owned = owned_scan;
        owned.push(*item);
        owned.len() + *item as usize
    });
    assert_eq!(scanned, Some(44));

    let owned_target = String::from("tag");
    let targeted = consumer.peek_partition_with::<usize>(2, move |item| {
        let bytes = owned_target.into_bytes();
        bytes.len() + *item as usize
    });
    assert_eq!(targeted, Some(43));

    // Peeking leaves the element queued.
    assert_eq!(consumer.poll_partition(2), Some(40));
}

#[test]
fn list_iter_and_plain_queue_auto_traits_match_runtime_fields() {
    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}
    fn assert_unpin<T: Unpin>() {}
    fn assert_unwind_safe<T: UnwindSafe>() {}
    fn assert_ref_unwind_safe<T: RefUnwindSafe>() {}

    fn check_plain_queue_generic<U: UnwindSafe>() {
        assert_unwind_safe::<PlainQueue<U>>();
    }

    fn check_plain_queue_ref<U: RefUnwindSafe>() {
        assert_ref_unwind_safe::<PlainQueue<U>>();
    }

    fn check_list_iter_generic<
        S: SlotStore + RefUnwindSafe + 'static,
        F: Fn(&S::Item) -> &ListLink + RefUnwindSafe + UnwindSafe + Unpin,
    >() {
        assert_unpin::<ListIter<'static, S, F>>();
        assert_unwind_safe::<ListIter<'static, S, F>>();
        assert_ref_unwind_safe::<ListIter<'static, S, F>>();
    }

    fn check_list_iter_send_sync<
        S: SlotStore + Sync + 'static,
        F: Fn(&S::Item) -> &ListLink + Send + Sync,
    >() {
        assert_send::<ListIter<'static, S, F>>();
        assert_sync::<ListIter<'static, S, F>>();
    }

    // Store whose Item lacks Unpin, UnwindSafe, RefUnwindSafe, Send, and Sync while the
    // store itself is Sync and RefUnwindSafe (items are never shared by reference).
    struct NonAutoItem {
        link: ListLink,
        _pin: PhantomPinned,
        _cell: Cell<u32>,
        _rc: Rc<u32>,
    }
    struct OpaqueStore;
    impl SlotStore for OpaqueStore {
        type Item = NonAutoItem;
        fn get_slot(&self, _index: usize) -> Option<&Self::Item> {
            None
        }
        fn get_slot_mut(&mut self, _index: usize) -> Option<&mut Self::Item> {
            None
        }
    }
    fn read_link(item: &NonAutoItem) -> &ListLink {
        &item.link
    }

    check_plain_queue_generic::<Cell<u32>>();
    check_plain_queue_ref::<u32>();
    assert_unpin::<PlainQueue<PhantomPinned>>();
    check_list_iter_generic::<OpaqueStore, fn(&NonAutoItem) -> &ListLink>();
    check_list_iter_send_sync::<OpaqueStore, fn(&NonAutoItem) -> &ListLink>();
    let mut iter = ListHead::new().iter(&OpaqueStore, read_link as fn(&NonAutoItem) -> &ListLink);
    assert_eq!(iter.next(), None);

    // Owned PlainQueue<Cell<u32>> crosses catch_unwind without AssertUnwindSafe.
    let mut owned_queue = PlainQueue::<Cell<u32>>::new(4);
    owned_queue.offer(Cell::new(7)).unwrap();
    let unwound = catch_unwind(move || {
        assert_eq!(owned_queue.peek().map(Cell::get), Some(7));
        panic!("owned queue unwind");
    });
    assert!(unwound.is_err());

    // Callback panic during stop leaves the inspected element queued; panic during consume
    // leaves the remaining FIFO suffix intact and the queue usable.
    let mut queue = PlainQueue::<u32>::new(2);
    for value in 1..=5 {
        queue.offer(value).unwrap();
    }
    let stop_panic = catch_unwind(AssertUnwindSafe(|| {
        queue.drain_while(
            |_| {},
            |item| {
                if *item == 2 {
                    panic!("stop panic");
                }
                false
            },
            5,
        );
    }));
    assert!(stop_panic.is_err());
    assert_eq!(queue.peek(), Some(&2));

    let consume_panic = catch_unwind(AssertUnwindSafe(|| {
        queue.drain(
            |item| {
                if item == 3 {
                    panic!("consume panic");
                }
            },
            5,
        );
    }));
    assert!(consume_panic.is_err());
    assert_eq!(queue.poll(), Some(4));
    assert_eq!(queue.poll(), Some(5));
    assert_eq!(queue.poll(), None);
}

#[test]
fn list_link_supports_const_pattern_matching_and_preserves_owner_identity() {
    const EMPTY: ListLink = ListLink::new();

    struct Node {
        link: ListLink,
    }

    let fresh = ListLink::new();
    assert!(matches!(fresh, EMPTY));
    assert_eq!(fresh, EMPTY);

    let mut slab_a = Slab::with_capacity(2);
    let slot_a = slab_a
        .insert(Node {
            link: ListLink::new(),
        })
        .ok()
        .expect("reserved slot");
    let mut head_a = ListHead::new();
    assert!(head_a.push_back(&mut slab_a, slot_a, |node| &mut node.link));
    assert!(!matches!(slab_a.get(slot_a).unwrap().link, EMPTY));

    // Dropping head_a leaves slot_a's retained owner allocation live; a new head gets a
    // distinct allocation identity, so linked nodes at identical slot indices stay unequal.
    drop(head_a);
    let mut slab_b = Slab::with_capacity(2);
    let slot_b = slab_b
        .insert(Node {
            link: ListLink::new(),
        })
        .ok()
        .expect("reserved slot");
    let mut head_b = ListHead::new();
    assert!(head_b.push_back(&mut slab_b, slot_b, |node| &mut node.link));

    let link_a = &slab_a.get(slot_a).unwrap().link;
    let link_b = &slab_b.get(slot_b).unwrap().link;
    assert_eq!(slot_a, slot_b);
    assert_eq!(link_a.prev(), link_b.prev());
    assert_eq!(link_a.next(), link_b.next());
    assert_ne!(link_a, link_b);
    assert!(!matches!(*link_a, EMPTY));
    assert!(!matches!(*link_b, EMPTY));

    assert!(head_b.unlink(&mut slab_b, slot_b, |node| &mut node.link));
    assert!(matches!(slab_b.get(slot_b).unwrap().link, EMPTY));
    assert_eq!(slab_b.get(slot_b).unwrap().link, EMPTY);
}

#[test]
fn claim_guard_and_taken_auto_traits_match_runtime_fields() {
    use euhedral_data_structures::sync::{ClaimGuard, Link, Linked, Sealed, TakeAllStack, Taken};
    use std::marker::PhantomPinned;
    use std::mem::{align_of, size_of};
    use std::panic::{RefUnwindSafe, UnwindSafe};
    use std::ptr::NonNull;

    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}
    fn assert_unpin<T: Unpin>() {}
    fn assert_unwind_safe<T: UnwindSafe>() {}
    fn assert_ref_unwind_safe<T: RefUnwindSafe>() {}

    fn check_claim_guard_generic<T>() {
        assert_unpin::<ClaimGuard<'_, T>>();
    }

    fn check_claim_guard_send_sync<T: Send + Sync>() {
        assert_send::<ClaimGuard<'_, T>>();
        assert_sync::<ClaimGuard<'_, T>>();
    }

    fn check_taken_generic<N: Linked>() {
        assert_unpin::<Taken<N>>();
    }

    fn check_taken_unwind<N: Linked + RefUnwindSafe>() {
        assert_unwind_safe::<Taken<N>>();
        assert_ref_unwind_safe::<Taken<N>>();
    }

    #[repr(align(4))]
    struct PinnedNode {
        link: Link<Self>,
        value: u64,
        _pinned: PhantomPinned,
    }

    // SAFETY: `PinnedNode` is aligned to at least 4 bytes and always returns its own `link` field.
    unsafe impl Linked for PinnedNode {
        fn link(&self) -> &Link<Self> {
            &self.link
        }
    }

    #[repr(align(4))]
    struct RefUnwindOnlyNode<'a> {
        link: AssertUnwindSafe<Link<Self>>,
        // `&mut` is RefUnwindSafe when its target is RefUnwindSafe, but not UnwindSafe.
        _slot: &'a mut u64,
    }

    // SAFETY: `RefUnwindOnlyNode` is aligned to at least 4 bytes and always returns its own `link` field.
    unsafe impl Linked for RefUnwindOnlyNode<'_> {
        fn link(&self) -> &Link<Self> {
            &self.link.0
        }
    }

    check_claim_guard_generic::<PhantomPinned>();
    check_claim_guard_send_sync::<u64>();
    check_taken_generic::<PinnedNode>();
    check_taken_unwind::<RefUnwindOnlyNode<'static>>();

    assert_eq!(
        size_of::<ClaimGuard<'_, PhantomPinned>>(),
        size_of::<&ClaimCell<PhantomPinned>>()
    );
    assert_eq!(
        align_of::<ClaimGuard<'_, PhantomPinned>>(),
        align_of::<&ClaimCell<PhantomPinned>>()
    );
    assert_eq!(size_of::<Taken<PinnedNode>>(), size_of::<*mut PinnedNode>());
    assert_eq!(
        align_of::<Taken<PinnedNode>>(),
        align_of::<*mut PinnedNode>()
    );

    let cell = ClaimCell::new((42u64, PhantomPinned));
    let mut guard = cell.try_claim().expect("unclaimed cell");
    guard.0 = 99;
    guard.release_seq_cst();
    assert_eq!(cell.into_inner().0, 99);

    let stack = TakeAllStack::<PinnedNode>::new();
    let mut node = PinnedNode {
        link: Link::new(),
        value: 7,
        _pinned: PhantomPinned,
    };
    let ptr = NonNull::from(&mut node);
    // SAFETY: `node` stays in place until `Taken` yields it below.
    assert_eq!(unsafe { stack.push(ptr) }, Ok(()));
    let mut taken = stack.seal(Sealed::Delivered);
    let yielded = taken.next().expect("pushed node");
    assert_eq!(yielded, ptr);
    assert!(taken.next().is_none());
    assert_eq!(node.value, 7);
}

#[test]
fn tagged_slot_auto_traits_and_layout_match_unsafe_cell() {
    use euhedral_data_structures::queues::{SpscQueue, TaggedSlot};
    use std::cell::{Cell, UnsafeCell};
    use std::mem::{MaybeUninit, align_of, size_of};
    use std::panic::UnwindSafe;
    use std::sync::atomic::AtomicU8;

    struct RustLayout<T> {
        _state: AtomicU8,
        _value: UnsafeCell<MaybeUninit<T>>,
    }

    fn assert_send<T: Send>() {}
    fn assert_unpin<T: Unpin>() {}
    fn assert_unwind_safe<T: UnwindSafe>() {}

    fn check_send<T: Send>() {
        assert_send::<TaggedSlot<T>>();
    }

    fn check_unpin<T: Unpin>() {
        assert_unpin::<TaggedSlot<T>>();
    }

    fn check_unwind_safe<U: UnwindSafe>() {
        assert_unwind_safe::<TaggedSlot<U>>();
    }

    fn check_layout<T>() {
        assert_eq!(size_of::<TaggedSlot<T>>(), size_of::<RustLayout<T>>());
        assert_eq!(align_of::<TaggedSlot<T>>(), align_of::<RustLayout<T>>());
    }

    check_send::<Cell<u8>>();
    check_unpin::<Cell<u8>>();
    check_unwind_safe::<Cell<u8>>();

    check_layout::<u8>();
    check_layout::<u64>();
    check_layout::<[u64; 3]>();
    check_layout::<Cell<u8>>();

    let queue = SpscQueue::<Cell<u8>>::new(4);
    let mut producer = queue.try_producer().expect("single producer");
    let mut consumer = queue.try_consumer().expect("single consumer");
    assert!(producer.offer(Cell::new(19)).is_ok());
    assert_eq!(consumer.poll().map(Cell::into_inner), Some(19));
}

#[test]
#[should_panic(expected = "chunk size must be positive")]
fn round_chunk_size_rejects_zero() {
    euhedral_data_structures::queues::queue_utils::round_chunk_size(0);
}

#[test]
fn hot_and_cold_guards_are_unwind_safe() {
    use euhedral_data_structures::sync::{ColdGuard, HotGuard};
    use std::panic::{RefUnwindSafe, UnwindSafe};

    fn requires_unwind_safety<T: RefUnwindSafe + UnwindSafe>() {}

    requires_unwind_safety::<HotGuard>();
    requires_unwind_safety::<ColdGuard>();
}
