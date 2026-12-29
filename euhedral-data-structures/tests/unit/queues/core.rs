use super::*;
use crate::queues::chunk::{EMPTY, FULL, LINK};
use crate::queues::core::assembly::mp_reserve::Reservation;
use crate::queues::queue::Sink;
use crate::queues::queue_utils::{INCREMENT, sp_next_ticket};
use crate::queues::vec_prefix::VecPrefixDrain;
use crate::queues::{Multi, Producer};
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

fn set_empty_tickets(core: &Core<u64>, position: i64) {
    core.consumer.head.store_relaxed(position);
    core.tail.store_relaxed(position);
    core.producer
        .epoch
        .store_relaxed(position.wrapping_add(core.config.window()));
}

const WRAP_STARTS: [i64; 2] = [i64::MAX - 3, -4];

#[test]
fn single_producer_offers_keep_fifo_and_exact_capacity_across_ticket_wrap() {
    for position in WRAP_STARTS {
        let core = Core::bounded(3, false, false);
        set_empty_tickets(&core, position);

        for item in [1, 2, 3] {
            // SAFETY: this test is the queue's only producer.
            assert_eq!(unsafe { core.sp_offer(item) }, Ok(()));
        }
        assert_eq!(core.size_long(), 3);
        assert_eq!(unsafe { core.sp_offer(4) }, Err(4));

        // SAFETY: this test is also the queue's only consumer.
        assert_eq!(unsafe { core.sc_poll() }, Some(1));
        assert_eq!(core.size_long(), 2);
        assert_eq!(unsafe { core.sc_peek() }, Some(&2));
        assert_eq!(unsafe { core.sp_offer(4) }, Ok(()));
        assert_eq!(drain_all_sc(&core), [2, 3, 4]);
        assert_eq!(core.size_long(), 0);
    }
}

#[test]
fn size_is_empty_when_the_consumer_wraps_before_the_producer_commits_its_tail() {
    for position in [i64::MAX - 1, -2] {
        let core = Core::bounded(3, false, false);
        set_empty_tickets(&core, position);
        // SAFETY: this test owns both roles and runs the consumer between payload and tail publication.
        let chunk = unsafe { &*core.producer.read_chunk() };
        unsafe { core.slot_at(chunk, position).publish(42) };

        assert_eq!(unsafe { core.sc_poll() }, Some(42));
        assert_eq!(core.size_long(), 0);

        core.tail.sp_publish_tail(position.wrapping_add(INCREMENT));
        assert_eq!(unsafe { core.sp_offer(43) }, Ok(()));
        assert_eq!(unsafe { core.sc_poll() }, Some(43));
    }
}

#[test]
fn a_claimed_consumer_can_drain_and_clear_batches_across_ticket_wrap() {
    for position in WRAP_STARTS {
        let core = Core::bounded(3, false, false);
        set_empty_tickets(&core, position);
        let mut items = vec![1, 2, 3, 4];
        // SAFETY: this test is the queue's only producer.
        assert_eq!(unsafe { core.sp_fill(&mut items) }, 3);
        assert_eq!(items, [4]);

        let claim = core.try_lock_consumers().expect("consumer claim");
        assert!(core.try_lock_consumers().is_none());
        let mut received = Vec::new();
        // SAFETY: the consumer claim is held throughout the drain.
        let drained =
            unsafe { core.sc_drain(&mut |item| received.push(item), &mut |item| *item == 3, 3) };
        assert_eq!(drained, 2);
        assert_eq!(received, [1, 2]);
        assert_eq!(core.size_long(), 1);
        drop(claim);

        let _claim = core.try_lock_consumers().expect("next consumer claim");
        assert_eq!(unsafe { core.sc_peek() }, Some(&3));
        assert_eq!(
            unsafe { core.sc_drain(&mut drop, &mut |_| false, u64::MAX) },
            1
        );
        assert_eq!(core.size_long(), 0);
        assert_eq!(unsafe { core.sp_fill(&mut items) }, 1);
        assert_eq!(unsafe { core.sc_poll() }, Some(4));
    }
}

#[test]
fn drain_takes_only_the_available_prefix_up_to_its_limit_across_ticket_wrap() {
    for position in WRAP_STARTS {
        for limit in [0, 1, 2, 3, 4, u64::MAX] {
            let core = Core::bounded(3, false, false);
            set_empty_tickets(&core, position);
            let mut received = Vec::new();

            // SAFETY: this test owns both queue roles and no producer runs during the drain.
            assert_eq!(unsafe { core.sp_fill(&mut vec![1, 2, 3]) }, 3);
            let moved =
                unsafe { core.sc_drain(&mut |item| received.push(item), &mut |_| false, limit) };

            let expected = limit.min(3);
            assert_eq!(moved, expected);
            assert_eq!(received, [1, 2, 3][..expected as usize]);
            assert_eq!(core.size_long(), 3 - expected);
        }
    }
}

impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {
    /// Checks a queue with a single link from the initial chunk to the current producer chunk.
    ///
    /// # Safety
    /// The test must own the consumer cursor and exclude concurrent access to it.
    pub(in crate::queues) unsafe fn assert_linked_front(&self, head: i64, state: u8) {
        let core = self.reservation_core();
        assert_eq!(core.consumer.head.sc_load_head(), head);
        // SAFETY: The test owns the cursor throughout this observation.
        let chunk = unsafe { core.consumer.read_chunk() };
        if state == LINK {
            assert_ne!(chunk, core.producer.read_chunk());
        } else {
            assert_eq!(chunk, core.producer.read_chunk());
        }
        // SAFETY: The cursor keeps its current chunk live through the slot read.
        assert_eq!(unsafe { core.slot_at(&*chunk, head) }.state(), state);
    }

    pub(in crate::queues) fn publish_after(&self, item: T, while_reserved: impl FnOnce()) {
        let core = self.reservation_core();
        // SAFETY: The handle permits concurrent producers. This call alone owns the reserved slot.
        let reservation = unsafe { core.mp_reserve::<true>(INCREMENT) };
        let Reservation::Reserved { chunk, tail, .. } = reservation else {
            panic!("expected room for the reserved item");
        };
        while_reserved();
        // SAFETY: The consumer cannot pass this reservation before its producer publishes it.
        unsafe { core.slot_at(&*chunk, tail).publish(item) };
    }
}

#[test]
fn a_claimed_drain_stops_at_an_unpublished_slot_across_ticket_wrap() {
    for position in [i64::MAX - 1, -2] {
        let core = Core::bounded(3, false, false);
        set_empty_tickets(&core, position);

        // SAFETY: all offers use the multi-producer path, and only this test owns the reservation.
        assert_eq!(unsafe { core.mp_offer(1) }, Ok(()));
        let reservation = unsafe { core.mp_reserve::<true>(INCREMENT) };
        let Reservation::Reserved { chunk, tail, .. } = reservation else {
            panic!("expected room for the second item");
        };
        assert_eq!(unsafe { core.mp_offer(3) }, Ok(()));

        let _claim = core.try_lock_consumers().expect("consumer claim");
        let mut received = Vec::new();
        // SAFETY: the claim protects both drains, and the reserved slot still belongs to its producer.
        assert_eq!(
            unsafe { core.sc_drain(&mut |item| received.push(item), &mut |_| false, 3) },
            1
        );
        assert_eq!(received, [1]);
        unsafe { core.slot_at(&*chunk, tail).publish(2) };
        assert_eq!(
            unsafe { core.sc_drain(&mut |item| received.push(item), &mut |_| false, 3) },
            2
        );
        assert_eq!(received, [1, 2, 3]);
    }
}

#[test]
fn a_transfer_refusal_at_ticket_wrap_keeps_the_item_at_the_front() {
    struct OneItem(Option<u64>);

    impl Sink<u64> for OneItem {
        fn push(&mut self, item: u64) -> Result<(), u64> {
            if self.0.is_some() {
                return Err(item);
            }
            self.0 = Some(item);
            Ok(())
        }
    }

    for position in WRAP_STARTS {
        let core = Core::bounded(3, false, false);
        set_empty_tickets(&core, position);
        let mut sink = OneItem(None);
        // SAFETY: this test is the only producer and consumer throughout both transfers.
        assert_eq!(unsafe { core.sp_fill(&mut vec![1, 2, 3]) }, 3);
        assert_eq!(unsafe { core.sc_transfer(&mut sink, &mut |_| {}, 3) }, 1);
        assert_eq!(sink.0, Some(1));
        assert_eq!(core.size_long(), 2);
        assert_eq!(unsafe { core.sc_peek() }, Some(&2));

        let mut remaining = Vec::new();
        assert_eq!(
            unsafe { core.sc_transfer(&mut remaining, &mut |_| {}, 3) },
            2
        );
        assert_eq!(remaining, [2, 3]);
        assert_eq!(core.size_long(), 0);
    }
}

#[test]
fn multi_producer_batches_keep_fifo_and_exact_capacity_across_ticket_wrap() {
    for position in WRAP_STARTS {
        let core = Core::bounded(3, false, false);
        set_empty_tickets(&core, position);

        // SAFETY: every producer call uses the multi-producer path.
        assert_eq!(unsafe { core.mp_offer(1) }, Ok(()));
        let mut items = vec![2, 3, 4];
        assert_eq!(unsafe { core.mp_fill(&mut items) }, 2);
        assert_eq!(items, [4]);
        assert_eq!(unsafe { core.mp_offer(5) }, Err(5));
        assert_eq!(core.size_long(), 3);

        let claim = core.try_lock_consumers().expect("consumer claim");
        // SAFETY: the consumer claim protects poll and peek.
        assert_eq!(unsafe { core.sc_poll() }, Some(1));
        assert_eq!(unsafe { core.sc_peek() }, Some(&2));
        assert_eq!(unsafe { core.mp_fill(&mut items) }, 1);
        assert_eq!(drain_all_sc(&core), [2, 3, 4]);
        drop(claim);
        assert_eq!(core.size_long(), 0);
    }
}

#[test]
fn a_linked_chunk_preserves_fifo_when_the_advanced_tail_wraps() {
    for position in [i64::MAX - 7, -8] {
        for multi_producer in [false, true] {
            let core = Core::new(4, 2, false, false);
            set_empty_tickets(&core, position);
            let mut items = vec![1, 2, 3, 4];

            // SAFETY: the test uses only one producer path and owns the consumer role.
            let moved = unsafe {
                if multi_producer {
                    core.mp_fill(&mut items)
                } else {
                    core.sp_fill(&mut items)
                }
            };
            assert_eq!(moved, 4);
            assert!(items.is_empty());
            assert_eq!(core.chunks_allocated(), 1);
            assert_eq!(core.size_long(), 4);
            assert_eq!(drain_all_sc(&core), [1, 2, 3, 4]);
            assert_eq!(core.pooled_chunks(), 1);
            assert_eq!(core.size_long(), 0);
        }
    }
}

#[test]
fn the_consumer_waits_at_the_first_reserved_slot_until_its_item_is_ready() {
    for prefix in [0, 3] {
        let core = Core::<u64>::new(4, 0, false, false);
        // SAFETY: the test sequences the producer calls and owns the sole consumer role.
        unsafe {
            for item in 0..prefix {
                assert_eq!(core.mp_offer(item), Ok(()));
            }
            let Reservation::Reserved { chunk, tail, count } = core.mp_reserve::<true>(INCREMENT)
            else {
                panic!("expected the first reservation");
            };
            assert_eq!(count, INCREMENT);
            assert_eq!(core.mp_offer(prefix + 1), Ok(()));
            for item in 0..prefix {
                assert_eq!(core.sc_poll(), Some(item));
            }

            let first = core.slot_at(&*chunk, tail);
            assert_eq!(
                core.slot_at(&*chunk, tail.wrapping_add(INCREMENT)).state(),
                FULL
            );
            assert_eq!(core.size_long(), 2);
            assert_eq!(core.sc_peek(), None);
            assert_eq!(core.sc_poll(), None);
            assert_eq!(first.state(), EMPTY);
            first.publish(prefix);

            assert_eq!(drain_all_sc(&core), [prefix, prefix + 1]);
        }
    }
}

#[test]
fn another_producer_can_claim_the_room_opened_by_an_epoch_renewal() {
    let core = Core::<u64>::bounded(3, false, false);
    // SAFETY: the test sequences the producer calls and owns the sole consumer role.
    unsafe {
        for item in [0, 1, 2] {
            assert_eq!(core.mp_offer(item), Ok(()));
        }
        assert_eq!(core.sc_poll(), Some(0));

        let tail = core.tail.mp_observe();
        let epoch = core.producer.epoch.mp_observe();
        assert_eq!(tail, epoch);
        let head = core.consumer.head.mp_observe();
        let (limit, renewal) =
            core.producer
                .epoch
                .mp_renew_epoch(epoch, head, core.config.window());
        assert_eq!(renewal, Ok(epoch));
        assert_eq!(limit, tail.wrapping_add(INCREMENT));

        assert_eq!(core.mp_offer(3), Ok(()));
        assert_eq!(core.tail.mp_claim::<true>(tail, INCREMENT), Err(limit));
        assert_eq!(drain_all_sc(&core), [1, 2, 3]);
    }
}

#[test]
fn growth_is_available_only_for_the_original_unbounded_core() {
    let bounded = Core::<u64>::bounded(3, true, true);
    let unbounded = Core::<u64>::new(3, 0, true, true);
    assert!(bounded.growing().is_none());
    let growing = unbounded.growing().unwrap();
    assert!(std::ptr::eq(growing.core(), &unbounded));
}

#[test]
fn a_resize_keeps_its_first_slot_when_epoch_renewal_races_its_install() {
    for refresh_first in [false, true] {
        let core = Core::<u64>::new(4, 0, false, false);
        // SAFETY: the test sequences the producer calls and owns the sole consumer role.
        unsafe {
            for item in [0, 1, 2] {
                assert_eq!(core.mp_offer(item), Ok(()));
            }
            let resize_tail = core.tail.mp_observe();
            let resize_epoch = core.producer.epoch.mp_observe();
            let old = core.producer.read_chunk();
            let resize_head = core.consumer.head.mp_observe();
            assert_eq!((resize_tail, resize_epoch, resize_head), (6, 6, 0));
            assert_eq!(resize_tail.wrapping_sub(resize_head), core.config.window());

            assert_eq!(drain_all_sc(&core), [0, 1, 2]);
            let renew_tail = core.tail.mp_observe();
            let renew_epoch = core.producer.epoch.mp_observe();
            let renew_head = core.consumer.head.mp_observe();
            assert_eq!((renew_tail, renew_epoch, renew_head), (6, 6, 6));
            assert_eq!(core.tail.mp_freeze(resize_tail), Ok(6));
            assert_eq!(core.tail.mp_observe(), 7);

            let growing = core.growing().unwrap();
            let next;
            if refresh_first {
                let (limit, refresh) = core.producer.epoch.mp_renew_epoch(
                    renew_epoch,
                    renew_head,
                    core.config.window(),
                );
                assert_eq!((limit, refresh), (12, Ok(6)));
                assert_eq!(core.producer.epoch.mp_observe(), 12);
                assert_eq!(core.tail.mp_claim::<true>(renew_tail, INCREMENT), Err(7));
                next = growing.mp_resize(old, resize_tail);
            } else {
                next = growing.mp_resize(old, resize_tail);
                let (limit, refresh) = core.producer.epoch.mp_renew_epoch(
                    renew_epoch,
                    renew_head,
                    core.config.window(),
                );
                assert_eq!((limit, refresh), (12, Err(12)));
            }
            assert_eq!(
                (core.tail.mp_observe(), core.producer.epoch.mp_observe()),
                (8, 12)
            );
            core.slot_at(&*next, resize_tail).publish(3);
            assert_eq!(drain_all_sc(&core), [3]);
        }
    }
}

#[test]
fn a_stale_resize_attempt_uses_the_published_head_before_retrying() {
    let core = Core::<u64>::new(4, 0, false, false);
    let stale_tail = core.tail.mp_observe();
    set_empty_tickets(&core, -18);

    // SAFETY: the test sequences the producer calls and owns the sole consumer role.
    unsafe {
        for item in [6, 7, 8] {
            assert_eq!(core.mp_offer(item), Ok(()));
        }
        assert_eq!(drain_all_sc(&core), [6, 7, 8]);
        for item in [0, 1, 2] {
            assert_eq!(core.mp_offer(item), Ok(()));
        }
        let tail = core.tail.mp_observe();
        let old = core.producer.read_chunk();
        let head = core.consumer.head.mp_observe();
        let window = core.config.window();
        assert_eq!((tail, head, window), (-6, -12, 6));
        assert_eq!(core.producer.epoch.mp_observe(), tail);
        assert_eq!(core.tail.mp_freeze(tail), Ok(tail));

        let growing = core.growing().unwrap();
        let next = growing.allocate_chunk::<true>();
        core.producer.write_chunk(next);
        core.producer.epoch.mp_install_epoch(tail, window);

        let sampled_epoch = core.producer.epoch.mp_observe();
        assert_eq!(sampled_epoch, stale_tail);
        let sampled_head = core.consumer.head.mp_observe();
        assert_eq!(sampled_head, head);
        assert!(stale_tail.wrapping_sub(sampled_head) as u64 >= window as u64);
        assert_eq!(core.tail.mp_freeze(stale_tail), Err(-5));

        growing.link(old, next, tail);
        core.tail.mp_finish_resize();
        let Reservation::Reserved {
            chunk,
            tail: following,
            count,
        } = core.mp_reserve::<false>(4 * INCREMENT)
        else {
            panic!("expected the remaining successor slots");
        };
        assert_eq!((chunk, following, count), (next, -4, 2 * INCREMENT));
        core.slot_at(&*chunk, following).publish(4);
        core.slot_at(&*chunk, following.wrapping_add(INCREMENT))
            .publish(5);
        core.slot_at(&*next, tail).publish(3);
        assert_eq!(drain_all_sc(&core), [0, 1, 2, 3, 4, 5]);
    }
}

#[test]
fn a_producer_with_a_retired_chunk_sample_must_retry_its_reservation() {
    let core = Core::<u64>::new(4, 1, false, false);
    // SAFETY: the test sequences the producer calls and owns the sole consumer role.
    unsafe {
        assert_eq!(core.mp_offer(0), Ok(()));
        assert_eq!(core.mp_offer(1), Ok(()));

        let tail = core.tail.mp_observe();
        let limit = core.producer.epoch.mp_observe();
        let old = core.producer.read_chunk();
        assert_eq!(limit, tail.wrapping_add(INCREMENT));

        assert_eq!(core.mp_offer(2), Ok(()));
        assert_eq!(core.mp_offer(3), Ok(()));
        assert_eq!(drain_all_sc(&core), [0, 1, 2, 3]);
        assert_eq!(core.pooled_chunks(), 1);
        assert_ne!(core.producer.read_chunk(), old);

        assert_eq!(
            core.tail.mp_claim::<true>(tail, INCREMENT),
            Err(limit.wrapping_add(INCREMENT))
        );
        assert_eq!(core.mp_offer(4), Ok(()));
        assert_eq!(core.sc_poll(), Some(4));
        assert_eq!(core.sc_poll(), None);
    }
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
    assert!(size_of::<std::sync::atomic::AtomicI64>() <= 128);
    assert!(size_of::<ConsumerState<Chunk<u64>>>() <= 128);
    assert!(size_of::<ProducerState<Chunk<u64>>>() <= 128);
    assert!(size_of::<Config>() <= 128);
    assert!(size_of::<assembly::Shared<u64>>() <= 128);
}

#[test]
fn the_queue_is_aligned_so_the_arc_header_sits_in_a_block_of_its_own() {
    assert_eq!(align_of::<Core<u64>>(), 128);
    assert_eq!(size_of::<Core<u64>>() % 128, 0);
    // `ArcInner` puts its two counters in front of the value; the value's 128-byte alignment
    // pushes it to the next block, so the counters share a line with nothing hot.
    let shared = Arc::new(Core::<u64>::new(8, 0, false, false));
    assert_eq!(Arc::as_ptr(&shared) as usize % 128, 0);
}

#[test]
fn partitions_do_not_share_a_core() {
    let a = Arc::new(Core::<u64>::new(8, 0, false, false));
    let b = Arc::new(Core::<u64>::new(8, 0, false, false));
    let (a, b) = (Arc::as_ptr(&a) as usize, Arc::as_ptr(&b) as usize);

    assert!(a.abs_diff(b) >= size_of::<Core<u64>>());
}

#[test]
fn sp_fill_moves_multi_chunk_batches_in_order_and_drops_each_item_once() {
    let drops = Rc::new(RefCell::new(Vec::new()));
    // Chunk size 4 holds 3 items per chunk (1 spare slot), so 25 items span > 8 chunks.
    let core = Core::<DropTracked>::new(4, 0, false, false);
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
    let core = Core::<DropTracked>::new(4, 0, false, false);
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
        let core = Core::<DropTracked>::bounded(5, false, false);
        let mut items: Vec<DropTracked> = (0..12).map(|id| DropTracked::new(id, &drops)).collect();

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
    let core_sp = Core::<u32>::new(4, 0, false, false);
    let core_mp = Core::<u32>::new(4, 0, false, false);
    let mut empty = Vec::<u32>::new();
    assert_eq!(unsafe { core_sp.sp_fill(&mut empty) }, 0);
    assert_eq!(unsafe { core_mp.mp_fill(&mut empty) }, 0);
    assert!(empty.is_empty());

    // Unit `()` across multiple chunks and bounded partial fill.
    let unit_unbounded = Core::<()>::new(4, 0, false, false);
    let mut units = vec![(); 17];
    assert_eq!(unsafe { unit_unbounded.sp_fill(&mut units) }, 17);
    assert!(units.is_empty());
    assert_eq!(drain_all_sc(&unit_unbounded).len(), 17);

    let unit_bounded = Core::<()>::bounded(3, false, false);
    let mut units = vec![(); 8];
    assert_eq!(unsafe { unit_bounded.mp_fill(&mut units) }, 3);
    assert_eq!(units.len(), 5);
    assert_eq!(drain_all_sc(&unit_bounded).len(), 3);

    // Drop-tracking ZST: every element dropped exactly once on partial fill.
    for use_mp in [false, true] {
        ZST_DROPS.with(|count| count.set(0));
        let core = Core::<ZstTracked>::bounded(4, false, false);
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
fn vec_prefix_drain_restores_the_suffix_when_a_batch_callback_panics() {
    let drops = Rc::new(RefCell::new(Vec::new()));
    let mut items: Vec<DropTracked> = (0..6).map(|id| DropTracked::new(id, &drops)).collect();
    let allocation = items.as_ptr();
    let capacity = items.capacity();
    let mut moved_out = Vec::new();

    let result = catch_unwind(AssertUnwindSafe(|| {
        let mut drain = VecPrefixDrain::new(&mut items);
        // SAFETY: The four-item reservation fits in the source.
        unsafe {
            drain.take_batch(4, (), |index, item, ()| {
                assert_eq!(index, item.id);
                if index == 1 {
                    panic!("simulated batch callback failure");
                }
                moved_out.push(item);
            });
        }
    }));
    let panic = result.expect_err("the batch callback should panic");
    assert_eq!(
        panic.downcast_ref::<&str>().copied(),
        Some("simulated batch callback failure")
    );

    assert_eq!(moved_out.iter().map(|t| t.id).collect::<Vec<_>>(), [0]);
    assert_eq!(items.iter().map(|t| t.id).collect::<Vec<_>>(), [2, 3, 4, 5]);
    assert_eq!(items.as_ptr(), allocation);
    assert_eq!(items.capacity(), capacity);
    assert_eq!(*drops.borrow(), [1]);

    drop(moved_out);
    assert_eq!(*drops.borrow(), [1, 0]);
    drop(items);
    assert_eq!(*drops.borrow(), [1, 0, 2, 3, 4, 5]);
}

#[test]
fn the_consumer_can_take_a_full_slot_before_tail_advances() {
    let core = Core::<u64>::bounded(1, true, true);
    let tail = core.tail.sp_load_tail();
    let chunk = core.producer.read_chunk();
    // SAFETY: The producer is suspended after publishing the first payload in its only slot.
    unsafe { core.slot_at(&*chunk, tail).publish(41) };

    assert_eq!(core.tail.sp_load_tail(), tail);
    // SAFETY: Only this consumer is active and the first slot is fully published.
    assert_eq!(unsafe { core.sc_poll() }, Some(41));
    core.tail.sp_publish_tail(sp_next_ticket(tail));
    // SAFETY: Only this consumer is active and the next slot is empty.
    assert_eq!(unsafe { core.sc_poll() }, None);
}
