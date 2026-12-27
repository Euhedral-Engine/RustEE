use super::*;
use crate::queues::vec_prefix::VecPrefixDrain;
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
