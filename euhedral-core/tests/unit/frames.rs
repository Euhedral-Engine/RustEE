use super::header::CompactOrigin;
use super::*;
use crate::flow_control::RoutingPolicy;
use crate::generics::AbstractExecutor;
use crate::impls::DefaultExecutor;
use euhedral_hardware_utils::topology::CpuInfo;
use euhedral_hashing::hasher_api::mix;
use std::error::Error;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

struct TestFrame {
    executed: bool,
}

impl TestFrame {
    fn new(id_hash: u64) -> TypedFrame<Self> {
        Self::with_kill_switch(id_hash, None)
    }

    fn with_kill_switch(id_hash: u64, kill_switch: Option<Arc<AtomicBool>>) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::with_kill_switch(id_hash, kill_switch),
            Self { executed: false },
        )
    }
}

impl Frame for TestFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.executed = true;
        Ok(())
    }
}

#[derive(Debug)]
struct DefaultFrame;

impl Frame for DefaultFrame {}

#[test]
fn a_new_header_is_ordered_alive_and_unplaced() {
    let frame = TestFrame::new(0x1234_5678);
    let header = frame.header();
    assert_eq!(header.id_hash(), 0x1234_5678);
    assert_eq!(header.routing_hash(), 0x1234_5678);
    assert!(header.is_ordered());
    assert!(frame.is_alive());
    assert_eq!(header.routing_policy(), RoutingPolicy::Anywhere);
    assert_eq!(header.origin(), None);
    assert!(header.kill_switch().is_none());
}

#[test]
fn a_header_with_a_kill_switch_dies_with_it() {
    let kill_switch = Arc::new(AtomicBool::new(false));
    let frame = TestFrame::with_kill_switch(0xab_cdef, Some(kill_switch.clone()));
    assert!(frame.header().is_ordered());
    assert!(frame.is_alive());
    assert!(Arc::ptr_eq(
        frame.header().kill_switch().unwrap(),
        &kill_switch
    ));

    kill_switch.store(true, Ordering::Release);
    assert!(!frame.is_alive());
}

#[test]
fn randomize_hash_mixes_the_seed_into_the_id_hash() {
    let mut frame = TestFrame::new(0x1000);
    frame.header_mut().randomize_hash(0x42);
    assert_eq!(frame.header().routing_hash(), 0x1000 ^ mix(0x42));
    assert!(!frame.header().is_ordered());

    let mut again = TestFrame::new(0x1000);
    again.header_mut().randomize_hash(0x42);
    assert_eq!(again.header().routing_hash(), frame.header().routing_hash());
}

#[test]
fn randomize_hash_with_seed_zero_still_unorders_the_frame() {
    assert_eq!(mix(0), 0, "the plain mix maps zero to itself");
    let mut frame = TestFrame::new(0x1000);
    frame.header_mut().randomize_hash(0);
    assert!(!frame.header().is_ordered());
}

#[test]
fn reset_hash_restores_the_id_hash() {
    let mut frame = TestFrame::new(0x2000);
    frame.header_mut().randomize_hash(99);
    assert!(!frame.header().is_ordered());

    frame.header_mut().reset_hash();
    assert_eq!(frame.header().routing_hash(), 0x2000);
    assert!(frame.header().is_ordered());
}

#[test]
fn routing_policy_is_configurable() {
    let mut frame = TestFrame::new(0x4000);
    for policy in [
        RoutingPolicy::SocketLocal,
        RoutingPolicy::CacheLocal,
        RoutingPolicy::Anywhere,
    ] {
        frame.header_mut().set_routing_policy(policy);
        assert_eq!(frame.header().routing_policy(), policy);
    }
}

#[test]
fn a_lent_kill_switch_survives_placement_and_goes_back_after_it_and_an_own_switch_is_never_lent_over()
 {
    let lent = Arc::new(AtomicBool::new(false));
    let mut frame = TestFrame::new(0x5001);
    assert!(frame.header_mut().lend_kill_switch(lent.clone()));
    let cpu = CpuInfo {
        cpu: 1,
        core: 0,
        socket: 0,
    };
    let mark = PlacementMark {
        owner_policy: RoutingPolicy::Anywhere,
        owner_cpu: 1,
        policy_marked: true,
        origin_marked: true,
    };
    frame
        .header_mut()
        .place(mark, cpu, RoutingPolicy::CacheLocal);
    frame.header_mut().unplace(|_| None);
    frame
        .header_mut()
        .set_routing_policy(RoutingPolicy::Anywhere);
    frame.header_mut().set_origin(None);
    frame.header_mut().return_kill_switch();
    assert!(frame.header().kill_switch().is_none());

    let own = Arc::new(AtomicBool::new(false));
    let mut owned = TestFrame::with_kill_switch(0x5002, Some(own.clone()));
    assert!(!owned.header_mut().lend_kill_switch(lent));
    owned.header_mut().return_kill_switch();
    assert!(Arc::ptr_eq(owned.header().kill_switch().unwrap(), &own));
}

#[test]
fn origin_is_settable_and_clearable() {
    let mut frame = TestFrame::new(0x5000);
    let cpu = CpuInfo {
        cpu: 1,
        core: 0,
        socket: 0,
    };
    frame.header_mut().set_origin(Some(cpu));
    assert_eq!(frame.header().origin(), Some(cpu));
    frame.header_mut().set_origin(None);
    assert_eq!(frame.header().origin(), None);
}

#[test]
fn a_lent_switch_is_replaced_by_the_next_lender_and_killing_a_lent_frame_leaves_the_lender_alone() {
    let first = Arc::new(AtomicBool::new(false));
    let second = Arc::new(AtomicBool::new(false));
    let mut frame = TestFrame::new(0x5003);
    assert!(frame.header_mut().lend_kill_switch(first.clone()));
    assert!(frame.header_mut().lend_kill_switch(second.clone()));
    assert!(Arc::ptr_eq(frame.header().kill_switch().unwrap(), &second));
    first.store(true, Ordering::Release);
    assert!(frame.is_alive(), "the earlier lender no longer reaches it");
    frame.kill();
    assert!(!frame.is_alive());
    assert!(!second.load(Ordering::Acquire), "the lender is untouched");
    assert!(
        !frame.header_mut().lend_kill_switch(second),
        "a killed frame keeps its own switch"
    );
}

#[test]
fn kill_without_a_kill_switch_does_nothing() {
    let mut frame = TestFrame::new(0x6000);
    frame.kill();
    assert!(frame.is_alive());
}

#[test]
fn kill_sets_the_shared_switch() {
    let kill_switch = Arc::new(AtomicBool::new(false));
    let mut frame = TestFrame::with_kill_switch(0x7000, Some(kill_switch.clone()));
    let sibling = TestFrame::with_kill_switch(0x7001, Some(kill_switch.clone()));

    frame.kill();
    assert!(kill_switch.load(Ordering::Acquire));
    assert!(!frame.is_alive());
    assert!(!sibling.is_alive());
}

#[test]
fn execute_runs_the_override_or_the_no_op_default() {
    let mut frame = TestFrame::new(0x8000);
    assert!(!frame.executed);
    DefaultExecutor::execute_typed(&mut frame).unwrap();
    assert!(frame.executed);

    let mut default = TypedFrame::new(FrameHeader::new(0x8001), DefaultFrame);
    assert!(DefaultExecutor::execute_typed(&mut default).is_ok());
}

#[test]
fn finalizers_without_a_pool_drop_the_frame() {
    DefaultExecutor::finish_typed(TestFrame::new(0x9000));
    DefaultExecutor::fail_typed(TestFrame::new(0x9001), FrameError::Cancelled);
    DefaultExecutor::recycle_typed(TestFrame::new(0x9002));
}

#[test]
fn frames_are_usable_as_frame_boxes() {
    let mut frames: Vec<FrameBox> = vec![
        TestFrame::new(1).into_box(),
        FrameBox::new(FrameHeader::new(2), DefaultFrame),
        DummyFrame::boxed(),
    ];
    for frame in &mut frames {
        DefaultExecutor::new().execute(frame).unwrap();
    }
    let ids: Vec<u64> = frames.iter().map(|f| f.header().id_hash()).collect();
    assert_eq!(ids, [1, 2, 0]);
    for frame in frames {
        DefaultExecutor::finish_box(frame);
    }
}

#[test]
fn a_frame_downcasts_back_to_its_type() {
    let frame: FrameBox = TestFrame::new(0xa000).into_box();
    assert!(frame.is::<TestFrame>());
    assert!(!frame.is::<DefaultFrame>());
    let frame = frame.downcast::<TestFrame>().ok().unwrap();
    assert_eq!(frame.header().id_hash(), 0xa000);
}

#[test]
fn the_dummy_frame_is_inert() {
    let mut dummy = DummyFrame::new();
    assert_eq!(dummy.header().id_hash(), 0);
    assert!(dummy.header().is_ordered());
    assert!(dummy.is_alive());
    assert!(DefaultExecutor::execute_typed(&mut dummy).is_ok());
}

#[test]
fn frame_errors_describe_themselves() {
    let cancelled = FrameError::Cancelled;
    assert!(cancelled.is_cancelled());
    assert_eq!(cancelled.to_string(), "frame cancelled");
    assert!(cancelled.source().is_none());

    let failed = FrameError::failed("stage blew up");
    assert!(!failed.is_cancelled());
    assert_eq!(failed.to_string(), "frame failed: stage blew up");
    assert_eq!(failed.source().unwrap().to_string(), "stage blew up");
}

#[test]
fn frame_box_and_typed_frame_are_pointer_sized_with_niche() {
    assert_eq!(size_of::<FrameBox>(), size_of::<usize>());
    assert_eq!(size_of::<Option<FrameBox>>(), size_of::<usize>());
    assert_eq!(size_of::<TypedFrame<TestFrame>>(), size_of::<usize>());
    assert_eq!(
        size_of::<Option<TypedFrame<TestFrame>>>(),
        size_of::<usize>()
    );
}

#[test]
fn frame_box_header_access_and_kill_switch_work_without_vtable() {
    let switch = Arc::new(AtomicBool::new(false));
    let mut frame = FrameBox::new(
        FrameHeader::with_kill_switch(42, Some(switch.clone())),
        TestFrame { executed: false },
    );
    assert_eq!(frame.header().id_hash(), 42);
    assert!(frame.header().is_ordered());
    frame.header_mut().randomize_hash(99);
    assert!(!frame.header().is_ordered());
    assert!(frame.is_alive());
    frame.kill();
    assert!(switch.load(Ordering::Acquire));
    assert!(!frame.is_alive());
}

#[test]
fn frame_box_execute_allows_disjoint_header_and_body_mutation() {
    struct HeaderMutator {
        runs: u32,
    }

    impl Frame for HeaderMutator {
        fn execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError> {
            self.runs += 1;
            header.randomize_hash(u64::from(self.runs));
            Ok(())
        }
    }

    let mut frame = FrameBox::new(FrameHeader::new(11), HeaderMutator { runs: 0 });
    assert!(frame.header().is_ordered());
    DefaultExecutor::new().execute(&mut frame).unwrap();
    assert!(!frame.header().is_ordered());
    assert_eq!(frame.downcast_ref::<HeaderMutator>().unwrap().runs, 1);
}

#[test]
fn frame_box_downcast_ref_mut_and_owned_match_and_mismatch() {
    let mut frame = FrameBox::new(FrameHeader::new(7), TestFrame { executed: false });
    assert!(frame.is::<TestFrame>());
    assert!(!frame.is::<DefaultFrame>());
    assert!(frame.downcast_ref::<DefaultFrame>().is_none());
    assert!(frame.downcast_mut::<DefaultFrame>().is_none());

    frame.downcast_mut::<TestFrame>().unwrap().executed = true;
    assert!(frame.downcast_ref::<TestFrame>().unwrap().executed);

    let frame = frame
        .downcast::<DefaultFrame>()
        .expect_err("wrong type hands FrameBox back");
    let typed = frame
        .downcast::<TestFrame>()
        .expect("matching type recovers TypedFrame");
    assert!(typed.executed);
    assert_eq!(typed.header().id_hash(), 7);
    let (header, body) = typed.into_inner();
    assert_eq!(header.id_hash(), 7);
    assert!(body.executed);
}

#[test]
fn frame_box_recycle_reuses_same_allocation_across_rounds() {
    use std::sync::Mutex;

    struct Pooled {
        value: u64,
        pool: Arc<Mutex<Vec<TypedFrame<Pooled>>>>,
    }

    impl Frame for Pooled {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.value += 1;
            Ok(())
        }

        fn recycle(frame: TypedFrame<Self>) {
            let pool = frame.pool.clone();
            pool.lock().unwrap().push(frame);
        }
    }

    let pool = Arc::new(Mutex::new(Vec::new()));
    let typed = TypedFrame::new(
        FrameHeader::new(5),
        Pooled {
            value: 0,
            pool: pool.clone(),
        },
    );
    let original_addr = &*typed as *const Pooled as usize;

    DefaultExecutor::new().run(typed.into_box());

    let mut recycled = pool.lock().unwrap().pop().expect("frame returned to pool");
    assert_eq!(&*recycled as *const Pooled as usize, original_addr);
    assert_eq!(recycled.value, 1);
    recycled
        .header_mut()
        .set_routing_policy(RoutingPolicy::CacheLocal);
    let mut boxed = recycled.into_box();
    assert_eq!(boxed.header().routing_policy(), RoutingPolicy::CacheLocal);
    DefaultExecutor::new().execute(&mut boxed).unwrap();
    DefaultExecutor::fail_box(boxed, FrameError::failed("boom"));

    let recycled_again = pool.lock().unwrap().pop().expect("returned after error");
    assert_eq!(&*recycled_again as *const Pooled as usize, original_addr);
    assert_eq!(recycled_again.value, 2);
}

#[test]
fn frame_box_drops_cleanly_on_execute_or_finalizer_panic() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::sync::atomic::AtomicUsize;

    struct DropTrack {
        drops: Arc<AtomicUsize>,
        panic_execute: bool,
        panic_finally: bool,
    }

    impl Drop for DropTrack {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::AcqRel);
        }
    }

    impl Frame for DropTrack {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            if self.panic_execute {
                panic!("execute boom");
            }
            Ok(())
        }

        fn do_finally(frame: TypedFrame<Self>) {
            if frame.panic_finally {
                panic!("finally boom");
            }
        }
    }

    let drops = Arc::new(AtomicUsize::new(0));
    let mut frame = FrameBox::new(
        FrameHeader::new(1),
        DropTrack {
            drops: drops.clone(),
            panic_execute: true,
            panic_finally: false,
        },
    );
    assert!(
        catch_unwind(AssertUnwindSafe(
            || DefaultExecutor::new().execute(&mut frame)
        ))
        .is_err()
    );
    drop(frame);
    assert_eq!(drops.load(Ordering::Acquire), 1);

    let frame = FrameBox::new(
        FrameHeader::new(2),
        DropTrack {
            drops: drops.clone(),
            panic_execute: false,
            panic_finally: true,
        },
    );
    assert!(catch_unwind(AssertUnwindSafe(|| DefaultExecutor::finish_box(frame))).is_err());
    assert_eq!(drops.load(Ordering::Acquire), 2);
}

#[test]
fn frame_box_and_typed_frame_are_send_across_threads() {
    let typed = TestFrame::new(99);
    let boxed = std::thread::scope(|scope| {
        scope
            .spawn(move || {
                let mut boxed = typed.into_box();
                DefaultExecutor::new().execute(&mut boxed).unwrap();
                boxed
            })
            .join()
            .unwrap()
    });
    assert_eq!(boxed.header().id_hash(), 99);
    assert!(boxed.downcast_ref::<TestFrame>().unwrap().executed);
}

#[test]
fn frame_box_handles_over_aligned_body_layout_and_drop() {
    use std::sync::atomic::AtomicUsize;

    #[repr(align(64))]
    struct Aligned64 {
        value: u64,
        drops: Arc<AtomicUsize>,
    }

    impl Frame for Aligned64 {
        fn execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError> {
            assert_eq!((self as *const Self as usize) % 64, 0);
            self.value += 1;
            header.randomize_hash(self.value);
            Ok(())
        }
    }

    impl Drop for Aligned64 {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Release);
        }
    }

    let drops = Arc::new(AtomicUsize::new(0));
    let mut frame = FrameBox::new(
        FrameHeader::new(42),
        Aligned64 {
            value: 10,
            drops: drops.clone(),
        },
    );
    assert_eq!(frame.header().id_hash(), 42);
    assert!(frame.header().is_ordered());
    frame.header_mut().randomize_hash(7);
    assert!(!frame.header().is_ordered());
    frame.header_mut().reset_hash();
    assert!(frame.header().is_ordered());
    DefaultExecutor::new().execute(&mut frame).unwrap();
    assert!(!frame.header().is_ordered());
    assert_eq!(
        (frame.downcast_ref::<Aligned64>().unwrap() as *const Aligned64 as usize) % 64,
        0
    );

    let typed = frame
        .downcast::<Aligned64>()
        .expect("matching over-aligned type recovers TypedFrame");
    assert_eq!(typed.value, 11);
    let (header, body) = typed.into_inner();
    assert_eq!(header.id_hash(), 42);
    assert!(!header.is_ordered());
    assert_eq!(body.value, 11);
    drop(body);
    assert_eq!(drops.load(Ordering::Acquire), 1);

    // Also exercise dropping an over-aligned body directly through FrameBox::drop.
    let dropped_direct = FrameBox::new(
        FrameHeader::new(43),
        Aligned64 {
            value: 20,
            drops: drops.clone(),
        },
    );
    drop(dropped_direct);
    assert_eq!(drops.load(Ordering::Acquire), 2);
}

#[test]
fn layout_and_size_invariants_hold() {
    assert_eq!(size_of::<Failure>(), 8);
    assert_eq!(size_of::<Option<Failure>>(), 8);
    assert_eq!(size_of::<FrameError>(), 8);
    assert_eq!(size_of::<RawExecResult>(), 8);
    assert!(size_of::<FrameHeader>() <= 32);
    assert_eq!(offset_of!(FrameHead, vtable), 32);
    assert_eq!(size_of::<FrameHead>(), 40);
}

#[test]
fn raw_exec_result_round_trips_ok_cancelled_failed_and_drops_without_leak() {
    use std::sync::atomic::AtomicUsize;

    #[derive(Debug)]
    struct DropError(Arc<AtomicUsize>);

    impl fmt::Display for DropError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("drop error")
        }
    }

    impl Error for DropError {}

    impl Drop for DropError {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Release);
        }
    }

    assert!(RawExecResult::from_result(Ok(())).into_result().is_ok());

    let cancelled = RawExecResult::from_result(Err(FrameError::Cancelled)).into_result();
    assert!(matches!(cancelled, Err(FrameError::Cancelled)));

    let drops = Arc::new(AtomicUsize::new(0));
    let failed =
        RawExecResult::from_result(Err(FrameError::failed(DropError(drops.clone())))).into_result();
    match failed {
        Err(FrameError::Failed(failure)) => {
            assert_eq!(failure.to_string(), "drop error");
            assert_eq!(drops.load(Ordering::Acquire), 0);
            drop(failure);
            assert_eq!(drops.load(Ordering::Acquire), 1);
        }
        other => panic!("expected Failed, got {other:?}"),
    }

    // Dropping RawExecResult without calling into_result must free the Failure allocation.
    let unconsumed = RawExecResult::from_result(Err(FrameError::failed(DropError(drops.clone()))));
    assert_eq!(drops.load(Ordering::Acquire), 1);
    drop(unconsumed);
    assert_eq!(drops.load(Ordering::Acquire), 2);
}

#[test]
fn compact_origin_round_trips_none_and_some() {
    assert_eq!(CompactOrigin::from_option(None).to_option(), None);

    for info in [
        CpuInfo {
            cpu: 0,
            core: 0,
            socket: 0,
        },
        CpuInfo {
            cpu: 17,
            core: 8,
            socket: 1,
        },
        CpuInfo {
            cpu: (PlacementMark::NO_CPU - 1) as usize,
            core: u16::MAX as usize,
            socket: u8::MAX as usize,
        },
    ] {
        assert_eq!(
            CompactOrigin::from_option(Some(info)).to_option(),
            Some(info)
        );
    }
}

#[test]
fn pointer_queues_carry_frame_box_and_typed_frame_with_8_byte_slots() {
    use euhedral_data_structures::queues::{
        PartitionedPointerMpscQueue, PointerMpscQueue, PointerSlot,
    };
    use std::sync::atomic::AtomicUsize;

    assert_eq!(size_of::<PointerSlot<FrameBox>>(), 8);
    assert_eq!(size_of::<PointerSlot<TypedFrame<DummyFrame>>>(), 8);

    struct Tracked {
        drops: Arc<AtomicUsize>,
    }

    impl Drop for Tracked {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::AcqRel);
        }
    }

    impl Frame for Tracked {}

    let drops = Arc::new(AtomicUsize::new(0));
    let (queue, producer, mut consumer) =
        PointerMpscQueue::<TypedFrame<Tracked>>::with_pool_and_handles(4, 2);

    for id in 0..10_u64 {
        let frame = TypedFrame::new(
            FrameHeader::new(id),
            Tracked {
                drops: drops.clone(),
            },
        );
        assert!(producer.offer(frame).is_ok());
    }
    assert_eq!(consumer.peek().unwrap().header().id_hash(), 0);
    for expected in 0..7_u64 {
        let frame = consumer.poll().expect("typed frame");
        assert_eq!(frame.header().id_hash(), expected);
        drop(frame);
    }
    assert_eq!(drops.load(Ordering::Acquire), 7);
    // Drop with 3 TypedFrames remaining in the queue.
    drop(consumer);
    drop(producer);
    drop(queue);
    assert_eq!(drops.load(Ordering::Acquire), 10);

    // PartitionedPointerMpscQueue with FrameBox across multiple partitions and chunks.
    let (_, pprod, mut pcons) =
        PartitionedPointerMpscQueue::<FrameBox>::with_pool_and_handles(2, 4, 1);
    for id in 0..12_u64 {
        let frame = FrameBox::new(
            FrameHeader::new(id),
            Tracked {
                drops: drops.clone(),
            },
        );
        assert!(pprod.offer_to((id as usize) % 2, frame).is_ok());
    }
    assert_eq!(pcons.peek_partition(0).unwrap().header().id_hash(), 0);
    assert_eq!(pcons.peek_partition(1).unwrap().header().id_hash(), 1);
    let mut drained = Vec::new();
    pcons.drain_all(|frame| drained.push(frame.header().id_hash()));
    drained.sort_unstable();
    assert_eq!(drained, (0..12).collect::<Vec<_>>());
    assert_eq!(drops.load(Ordering::Acquire), 22);
}
