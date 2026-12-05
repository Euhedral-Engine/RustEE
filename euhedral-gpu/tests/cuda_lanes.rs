//! Shared lanes under an ordered work pool on the CUDA backend, on a real device. Every test skips, passing, when no
//! driver or device is present.
#![cfg(feature = "cuda")]
#![allow(
    clippy::disallowed_methods,
    reason = "the test thread is not a lattice worker: it pumps the pool and sleeps between rounds"
)]

mod common;

use std::sync::Arc;
use std::time::Duration;

use common::cuda_support::{Pinned, device_word, gpu, module, wait_until};
use common::{HostWord, Item, Plan, Work, lock, pump, work_pool};
use euhedral_gpu::cuda::{CudaModule, CudaStream};
use euhedral_gpu::{Args, Gpu, Module, Stream, StreamOptions, StreamPriority, open_shared_lanes};
use euhedral_graph::testing::{FakeTimeline, StepClock};
use euhedral_graph::{ControlError, LaneControl, LaneId};

type CudaLane = <CudaStream as Stream>::Lane;

/// A chain of `steps` fold items: even steps spin for about a millisecond, then every step sets `x = 0.5 * x + c`, an
/// order-sensitive fold of a float word; the host word receives its bits. A step that ran before its predecessor
/// finished (a lane that did not wait for the marker) would read the word too early.
fn fold_plan(
    module: &CudaModule,
    lanes: &Arc<euhedral_graph::LanePool<CudaLane>>,
    work: &Arc<Work<CudaLane>>,
    word: u64,
    host: HostWord,
    steps: u32,
    route: impl Fn(u32) -> usize + Send + Sync + 'static,
) -> (Arc<Plan<CudaLane>>, f32) {
    let spin = module.kernel("spin").unwrap();
    let axpb = module.kernel("axpb").unwrap();
    let c = |step: u32| ((step % 7) + 1) as f32;
    let expected = (0..steps).fold(0.0f32, |x, step| 0.5 * x + c(step));
    let plan = Plan::new(
        lanes,
        work,
        steps,
        route,
        move |step| {
            let fold = (
                axpb.clone(),
                Args::new()
                    .device(word)
                    .device(word)
                    .arg(0.5f32)
                    .arg(c(step))
                    .arg(1u32),
            );
            if step % 2 == 0 {
                vec![(spin.clone(), Args::new().arg(2_000_000u64)), fold]
            } else {
                vec![fold]
            }
        },
        word,
        host,
    );
    (Arc::new(plan), expected)
}

#[test]
fn lanes_on_the_device_run_a_chain_and_retire_it() {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("k0", StreamOptions::default()),
            ("k1", StreamOptions::default()),
            ("k2", StreamOptions::default()),
            (
                "kv",
                StreamOptions {
                    priority: StreamPriority::High,
                    ..StreamOptions::default()
                },
            ),
        ],
    )
    .unwrap();
    let work = work_pool::<CudaLane>(4, || {});
    // 300 items alternate between the first three lanes and the high-priority lane, then one copies the word out and
    // retires.
    let steps = 300;
    let (plan, expected) = fold_plan(
        &module,
        &lanes.pool,
        &work,
        block.addr,
        pinned.word(),
        steps,
        |step| {
            if step % 2 == 0 {
                usize::try_from(step / 2 % 3).unwrap()
            } else {
                3
            }
        },
    );
    let offered = work.offer(0, work.take_frame(Item::first(&plan)));
    assert!(offered.is_ok(), "the pool refused the item");
    assert!(
        wait_until(Duration::from_secs(10), || {
            pump(&work);
            !plan.probe.received().is_empty()
        }),
        "the chain did not finish in time: {} items ran",
        plan.probe.ran().len()
    );
    assert_eq!(plan.probe.received().len(), 1);
    let got = f32::from_bits(u32::try_from(plan.probe.received()[0]).unwrap());
    assert_eq!(got, expected, "the fold ran out of order");
    assert!(lock(&plan.probe.failed).is_empty());
    assert_eq!(lock(&plan.probe.retired).len(), 1);
    assert_eq!(plan.probe.ran().len(), steps as usize + 1);
    drop((work, plan, lanes));
    // SAFETY: the lanes are gone (their streams waited for their work); nothing uses the block.
    unsafe { euhedral_memory::Backend::free(&mem, block) };
    drop(pinned);
}

/// The dead flag is the device's: a declaration on lanes of one `CudaGpu` reaches the lanes of another over the same
/// `Device` object.
#[test]
fn two_gpus_over_one_device_share_its_dead_flag() {
    let Some(first) = gpu() else { return };
    let second = euhedral_gpu::cuda::CudaGpu::from_device(first.device().clone()).unwrap();
    let options = [("a", StreamOptions::default())];
    let on_first = open_shared_lanes(&first, &options).unwrap();
    let on_second = open_shared_lanes(&second, &options).unwrap();
    assert!(!on_first.pool.is_dead() && !on_second.pool.is_dead());
    on_first.pool.declare_dead();
    assert!(
        on_second.pool.is_dead(),
        "the second GPU's lanes see the declaration"
    );
}

#[test]
fn the_high_priority_lane_has_the_devices_greatest_priority() {
    let Some(gpu) = gpu() else { return };
    let options = [
        StreamOptions {
            priority: StreamPriority::High,
            ..StreamOptions::default()
        },
        StreamOptions::default(),
    ];
    let s = gpu
        .open_lanes_at(LaneId(0), &["high", "normal"], &options)
        .unwrap();
    let range = gpu.device().driver.symbol(c"cuCtxGetStreamPriorityRange");
    assert!(!range.is_null());
    // SAFETY: the driver exports cuCtxGetStreamPriorityRange(int *least, int *greatest) -> CUresult.
    let range: unsafe extern "C" fn(*mut i32, *mut i32) -> i32 =
        unsafe { std::mem::transmute(range) };
    let (mut least, mut greatest) = (0, 0);
    {
        let _c = gpu.device().enter().unwrap();
        // SAFETY: out pointers; the context is current.
        assert_eq!(unsafe { range(&mut least, &mut greatest) }, 0);
    }
    assert_eq!(s[0].priority().unwrap(), greatest);
    assert_eq!(s[1].priority().unwrap(), 0);
    assert!(greatest <= 0 && least >= 0);
}

#[test]
fn a_foreign_marker_is_bridged_by_the_item_not_awaited_by_the_lane() {
    let Some(gpu) = gpu() else { return };
    let Some(module) = module(&gpu) else { return };
    let (mem, block) = device_word(&gpu);
    let pinned = Pinned::new(&gpu);
    let lanes = open_shared_lanes(
        &gpu,
        &[
            ("a", StreamOptions::default()),
            ("b", StreamOptions::default()),
        ],
    )
    .unwrap();
    let work = work_pool::<CudaLane>(2, || {});
    // A lane of another backend: its marker completes when the test steps the clock.
    let clock = StepClock::new();
    let (foreign, devices) = FakeTimeline::pool_stepped(&["foreign"], &clock);
    let marker = devices[0].submit(Duration::from_millis(5), &[]);
    // Awaiting it on the device is refused, not an index out of range.
    assert!(matches!(
        lanes.pool.lane(LaneId(0)).unwrap().await_marker(marker),
        Err(ControlError::Invalid(_))
    ));
    let (plan, expected) = fold_plan(
        &module,
        &lanes.pool,
        &work,
        block.addr,
        pinned.word(),
        1,
        |step| step as usize,
    );
    let offered = work.offer(
        0,
        work.take_frame(Item::behind_foreign(&plan, &foreign, marker)),
    );
    assert!(offered.is_ok(), "the pool refused the item");
    pump(&work);
    assert!(
        plan.probe.ran().is_empty(),
        "the foreign marker is not reached"
    );
    clock.advance_by(Duration::from_millis(5));
    assert!(wait_until(Duration::from_secs(10), || {
        pump(&work);
        !plan.probe.received().is_empty()
    }));
    assert_eq!(*lock(&plan.probe.bridged), vec![(0, marker)]);
    assert!(lock(&plan.probe.failed).is_empty());
    assert_eq!(
        f32::from_bits(u32::try_from(plan.probe.received()[0]).unwrap()),
        expected
    );
    drop((work, plan, lanes));
    // SAFETY: the lanes are gone; nothing uses the block.
    unsafe { euhedral_memory::Backend::free(&mem, block) };
    drop(pinned);
}
