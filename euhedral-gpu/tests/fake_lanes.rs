//! A device's shared lanes under an ordered work pool, on the fake backend: chains across lanes, retirement, a foreign
//! marker, the priority, a faulted device and one declaration reaching every waiter. No GPU, no wall clock.
#![cfg(feature = "fake")]
#![allow(
    clippy::disallowed_types,
    reason = "the switch of a test's health check is one atomic flag"
)]

mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use common::{HostWord, Item, Plan, Retirement, health_check, lock, pump, work_pool};
use euhedral_gpu::fake::{FAKE_GREATEST_PRIORITY, FakeGpu, FakeModule, FakeOp};
use euhedral_gpu::{
    Args, CompileOptions, Gpu, GpuError, Module, SharedLanes, Stream, StreamOptions,
    StreamPriority, open_shared_lanes,
};
use euhedral_graph::testing::{FakeTimeline, StepClock};
use euhedral_graph::{ControlError, LaneControl, LaneId, LanePool, Timeline};

type FakeLane = <<FakeGpu as Gpu>::Stream as Stream>::Lane;

fn gpu() -> Arc<FakeGpu> {
    let gpu = FakeGpu::new();
    // word = word * 31 + c: an order-sensitive fold.
    gpu.define("fold", |mem, _launch, args| {
        let at = args.read::<u64>(0).unwrap();
        let c = args.read::<u32>(1).unwrap();
        let word = mem.bytes_mut(at, 4)?;
        let v = u32::from_le_bytes(word.try_into().unwrap())
            .wrapping_mul(31)
            .wrapping_add(c);
        word.copy_from_slice(&v.to_le_bytes());
        Ok(())
    });
    gpu.define("illegal", |_, _, _| {
        Err(euhedral_gpu::fake::FakeFault::IllegalAddress)
    });
    gpu
}

fn open(gpu: &Arc<FakeGpu>, names: &[&str]) -> SharedLanes<FakeLane> {
    let lanes: Vec<(&str, StreamOptions)> = names
        .iter()
        .map(|name| (*name, StreamOptions::default()))
        .collect();
    open_shared_lanes(gpu, &lanes).unwrap()
}

/// `steps` fold items on the lanes `route` names, and the value the word ends with.
fn fold_plan(
    gpu: &Arc<FakeGpu>,
    lanes: &SharedLanes<FakeLane>,
    work: &Arc<common::Work<FakeLane>>,
    steps: u32,
    route: impl Fn(u32) -> usize + Send + Sync + 'static,
) -> (Plan<FakeLane>, u32) {
    let module =
        FakeModule::from_source(gpu, "// fake source", &CompileOptions::default()).unwrap();
    let kernel = module.kernel("fold").unwrap();
    let word = gpu.alloc(4);
    let expected = (0..steps).fold(0u32, |v, i| v.wrapping_mul(31).wrapping_add(i + 1));
    let plan = Plan::new(
        &lanes.pool,
        work,
        steps,
        route,
        move |step| vec![(kernel.clone(), Args::new().device(word).arg(step + 1))],
        word,
        HostWord::leaked(),
    );
    (plan, expected)
}

/// Offers `item` to the partition of lane `lane`.
fn offer(work: &common::Work<FakeLane>, lane: usize, item: Item<FakeLane>) {
    if work.offer(lane, work.take_frame(item)).is_err() {
        panic!("the pool refused the item");
    }
}

#[test]
fn a_chain_of_kernel_items_across_lanes_runs_in_order() {
    let gpu = gpu();
    // Lanes 0, 1, 2 take the even steps in turn; lane 3 takes the odd steps.
    let lanes = open(&gpu, &["a", "b", "c", "x"]);
    let work = work_pool::<FakeLane>(4, || {});
    let steps = if cfg!(miri) { 8 } else { 40 };
    let (plan, expected) = fold_plan(&gpu, &lanes, &work, steps, |step| {
        if step % 2 == 0 {
            usize::try_from(step / 2 % 3).unwrap()
        } else {
            3
        }
    });
    let plan = Arc::new(plan);
    offer(&work, 0, Item::first(&plan));
    // The device does not run until the whole chain is submitted, so no marker has completed when its successor orders
    // itself behind it (an await on a completed marker is elided, as the driver's would be).
    for round in 0..1000 {
        pump(&work);
        if plan.probe.ran().len() == steps as usize + 1 {
            break;
        }
        assert!(round < 999, "the chain did not finish");
    }
    gpu.run_until_idle();
    pump(&work);
    assert_eq!(plan.probe.received(), vec![u64::from(expected)]);
    assert_eq!(plan.host_word.load(), expected);
    assert!(lock(&plan.probe.failed).is_empty());
    assert!(
        lock(&plan.probe.retired)
            .iter()
            .all(|(_, _, outcome)| *outcome == Retirement::Ok)
    );
    // Odd steps ran on lane x (3); even steps on the first three lanes.
    let log = gpu.log();
    let launches: Vec<(usize, u16)> = log
        .iter()
        .enumerate()
        .filter_map(|(at, op)| match op {
            FakeOp::Launch { lane, .. } => Some((at, *lane)),
            _ => None,
        })
        .collect();
    assert_eq!(launches.len(), steps as usize);
    for (i, (_, lane)) in launches.iter().enumerate() {
        assert_eq!(*lane == 3, i % 2 == 1, "step {i} ran on lane {lane}");
    }
    // Every step but the first ran behind an await of the previous step's marker on its own lane (each is on another
    // lane than its predecessor): a lane that skipped the await would show a launch with no `Await` before it.
    for (i, &(at, lane)) in launches.iter().enumerate().skip(1) {
        let before = launches[i - 1].1;
        let predecessor_mark = log[..at]
            .iter()
            .rev()
            .find_map(|op| match op {
                FakeOp::Mark { lane: l, value } if *l == before => Some(*value),
                _ => None,
            })
            .expect("the predecessor was marked");
        assert_eq!(
            log[at - 1],
            FakeOp::Await {
                lane,
                value: predecessor_mark
            },
            "step {i} is not ordered behind its predecessor's marker"
        );
    }
    let used: std::collections::BTreeSet<u16> = launches.iter().map(|(_, lane)| *lane).collect();
    assert_eq!(used.len(), 4, "every lane took work: {used:?}");
}

#[test]
fn a_retirement_continuation_reads_back_the_result() {
    let gpu = gpu();
    let lanes = open(&gpu, &["a"]);
    let work = work_pool::<FakeLane>(1, || {});
    let (plan, _) = fold_plan(&gpu, &lanes, &work, 3, |_| 0);
    gpu.write(plan.device_word, &7u32.to_le_bytes());
    let expected = (0..3u32).fold(7u32, |v, i| v.wrapping_mul(31).wrapping_add(i + 1));
    let plan = Arc::new(plan);
    offer(&work, 0, Item::first(&plan));
    // The chain runs on the one lane; the copy is enqueued last and asks for a retirement, which holds the partition.
    pump(&work);
    assert!(plan.probe.received().is_empty(), "nothing retired yet");
    gpu.run_until_idle();
    pump(&work);
    assert_eq!(plan.probe.received(), vec![u64::from(expected)]);
    assert_eq!(lock(&plan.probe.retired).len(), 1);
}

#[test]
fn an_item_behind_a_foreign_marker_waits_for_it_and_the_lane_refuses_that_marker() {
    let gpu = gpu();
    let lanes = open(&gpu, &["gpu"]);
    let work = work_pool::<FakeLane>(1, || {});
    // A lane of another backend: its marker completes when the test steps the clock.
    let clock = StepClock::new();
    let (foreign, devices) = FakeTimeline::pool_stepped(&["foreign"], &clock);
    let marker = devices[0].submit(Duration::from_millis(5), &[]);
    assert!(matches!(
        lanes.pool.lane(LaneId(0)).unwrap().await_marker(marker),
        Err(ControlError::Invalid(_))
    ));
    let (plan, expected) = fold_plan(&gpu, &lanes, &work, 0, |_| 0);
    let plan = Arc::new(plan);
    offer(&work, 0, Item::behind_foreign(&plan, &foreign, marker));
    pump(&work);
    assert!(
        plan.probe.ran().is_empty(),
        "the foreign marker is not reached"
    );
    clock.advance_by(Duration::from_millis(5));
    pump(&work);
    assert_eq!(*lock(&plan.probe.bridged), vec![(0, marker)]);
    gpu.run_until_idle();
    pump(&work);
    assert!(lock(&plan.probe.failed).is_empty(), "no await was refused");
    assert_eq!(plan.probe.received(), vec![u64::from(expected)]);
}

#[test]
fn the_high_priority_lane_is_opened_with_high_priority() {
    let gpu = gpu();
    let lanes = open_shared_lanes(
        &gpu,
        &[
            (
                "kv",
                StreamOptions {
                    priority: StreamPriority::High,
                    ..StreamOptions::default()
                },
            ),
            ("k0", StreamOptions::default()),
        ],
    )
    .unwrap();
    let priority = |lane: u16| {
        gpu.lane_priority(Timeline::id(
            lanes.pool.lane(LaneId(lane)).unwrap().as_ref(),
        ))
    };
    assert_eq!(priority(0), Some(FAKE_GREATEST_PRIORITY));
    assert_eq!(priority(1), Some(0));
}

#[test]
fn a_pool_has_one_to_sixty_four_lanes() {
    let gpu = gpu();
    assert!(matches!(
        open_shared_lanes(&gpu, &[]),
        Err(GpuError::Invalid(_))
    ));
    let many = vec![("l", StreamOptions::default()); 65];
    assert!(matches!(
        open_shared_lanes(&gpu, &many),
        Err(GpuError::Invalid(_))
    ));
}

/// A chain of one step behind a lane that never completes it (the stepped device has not run), whose retirement frame
/// waits in `work`; `declare` then declares the device dead from another pool over its streams, and the frame ends
/// unanswered.
fn released_by_a_declaration_on(
    gpu: &Arc<FakeGpu>,
    waiter: &Arc<LanePool<FakeLane>>,
    declare: impl FnOnce(),
) {
    let work = work_pool::<FakeLane>(1, || {});
    let plan = Arc::new(fold_plan_on(gpu, waiter, &work));
    offer(&work, 0, Item::first(&plan));
    pump(&work);
    assert!(
        lock(&plan.probe.retired).is_empty(),
        "nothing answered yet: {:?}",
        lock(&plan.probe.retired)
    );
    declare();
    pump(&work);
    assert_eq!(
        *lock(&plan.probe.retired),
        vec![(0, 0, Retirement::Unanswered)]
    );
}

fn fold_plan_on(
    gpu: &Arc<FakeGpu>,
    pool: &Arc<LanePool<FakeLane>>,
    work: &Arc<common::Work<FakeLane>>,
) -> Plan<FakeLane> {
    let module =
        FakeModule::from_source(gpu, "// fake source", &CompileOptions::default()).unwrap();
    let kernel = module.kernel("fold").unwrap();
    let word = gpu.alloc(4);
    Plan::new(
        pool,
        work,
        0,
        |_| 0,
        move |step| vec![(kernel.clone(), Args::new().device(word).arg(step + 1))],
        word,
        HostWord::leaked(),
    )
}

#[test]
fn a_declaration_on_the_query_view_releases_a_waiter_reading_the_pool() {
    let gpu = gpu();
    // The query view `open_shared_lanes` makes shares its pool's flag.
    let lanes = open(&gpu, &["a"]);
    released_by_a_declaration_on(&gpu, &lanes.pool, || lanes.queues.declare_dead());
}

#[test]
fn a_declaration_on_one_pool_releases_a_waiter_reading_another_over_the_same_device() {
    let gpu = gpu();
    let streams = gpu
        .open_lanes_at(LaneId(0), &["a"], &[StreamOptions::default()])
        .unwrap();
    let handles = || streams.iter().map(Stream::shared).collect();
    let (first, second) = (
        Arc::new(LanePool::typed(handles()).unwrap()),
        Arc::new(LanePool::typed(handles()).unwrap()),
    );
    released_by_a_declaration_on(&gpu, &first, || second.declare_dead());
}

#[test]
fn a_declaration_does_not_reach_another_device() {
    let (gpu, other) = (gpu(), gpu());
    let (lanes, elsewhere) = (open(&gpu, &["a"]), open(&other, &["a"]));
    lanes.pool.declare_dead();
    assert!(lanes.queues.is_dead());
    assert!(!elsewhere.pool.is_dead() && !elsewhere.queues.is_dead());
}

/// Lane a faults on the device; lane b's item waits for lane a's marker and asks for a retirement. With `retire_steps`
/// the faulting item asks for one as well. The health check is the user's: it runs with each request once `armed`.
fn fault_run(retire_steps: bool) {
    let gpu = gpu();
    let lanes = open(&gpu, &["a", "b"]);
    let check = health_check(&gpu, &lanes.queues);
    let armed = Arc::new(AtomicBool::new(false));
    let switch = armed.clone();
    let work = work_pool::<FakeLane>(2, move || {
        if switch.load(Ordering::Acquire) {
            check();
        }
    });
    let module =
        FakeModule::from_source(&gpu, "// fake source", &CompileOptions::default()).unwrap();
    let kernel = module.kernel("illegal").unwrap();
    let mut plan = Plan::new(
        &lanes.pool,
        &work,
        1,
        |step| step as usize,
        move |_| vec![(kernel.clone(), Args::new())],
        gpu.alloc(256),
        HostWord::leaked(),
    );
    plan.retire_steps = retire_steps;
    let plan = Arc::new(plan);
    offer(&work, 0, Item::first(&plan));
    // Step 0 faults on lane a; step 1 on lane b waits for lane a's marker, which never completes, so its callback
    // never fires.
    pump(&work);
    gpu.run_until_idle();
    for _ in 0..3 {
        pump(&work);
    }
    let answered = usize::from(retire_steps);
    assert_eq!(
        lock(&plan.probe.retired).len(),
        answered,
        "only the faulting lane's own retirement is answered: {:?}",
        lock(&plan.probe.retired)
    );
    // The user's health check learns of the fault and declares the device dead: the stranded retirement ends.
    armed.store(true, Ordering::Release);
    pump(&work);
    let retired = lock(&plan.probe.retired).clone();
    assert_eq!(retired.len(), answered + 1, "{retired:?}");
    let step = |n: u32| retired.iter().find(|(_, step, _)| *step == n).map(|r| &r.2);
    let cause = gpu.poisoned().expect("the failure poisoned the device");
    assert!(
        matches!(&cause, GpuError::Fault { code: 700, .. }),
        "{cause:?}"
    );
    assert_eq!(step(1), Some(&Retirement::Unanswered));
    if retire_steps {
        let expected = ControlError::Failed(GpuError::Poisoned(Box::new(cause)).to_string());
        assert_eq!(step(0), Some(&Retirement::Failed(expected)));
    } else {
        assert!(step(0).is_none());
    }
    assert!(
        lock(&plan.probe.failed).is_empty(),
        "nothing was refused yet"
    );
    // Later work fails fast: an item's submission on the poisoned device ends it with `failed`.
    let mut late = Item::first(&plan);
    late.tag = 9;
    offer(&work, 0, late);
    pump(&work);
    let failed = lock(&plan.probe.failed).clone();
    assert_eq!(failed.len(), 1, "{failed:?}");
    assert_eq!((failed[0].0, failed[0].1), (9, 0));
    assert!(
        matches!(failed[0].2, GpuError::Poisoned(_)),
        "{:?}",
        failed[0].2
    );
    assert!(
        gpu.log()
            .iter()
            .filter(|op| matches!(op, FakeOp::Launch { .. }))
            .count()
            <= 1,
        "nothing ran behind the fault"
    );
}

#[test]
fn a_retirement_behind_a_faulted_lane_ends_once_the_health_check_declares_the_device_dead() {
    fault_run(false);
}

#[test]
fn every_retirement_of_a_fault_run_reaches_its_item() {
    fault_run(true);
}
