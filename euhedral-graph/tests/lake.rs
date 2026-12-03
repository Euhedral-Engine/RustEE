//! Lakes on a real lattice of one CPU.
//!
//! CI runners have two cores, so nothing here assumes more than one: the lattice is given a single
//! CPU, one the process may run on, and the tests assert structure (order, attachment, counts), not
//! simultaneity.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its records"
)]
// The test thread is the harness, not a frame: it polls for what the lattice did, and waits on a
// one-shot, with sleeps no frame may make.
#![allow(clippy::disallowed_methods)]

use euhedral_core::generics::AbstractExecutor;
use std::num::NonZeroUsize;
use std::ptr;
use std::sync::atomic::{AtomicPtr, AtomicU64, Ordering};
use std::sync::{Arc, Barrier, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::TypedFrame;
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, RunnableFrame};
use euhedral_core::generics::{FrameSink, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::impls::FrameFactory;
use euhedral_data_structures::sync::HotScope;
use euhedral_graph::{Lake, WorkLake, WorkLane, WorkShard};
use euhedral_hardware_utils::affinity;
use euhedral_hardware_utils::util::CpuSet;
use euhedral_hashing::hasher_api::mix;

/// The tests build lattices on the same CPU, whose pinned executor is one per process: a lattice that closes leaves the
/// executor closed with a worker still winding down, and a lattice built meanwhile cannot get it. The tests therefore
/// take turns, and a turn begins and ends only when the CPU accepts an executor again.
fn turn() -> Turn {
    static TURN: Mutex<()> = Mutex::new(());
    let turn = Turn(TURN.lock().unwrap_or_else(PoisonError::into_inner));
    settle();
    turn
}

struct Turn(#[allow(dead_code)] MutexGuard<'static, ()>);

impl Drop for Turn {
    fn drop(&mut self) {
        settle();
    }
}

/// Waits until the lattice CPU's executor is not closed with tasks left. A wind-down that takes more than 100 ms is
/// reported, so that a stall in a close is not absorbed by the wait; one that takes more than 1 s fails the test.
fn settle() {
    let Some(cpu) = affinity::base_mask().first() else {
        return;
    };
    let started = Instant::now();
    let settled = affinity::PinnedThreadExecutor::get_or_create_within(
        cpu,
        "lake-test-settle",
        Duration::from_secs(1),
    )
    .map(|executor| executor.release());
    let waited = started.elapsed();
    if waited > Duration::from_millis(100) {
        eprintln!("the executor of CPU {cpu} took {waited:?} to wind down");
    }
    if let Err(error) = settled
        && !std::thread::panicking()
    {
        panic!("the executor of CPU {cpu} did not wind down in 1 s: {error}");
    }
}

/// A lattice of the first CPU this process may run on.
fn one_cpu_lattice() -> Arc<ControlPlaneLattice> {
    let cpu = affinity::base_mask()
        .first()
        .expect("the process may run on a CPU");
    let mut config = LatticeConfig::with_executor(DefaultExecutor::new());
    config.name = "lake-test".into();
    config.shard_name = "lake-test".into();
    config.allowed_cpus = CpuSet::range(cpu, cpu + 1);
    config.startup_timeout = Duration::from_secs(10);
    config.shutdown_timeout = Duration::from_secs(5);
    ControlPlaneLattice::new(config).expect("a lattice")
}

fn sinks(count: usize) -> NonZeroUsize {
    NonZeroUsize::new(count).expect("at least one sink")
}

/// Polls `condition` until it holds; the lattice is running it on another thread.
fn eventually(what: &str, condition: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(20);
    while !condition() {
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// A frame of ordered lane `lane` that counts itself in `ran` and notes `value` in `seen`. Lanes are
/// hashed as real ids are, so the lake's multiply-high routing spreads them over its sinks.
fn noting(lane: u64, value: u64, seen: &Arc<Mutex<Vec<u64>>>, ran: &Arc<AtomicU64>) -> FrameBox {
    let (seen, ran) = (seen.clone(), ran.clone());
    RunnableFrame::new(
        mix(lane),
        Arc::new(move || {
            seen.lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(value);
            ran.fetch_add(1, Ordering::AcqRel);
        }),
    )
    .into_box()
}

fn counting(lane: u64, ran: &Arc<AtomicU64>) -> FrameBox {
    let ran = ran.clone();
    RunnableFrame::new(
        mix(lane),
        Arc::new(move || {
            ran.fetch_add(1, Ordering::AcqRel);
        }),
    )
    .into_box()
}

#[test]
fn frames_of_one_hash_keep_order() {
    let _turn = turn();
    const LANE: u64 = 0x1a4e;
    const FRAMES: u64 = 500;
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(3), Duration::ZERO);
    let unit = lake.admit().expect("a unit");

    let seen = Arc::new(Mutex::new(Vec::new()));
    let ran = Arc::new(AtomicU64::new(0));
    let noise = Arc::new(Mutex::new(Vec::new()));
    for value in 0..FRAMES {
        assert!(lake.offer(noting(LANE, value, &seen, &ran)).is_ok());
        // Other lanes, other sinks, interleaved with the one under test.
        assert!(
            lake.offer(noting(LANE + 1 + value % 5, value, &noise, &ran))
                .is_ok()
        );
    }
    eventually("every frame to run", || {
        ran.load(Ordering::Acquire) == 2 * FRAMES
    });

    let seen = seen.lock().unwrap_or_else(PoisonError::into_inner);
    assert_eq!(*seen, (0..FRAMES).collect::<Vec<_>>());
    drop(unit);
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn sinks_detach_after_idle_and_reattach_on_admit() {
    let _turn = turn();
    const IDLE: Duration = Duration::from_millis(30);
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(2), IDLE);
    assert!(
        !lake.is_attached(),
        "nothing attaches before the first unit"
    );
    assert_eq!(lake.attachments(), 0);

    let ran = Arc::new(AtomicU64::new(0));
    let unit = lake.admit().expect("a unit");
    assert!(lake.is_attached());
    assert_eq!(lake.attachments(), 1);
    assert!(lake.offer(counting(7, &ran)).is_ok());
    eventually("the first frame to run", || {
        ran.load(Ordering::Acquire) == 1
    });

    // While a unit is admitted the sinks stay, however long it takes.
    std::thread::sleep(IDLE * 4);
    assert!(lake.is_attached(), "a unit is admitted");
    assert_eq!(lake.attachments(), 1);

    // The last unit ends: after the idle time the watch detaches the set.
    drop(unit);
    eventually("the sinks to detach", || !lake.is_attached());
    assert_eq!(lake.active(), 0);
    assert!(!lake.is_complete(), "a detached lake can take units again");

    // The next unit attaches a fresh set, which runs frames.
    let unit = lake.admit().expect("a unit after the detach");
    assert!(lake.is_attached());
    assert_eq!(lake.attachments(), 2);
    assert!(lake.offer(counting(7, &ran)).is_ok());
    eventually("the second frame to run", || {
        ran.load(Ordering::Acquire) == 2
    });

    drop(unit);
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn a_lake_with_no_idle_time_never_detaches() {
    let _turn = turn();
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(1), Duration::ZERO);
    drop(lake.admit().expect("a unit"));
    std::thread::sleep(Duration::from_millis(100));
    assert!(lake.is_attached());
    assert_eq!(lake.attachments(), 1);
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn offer_without_admitted_unit_is_refused() {
    let _turn = turn();
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(2), Duration::ZERO);
    let ran = Arc::new(AtomicU64::new(0));

    // Never admitted: the same frame comes back, and nothing attached.
    let refused = lake
        .offer(counting(11, &ran))
        .expect_err("no unit is admitted");
    assert_eq!(refused.header().id_hash(), mix(11));
    assert!(!lake.is_attached());
    assert_eq!(lake.attachments(), 0);

    // Admitted and ended: refused again, through the `FrameSink` the stage graphs use.
    drop(lake.admit().expect("a unit"));
    let sink: &dyn FrameSink = &*lake;
    let refused = sink.offer(counting(12, &ran)).expect_err("the unit ended");
    assert_eq!(refused.header().id_hash(), mix(12));

    // A refused frame was not queued anywhere.
    std::thread::sleep(Duration::from_millis(50));
    assert_eq!(ran.load(Ordering::Acquire), 0);
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn complete_gracefully_drains_then_completes() {
    let _turn = turn();
    const FRAMES: u64 = 200;
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(2), Duration::ZERO);
    let unit = lake.admit().expect("a unit");
    let ran = Arc::new(AtomicU64::new(0));
    for index in 0..FRAMES {
        assert!(lake.offer(counting(index, &ran)).is_ok());
    }

    // Admission closes; the unit still holds the lake open and may fork more work.
    lake.complete_gracefully();
    assert!(lake.admit().is_err(), "admission is closed");
    assert!(!lake.is_complete(), "a unit is still admitted");
    let forked = unit.fork();
    assert_eq!(lake.active(), 2);
    assert!(
        lake.offer(counting(1000, &ran)).is_ok(),
        "a unit may still offer"
    );

    drop(unit);
    assert!(!lake.is_complete(), "the forked unit is still admitted");
    assert!(lake.offer(counting(1001, &ran)).is_ok());
    drop(forked);
    assert!(lake.is_complete(), "the last unit ended");

    // The sinks drain what they hold, then complete and detach: they are attached until then.
    eventually("the sinks to complete", || !lake.is_attached());
    assert_eq!(
        ran.load(Ordering::Acquire),
        FRAMES + 2,
        "the sinks completed only after the drain"
    );
    assert!(
        lake.offer(counting(1002, &ran)).is_err(),
        "a completed lake takes nothing"
    );
    assert_eq!(ran.load(Ordering::Acquire), FRAMES + 2);
    lattice.close();
}

#[test]
fn a_frame_that_completes_its_sink_does_not_panic() {
    let _turn = turn();
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(2), Duration::ZERO);
    let unit = Arc::new(Mutex::new(Some(lake.admit().expect("a unit"))));
    let done = Arc::new(AtomicU64::new(0));

    // The frame ends the lake's last unit on a worker: the sinks complete from inside a frame, which is
    // lifecycle work done on the hot path's thread.
    let frame: FrameBox = {
        let (lake, unit, done) = (lake.clone(), unit.clone(), done.clone());
        RunnableFrame::new(
            1,
            Arc::new(move || {
                lake.complete_gracefully();
                drop(unit.lock().unwrap_or_else(PoisonError::into_inner).take());
                done.fetch_add(1, Ordering::AcqRel);
            }),
        )
        .into_box()
    };
    assert!(lake.offer(frame).is_ok());
    eventually("the frame to run", || done.load(Ordering::Acquire) == 1);
    eventually("the lake to complete", || lake.is_complete());
    eventually("the sinks to complete", || !lake.is_attached());
    lattice.close();
}

#[test]
fn offers_racing_an_idle_detach_land_in_exactly_one_set() {
    const THREADS: u64 = 8;
    const BURSTS: u64 = 25;
    const PER_BURST: u64 = 20;
    let _turn = turn();
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(3), Duration::from_millis(1));
    let ran = Arc::new(AtomicU64::new(0));
    let offered = Arc::new(AtomicU64::new(0));
    // The threads end each burst together, so every unit is over at one moment and the lake really is idle. Without
    // that the eight threads' gaps overlap and some thread's unit is nearly always open: the set may never detach.
    let ended = Arc::new(Barrier::new(THREADS as usize));
    let threads: Vec<_> = (0..THREADS)
        .map(|thread| {
            let (lake, ran, offered, ended) =
                (lake.clone(), ran.clone(), offered.clone(), ended.clone());
            std::thread::spawn(move || {
                for burst in 0..BURSTS {
                    let unit = lake.admit().expect("a unit");
                    for frame in 0..PER_BURST {
                        let lane = thread * 1000 + burst * 31 + frame;
                        if lake.offer(counting(lane, &ran)).is_ok() {
                            offered.fetch_add(1, Ordering::AcqRel);
                        }
                    }
                    drop(unit);
                    ended.wait();
                    if burst % 2 == 0 {
                        // Idle until the watch has detached the set, so the next burst attaches another.
                        if thread == 0 {
                            eventually("the idle set to detach", || !lake.is_attached());
                        }
                    }
                    // On the other bursts the next one starts at once and races the watch's detach.
                    ended.wait();
                }
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
    let offered = offered.load(Ordering::Acquire);
    assert_eq!(
        offered,
        THREADS * BURSTS * PER_BURST,
        "a unit holds the lake open"
    );
    eventually("every offered frame to run", || {
        ran.load(Ordering::Acquire) == offered
    });
    assert!(
        lake.attachments() > 1,
        "the idle gaps detached the set and the next burst attached another ({} attachments)",
        lake.attachments()
    );
    std::thread::sleep(Duration::from_millis(20));
    assert_eq!(ran.load(Ordering::Acquire), offered, "each frame ran once");
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn offers_on_an_attached_set_take_no_lock() {
    let _turn = turn();
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(2), Duration::ZERO);
    let unit = lake.admit().expect("a unit");
    let ran = Arc::new(AtomicU64::new(0));
    {
        // A lifecycle lock taken in here ends a debug run.
        let _hot = HotScope::enter();
        for index in 0..10_000 {
            assert!(lake.offer(counting(index, &ran)).is_ok());
        }
    }
    eventually("the frames to run", || {
        ran.load(Ordering::Acquire) == 10_000
    });
    drop(unit);
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn an_attached_for_life_lake_never_detaches() {
    let _turn = turn();
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(2), Duration::ZERO);
    drop(lake.admit().expect("a unit"));
    std::thread::sleep(Duration::from_millis(50));
    assert!(lake.is_attached());
    assert_eq!(lake.attachments(), 1);
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn offers_from_8_threads_racing_complete_finish_every_admitted_unit() {
    let _turn = turn();
    const THREADS: u64 = 8;
    for _ in 0..5 {
        let lattice = one_cpu_lattice();
        let lake = Lake::new(lattice.clone(), sinks(2), Duration::from_millis(1));
        let ran = Arc::new(AtomicU64::new(0));
        let accepted = Arc::new(AtomicU64::new(0));
        let units = Arc::new(AtomicU64::new(0));
        let threads: Vec<_> = (0..THREADS)
            .map(|thread| {
                let (lake, ran, accepted, units) =
                    (lake.clone(), ran.clone(), accepted.clone(), units.clone());
                std::thread::spawn(move || {
                    for round in 0..200 {
                        let Ok(unit) = lake.admit() else { return };
                        units.fetch_add(1, Ordering::AcqRel);
                        for frame in 0..4 {
                            if lake
                                .offer(counting(thread * 100_000 + round * 10 + frame, &ran))
                                .is_ok()
                            {
                                accepted.fetch_add(1, Ordering::AcqRel);
                            }
                        }
                        // A unit may fork while the lake drains.
                        let forked = unit.fork();
                        drop(unit);
                        drop(forked);
                    }
                })
            })
            .collect();
        // Complete once a unit is in: the threads go on admitting and offering while the lake drains.
        eventually("a unit to be admitted", || {
            units.load(Ordering::Acquire) > 0
        });
        lake.complete_gracefully();
        for thread in threads {
            thread.join().unwrap();
        }
        assert!(
            units.load(Ordering::Acquire) > 0,
            "some units were admitted"
        );
        eventually("the lake to complete", || lake.is_complete());
        assert_eq!(lake.active(), 0, "every admitted unit terminated");
        let accepted = accepted.load(Ordering::Acquire);
        eventually("every accepted frame to run", || {
            ran.load(Ordering::Acquire) == accepted
        });
        eventually("the sinks to complete", || !lake.is_attached());
        assert_eq!(ran.load(Ordering::Acquire), accepted, "each ran once");
        lattice.close();
    }
}

/// A value a frame hands to the main thread: a boxed value behind an `AtomicPtr`, published with release ordering and taken with
/// acquire ordering. Nothing waits; the main thread checks.
struct Handoff(AtomicPtr<u64>);

impl Handoff {
    fn new() -> Arc<Handoff> {
        Arc::new(Handoff(AtomicPtr::new(ptr::null_mut())))
    }

    fn send(&self, value: u64) {
        let old = self
            .0
            .swap(Box::into_raw(Box::new(value)), Ordering::Release);
        assert!(old.is_null(), "a hand-off carries one value");
    }

    fn is_set(&self) -> bool {
        !self.0.load(Ordering::Acquire).is_null()
    }

    fn take(&self) -> Option<u64> {
        let value = self.0.swap(ptr::null_mut(), Ordering::Acquire);
        // SAFETY: a pointer from `Box::into_raw` in `send`; the swap handed its ownership to this call alone.
        (!value.is_null()).then(|| *unsafe { Box::from_raw(value) })
    }
}

impl Drop for Handoff {
    fn drop(&mut self) {
        let value = *self.0.get_mut();
        if !value.is_null() {
            // SAFETY: as in `take`; `&mut self` rules out any other access.
            drop(unsafe { Box::from_raw(value) });
        }
    }
}

/// A frame that hands a value to the main thread when it runs.
struct SendOnce {
    handoff: Arc<Handoff>,
    value: u64,
}

impl Frame for SendOnce {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.handoff.send(self.value);
        Ok(())
    }
}

#[test]
fn a_value_sent_before_the_check_is_there() {
    let _turn = turn();
    let handoff = Handoff::new();
    handoff.send(41_u64 + 1);
    assert!(handoff.is_set());
    assert_eq!(handoff.take(), Some(42));
    assert_eq!(handoff.take(), None);
}

#[test]
fn a_value_sent_from_a_frame_arrives_for_a_main_thread_that_checks() {
    let _turn = turn();
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(1), Duration::ZERO);
    let unit = lake.admit().expect("a unit");
    let handoff = Handoff::new();
    let frame = FrameBox::new(
        FrameHeader::new(3),
        SendOnce {
            handoff: handoff.clone(),
            value: 1234,
        },
    );
    assert!(lake.offer(frame).is_ok());
    // The test thread checks until the frame has run on the lattice's worker.
    eventually("the frame to send", || handoff.is_set());
    assert_eq!(handoff.take(), Some(1234));
    drop(unit);
    lake.complete_gracefully();
    lattice.close();
}

/// A receiver that keeps what a source pushes, to be run by the test as a worker would.
#[derive(Default)]
struct Keep {
    frames: Mutex<Vec<FrameBox>>,
}

impl Keep {
    fn kept(&self) -> usize {
        self.frames
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .len()
    }

    /// Runs every frame kept, as a worker's executor does, and returns how many.
    fn run(&self) -> usize {
        let frames =
            std::mem::take(&mut *self.frames.lock().unwrap_or_else(PoisonError::into_inner));
        let n = frames.len();
        for frame in frames {
            DefaultExecutor::new().run(frame);
        }
        n
    }
}

impl LatticeTerminal for Keep {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Keep {
    fn push(&self, frame: FrameBox) {
        self.frames
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn an_idle_watch_detaches_in_a_frame_and_not_in_a_request() {
    let _turn = turn();
    let lattice = one_cpu_lattice();
    // An idle time of zero keeps the lake's own watch away: this one is driven by hand.
    let lake = Lake::new(lattice.clone(), sinks(2), Duration::ZERO);
    let unit = lake.admit().expect("a unit");
    assert!(lake.is_attached());
    let watch = lake
        .idle_watch_by_hand(Duration::ZERO)
        .expect("a set is attached");
    let keep = Arc::new(Keep::default());
    watch.clone().add_downstream(keep.clone());

    // While a unit is admitted the lake is busy: the watch looks and pushes nothing.
    watch.request(8);
    assert_eq!(keep.kept(), 0, "a busy lake is left alone");

    // The lake is idle. A pull pushes nothing and hands nothing out (the detach is long: a lock and the completion of
    // every sink), whatever it is asked.
    drop(unit);
    for stop in [false, true] {
        assert_eq!(
            watch.pull(
                &mut |_| panic!("a pull hands out no frame"),
                &mut |_| stop,
                8
            ),
            0
        );
    }
    assert!(lake.is_attached(), "a pull detaches nothing");
    assert_eq!(keep.kept(), 0, "and pushes nothing");
    // A request pushes the frame that detaches, and detaches nothing itself.
    watch.request(8);
    assert!(lake.is_attached(), "a request detaches nothing");
    assert_eq!(keep.kept(), 1, "it pushed the frame that detaches");
    watch.request(8);
    assert_eq!(keep.kept(), 1, "one detach frame at a time");

    // The worker that runs the frame detaches the set.
    assert_eq!(keep.run(), 1);
    eventually("the sinks to detach", || !lake.is_attached());
    assert!(!lake.is_complete(), "a detached lake can take units again");
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn a_detach_frame_that_finds_the_lake_busy_again_keeps_the_set_and_goes_home() {
    let _turn = turn();
    let lattice = one_cpu_lattice();
    let lake = Lake::new(lattice.clone(), sinks(2), Duration::ZERO);
    drop(lake.admit().expect("a unit"));
    let watch = lake
        .idle_watch_by_hand(Duration::ZERO)
        .expect("a set is attached");
    let keep = Arc::new(Keep::default());
    watch.clone().add_downstream(keep.clone());
    watch.request(8);
    assert_eq!(keep.kept(), 1);

    // A unit is admitted after the frame was pushed and before it runs.
    let unit = lake.admit().expect("a unit");
    assert_eq!(keep.run(), 1);
    assert!(lake.is_attached(), "the frame found the lake busy");
    assert_eq!(lake.attachments(), 1);

    // The frame is home again: the next idle time pushes it again.
    watch.request(8);
    assert_eq!(keep.kept(), 0, "busy again: nothing is pushed");
    drop(unit);
    watch.request(8);
    assert_eq!(keep.kept(), 1, "idle again: the frame is pushed again");
    keep.run();
    eventually("the sinks to detach", || !lake.is_attached());
    lake.complete_gracefully();
    lattice.close();
}

/// A frame made of a work item: it notes the item's value when it runs.
struct Made {
    value: u64,
    seen: Arc<Mutex<Vec<u64>>>,
}

impl Frame for Made {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.seen
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(self.value);
        Ok(())
    }
}

fn work_lake(
    lattice: &Arc<ControlPlaneLattice>,
    shards: usize,
    idle: Duration,
    seen: &Arc<Mutex<Vec<u64>>>,
) -> Arc<WorkLake<u64, Made>> {
    let seen = seen.clone();
    WorkLake::with_factory(lattice.clone(), sinks(shards), idle, move |_recycler| {
        let seen = seen.clone();
        FrameFactory::new(
            move |id, value| {
                TypedFrame::new(
                    FrameHeader::new(id),
                    Made {
                        value,
                        seen: seen.clone(),
                    },
                )
            },
            |value, frame: &mut TypedFrame<Made>| frame.value = value,
        )
    })
}

fn sorted(seen: &Mutex<Vec<u64>>) -> Vec<u64> {
    let mut values = seen.lock().unwrap_or_else(PoisonError::into_inner).clone();
    values.sort_unstable();
    values
}

#[test]
fn a_work_lake_refuses_work_and_frames_without_a_unit_and_returns_them() {
    let _turn = turn();
    let lattice = one_cpu_lattice();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let ran = Arc::new(AtomicU64::new(0));
    let lake = work_lake(&lattice, 2, Duration::ZERO, &seen);

    assert_eq!(lake.offer_work(mix(1), 41), Err(41));
    let refused = lake
        .offer(counting(11, &ran))
        .expect_err("no unit is admitted");
    assert_eq!(refused.header().id_hash(), mix(11));
    assert!(!lake.is_attached());
    assert_eq!(lake.attachments(), 0);

    drop(lake.admit().expect("a unit"));
    assert_eq!(lake.offer_work(mix(1), 42), Err(42), "the unit ended");
    // Refused means not queued: nothing was given to the lattice to run.
    assert!(sorted(&seen).is_empty());
    assert_eq!(ran.load(Ordering::Acquire), 0);
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn a_work_lake_detaches_after_idle_and_runs_work_after_it_reattaches() {
    let _turn = turn();
    const IDLE: Duration = Duration::from_millis(30);
    let lattice = one_cpu_lattice();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let lake = work_lake(&lattice, 2, IDLE, &seen);

    let unit = lake.admit().expect("a unit");
    assert_eq!(lake.attachments(), 1);
    assert!(lake.offer_work(mix(1), 1).is_ok());
    eventually("the first item to run", || sorted(&seen) == [1]);
    drop(unit);
    eventually("the shards to detach", || !lake.is_attached());

    let unit = lake.admit().expect("a unit after the detach");
    assert_eq!(lake.attachments(), 2);
    assert!(lake.offer_work(mix(2), 2).is_ok());
    eventually("the second item to run", || sorted(&seen) == [1, 2]);
    drop(unit);
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn work_pushed_as_a_shard_retires_runs_on_the_next_attach() {
    let _turn = turn();
    const IDLE: Duration = Duration::from_millis(30);
    let lattice = one_cpu_lattice();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let lane: Arc<WorkLane<u64, Made>> = WorkLane::new({
        let seen = seen.clone();
        move |_recycler| {
            FrameFactory::new(
                move |id, value| {
                    TypedFrame::new(
                        FrameHeader::new(id),
                        Made {
                            value,
                            seen: seen.clone(),
                        },
                    )
                },
                |value, frame: &mut TypedFrame<Made>| frame.value = value,
            )
        }
    });
    let lake = Lake::with_shards(lattice.clone(), sinks(1), IDLE, {
        let lane = lane.clone();
        move |_index| WorkShard::new(lane.clone())
    });

    let unit = lake.admit().expect("a unit");
    assert!(lake.offer_work(mix(1), 1).is_ok());
    eventually("the first item to run", || sorted(&seen) == [1]);
    drop(unit);
    eventually("the shard to retire", || !lake.is_attached());

    // The window the retiring shard left: a producer that passed its refusal check pushes after it completed.
    assert!(lane.offer(2).is_ok());
    assert_eq!(lane.queued(), 1);
    let unit = lake.admit().expect("a unit after the detach");
    assert_eq!(lake.attachments(), 2);
    eventually("the item pushed in the window to run", || {
        sorted(&seen) == [1, 2]
    });
    drop(unit);
    lake.complete_gracefully();
    lattice.close();
}

#[test]
fn a_work_lake_drains_every_item_and_frame_before_it_completes() {
    let _turn = turn();
    const ITEMS: u64 = 300;
    let lattice = one_cpu_lattice();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let ran = Arc::new(AtomicU64::new(0));
    let lake = work_lake(&lattice, 3, Duration::ZERO, &seen);

    let unit = lake.admit().expect("a unit");
    for value in 0..ITEMS {
        assert!(lake.offer_work(mix(value), value).is_ok());
        if value % 10 == 0 {
            assert!(lake.offer(counting(value, &ran)).is_ok());
        }
    }
    lake.complete_gracefully();
    assert!(lake.admit().is_err(), "admission is closed");
    drop(unit);
    assert!(lake.is_complete(), "the last unit ended");

    eventually("the shards to complete", || !lake.is_attached());
    assert_eq!(sorted(&seen), (0..ITEMS).collect::<Vec<_>>());
    assert_eq!(ran.load(Ordering::Acquire), ITEMS / 10);
    assert_eq!(
        lake.offer_work(mix(1), 1),
        Err(1),
        "a completed lake takes nothing"
    );
    lattice.close();
}
