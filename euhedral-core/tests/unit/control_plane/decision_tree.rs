use super::*;
use crate::config::TimingProvider;
use crate::flow_control::upstream_queue::note_routed_push;
use crate::flow_control::{Claim, UpstreamHandle, UpstreamRegistry};
use crate::frames::FrameBox;
use euhedral_hardware_utils::util::CpuSet;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

fn nanos(nanos: u64) -> Duration {
    Duration::from_nanos(nanos)
}

/// A tree taking bodies of 1000 ns as expensive and running bodies of up to 500 ns direct.
fn tree_with(policy: IdlePolicy) -> DecisionTree {
    DecisionTree::with_thresholds(policy, BodyCost::new(), nanos(1000), nanos(500))
}

fn tree() -> DecisionTree {
    tree_with(IdlePolicy::default())
}

fn record_all(body_cost: &mut BodyCost, samples: impl IntoIterator<Item = u64>) {
    for sample in samples {
        body_cost.record(nanos(sample));
    }
}

#[test]
fn batches_follow_the_work_target_by_halvings_and_doublings() {
    // Traced from the upstream policy.
    let mut tree = tree();
    assert_eq!(tree.complete_batch(4096), 2);
    tree.record_execution(nanos(1000), 1);
    let batches: Vec<u64> = (0..7).map(|_| tree.complete_batch(4096)).collect();
    assert_eq!(batches, [4, 8, 16, 32, 64, 128, 128]);

    tree.record_execution(nanos(100_000), 10);
    assert_eq!(tree.service_time_ns(), 2125.0);
    assert_eq!(tree.complete_batch(4096), 64);

    record_all(tree.body_cost_mut(), 600..632);
    assert_eq!(tree.body_cost().estimate_ns(), 601.0);
    assert_eq!(tree.select_path(0, 1, 2, 0), ExecutionPath::Staged);
    assert_eq!(tree.complete_batch(4096), 128);
    assert_eq!(tree.complete_batch(100), 100);
    assert_eq!(tree.complete_batch(1), 2);
    assert_eq!(tree.batch_size(), 2);
}

#[test]
fn a_huge_cap_or_a_tiny_service_time_never_overflows() {
    let mut tree = tree();
    tree.record_execution(nanos(1), 1_000_000);
    let mut batch = 0;
    for _ in 0..200 {
        batch = tree.complete_batch(u64::MAX);
    }
    // 250 us over at least 1 ns per frame.
    assert_eq!(batch, 1 << 17);
}

#[test]
fn slow_frames_keep_the_batch_at_two() {
    let mut tree = tree();
    tree.record_execution(nanos(1_000_000), 1);
    assert_eq!(tree.complete_batch(4096), 2);
    tree.complete_batch(0);
    assert_eq!(tree.batch_size(), 2);
}

#[test]
fn an_odd_batch_halves_rounding_up() {
    let mut tree = tree();
    tree.record_execution(nanos(1), 1);
    for _ in 0..10 {
        tree.complete_batch(4096);
    }
    assert_eq!(tree.complete_batch(101), 101);
    tree.record_execution(nanos(100_000_000), 1);
    assert_eq!(tree.complete_batch(4096), 51);
}

#[test]
fn execution_samples_without_time_or_frames_are_ignored() {
    let mut tree = tree();
    tree.record_execution(Duration::ZERO, 10);
    tree.record_execution(nanos(10), 0);
    assert_eq!(tree.service_time_ns(), 0.0);
    tree.record_execution(nanos(800), 2);
    assert_eq!(tree.service_time_ns(), 400.0);
    tree.record_execution(nanos(1200), 1);
    assert_eq!(tree.service_time_ns(), 500.0);
}

#[test]
fn expensive_windows_need_confirming_and_cheap_ones_do_not() {
    // Traced from the upstream policy.
    let mut tree = tree();
    assert!(!tree.body_cost().has_history());
    record_all(
        tree.body_cost_mut(),
        (0..32).map(|i| 100 + 10 * ((i * 7) % 32)),
    );
    assert!(tree.body_cost().has_history());
    assert_eq!(tree.body_cost().estimate_ns(), 110.0);
    record_all(tree.body_cost_mut(), 2000..2032);
    assert_eq!(tree.body_cost().estimate_ns(), 110.0);
    record_all(tree.body_cost_mut(), 3000..3031);
    assert_eq!(tree.body_cost().estimate_ns(), 110.0);
    tree.body_cost_mut().record(nanos(5));
    assert_eq!(tree.body_cost().estimate_ns(), 3000.0);
    record_all(tree.body_cost_mut(), (0..32).map(|i| 4000 - i));
    assert_eq!(tree.body_cost().estimate_ns(), 3970.0);
    record_all(tree.body_cost_mut(), (0..32).map(|i| 4000 - i));
    assert_eq!(tree.body_cost().estimate_ns(), 3970.0);
}

#[test]
fn a_body_at_the_expensive_threshold_is_expensive() {
    let mut tree = tree();
    record_all(tree.body_cost_mut(), [999; 32]);
    record_all(tree.body_cost_mut(), [1000; 32]);
    assert_eq!(tree.body_cost().estimate_ns(), 999.0);
    record_all(tree.body_cost_mut(), [1000; 32]);
    assert_eq!(tree.body_cost().estimate_ns(), 1000.0);
}

#[test]
fn a_cheap_window_cancels_a_pending_confirmation() {
    let mut tree = tree();
    record_all(tree.body_cost_mut(), [200; 32]);
    record_all(tree.body_cost_mut(), [5000; 32]);
    record_all(tree.body_cost_mut(), [300; 32]);
    record_all(tree.body_cost_mut(), [5000; 32]);
    assert_eq!(tree.body_cost().estimate_ns(), 300.0);
    record_all(tree.body_cost_mut(), [5000; 32]);
    assert_eq!(tree.body_cost().estimate_ns(), 5000.0);
}

#[test]
fn the_estimate_waits_for_a_full_window_and_skips_zero_samples() {
    let mut tree = tree();
    record_all(tree.body_cost_mut(), [100; 31]);
    tree.body_cost_mut().record(Duration::ZERO);
    assert!(!tree.body_cost().has_history());
    assert_eq!(tree.body_cost().estimate_ns(), 0.0);
    tree.body_cost_mut().record(nanos(100));
    assert_eq!(tree.body_cost().estimate_ns(), 100.0);
}

#[test]
fn the_estimate_follows_expensive_and_cheap_windows() {
    let mut body_cost = BodyCost::new();
    body_cost.calibrate(nanos(1000));
    // A window of falling samples whose second-smallest is 90, then a window of costly ones, then
    // another: the first costly window waits for its confirmation, the second replaces the estimate.
    let falling = (0..30).map(|i| 400 - i * 3).chain([40, 90]);
    record_all(&mut body_cost, falling);
    assert_eq!(body_cost.estimate_ns(), 90.0);
    record_all(&mut body_cost, (0..32).map(|i| 1000 + i));
    assert_eq!(body_cost.estimate_ns(), 90.0);
    record_all(&mut body_cost, (0..32).map(|i| 2000 + i));
    assert_eq!(body_cost.estimate_ns(), 2001.0);
    // A cheap window replaces it at once and clears the confirmation.
    record_all(&mut body_cost, [5; 32]);
    assert_eq!(body_cost.estimate_ns(), 5.0);
    record_all(&mut body_cost, [9000; 32]);
    assert_eq!(body_cost.estimate_ns(), 5.0);
}

#[test]
fn recalibrating_forgets_the_window() {
    let mut body_cost = BodyCost::new();
    body_cost.calibrate(nanos(100));
    record_all(&mut body_cost, [500; 32]);
    record_all(&mut body_cost, [500; 32]);
    assert_eq!(body_cost.estimate_ns(), 500.0);
    body_cost.calibrate(nanos(1000));
    assert!(!body_cost.has_history());
    assert_eq!(body_cost.estimate_ns(), 0.0);
    record_all(&mut body_cost, [500; 32]);
    assert_eq!(body_cost.estimate_ns(), 500.0);
}

#[test]
fn an_uncalibrated_estimate_takes_nothing_as_expensive() {
    let mut body_cost = BodyCost::new();
    record_all(&mut body_cost, [u32::MAX as u64; 32]);
    assert_eq!(body_cost.estimate_ns(), u32::MAX as f64);
}

#[test]
fn reset_forgets_the_history_and_the_batch() {
    let mut tree = tree();
    record_all(tree.body_cost_mut(), [700; 32]);
    record_all(tree.body_cost_mut(), [5000; 32]);
    tree.record_execution(nanos(10), 1);
    tree.complete_batch(4096);
    assert_eq!(tree.select_path(0, 1, 2, 0), ExecutionPath::Staged);

    tree.reset();

    assert!(!tree.body_cost().has_history());
    assert_eq!(tree.body_cost().estimate_ns(), 0.0);
    assert_eq!(tree.batch_size(), 2);
    assert_eq!(tree.service_time_ns(), 0.0);
    // The pending confirmation is gone too: one expensive window is not enough.
    record_all(tree.body_cost_mut(), [5000; 32]);
    assert!(tree.body_cost().has_history());
    assert_eq!(tree.body_cost().estimate_ns(), 0.0);
    // And batches aim for the direct work target again.
    tree.record_execution(nanos(1000), 1);
    for _ in 0..10 {
        tree.complete_batch(4096);
    }
    assert_eq!(tree.batch_size(), 128);
}

#[test]
fn idle_decisions_follow_the_upstream_policy() {
    // Traced from the upstream policy.
    let mut tree = tree();
    assert!(!tree.should_idle(950_000, 1, 8, Some(4)));
    record_all(tree.body_cost_mut(), [50; 32]);
    assert!(tree.should_idle(950_000, 2, 16, Some(8)));
    assert!(!tree.should_idle(50_000, 2, 16, Some(8)));
    assert!(tree.should_idle(50_000, 0, 16, Some(8)));
    assert!(!tree.should_idle(950_000, 16, 16, Some(8)));
    assert!(!tree.should_idle(950_000, 2, 16, Some(1)));
    assert!(!tree.should_idle(950_000, 0, 1, Some(8)));
    assert!(!tree.should_idle(950_000, 0, 16, None));
    assert!(tree.should_idle(950_000, 0, 16, Some(2)));
    assert!(!tree.should_idle(950_000, 0, 0, Some(2)));
}

#[test]
fn paths_stay_direct_until_staging_pays() {
    let mut tree = tree();
    // No history yet.
    assert_eq!(tree.select_path(0, 4, 8, 900_000), ExecutionPath::Direct);
    record_all(tree.body_cost_mut(), [501; 32]);
    assert_eq!(tree.select_path(0, 4, 8, 900_000), ExecutionPath::Staged);
    // Nothing upstream, a lone worker, or a productive handle per worker.
    assert_eq!(tree.select_path(0, 0, 8, 900_000), ExecutionPath::Direct);
    assert_eq!(tree.select_path(0, 4, 1, 900_000), ExecutionPath::Direct);
    assert_eq!(tree.select_path(8, 4, 8, 900_000), ExecutionPath::Direct);
    assert_eq!(tree.select_path(7, 4, 8, 900_000), ExecutionPath::Staged);
    // Bodies above the direct threshold stage even under light contention.
    assert_eq!(tree.select_path(0, 4, 8, 0), ExecutionPath::Staged);

    record_all(tree.body_cost_mut(), [500; 32]);
    assert_eq!(tree.select_path(0, 4, 8, 850_000), ExecutionPath::Direct);
    assert_eq!(tree.select_path(0, 4, 8, 850_001), ExecutionPath::Staged);
}

#[test]
fn the_path_picks_the_batch_work_target() {
    let mut tree = tree();
    record_all(tree.body_cost_mut(), [900; 32]);
    tree.record_execution(nanos(1000), 1);
    for _ in 0..20 {
        tree.complete_batch(u64::MAX);
    }
    assert_eq!(tree.batch_size(), 128);
    tree.select_path(0, 4, 8, 900_000);
    for _ in 0..20 {
        tree.complete_batch(u64::MAX);
    }
    assert_eq!(tree.batch_size(), 4096);
    tree.select_path(0, 0, 8, 900_000);
    tree.complete_batch(u64::MAX);
    assert_eq!(tree.batch_size(), 2048);
}

/// Answers with fixed timings and records what it was asked.
#[derive(Debug, Default)]
struct Recording {
    park: Duration,
    half_life: Duration,
    asked: Mutex<Vec<(f64, f64, f64, Duration)>>,
}

impl TimingProvider for Recording {
    fn park(&self, contention: f64, ratio: f64, body: f64, fallback: Duration) -> Duration {
        self.asked
            .lock()
            .unwrap()
            .push((contention, ratio, body, fallback));
        self.park
    }

    fn half_life(&self, contention: f64, ratio: f64, body: f64, fallback: Duration) -> Duration {
        self.asked
            .lock()
            .unwrap()
            .push((contention, ratio, body, fallback));
        self.half_life
    }
}

/// A handle that is always held by someone else, so every pull records full contention.
struct Contended;

impl UpstreamHandle for Contended {
    fn sequence(&self) -> u64 {
        0
    }

    fn pull(
        &self,
        _claim: &mut Claim,
        _: &mut dyn FnMut(FrameBox),
        _: &mut dyn FnMut(&FrameBox) -> bool,
        _: u64,
    ) -> Option<u64> {
        Some(0)
    }

    fn request(&self, _claim: &mut Claim, _: u64) {}

    fn is_complete(&self) -> bool {
        false
    }

    fn try_acquire(&self) -> Option<Claim> {
        None
    }
}

/// Runs `f` with a worker queue on this thread that has seen full contention.
fn with_contended_queue<R>(f: impl FnOnce(&mut UpstreamQueue) -> R) -> R {
    let registry = UpstreamRegistry::with_topology(1, CpuSet::new());
    registry.register_with(|| Some(0));
    registry.add_handle(Arc::new(Contended));
    let result = registry
        .with_thread_queue(|queue| {
            queue.pull(&mut |_| {}, &mut |_| false, 1);
            f(queue)
        })
        .unwrap();
    registry.remove_thread();
    result
}

fn policy_with(function: Arc<Recording>) -> IdlePolicy {
    IdlePolicy::new(nanos(15_000), nanos(1_000_000), function).unwrap()
}

#[test]
fn the_idle_park_asks_the_function_and_installs_its_half_life() {
    let function = Arc::new(Recording {
        park: nanos(77_000),
        half_life: nanos(5_000),
        ..Default::default()
    });
    let mut tree = tree_with(policy_with(function.clone()));
    record_all(tree.body_cost_mut(), [250; 32]);
    let now = Instant::now();

    let (park, later) = with_contended_queue(|queue| {
        let park = tree.idle_park(queue, now, 4, 1);
        (
            park,
            queue.adaptive_contention(now + nanos(5_000), nanos(1_000_000)),
        )
    });

    assert_eq!(park, nanos(77_000));
    assert_eq!(
        *function.asked.lock().unwrap(),
        [
            (1.0, 0.25, 250.0, nanos(15_000)),
            (1.0, 0.25, 250.0, nanos(1_000_000)),
        ]
    );
    // One installed half-life later, the contention has halved.
    assert_eq!(later, ACQUIRE_CONTENTION_SCALE / 2);
}

#[test]
fn a_zero_half_life_keeps_the_policys_and_no_workers_is_no_ratio() {
    let function = Arc::new(Recording::default());
    let tree = tree_with(policy_with(function.clone()));
    let now = Instant::now();

    let (park, later) = with_contended_queue(|queue| {
        let park = tree.idle_park(queue, now, 0, 3);
        (
            park,
            queue.adaptive_contention(now + nanos(1_000_000), nanos(1)),
        )
    });

    assert_eq!(park, Duration::ZERO);
    let asked = function.asked.lock().unwrap();
    assert!(asked[0].1.is_nan());
    assert_eq!(asked[0].2, 0.0);
    assert_eq!(later, ACQUIRE_CONTENTION_SCALE / 2);
}

#[test]
fn a_fixed_policy_parks_for_its_idle_park() {
    let policy = IdlePolicy::fixed(nanos(3_000), nanos(1_000)).unwrap();
    let tree = tree_with(policy);
    let park = with_contended_queue(|queue| tree.idle_park(queue, Instant::now(), 2, 1));
    assert_eq!(park, nanos(3_000));
    assert_eq!(tree.idle_policy().idle_park(), nanos(3_000));
}

#[test]
fn calibration_measures_both_thresholds() {
    let tree = DecisionTree::calibrated(IdlePolicy::default(), BodyCost::new());
    assert!(tree.direct_threshold_ns > 0.0);
    let threshold = tree.body_cost().expensive_threshold_ns;
    assert!(threshold > 0.0);
    assert!(threshold.is_finite());
}

/// A source whose every pull finds 0. A lane source never pushes. A push-only one pushes from
/// `request`, routing a frame through its handle on every `push_every`th request (the frame itself
/// is not made: the handle only reports the push, as the vertex does for one it routes).
struct Source {
    sequence: u64,
    push_every: u64,
    requests: AtomicU64,
    claimed: AtomicBool,
}

impl Source {
    fn lane(sequence: u64) -> Arc<Self> {
        Self::push_only(sequence, 0)
    }

    fn push_only(sequence: u64, push_every: u64) -> Arc<Self> {
        Arc::new(Self {
            sequence,
            push_every,
            requests: AtomicU64::new(0),
            claimed: AtomicBool::new(false),
        })
    }
}

impl UpstreamHandle for Source {
    fn sequence(&self) -> u64 {
        self.sequence
    }

    fn pull(
        &self,
        _claim: &mut Claim,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> Option<u64> {
        Some(0)
    }

    fn request(&self, claim: &mut Claim, _demand: u64) {
        let requests = self.requests.fetch_add(1, Ordering::Relaxed) + 1;
        if self.push_every != 0 && requests.is_multiple_of(self.push_every) {
            note_routed_push(claim.owner(), true);
        }
    }

    fn is_complete(&self) -> bool {
        false
    }

    fn try_acquire(&self) -> Option<Claim> {
        (!self.claimed.swap(true, Ordering::Acquire)).then(|| Claim::new(self.sequence))
    }

    fn release(&self, _claim: Claim) {
        self.claimed.store(false, Ordering::Release);
    }
}

/// The demand of a cycle's request: a batch scaled by the pull multiplier, enough to reach every handle.
const REQUEST: u64 = 1 << 16;

/// What the workers of a lattice with no work did, cycle by cycle.
#[derive(Debug, PartialEq, Eq)]
struct Idling {
    /// Cycles that ended in a park, in the unproductive park or the idle path.
    parks: u64,
    /// Workers that did not park in their last cycle.
    awake: u64,
    /// The productive handle count each worker saw in its last cycle, by rank.
    productive: Vec<u64>,
}

/// Runs `cycles` cycles of each of `workers` workers in turn, over `lanes` sources that have
/// nothing and `push_only` more that only push (every `push_every`th request), with the choices of the worker loop (the
/// productive count, `should_idle`, the path, the parks of a cycle that processed nothing) made by
/// the real queue and tree. Bodies cost `body_ns`, which sets the path.
fn idle_workers(
    workers: usize,
    lanes: u64,
    push_only: u64,
    push_every: u64,
    body_ns: u64,
    cycles: u64,
) -> Idling {
    let registry = UpstreamRegistry::with_topology(workers + 1, CpuSet::new());
    for sequence in 0..lanes {
        registry.add_handle(Source::lane(sequence));
    }
    for sequence in lanes..lanes + push_only {
        registry.add_handle(Source::push_only(sequence, push_every));
    }
    let mut idling = Idling {
        parks: 0,
        awake: 0,
        productive: Vec::new(),
    };
    for rank in 1..=workers {
        let registry = registry.clone();
        let (parks, awake, productive) = std::thread::spawn(move || {
            registry.register_with(|| Some(rank));
            let mut tree = tree();
            record_all(tree.body_cost_mut(), [body_ns; 64]);
            let now = Instant::now();
            let (mut parks, mut awake, mut productive) = (0, false, 0);
            for _ in 0..cycles {
                (awake, productive) = registry
                    .with_thread_queue(|queue| {
                        let contention = queue.adaptive_contention(now, nanos(1_000_000));
                        let productive = queue.productive_handle_count();
                        let upstreams = queue.cached_upstream_count();
                        let path = if tree.should_idle(contention, productive, workers, Some(rank))
                        {
                            ExecutionPath::Idle
                        } else {
                            tree.select_path(productive, upstreams, workers, contention)
                        };
                        match path {
                            ExecutionPath::Direct => {
                                queue.pull(&mut |_| {}, &mut |_| false, 2);
                                queue.request(REQUEST);
                            }
                            ExecutionPath::Staged => queue.request(REQUEST),
                            ExecutionPath::Idle => {}
                        }
                        let parked =
                            path == ExecutionPath::Idle || queue.productive_handle_count() == 0;
                        (!parked, productive)
                    })
                    .unwrap();
                parks += u64::from(!awake);
            }
            registry.remove_thread();
            (parks, awake, productive)
        })
        .join()
        .unwrap();
        idling.parks += parks;
        idling.awake += u64::from(awake);
        idling.productive.push(productive);
    }
    idling
}

/// A source that only pushes (its pull always finds 0, and it pushes from `request`) is one more
/// handle in the productive count, and it is productive exactly when its requests push.
///
/// - Where workers pull (cheap bodies, the Direct path), a pull that finds a handle empty ends its
///   productivity, so every handle is found empty in turn, the count falls to 0 and all workers park.
///   A push-only source that does not push in these cycles is found empty like a lane source, so the
///   lattice is the same as one with one more lane source. One that pushes on every request is
///   made productive again by each request that follows the pull, so the count stays at 1 and no
///   worker reaches the unproductive park.
/// - Where they only request (costly bodies, the Staged path), a request that issues no frame shows its
///   handle empty as a pull does, so a lane source and a push-only source that does not push are found
///   empty, and the count falls to 0 as it does on the Direct path; one that pushes on every request is
///   the one productive handle.
#[test]
fn a_source_that_only_pushes_is_productive_when_it_pushes() {
    // Never reached in the cycles run.
    const QUIET: u64 = 1 << 40;
    for total in 3..=9 {
        // Cheap bodies, a source that does not push: found empty like the others, every worker parks.
        let lanes = idle_workers(8, total, 0, 0, 250, 100);
        let quiet = idle_workers(8, total - 1, 1, QUIET, 250, 100);
        assert_eq!(
            (lanes.awake, &lanes.productive),
            (0, &vec![0; 8]),
            "{lanes:?}"
        );
        assert_eq!(
            (quiet.awake, &quiet.productive),
            (0, &vec![0; 8]),
            "{quiet:?}"
        );

        // Cheap bodies, a source that pushes on every request: it is the one productive handle, and
        // the unproductive park, which needs none, never comes.
        let pushing = idle_workers(8, total - 1, 1, 1, 250, 100);
        assert_eq!(pushing.productive, [1; 8], "{pushing:?}");
        assert!(
            pushing.parks < lanes.parks,
            "{pushing:?} parks as often as {lanes:?}"
        );

        // Costly bodies: a push-only source that does not push is found empty by its requests like a lane source;
        // one that pushes on every request is the one productive handle.
        let lanes = idle_workers(8, total, 0, 0, 1_200, 100);
        let quiet = idle_workers(8, total - 1, 1, QUIET, 1_200, 100);
        let pushing = idle_workers(8, total - 1, 1, 1, 1_200, 100);
        // (The view of a worker that sits out from its first cycle is the one it began with, so only the
        // first-ranked worker, which always enters its handles, is compared across the lattices.)
        assert_eq!(lanes.productive[0], 0, "{lanes:?}");
        assert_eq!(quiet.productive, lanes.productive, "{quiet:?} {lanes:?}");
        assert_eq!((lanes.awake, quiet.awake), (0, 0), "{quiet:?} {lanes:?}");
        assert_eq!(pushing.productive[0], 1, "{pushing:?}");
        assert!(
            pushing.parks < lanes.parks,
            "{pushing:?} parks as often as {lanes:?}"
        );
    }
}

#[test]
fn body_cost_timed_skips_between_samples_and_stops_watch_on_panic() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let mut cost = BodyCost::new();
    let interval = cost.watch.interval().get();

    // First call is sampled and arms the skip countdown for the remaining `interval - 1` calls.
    assert_eq!(cost.timed(|| 7), 7);
    for i in 1..interval {
        assert_eq!(cost.timed(|| i), i);
    }
    // Countdown reached zero: the next call is sampled again.
    assert!(!cost.watch.try_skip());

    // A panic inside a sampled body still runs the drop guard and resets the watch for future
    // skipped calls instead of leaving the clock running.
    let result = catch_unwind(AssertUnwindSafe(|| {
        cost.timed(|| -> () { panic!("body failed") });
    }));
    assert!(result.is_err());
    assert!(cost.watch.try_skip());
}
