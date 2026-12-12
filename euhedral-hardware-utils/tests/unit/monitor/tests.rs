use super::*;
use crate::monitor::sampling::{FastHardwareSample, SlowHardwareSample};
use crate::topology::TopologyMapper;
use crate::topology::source::{CoreKind, LogicalCpu, TopologyInput, normalize};
use crate::util::CpuSet;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicUsize};
use std::sync::{Condvar, Mutex, Weak, mpsc};

const SPAN: usize = 2;
const SECOND: i64 = 1_000_000_000;

/// Each snapshot is one second after the previous, with
/// half a CPU of usage and a tenth of throttling per second.
struct Incrementing {
    samples: Arc<AtomicI64>,
}

impl SystemSnapshotProvider for Incrementing {
    fn snapshot(&mut self) -> Option<SystemSnapshot> {
        let sample = self.samples.fetch_add(1, Ordering::SeqCst);
        let elapsed = u64::try_from(sample).unwrap() * SECOND as u64;
        SystemSnapshot::new(
            sample * SECOND,
            SPAN,
            1.0,
            100_000,
            elapsed / 2,
            elapsed / 10,
            CpuSet::range(0, SPAN),
            &[0.0; SPAN],
            1_000,
            600,
            100,
            u64::try_from(sample).unwrap() * 200,
        )
        .ok()
    }
}

/// A clock one second past the most recent snapshot.
struct SampleClock(Arc<AtomicI64>);

impl MonotonicClock for SampleClock {
    fn now_ns(&self) -> i64 {
        self.0.load(Ordering::SeqCst) * SECOND
    }
}

fn incrementing(update: TopologyUpdate) -> (ResourceMonitor, Arc<AtomicI64>) {
    let samples = Arc::new(AtomicI64::new(0));
    let provider = Box::new(LegacyAdapter::new(Incrementing {
        samples: Arc::clone(&samples),
    }));
    let clock = Arc::new(SampleClock(Arc::clone(&samples)));
    let monitor =
        ResourceMonitor::build(SPAN, DEFAULT_PERIOD, provider, clock, false, update).unwrap();
    (monitor, samples)
}

fn no_update() -> TopologyUpdate {
    Box::new(|_| {})
}

fn wait_until(what: &str, condition: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(10);
    while !condition() {
        assert!(Instant::now() < deadline, "timed out waiting for {what}");
        thread::sleep(Duration::from_millis(1));
    }
}

/// A detailed provider driven by a closure.
struct FnProvider<F>(F);

impl<F: FnMut(i64) -> Option<FastHardwareSample> + Send> DetailedSnapshotProvider
    for FnProvider<F>
{
    fn sample_fast(&mut self, requested_at_ns: i64) -> Option<FastHardwareSample> {
        (self.0)(requested_at_ns)
    }

    fn sample_slow(&mut self, _requested_at_ns: i64) -> Option<SlowHardwareSample> {
        None
    }
}

fn quiet(at: i64) -> Option<FastHardwareSample> {
    Some(FastHardwareSample::unsupported(
        at,
        SPAN,
        CpuSet::range(0, SPAN),
    ))
}

fn with_fn_provider(
    provider: impl FnMut(i64) -> Option<FastHardwareSample> + Send + 'static,
    period: Duration,
) -> ResourceMonitor {
    ResourceMonitor::build(
        SPAN,
        period,
        Box::new(FnProvider(provider)),
        Arc::new(SystemClock),
        true,
        no_update(),
    )
    .unwrap()
}

#[test]
fn utilization_before_start_evaluates_once_and_caches() {
    let updates = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&updates);
    let (monitor, samples) = incrementing(Box::new(move |_| {
        counted.fetch_add(1, Ordering::SeqCst);
    }));
    let first = monitor.utilization().unwrap();
    let after_first = samples.load(Ordering::SeqCst);
    assert!(Arc::ptr_eq(&first, &monitor.utilization().unwrap()));
    assert_eq!(samples.load(Ordering::SeqCst), after_first);
    assert_eq!(updates.load(Ordering::SeqCst), 1);
    assert_eq!(monitor.state(), MonitorState::New);
}

#[test]
fn calculates_utilization_from_injected_snapshots() {
    let (monitor, _samples) = incrementing(no_update());
    let captured = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&captured);
    monitor.add_listener(move |utilization| sink.lock().unwrap().push(Arc::clone(utilization)));
    monitor.start().unwrap();
    wait_until("four publications", || captured.lock().unwrap().len() >= 4);
    monitor.close();

    let utilization = captured.lock().unwrap().last().cloned().unwrap();
    assert_eq!(utilization.quota_cpus, 1.0);
    assert!(
        (utilization.quota_cpu_usage - 0.5).abs() < 0.05,
        "{}",
        utilization.quota_cpu_usage
    );
    assert!(
        (utilization.cpu_throttle_ratio - 0.1).abs() < 0.01,
        "{}",
        utilization.cpu_throttle_ratio
    );
    assert_eq!(utilization.global_memory_pool, 1_000);
    assert_eq!(utilization.total_memory_utilization, 0.5);
    assert!(utilization.disk_io_bytes_per_second > 0.0);
    assert_eq!(utilization.global_effective_cpus, CpuSet::range(0, SPAN));
    assert_eq!(monitor.state(), MonitorState::Closed);
}

#[test]
fn a_restart_starts_counters_from_a_new_baseline() {
    // The topology update sees every evaluation; listeners may skip values.
    let captured = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&captured);
    let (monitor, samples) = incrementing(Box::new(move |utilization: &HardwareUtilization| {
        sink.lock()
            .unwrap()
            .push((utilization.timestamp_ns, utilization.quota_cpu_usage))
    }));
    monitor.start().unwrap();
    wait_until("steady usage", || {
        captured
            .lock()
            .unwrap()
            .iter()
            .filter(|&&(_, usage)| usage > 0.4)
            .count()
            >= 2
    });
    monitor.stop();
    wait_until("the reading after the stop", || {
        let raw = monitor.shared.lifecycle.load(Ordering::SeqCst);
        (raw & COALESCED_READ_BIT == 0) && decode_evaluating(raw) == 0
    });
    // The poller is parked, so the next snapshot handed out is the restart's first. Results are
    // stamped by the clock after their snapshot, so the reading after the stop is stamped exactly
    // here and the restart's first evaluation later.
    let restarted_at = samples.load(Ordering::SeqCst) * SECOND;
    monitor.start().unwrap();
    let first_after_restart = || {
        captured
            .lock()
            .unwrap()
            .iter()
            .find(|&&(at, _)| at > restarted_at)
            .map(|&(_, usage)| usage)
    };
    wait_until("an evaluation after restart", || {
        first_after_restart().is_some()
    });
    monitor.close();
    assert_eq!(
        first_after_restart(),
        Some(0.0),
        "the first interval after a restart must be a baseline"
    );
}

#[test]
fn stopped_monitor_parks_and_restarts() {
    let calls = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&calls);
    let monitor = with_fn_provider(
        move |at| {
            counted.fetch_add(1, Ordering::SeqCst);
            quiet(at)
        },
        Duration::from_millis(1),
    );
    monitor.start().unwrap();
    wait_until("sampling", || calls.load(Ordering::SeqCst) >= 3);
    monitor.stop();
    assert_eq!(monitor.state(), MonitorState::Stopped);
    thread::sleep(Duration::from_millis(20));
    let stopped = calls.load(Ordering::SeqCst);
    thread::sleep(Duration::from_millis(50));
    assert_eq!(
        calls.load(Ordering::SeqCst),
        stopped,
        "a stopped monitor kept sampling"
    );
    for _ in 0..3 {
        monitor.start().unwrap();
        let resumed = calls.load(Ordering::SeqCst);
        wait_until("sampling after restart", || {
            calls.load(Ordering::SeqCst) > resumed
        });
        monitor.stop();
    }
    assert!(monitor.close_timeout(Duration::from_secs(5)));
}

#[test]
fn close_from_a_listener_returns() {
    let monitor = Arc::new(with_fn_provider(quiet, Duration::from_millis(1)));
    let (sender, receiver) = mpsc::channel();
    let sender = Mutex::new(sender);
    let weak = Arc::downgrade(&monitor);
    monitor.add_listener(move |_| {
        if let Some(monitor) = weak.upgrade() {
            let closed = monitor.close_timeout(Duration::from_secs(5));
            let _ = sender.lock().unwrap().send(closed);
        }
    });
    monitor.start().unwrap();
    let closed_from_listener = receiver.recv_timeout(Duration::from_secs(10)).unwrap();
    assert!(
        !closed_from_listener,
        "a listener cannot see the monitor fully closed"
    );
    assert!(monitor.close_timeout(Duration::from_secs(5)));
    assert_eq!(monitor.state(), MonitorState::Closed);
}

#[test]
fn close_with_a_blocked_provider_times_out_then_completes() {
    let (entered, entered_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel::<()>();
    let blocked = Arc::new(AtomicBool::new(true));
    let blocking = Arc::clone(&blocked);
    let monitor = with_fn_provider(
        move |at| {
            if blocking.swap(false, Ordering::SeqCst) {
                entered.send(()).unwrap();
                release_rx.recv().unwrap();
            }
            quiet(at)
        },
        Duration::from_millis(1),
    );
    monitor.start().unwrap();
    entered_rx.recv_timeout(Duration::from_secs(10)).unwrap();
    assert!(!monitor.close_timeout(Duration::from_millis(50)));
    assert_eq!(monitor.state(), MonitorState::Closing);
    release.send(()).unwrap();
    assert!(monitor.close_timeout(Duration::from_secs(5)));
    assert_eq!(monitor.state(), MonitorState::Closed);
}

#[test]
fn a_panicking_provider_does_not_kill_the_monitor() {
    let calls = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&calls);
    let monitor = with_fn_provider(
        move |at| {
            if counted.fetch_add(1, Ordering::SeqCst).is_multiple_of(2) {
                panic!("provider failure");
            }
            quiet(at)
        },
        Duration::from_millis(1),
    );
    let published = Arc::new(AtomicUsize::new(0));
    let sink = Arc::clone(&published);
    monitor.add_listener(move |_| {
        sink.fetch_add(1, Ordering::SeqCst);
    });
    monitor.start().unwrap();
    wait_until("publications despite panics", || {
        published.load(Ordering::SeqCst) >= 2
    });
    assert_eq!(monitor.state(), MonitorState::Running);
    assert!(monitor.close_timeout(Duration::from_secs(5)));
}

#[test]
fn close_from_inside_an_evaluation_does_not_deadlock() {
    let slot: Arc<OnceLock<Weak<ResourceMonitor>>> = Arc::new(OnceLock::new());
    let inner = Arc::clone(&slot);
    let monitor = Arc::new(with_fn_provider(
        move |at| {
            if let Some(monitor) = inner.get().and_then(Weak::upgrade) {
                assert!(!monitor.close_timeout(Duration::from_secs(5)));
                // A nested read returns the cached value instead of re-entering the evaluation.
                let _ = monitor.utilization();
            }
            quiet(at)
        },
        Duration::from_millis(1),
    ));
    slot.set(Arc::downgrade(&monitor)).unwrap();
    monitor.start().unwrap();
    wait_until("the self-close", || {
        monitor.state() != MonitorState::Running
    });
    assert!(monitor.close_timeout(Duration::from_secs(5)));
}

#[test]
fn closed_monitors_reject_start_and_publish_nothing() {
    let monitor = with_fn_provider(quiet, Duration::from_millis(1));
    monitor.close();
    assert!(matches!(monitor.start(), Err(MonitorError::Closed)));
    assert!(monitor.utilization().is_none());
    monitor.close();
}

#[test]
fn invalid_periods_are_rejected() {
    let build = |period| {
        ResourceMonitor::build(
            SPAN,
            period,
            Box::new(FnProvider(quiet)),
            Arc::new(SystemClock),
            true,
            no_update(),
        )
    };
    assert!(matches!(
        build(Duration::ZERO),
        Err(MonitorError::InvalidPeriod(_))
    ));
    assert!(matches!(
        build(Duration::MAX),
        Err(MonitorError::InvalidPeriod(_))
    ));
}

#[test]
fn the_poller_exits_when_dropped() {
    let monitor = with_fn_provider(quiet, Duration::from_millis(1));
    monitor.start().unwrap();
    let shared = Arc::clone(&monitor.shared);
    drop(monitor);
    let deadline = Instant::now() + Duration::from_secs(10);
    while decode_poller_alive(shared.lifecycle.load(Ordering::SeqCst)) {
        assert!(
            Instant::now() < deadline,
            "the poller never exited after the monitor was dropped"
        );
        thread::yield_now();
    }
    assert_eq!(state_of(&shared), MonitorState::Closed);
}

fn state_of(shared: &Shared) -> MonitorState {
    decode_state(shared.lifecycle.load(Ordering::SeqCst))
}

#[cfg(debug_assertions)]
mod hot_drop {
    use super::*;
    use std::cell::Cell;
    use std::panic::Location;

    static VIOLATIONS: AtomicUsize = AtomicUsize::new(0);
    /// The hook is process-wide, so the tests that install it take turns.
    static TURN: Mutex<()> = Mutex::new(());

    thread_local! {
        static WATCHED: Cell<bool> = const { Cell::new(false) };
    }

    /// Counts the violations of the watching thread; any other thread's is not a test's to swallow.
    fn record(at: &'static Location<'static>) {
        if WATCHED.with(Cell::get) {
            VIOLATIONS.fetch_add(1, Ordering::SeqCst);
        } else {
            HotScope::report_default(at);
        }
    }

    /// The lifecycle locks taken while `body` runs inside a hot scope.
    pub(super) fn locks_taken_in_a_hot_scope(body: impl FnOnce()) -> usize {
        let _turn = TURN
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        VIOLATIONS.store(0, Ordering::SeqCst);
        let _hook = HotScope::install_violation_hook(record);
        WATCHED.with(|watched| watched.set(true));
        {
            let _hot = HotScope::enter();
            body();
        }
        WATCHED.with(|watched| watched.set(false));
        VIOLATIONS.load(Ordering::SeqCst)
    }
}

#[cfg(debug_assertions)]
#[test]
fn dropping_a_started_monitor_in_a_hot_scope_takes_no_lifecycle_lock() {
    let monitor = with_fn_provider(quiet, Duration::from_millis(1));
    monitor.start().unwrap();
    let shared = Arc::clone(&monitor.shared);
    let taken = hot_drop::locks_taken_in_a_hot_scope(|| drop(monitor));
    assert_eq!(taken, 0, "the drop took a lifecycle lock");
    let deadline = Instant::now() + Duration::from_secs(10);
    while decode_poller_alive(shared.lifecycle.load(Ordering::SeqCst)) {
        assert!(
            Instant::now() < deadline,
            "the poller never exited after the drop"
        );
        thread::yield_now();
    }
}

#[cfg(debug_assertions)]
#[test]
fn dropping_a_monitor_never_started_in_a_hot_scope_takes_no_lifecycle_lock() {
    let monitor = with_fn_provider(quiet, Duration::from_millis(1));
    let taken = hot_drop::locks_taken_in_a_hot_scope(|| drop(monitor));
    assert_eq!(taken, 0, "the drop took a lifecycle lock");
}

#[test]
fn a_regressing_clock_reanchors_instead_of_stalling() {
    struct Backwards(AtomicI64);
    impl MonotonicClock for Backwards {
        fn now_ns(&self) -> i64 {
            // Jumps back by an hour every 64 readings.
            let reading = self.0.fetch_add(1, Ordering::SeqCst);
            (reading % 64) * 10_000_000 - (reading / 64) * 3_600 * SECOND
        }
    }
    let calls = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&calls);
    let provider = FnProvider(move |at| {
        counted.fetch_add(1, Ordering::SeqCst);
        quiet(at)
    });
    let monitor = ResourceMonitor::build(
        SPAN,
        Duration::from_millis(1),
        Box::new(provider),
        Arc::new(Backwards(AtomicI64::new(0))),
        true,
        no_update(),
    )
    .unwrap();
    monitor.start().unwrap();
    wait_until("sampling across clock regressions", || {
        calls.load(Ordering::SeqCst) >= 20
    });
    assert!(monitor.close_timeout(Duration::from_secs(5)));
}

/// One-shot deadline-bounded gate for deterministic interleaving tests.
struct Gate {
    open: Mutex<bool>,
    cv: Condvar,
}

impl Gate {
    fn new() -> Self {
        Self {
            open: Mutex::new(false),
            cv: Condvar::new(),
        }
    }

    fn open(&self) {
        let mut flag = self.open.lock().unwrap();
        *flag = true;
        self.cv.notify_all();
    }

    fn wait_until(&self, deadline: Instant, what: &str) {
        let mut flag = self.open.lock().unwrap();
        while !*flag {
            let remaining = deadline.saturating_duration_since(Instant::now());
            assert!(!remaining.is_zero(), "timed out waiting for {what}");
            let (next, _) = self.cv.wait_timeout(flag, remaining).unwrap();
            flag = next;
        }
    }
}

struct StopOnDrop<'a>(&'a AtomicBool);

impl StopOnDrop<'_> {
    fn disarm(self) {
        mem::forget(self);
    }
}

impl Drop for StopOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

#[test]
fn monitor_state_discriminants_round_trip() {
    let all = [
        (MonitorState::New, 0u8),
        (MonitorState::Starting, 1),
        (MonitorState::Running, 2),
        (MonitorState::Stopped, 3),
        (MonitorState::Closing, 4),
        (MonitorState::Closed, 5),
    ];
    for (variant, expected) in all {
        assert_eq!(variant as u8, expected);
        assert_eq!(MonitorState::from_u8(expected), Some(variant));
    }
    for invalid in 6u8..=u8::MAX {
        assert_eq!(MonitorState::from_u8(invalid), None);
    }
}

#[test]
fn stop_and_start_while_polling_never_lose_a_transition() {
    let deadline = Instant::now() + Duration::from_secs(15);
    let (monitor, samples) = incrementing(no_update());
    monitor.start().unwrap();

    // Drive repeated stop/start cycles while the unpaced poller is actively ticking, verifying
    // each stop finishes its coalesced read and each start resumes sampling.
    for cycle in 0..16 {
        let before_tick = samples.load(Ordering::SeqCst);
        wait_until("poller advances while running", || {
            samples.load(Ordering::SeqCst) > before_tick
        });
        monitor.stop();
        assert_eq!(monitor.state(), MonitorState::Stopped);
        wait_until("coalesced read finishes after stop", || {
            let raw = monitor.shared.lifecycle.load(Ordering::SeqCst);
            decode_state(raw) == MonitorState::Stopped
                && (raw & COALESCED_READ_BIT == 0)
                && decode_evaluating(raw) == 0
        });
        // A redundant stop while already stopped is a safe no-op.
        monitor.stop();
        assert_eq!(monitor.state(), MonitorState::Stopped);

        let before_resume = samples.load(Ordering::SeqCst);
        monitor.start().unwrap();
        assert_eq!(monitor.state(), MonitorState::Running);
        wait_until("poller resumes after start", || {
            samples.load(Ordering::SeqCst) > before_resume
        });
        assert!(Instant::now() < deadline, "stalled on cycle {cycle}");
    }

    // Concurrent stop/start storm from two peer threads while the poller runs; after joining, a
    // final start must leave the monitor running and sampling.
    let stop_flag = AtomicBool::new(false);
    let toggles = 64usize;
    thread::scope(|scope| {
        let monitor_a = &monitor;
        let monitor_b = &monitor;
        let stop_flag_ref = &stop_flag;
        scope.spawn(move || {
            let stop_guard = StopOnDrop(stop_flag_ref);
            for _ in 0..toggles {
                if stop_flag_ref.load(Ordering::Acquire) {
                    return;
                }
                monitor_a.stop();
                thread::yield_now();
            }
            stop_guard.disarm();
        });
        scope.spawn(move || {
            let stop_guard = StopOnDrop(stop_flag_ref);
            for _ in 0..toggles {
                if stop_flag_ref.load(Ordering::Acquire) {
                    return;
                }
                monitor_b.start().unwrap();
                thread::yield_now();
            }
            stop_guard.disarm();
        });
    });

    monitor.start().unwrap();
    assert_eq!(monitor.state(), MonitorState::Running);
    let after_storm = samples.load(Ordering::SeqCst);
    wait_until("poller keeps ticking after concurrent stop/start", || {
        samples.load(Ordering::SeqCst) > after_storm
    });
    assert!(monitor.close_timeout(Duration::from_secs(5)));
    assert_eq!(monitor.state(), MonitorState::Closed);
}

#[test]
fn close_racing_an_in_flight_evaluation_waits_until_evaluation_finishes() {
    let deadline = Instant::now() + Duration::from_secs(15);
    let entered = Arc::new(Gate::new());
    let release = Arc::new(Gate::new());
    let entered_p = Arc::clone(&entered);
    let release_p = Arc::clone(&release);
    let first = AtomicBool::new(true);
    let monitor = Arc::new(
        ResourceMonitor::build(
            SPAN,
            DEFAULT_PERIOD,
            Box::new(FnProvider(move |at| {
                if first.swap(false, Ordering::SeqCst) {
                    entered_p.open();
                    release_p.wait_until(deadline, "release blocked evaluation");
                }
                quiet(at)
            })),
            Arc::new(SystemClock),
            false,
            no_update(),
        )
        .unwrap(),
    );
    monitor.start().unwrap();
    entered.wait_until(deadline, "poller enters gated provider");

    let close_done = Arc::new(Gate::new());
    let close_done_t = Arc::clone(&close_done);
    let monitor_t = Arc::clone(&monitor);
    thread::scope(|scope| {
        scope.spawn(move || {
            monitor_t.close();
            close_done_t.open();
        });
        wait_until("monitor transitions to Closing", || {
            monitor.state() == MonitorState::Closing
        });
        assert!(
            !*close_done.open.lock().unwrap(),
            "close must not complete while an evaluation is in flight"
        );
        let raw = monitor.shared.lifecycle.load(Ordering::SeqCst);
        assert_eq!(decode_evaluating(raw), 1);
        release.open();
        close_done.wait_until(deadline, "close completes after evaluation finishes");
    });

    assert_eq!(monitor.state(), MonitorState::Closed);
    let raw = monitor.shared.lifecycle.load(Ordering::SeqCst);
    assert_eq!(decode_evaluating(raw), 0);
    assert!(!decode_poller_alive(raw));
}

#[test]
fn an_on_demand_read_during_a_tick_returns_the_last_value_without_waiting() {
    let deadline = Instant::now() + Duration::from_secs(15);

    // Case 1: tick 1 publishes a value; tick 2 blocks in the gated provider holding the evaluation
    // claim. Both `utilization()` and an on-demand `evaluate_and_publish(false)` return
    // immediately without waiting and preserve the last published value.
    let call_count = Arc::new(AtomicUsize::new(0));
    let call_count_p = Arc::clone(&call_count);
    let entered_second = Arc::new(Gate::new());
    let entered_second_p = Arc::clone(&entered_second);
    let release_second = Arc::new(Gate::new());
    let release_second_p = Arc::clone(&release_second);
    let clock_step = Arc::new(AtomicI64::new(1));
    let clock_step_p = Arc::clone(&clock_step);
    let monitor = ResourceMonitor::build(
        SPAN,
        DEFAULT_PERIOD,
        Box::new(FnProvider(move |at| {
            let call = call_count_p.fetch_add(1, Ordering::SeqCst);
            clock_step_p.fetch_add(1, Ordering::SeqCst);
            if call == 1 {
                entered_second_p.open();
                release_second_p.wait_until(deadline, "release second tick");
            }
            quiet(at)
        })),
        Arc::new(SampleClock(Arc::clone(&clock_step))),
        false,
        no_update(),
    )
    .unwrap();
    monitor.start().unwrap();
    entered_second.wait_until(deadline, "poller enters second tick");

    let first_value = monitor
        .utilization()
        .expect("first tick published before second tick entered");
    // Direct on-demand evaluation while the second tick holds the ClaimCell must coalesce and
    // return immediately without blocking or taking a lock.
    {
        let _hot = HotScope::enter();
        monitor.shared.evaluate_and_publish(false);
    }
    let again = monitor.utilization().expect("last value stays published");
    assert!(Arc::ptr_eq(&first_value, &again));
    release_second.open();
    assert!(monitor.close_timeout(Duration::from_secs(5)));

    // Case 2: tick 1 blocks before any value is published (`last == None`); monitor transitions to
    // `Stopped` and another thread calls `utilization()`. It must coalesce on `ClaimCell` and
    // return `None` immediately rather than blocking on the evaluation lock.
    let entered_first = Arc::new(Gate::new());
    let entered_first_p = Arc::clone(&entered_first);
    let release_first = Arc::new(Gate::new());
    let release_first_p = Arc::clone(&release_first);
    let gate_once = AtomicBool::new(true);
    let monitor_empty = ResourceMonitor::build(
        SPAN,
        DEFAULT_PERIOD,
        Box::new(FnProvider(move |at| {
            if gate_once.swap(false, Ordering::SeqCst) {
                entered_first_p.open();
                release_first_p.wait_until(deadline, "release first tick");
            }
            quiet(at)
        })),
        Arc::new(SystemClock),
        false,
        no_update(),
    )
    .unwrap();
    monitor_empty.start().unwrap();
    entered_first.wait_until(deadline, "poller enters first tick");
    monitor_empty.stop();
    assert_eq!(monitor_empty.state(), MonitorState::Stopped);
    assert!(
        monitor_empty.utilization().is_none(),
        "on-demand read must not block while a tick holds the claim"
    );
    release_first.open();
    assert!(monitor_empty.close_timeout(Duration::from_secs(5)));
}

#[test]
fn utilization_mailbox_publishes_replaces_and_drains_without_leaking() {
    let (monitor, _samples) = incrementing(no_update());
    let make = |timestamp_ns| {
        Arc::new(HardwareUtilization::new(HardwareUtilizationParts {
            timestamp_ns,
            global_effective_cpus: CpuSet::range(0, SPAN),
            ..Default::default()
        }))
    };

    let u1 = make(10);
    let w1 = Arc::downgrade(&u1);
    let u2 = make(20);
    let w2 = Arc::downgrade(&u2);
    {
        let _hot = HotScope::enter();
        monitor.shared.publish_utilization(u1);
        assert_eq!(w1.strong_count(), 1);
        // Replacing an undrained box frees the superseded Arc immediately.
        monitor.shared.publish_utilization(u2);
        assert_eq!(w1.strong_count(), 0);
        assert_eq!(w2.strong_count(), 1);
    }

    // Cold read drains `latest_pending` into `last` and returns `u2`.
    let read = monitor.utilization().expect("mailbox held u2");
    assert_eq!(read.timestamp_ns, 20);
    assert!(
        monitor
            .shared
            .latest_pending
            .load(Ordering::Acquire)
            .is_null()
    );
    drop(read);
    assert_eq!(w2.strong_count(), 1, "retained in cold `last` cache");

    // Leave `u3` undrained in `latest_pending` and drop the monitor: `Shared::drop` must free it.
    let u3 = make(30);
    let w3 = Arc::downgrade(&u3);
    {
        let _hot = HotScope::enter();
        monitor.shared.publish_utilization(u3);
    }
    assert!(
        !monitor
            .shared
            .latest_pending
            .load(Ordering::Acquire)
            .is_null()
    );
    let shared_weak = Arc::downgrade(&monitor.shared);
    drop(monitor);
    // Wait for the dispatcher's close hook to drop its transient `Arc<Shared>` and for
    // `Shared::drop` and `Shared.last` to finish freeing the cached and undrained values
    // (`Arc::drop` decrements `strong_count` to 0 before running `drop_slow`).
    let deadline = Instant::now() + Duration::from_secs(10);
    while shared_weak.strong_count() > 0 || w2.strong_count() > 0 || w3.strong_count() > 0 {
        assert!(
            Instant::now() < deadline,
            "timed out waiting for Shared and its utilization boxes to drop \
             (shared={}, last={}, latest_pending={})",
            shared_weak.strong_count(),
            w2.strong_count(),
            w3.strong_count()
        );
        thread::yield_now();
    }
    assert_eq!(
        w2.strong_count(),
        0,
        "cold `last` cache dropped with monitor"
    );
    assert_eq!(
        w3.strong_count(),
        0,
        "Shared::drop must free undrained `latest_pending` box"
    );
}

#[test]
fn utilization_reads_during_ticks_see_a_whole_value() {
    let deadline = Instant::now() + Duration::from_secs(30);
    let (monitor, _samples) = incrementing(no_update());
    monitor.start().unwrap();
    wait_until("first published utilization", || {
        monitor.utilization().is_some()
    });

    let stop = AtomicBool::new(false);
    let expected_cpus = CpuSet::range(0, SPAN);
    let target_distinct = if cfg!(miri) { 4usize } else { 32usize };
    let readers = if cfg!(miri) { 2usize } else { 4usize };

    thread::scope(|scope| {
        for reader_id in 0..readers {
            let monitor = &monitor;
            let stop = &stop;
            let expected_cpus = expected_cpus.clone();
            scope.spawn(move || {
                let stop_guard = StopOnDrop(stop);
                let mut prev_ts = i64::MIN;
                let mut distinct = 0usize;
                while distinct < target_distinct && !stop.load(Ordering::Acquire) {
                    assert!(
                        Instant::now() < deadline,
                        "reader {reader_id} timed out observing distinct publications"
                    );
                    let util = monitor
                        .utilization()
                        .expect("published utilization never reverts to None");
                    assert_eq!(util.quota_cpus, 1.0);
                    assert_eq!(util.global_memory_pool, 1_000);
                    assert_eq!(util.global_effective_cpus, expected_cpus);
                    assert!(
                        util.timestamp_ns >= prev_ts,
                        "reader {reader_id} observed timestamp regression: {} < {}",
                        util.timestamp_ns,
                        prev_ts
                    );
                    if util.timestamp_ns > prev_ts {
                        prev_ts = util.timestamp_ns;
                        distinct += 1;
                    }
                    thread::yield_now();
                }
                stop_guard.disarm();
            });
        }
    });

    assert!(monitor.close_timeout(Duration::from_secs(5)));
}

#[test]
fn ticks_take_no_lock_inside_a_hot_scope() {
    let deadline = Instant::now() + Duration::from_secs(15);
    let topology = normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus: vec![
            LogicalCpu {
                id: 0,
                socket_key: "linux:package:0000000000".to_string(),
                die_key: "linux:die:0000000000".to_string(),
                core_key: "linux:core:0000000000".to_string(),
                kind: CoreKind::Unknown,
            },
            LogicalCpu {
                id: 1,
                socket_key: "linux:package:0000000000".to_string(),
                die_key: "linux:die:0000000000".to_string(),
                core_key: "linux:core:0000000001".to_string(),
                kind: CoreKind::Unknown,
            },
        ],
        caches: Vec::new(),
    })
    .unwrap();
    let mapper = Arc::new(TopologyMapper::with_topology(
        topology,
        &CpuSet::range(0, SPAN),
    ));
    let samples = Arc::new(AtomicI64::new(0));
    let mut inner = LegacyAdapter::new(Incrementing {
        samples: Arc::clone(&samples),
    });
    let poller_armed = Arc::new(AtomicBool::new(false));
    let poller_armed_u = Arc::clone(&poller_armed);
    let ticked = Arc::new(Gate::new());
    let ticked_u = Arc::clone(&ticked);
    let mapper_u = Arc::clone(&mapper);
    let monitor = ResourceMonitor::build(
        SPAN,
        DEFAULT_PERIOD,
        Box::new(FnProvider(move |at| {
            let _hot = HotScope::enter();
            inner.sample_fast(at)
        })),
        Arc::new(SampleClock(Arc::clone(&samples))),
        false,
        Box::new(move |utilization| {
            {
                let _hot = HotScope::enter();
                mapper_u.update_from(utilization);
            }
            if poller_armed_u.load(Ordering::Acquire) {
                ticked_u.open();
            }
        }),
    )
    .unwrap();

    // Direct tick + state/version queries + legacy system_snapshot inside a hot scope.
    {
        let _hot = HotScope::enter();
        monitor.shared.evaluate_and_publish(true);
        assert_eq!(monitor.state(), MonitorState::New);
        assert_eq!(mapper.global_version(), 1);
        let _ = system_snapshot();
    }
    let samples_after_direct = samples.load(Ordering::SeqCst);
    assert!(monitor.utilization().is_some());
    assert_eq!(mapper.effective_cpus(), CpuSet::range(0, SPAN));

    // Real poller thread running ticks whose provider and topology update enter HotScope.
    poller_armed.store(true, Ordering::Release);
    monitor.start().unwrap();
    ticked.wait_until(deadline, "poller tick inside hot scope");
    assert!(
        samples.load(Ordering::SeqCst) > samples_after_direct,
        "poller thread must execute at least one tick"
    );
    {
        let _hot = HotScope::enter();
        assert_eq!(mapper.global_version(), 1);
    }
    assert!(monitor.utilization().is_some());
    assert_eq!(mapper.effective_cpus(), CpuSet::range(0, SPAN));
    assert!(monitor.close_timeout(Duration::from_secs(5)));
}

#[test]
fn evaluation_during_tls_teardown_does_not_leak_count_or_wedge_close() {
    struct OnThreadExit {
        monitor: Arc<ResourceMonitor>,
        tls_destroyed: Arc<AtomicBool>,
        panicked: Arc<AtomicBool>,
        ran: Arc<AtomicBool>,
    }

    impl Drop for OnThreadExit {
        fn drop(&mut self) {
            self.tls_destroyed
                .store(EVALUATING.try_with(|_| ()).is_err(), Ordering::Relaxed);
            let eval_result = catch_unwind(AssertUnwindSafe(|| {
                self.monitor.shared.evaluate_and_publish(false);
            }));
            let in_eval_result =
                catch_unwind(AssertUnwindSafe(|| self.monitor.shared.in_evaluation()));
            let util_result = catch_unwind(AssertUnwindSafe(|| self.monitor.utilization()));
            if eval_result.is_err() || in_eval_result.is_err() || util_result.is_err() {
                self.panicked.store(true, Ordering::SeqCst);
            }
            self.ran.store(true, Ordering::SeqCst);
        }
    }

    thread_local! {
        static TEARDOWN_HOOK: RefCell<Option<OnThreadExit>> = const { RefCell::new(None) };
    }

    let (monitor, _samples) = incrementing(no_update());
    let monitor = Arc::new(monitor);
    let tls_destroyed = Arc::new(AtomicBool::new(false));
    let panicked = Arc::new(AtomicBool::new(false));
    let ran = Arc::new(AtomicBool::new(false));

    let monitor_t = Arc::clone(&monitor);
    let tls_destroyed_t = Arc::clone(&tls_destroyed);
    let panicked_t = Arc::clone(&panicked);
    let ran_t = Arc::clone(&ran);
    thread::spawn(move || {
        // Register `TEARDOWN_HOOK` before touching `EVALUATING` so LIFO TLS destruction drops
        // `EVALUATING` first, then runs `OnThreadExit::drop` after `EVALUATING` is destroyed.
        TEARDOWN_HOOK.with(|slot| {
            *slot.borrow_mut() = Some(OnThreadExit {
                monitor: Arc::clone(&monitor_t),
                tls_destroyed: tls_destroyed_t,
                panicked: panicked_t,
                ran: ran_t,
            });
        });
        assert!(!monitor_t.shared.in_evaluation());
    })
    .join()
    .unwrap();

    assert!(ran.load(Ordering::SeqCst));
    let leaked = decode_evaluating(monitor.shared.lifecycle.load(Ordering::SeqCst));
    if leaked != 0 {
        // Avoid hanging in `ResourceMonitor::drop` while unwinding the failure below.
        mem::forget(monitor);
        panic!("evaluating count leaked after TLS-teardown evaluation: {leaked}");
    }
    assert!(
        tls_destroyed.load(Ordering::Relaxed),
        "EVALUATING TLS must be destroyed before OnThreadExit::drop runs"
    );
    assert!(
        !panicked.load(Ordering::SeqCst),
        "evaluation during TLS teardown must not panic on AccessError"
    );
    assert!(monitor.close_timeout(Duration::from_secs(5)));
    assert_eq!(monitor.state(), MonitorState::Closed);
}

#[test]
fn resource_monitor_is_send_and_sync() {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<ResourceMonitor>();
}
