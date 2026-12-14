#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "public-API tests drive background dispatcher and registry threads with gates"
)]

use euhedral_hardware_utils::affinity::controller::AffinityController;
use euhedral_hardware_utils::affinity::executor::{Registry, TaskBinding};
use euhedral_hardware_utils::affinity::{self, ExecutorError};
use euhedral_hardware_utils::monitor::compat::LegacyAdapter;
use euhedral_hardware_utils::monitor::dispatcher::LatestValueDispatcher;
use euhedral_hardware_utils::monitor::engine::{
    SLOW_PERIOD_NS, SLOW_TTL_NS, SampleStateEngine, SlowSampleCache,
};
use euhedral_hardware_utils::monitor::pressure::{PressureState, evaluate};
use euhedral_hardware_utils::monitor::sampling::{
    DetailedSnapshotProvider, FastHardwareSample, Signal, SignalResolution, SignalValidity,
    SlowHardwareSample, SystemSnapshotProvider,
};
use euhedral_hardware_utils::monitor::thread_usage::ThreadUsage;
use euhedral_hardware_utils::monitor::utilization::{
    SystemSnapshot, UtilizationError, sanitize_ratio, sanitize_telemetry,
};
use euhedral_hardware_utils::topology::mapper::TopologyMapper;
use euhedral_hardware_utils::topology::ranges;
use euhedral_hardware_utils::util::cpu_set::CpuSet;
use std::any::Any;
use std::io;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, mpsc};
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

struct NoopBinding {
    binds: AtomicUsize,
}

impl TaskBinding for NoopBinding {
    fn bind(&self, _cpu: usize) -> Option<Box<dyn Any>> {
        self.binds.fetch_add(1, Ordering::AcqRel);
        Some(Box::new(()))
    }

    fn set_affinity(&self, _cpu: usize) -> bool {
        true
    }

    fn release_affinity(&self) {}
}

#[test]
fn cpu_set_from_owned_words_and_topology_ranges() {
    let from_owned = CpuSet::from_owned_words(vec![0b101, 0, 0]);
    assert_eq!(from_owned, CpuSet::from_words(&[0b101]));
    assert_eq!(from_owned.words(), &[0b101]);

    assert_eq!(ranges([]), "");
    assert_eq!(ranges([3]), "3");
    assert_eq!(ranges([0, 1, 2, 5, 7, 8]), "0-2,5,7-8");
    assert_eq!(
        ranges([usize::MAX, 0]),
        format!("{},0", usize::MAX),
        "usize::MAX followed by 0 must not overflow"
    );

    let mapper = TopologyMapper::new();
    assert!(mapper.topology().cpu_count() >= 1);
}

#[test]
fn affinity_registry_and_task_binding_public_api() {
    let controller = AffinityController::new(None, &CpuSet::range(0, 2), 2).unwrap();
    assert_eq!(
        controller.capability(),
        affinity::AffinityCapability::Unsupported
    );

    let binding = Arc::new(NoopBinding {
        binds: AtomicUsize::new(0),
    });
    let registry = Registry::new(Arc::clone(&binding) as Arc<dyn TaskBinding>, |cpu| cpu < 2);

    assert_eq!(registry.entry_count(), 0);
    assert_eq!(
        registry.acquire(2, "bad-cpu").unwrap_err(),
        ExecutorError::InvalidCpu(2)
    );
    assert_eq!(
        registry.acquire(0, "bad\0name").unwrap_err(),
        ExecutorError::InvalidName
    );
    assert!(registry.get(0).unwrap().is_none());

    let exec = registry
        .acquire_within(0, "custom-exec", Duration::MAX)
        .unwrap();
    assert_eq!(registry.entry_count(), 1);
    let second = registry.get(0).unwrap().expect("running executor is found");
    let ran = exec.submit(|| 42u32).unwrap().join().unwrap();
    assert_eq!(ran, 42);
    assert_eq!(binding.binds.load(Ordering::Acquire), 1);

    drop(second);
    drop(exec);
    registry.close_all();
    assert_eq!(registry.entry_count(), 0);
}

#[test]
fn monitor_engine_pressure_compat_and_helpers_public_api() {
    const {
        assert!(SLOW_PERIOD_NS == 5_000_000_000);
        assert!(SLOW_TTL_NS == 15_000_000_000);
    }

    // Refusal contract: zero logical span returns an error rather than panicking.
    assert_eq!(
        SampleStateEngine::new(0, 100_000_000).unwrap_err(),
        UtilizationError::ZeroCpus
    );
    assert_eq!(
        PressureState::new(0).unwrap_err(),
        UtilizationError::ZeroCpus
    );

    // Signal::ratio rejects ratios above 1.0 as transient failures.
    let valid_ratio = Signal::valid(0.5, 100).ratio();
    assert_eq!(valid_ratio.validity(), SignalValidity::Valid);
    assert_eq!(valid_ratio.get(), Some(0.5));
    let over_ratio = Signal::valid(1.5, 100).ratio();
    assert_eq!(over_ratio.validity(), SignalValidity::TransientFailure);

    // Utilization sanitizers.
    assert_eq!(sanitize_ratio(-0.5), 0.0);
    assert_eq!(sanitize_ratio(f64::NAN), 0.0);
    assert_eq!(sanitize_ratio(f64::INFINITY), 0.0);
    assert_eq!(sanitize_ratio(2.5), 1.0);
    assert_eq!(sanitize_ratio(0.25), 0.25);

    assert_eq!(sanitize_telemetry(-1.0), 0.0);
    assert_eq!(sanitize_telemetry(f64::NAN), 0.0);
    assert_eq!(sanitize_telemetry(f64::INFINITY), f64::MAX);
    assert_eq!(sanitize_telemetry(12.5), 12.5);

    // SlowSampleCache public lifecycle.
    let mut cache = SlowSampleCache::default();
    assert!(cache.is_due(1_000));
    cache.anchor_and_store(1_000, SlowHardwareSample::unsupported(1_000, 2));
    assert!(!cache.is_due(2_000));
    let (_, first_res) = cache.resolve(2_000).unwrap();
    assert_eq!(first_res, SignalResolution::Current);
    let (_, second_res) = cache.resolve(3_000).unwrap();
    assert_eq!(second_res, SignalResolution::Cached);
    cache.clear();
    assert!(cache.resolve(3_000).is_none());

    // LegacyAdapter -> SampleStateEngine -> PressureState -> evaluate (including mismatched span).
    struct OneShot(bool);
    impl SystemSnapshotProvider for OneShot {
        fn snapshot(&mut self) -> Option<SystemSnapshot> {
            let at = if self.0 { 2_000_000_000 } else { 1_000_000_000 };
            self.0 = true;
            SystemSnapshot::new(
                at,
                2,
                2.0,
                100_000,
                at as u64 / 2,
                0,
                CpuSet::range(0, 2),
                &[0.2, 0.4],
                1_000,
                500,
                100,
                0,
            )
            .ok()
        }
    }

    let mut adapter = LegacyAdapter::new(OneShot(false));
    let s1 = adapter.sample_fast(1_000_000_000).unwrap();
    let s2 = adapter.sample_fast(2_000_000_000).unwrap();
    assert!(adapter.sample_slow(2_000_000_000).is_none());

    let mut engine = SampleStateEngine::new(2, 200_000_000).unwrap();
    assert_eq!(engine.fast_ttl_ns(), 1_000_000_000);
    assert!(engine.is_slow_due(1_000_000_000));
    engine.process_slow(1_000_000_000, None);
    let _ = engine.process_fast(1_000_000_000, Some(&s1)).unwrap();
    let interval = engine.process_fast(2_000_000_000, Some(&s2)).unwrap();

    // Even a smaller PressureState span evaluates without panicking.
    let mut small_pressure = PressureState::new(1).unwrap();
    let _ = evaluate(&interval, &mut small_pressure, 2_000_000_000);

    let mut pressure = PressureState::new(2).unwrap();
    let util = evaluate(&interval, &mut pressure, 2_000_000_000);
    assert_eq!(util.global_effective_cpus, CpuSet::range(0, 2));
    pressure.clear();
    engine.reset_counter_state();
    engine.clear_all();

    // ThreadUsage module is publicly addressable.
    let _ = ThreadUsage::now();

    let _ = FastHardwareSample::unsupported(0, 1, CpuSet::range(0, 1));
}

#[test]
fn latest_value_dispatcher_public_api() {
    let err = LatestValueDispatcher::<u32>::new("bad\0name")
        .err()
        .expect("NUL thread name is refused");
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);

    let dispatcher = Arc::new(LatestValueDispatcher::<u32>::new("public-dispatcher").unwrap());
    let (tx, rx) = mpsc::channel();
    let in_dispatch = Arc::new(AtomicBool::new(false));
    let weak = Arc::downgrade(&dispatcher);
    let in_dispatch_t = Arc::clone(&in_dispatch);
    let id = dispatcher.add_listener(move |value| {
        if let Some(d) = weak.upgrade() {
            in_dispatch_t.store(d.is_dispatch_thread(), Ordering::Release);
        }
        let _ = tx.send(*value);
    });
    assert!(!dispatcher.is_dispatch_thread());
    dispatcher.offer(7);
    assert_eq!(rx.recv_timeout(HANG_GUARD).unwrap(), 7);
    assert!(in_dispatch.load(Ordering::Acquire));
    assert!(dispatcher.remove_listener(id));
    assert!(!dispatcher.remove_listener(id));

    let hook_ran = Arc::new(AtomicBool::new(false));
    let hook_flag = Arc::clone(&hook_ran);
    dispatcher.begin_close(Some(Box::new(move || {
        hook_flag.store(true, Ordering::Release);
    })));
    wait_until("dispatcher close hook", || {
        hook_ran.load(Ordering::Acquire) && dispatcher.is_closed()
    });

    let detached = LatestValueDispatcher::<u32>::new("detached-dispatcher").unwrap();
    detached.close_detached();
    wait_until("detached dispatcher closes", || detached.is_closed());
}
