use super::*;
use crate::monitor::sampling::SignalValidity;
use crate::topology::source;

#[derive(Default)]
struct Fake {
    usage: Option<ProcessUsage>,
    memory: Option<HostMemory>,
    thermal: Option<i64>,
    low_power: Option<bool>,
}

impl Probe for Fake {
    fn process_usage(&mut self) -> Option<ProcessUsage> {
        self.usage
    }
    fn host_memory(&mut self) -> Option<HostMemory> {
        self.memory
    }
    fn thermal_state(&mut self) -> Option<i64> {
        self.thermal
    }
    fn low_power_mode(&mut self) -> Option<bool> {
        self.low_power
    }
}

fn resources(fake: Fake) -> MacosResources<Fake> {
    MacosResources::with_probe(fake, &source::fallback(4))
}

#[test]
fn ticks_convert_through_the_timebase() {
    assert_eq!(ticks_to_ns(3, 125, 3), 125);
    assert_eq!(ticks_to_ns(1_000_000_000, 1, 1), 1_000_000_000);
    assert_eq!(ticks_to_ns(u64::MAX, 125, 3), u64::MAX);
    assert_eq!(ticks_to_ns(7, 1, 0), 7);
}

#[test]
fn host_memory_counts_inactive_pages_as_reclaimable() {
    let memory = HostMemory::from_pages(100 * 16_384, 16_384, 10, 20, 5);
    assert_eq!(memory.used_bytes, 90 * 16_384);
    assert_eq!(memory.reclaimable_bytes, 25 * 16_384);
    let overcounted = HostMemory::from_pages(10, 1, 8, 9, 9);
    assert_eq!(
        (overcounted.used_bytes, overcounted.reclaimable_bytes),
        (2, 2)
    );
}

#[test]
fn fast_samples_carry_cpu_io_and_host_memory() {
    let mut resources = resources(Fake {
        usage: Some(ProcessUsage {
            cpu_ns: 1_000_000_000,
            io_bytes: Some(4_096),
        }),
        memory: Some(HostMemory::from_pages(1_000, 1, 100, 200, 0)),
        ..Fake::default()
    });
    let sample = resources.sample_fast(7).unwrap();
    assert_eq!(sample.check_shape(), Ok(()));
    assert_eq!(sample.effective_cpus, CpuSet::range(0, 4));
    assert_eq!(sample.productive_cpu_ns.get(), Some(1_000_000_000));
    assert_eq!(sample.io_signals.productive_bytes.get(), Some(4_096));
    assert_eq!(sample.memory_signals.hard_limit_bytes.get(), Some(1_000));
    assert_eq!(sample.memory_signals.usage_bytes.get(), Some(900));
    assert_eq!(sample.memory_signals.inactive_file_bytes.get(), Some(200));
    assert_eq!(
        sample.quota_capacity_cpus.validity(),
        SignalValidity::Unsupported
    );
    assert_eq!(
        sample.scope_quota_throttled_ns.validity(),
        SignalValidity::Unsupported
    );

    let snapshot = resources.snapshot().unwrap();
    assert_eq!(snapshot.quota_cpus, 4.0);
    assert_eq!(
        (snapshot.cpu_usage_ns, snapshot.disk_io_bytes),
        (1_000_000_000, 4_096)
    );
    assert_eq!(snapshot.memory_limit_bytes, 1_000);
}

#[test]
fn failed_reads_are_transient_failures_and_fail_the_snapshot() {
    let mut resources = resources(Fake {
        usage: Some(ProcessUsage {
            cpu_ns: 5,
            io_bytes: None,
        }),
        ..Fake::default()
    });
    let sample = resources.sample_fast(1).unwrap();
    assert_eq!(sample.productive_cpu_ns.get(), Some(5));
    assert_eq!(
        sample.io_signals.productive_bytes.validity(),
        SignalValidity::TransientFailure
    );
    assert_eq!(
        sample.memory_signals.usage_bytes.validity(),
        SignalValidity::TransientFailure
    );
    assert!(resources.snapshot().is_none());
}

#[test]
fn slow_samples_map_the_thermal_state_and_low_power_mode() {
    let mut resources = resources(Fake {
        thermal: Some(2),
        low_power: Some(true),
        ..Fake::default()
    });
    let sample = resources.sample_slow(3).unwrap();
    assert_eq!(sample.check_shape(), Ok(()));
    assert_eq!(
        sample.system_signals.thermal_severity.get(),
        Some(ThermalSeverity::Serious)
    );
    assert_eq!(sample.system_signals.low_power_mode.get(), Some(true));

    resources.probe.thermal = Some(9);
    resources.probe.low_power = None;
    let sample = resources.sample_slow(4).unwrap();
    assert_eq!(
        sample.system_signals.thermal_severity.validity(),
        SignalValidity::TransientFailure
    );
    assert_eq!(
        sample.system_signals.low_power_mode.validity(),
        SignalValidity::Unsupported
    );
    resources.probe.thermal = None;
    let thermal = resources
        .sample_slow(5)
        .unwrap()
        .system_signals
        .thermal_severity;
    assert_eq!(thermal.validity(), SignalValidity::Unsupported);
}
