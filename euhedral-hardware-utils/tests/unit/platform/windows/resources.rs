use super::*;
use crate::monitor::sampling::SignalValidity;
use crate::topology::source;

struct Fake {
    cap: Reading<f64>,
    cpu: Option<u64>,
    memory: Option<Memory>,
    io: Option<u64>,
    cpus: Option<CpuSet>,
    saver: Reading<bool>,
}

impl Default for Fake {
    fn default() -> Self {
        Self {
            cap: Reading::Unsupported,
            cpu: Some(0),
            memory: Some(Memory {
                limit_bytes: 0,
                usage_bytes: 0,
            }),
            io: Some(0),
            cpus: None,
            saver: Reading::Unsupported,
        }
    }
}

impl Probe for Fake {
    fn cpu_rate_cap(&mut self) -> Reading<f64> {
        self.cap
    }
    fn cpu_time_ns(&mut self) -> Option<u64> {
        self.cpu
    }
    fn memory(&mut self) -> Option<Memory> {
        self.memory
    }
    fn io_bytes(&mut self) -> Option<u64> {
        self.io
    }
    fn process_cpus(&mut self) -> Option<CpuSet> {
        self.cpus.clone()
    }
    fn battery_saver(&mut self) -> Reading<bool> {
        self.saver
    }
}

fn resources(fake: Fake) -> WindowsResources<Fake> {
    WindowsResources::with_probe(fake, &source::fallback(8))
}

#[test]
fn a_job_cap_is_a_fractional_quota_of_every_processor() {
    let mut resources = resources(Fake {
        cap: Reading::Value(0.0625),
        cpu: Some(2_000),
        memory: Some(Memory {
            limit_bytes: 1 << 30,
            usage_bytes: 1 << 29,
        }),
        io: Some(512),
        cpus: Some(CpuSet::range(2, 12)),
        ..Fake::default()
    });
    let sample = resources.sample_fast(5).unwrap();
    assert_eq!(sample.check_shape(), Ok(()));
    assert_eq!(sample.quota_capacity_cpus.get(), Some(0.5));
    assert_eq!(sample.effective_cpus, CpuSet::range(2, 8));
    assert_eq!(sample.productive_cpu_ns.get(), Some(2_000));
    assert_eq!(sample.io_signals.productive_bytes.get(), Some(512));
    assert_eq!(sample.memory_signals.hard_limit_bytes.get(), Some(1 << 30));
    assert_eq!(sample.memory_signals.usage_bytes.get(), Some(1 << 29));
    assert_eq!(
        sample.scope_quota_throttled_ns.validity(),
        SignalValidity::Unsupported
    );
    assert_eq!(
        sample.quota_period_ns.validity(),
        SignalValidity::Unsupported
    );
    assert!(sample.cpu_signals.iter().all(
        |cpu| cpu.reported_scheduler_stall_ratio.validity() == SignalValidity::Unsupported
    ));

    let snapshot = resources.snapshot().unwrap();
    assert_eq!((snapshot.quota_cpus, snapshot.cpu_usage_ns), (0.5, 2_000));
}

#[test]
fn without_a_job_the_quota_is_unsupported_and_cpus_default_to_the_topology() {
    let mut resources = resources(Fake::default());
    let sample = resources.sample_fast(1).unwrap();
    assert_eq!(
        sample.quota_capacity_cpus.validity(),
        SignalValidity::Unsupported
    );
    assert_eq!(sample.effective_cpus, CpuSet::range(0, 8));
    assert_eq!(resources.snapshot().unwrap().quota_cpus, 8.0);
}

#[test]
fn failed_reads_are_transient_failures() {
    let mut resources = resources(Fake {
        cap: Reading::Failed,
        cpu: None,
        memory: None,
        io: None,
        ..Fake::default()
    });
    let sample = resources.sample_fast(1).unwrap();
    for validity in [
        sample.quota_capacity_cpus.validity(),
        sample.productive_cpu_ns.validity(),
        sample.io_signals.productive_bytes.validity(),
        sample.memory_signals.hard_limit_bytes.validity(),
        sample.memory_signals.usage_bytes.validity(),
    ] {
        assert_eq!(validity, SignalValidity::TransientFailure);
    }
    assert!(resources.snapshot().is_none());
}

#[test]
fn battery_saver_is_the_low_power_signal() {
    let mut resources = resources(Fake {
        saver: Reading::Value(true),
        ..Fake::default()
    });
    let sample = resources.sample_slow(2).unwrap();
    assert_eq!(sample.check_shape(), Ok(()));
    assert_eq!(sample.system_signals.low_power_mode.get(), Some(true));
    assert_eq!(
        sample.system_signals.thermal_severity.validity(),
        SignalValidity::Unsupported
    );
}
