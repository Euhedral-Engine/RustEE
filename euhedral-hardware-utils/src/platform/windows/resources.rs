//! Windows resources (upstream `WindowsResources`).
//!
//! Inside a job object the scope is the job: its CPU rate cap is the quota, its accounting gives the
//! CPU time, and its memory limit is the hard limit. Outside one the scope is this process for CPU
//! and I/O and the host for memory. The process's I/O transfer counters are the productive I/O; they
//! include network and device I/O as well as disk. Windows reports no scheduler wait, stall,
//! throttling or reclaim, so those signals are unsupported; the power slow signal is Battery Saver.

use crate::monitor::sampling::{
    DetailedSnapshotProvider, FastHardwareSample, Signal, SignalValue, SlowHardwareSample,
    SystemSnapshotProvider,
};
use crate::monitor::{SystemSnapshot, monotonic_now_ns};
use crate::topology::Topology;
use crate::util::CpuSet;

/// One read of a value the host may not provide.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Reading<T> {
    Value(T),
    /// The host does not have it, such as a CPU cap outside a job.
    Unsupported,
    Failed,
}

impl<T: SignalValue> Reading<T> {
    fn signal(self, at: i64) -> Signal<T> {
        match self {
            Reading::Value(value) => Signal::valid(value, at),
            Reading::Unsupported => Signal::unsupported(at),
            Reading::Failed => Signal::transient_failure(at),
        }
    }
}

/// The memory limit of the scope and the usage it applies to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Memory {
    pub(crate) limit_bytes: u64,
    pub(crate) usage_bytes: u64,
}

/// The system reads behind [`WindowsResources`].
pub(crate) trait Probe: Send {
    /// The job's hard CPU rate cap, as a fraction of every processor in the system.
    fn cpu_rate_cap(&mut self) -> Reading<f64>;

    /// Cumulative CPU time of the scope, ns.
    fn cpu_time_ns(&mut self) -> Option<u64>;

    fn memory(&mut self) -> Option<Memory>;

    /// Cumulative bytes transferred by the process's I/O.
    fn io_bytes(&mut self) -> Option<u64>;

    /// The CPUs the process may run on, as logical CPU ids.
    fn process_cpus(&mut self) -> Option<CpuSet>;

    /// Whether Battery Saver is on.
    fn battery_saver(&mut self) -> Reading<bool>;
}

/// Detailed and legacy samples of this process or its job.
pub(crate) struct WindowsResources<P> {
    probe: P,
    span: usize,
    cpus: CpuSet,
}

#[cfg(windows)]
impl WindowsResources<super::system::SystemProbe> {
    pub(crate) fn new(topology: &Topology) -> Self {
        Self::with_probe(super::system::SystemProbe::new(), topology)
    }
}

impl<P: Probe> WindowsResources<P> {
    pub(crate) fn with_probe(probe: P, topology: &Topology) -> Self {
        Self {
            probe,
            span: topology.cpu_span(),
            cpus: topology.cpu_set().clone(),
        }
    }

    fn sample_fast_at(&mut self, at: i64) -> FastHardwareSample {
        let effective = self
            .probe
            .process_cpus()
            .map(|cpus| cpus.intersection(&self.cpus))
            .filter(|cpus| !cpus.is_empty())
            .unwrap_or_else(|| self.cpus.clone());
        let mut sample = FastHardwareSample::unsupported(at, self.span, effective);
        let processors = self.cpus.len() as f64;
        sample.quota_capacity_cpus = match self.probe.cpu_rate_cap() {
            Reading::Value(fraction) => Reading::Value(fraction * processors),
            other => other,
        }
        .signal(at);
        let counter = |value: Option<u64>| {
            value.map_or_else(|| Signal::transient_failure(at), |v| Signal::valid(v, at))
        };
        sample.productive_cpu_ns = counter(self.probe.cpu_time_ns());
        sample.io_signals.productive_bytes = counter(self.probe.io_bytes());
        let memory = self.probe.memory();
        sample.memory_signals.hard_limit_bytes = counter(memory.map(|memory| memory.limit_bytes));
        sample.memory_signals.usage_bytes = counter(memory.map(|memory| memory.usage_bytes));
        sample
    }

    fn sample_slow_at(&mut self, at: i64) -> SlowHardwareSample {
        let mut sample = SlowHardwareSample::unsupported(at, self.span);
        sample.system_signals.low_power_mode = self.probe.battery_saver().signal(at);
        sample
    }
}

impl<P: Probe> DetailedSnapshotProvider for WindowsResources<P> {
    fn sample_fast(&mut self, requested_at_ns: i64) -> Option<FastHardwareSample> {
        Some(self.sample_fast_at(requested_at_ns))
    }

    fn sample_slow(&mut self, requested_at_ns: i64) -> Option<SlowHardwareSample> {
        Some(self.sample_slow_at(requested_at_ns))
    }
}

/// Snapshots carry cumulative values only, so they need no interval state of their own.
impl<P: Probe> SystemSnapshotProvider for WindowsResources<P> {
    fn snapshot(&mut self) -> Option<SystemSnapshot> {
        let sample = self.sample_fast_at(monotonic_now_ns());
        crate::platform::legacy_snapshot(&sample, &vec![0.0; sample.logical_span])
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/platform/windows/resources.rs"]
mod tests;
