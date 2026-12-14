//! Adapts a legacy [`SystemSnapshotProvider`] to the detailed sampling interface (upstream
//! `SystemSnapshotCompatibilityAdapter`).
//!
//! Snapshots are read in the canonical form: periods are nanoseconds, counters are cumulative nanoseconds and bytes, and the
//! per-CPU pressure is a reported scheduler-stall ratio.

use super::sampling::{
    CpuFastSignals, DetailedSnapshotProvider, FastHardwareSample, Signal, SlowHardwareSample,
    SystemSnapshotProvider,
};

/// Adapts a [`SystemSnapshotProvider`] to [`DetailedSnapshotProvider`].
pub struct LegacyAdapter<P> {
    delegate: P,
}

impl<P: SystemSnapshotProvider> LegacyAdapter<P> {
    /// Wraps `delegate` as a detailed snapshot provider.
    pub fn new(delegate: P) -> Self {
        Self { delegate }
    }
}

impl<P: SystemSnapshotProvider> DetailedSnapshotProvider for LegacyAdapter<P> {
    /// A failed snapshot is a failed sample, so the engine keeps its membership and baselines.
    fn sample_fast(&mut self, _requested_at_ns: i64) -> Option<FastHardwareSample> {
        let snapshot = self.delegate.snapshot()?;
        let at = snapshot.time_ns;
        let mut sample = FastHardwareSample::unsupported(
            at,
            snapshot.total_cpus,
            snapshot.effective_cpus.clone(),
        );
        sample.quota_capacity_cpus = Signal::valid(snapshot.quota_cpus, at);
        sample.quota_period_ns = match snapshot.period_ns {
            0 => Signal::unsupported(at),
            period => Signal::valid(period, at),
        };
        sample.productive_cpu_ns = Signal::valid(snapshot.cpu_usage_ns, at);
        sample.scope_quota_throttled_ns = Signal::valid(snapshot.cpu_throttle_ns, at);
        sample.cpu_signals = snapshot
            .pressure_per_cpu
            .iter()
            .map(|&pressure| CpuFastSignals {
                reported_scheduler_stall_ratio: Signal::valid(pressure, at),
                ..CpuFastSignals::unsupported(at)
            })
            .collect();
        let memory = &mut sample.memory_signals;
        memory.hard_limit_bytes = match snapshot.memory_limit_bytes {
            u64::MAX => Signal::unsupported(at),
            limit => Signal::valid(limit, at),
        };
        memory.usage_bytes = Signal::valid(snapshot.memory_usage_bytes, at);
        memory.inactive_file_bytes = Signal::valid(snapshot.inactive_file_bytes, at);
        sample.io_signals.productive_bytes = Signal::valid(snapshot.disk_io_bytes, at);
        Some(sample)
    }

    /// Legacy providers have no slow signals; returning `None` keeps the slow cache empty without
    /// calling the delegate.
    fn sample_slow(&mut self, _requested_at_ns: i64) -> Option<SlowHardwareSample> {
        None
    }
}

#[cfg(test)]
#[path = "../../tests/unit/monitor/compat.rs"]
mod tests;
