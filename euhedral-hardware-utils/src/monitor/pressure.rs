//! Turns a resolved interval sample into a published [`HardwareUtilization`] (upstream
//! `PressureEvaluator`, `PressureState`, `PressureConstants` and `PressureProjection`).
//!
//! Each input becomes a raw ratio in `[0, 1]`, is smoothed by an asymmetric EWMA (fast attack, slow
//! release), and the smoothed cells combine by `max` within and across the CPU, memory and I/O
//! domains.

use super::sampling::{
    CounterDelta, IntervalHardwareSample, Resolved, SignalResolution, ThermalSeverity,
};
use super::utilization::{HardwareUtilization, HardwareUtilizationParts, UtilizationError};

const ATTACK_TAU_SECONDS: f64 = 0.8962840235449102;
const RELEASE_TAU_SECONDS: f64 = 3.8991451492447347;
const HEADROOM_ONSET: f64 = 0.80;
const HEADROOM_RANGE: f64 = 0.20;
/// Reclaiming 2% of the limit per second is full reclaim pressure.
const RECLAIM_FULL_FRACTION: f64 = 0.02;
const RUN_QUEUE_ONSET: f64 = 1.0;
const RUN_QUEUE_RANGE: f64 = 3.0;
const IO_LATENCY_ONSET_NS: f64 = 1_000_000.0;
const IO_LATENCY_RANGE_NS: f64 = 49_000_000.0;
const IO_QUEUE_ONSET: f64 = 1.0;
const IO_QUEUE_RANGE: f64 = 7.0;
const LOW_POWER_LOSS: f64 = 0.15;

/// Clamps to `[0, 1]`; NaN becomes 0.
fn unit(x: f64) -> f64 {
    if x > 0.0 { x.min(1.0) } else { 0.0 }
}

fn thermal_loss(severity: ThermalSeverity) -> f64 {
    match severity {
        ThermalSeverity::Nominal => 0.0,
        ThermalSeverity::Fair => 0.15,
        ThermalSeverity::Serious => 0.35,
        ThermalSeverity::Critical => 0.65,
        ThermalSeverity::Emergency => 1.0,
    }
}

fn low_power_loss(low_power: bool) -> f64 {
    if low_power { LOW_POWER_LOSS } else { 0.0 }
}

fn max(values: &[f64]) -> f64 {
    values
        .iter()
        .fold(0.0, |max, &v| if v > max { v } else { max })
}

/// The fraction of the interval a counter spent stalled; 0 without a usable interval.
fn rate(delta: &CounterDelta) -> f64 {
    delta.rate().map_or(0.0, unit)
}

fn gauge_ratio(gauge: &Resolved<f64>) -> f64 {
    gauge.get().map_or(0.0, unit)
}

/// Whether both members of a ratio pair are available; `Current` stands for the pair.
fn pair(a: SignalResolution, b: SignalResolution) -> SignalResolution {
    if a == SignalResolution::Unavailable || b == SignalResolution::Unavailable {
        SignalResolution::Unavailable
    } else {
        SignalResolution::Current
    }
}

const CELL_SCOPE_WAIT: usize = 0;
const CELL_SCOPE_PSI: usize = 1;
const CELL_SCOPE_REPORTED: usize = 2;
const CELL_GLOBAL_THROTTLE: usize = 3;
const CELL_SYSTEM_THERMAL: usize = 4;
const CELL_SYSTEM_LOW_POWER: usize = 5;
const CELL_HEADROOM: usize = 6;
const CELL_RECLAIM: usize = 7;
const CELL_MEMORY_STALL: usize = 8;
const CELL_IO_STALL: usize = 9;
const CELL_IO_LATENCY: usize = 10;
const CELL_IO_QUEUE: usize = 11;
const GLOBAL_CELL_COUNT: usize = 12;

const PC_WAIT: usize = 0;
const PC_PSI: usize = 1;
const PC_REPORTED: usize = 2;
const PC_RUN_QUEUE: usize = 3;
const PC_CPU_THROTTLE: usize = 4;
const PC_STEAL: usize = 5;
const PC_EXTERNAL: usize = 6;
const PC_CAPACITY_LOSS: usize = 7;
const PC_FREQUENCY_LOSS: usize = 8;
const PC_THERMAL: usize = 9;
const PC_LOW_POWER: usize = 10;
const PER_CPU_CELL_COUNT: usize = 11;

/// One smoothed value and the evaluation that last moved it.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Cell {
    value: f64,
    at_ns: i64,
}

/// The smoother's memory: one cell per global input and per input of each logical CPU.
///
/// Single-owner (`&mut self`); not synchronized.
#[derive(Clone, Debug)]
pub struct PressureState {
    logical_span: usize,
    cells: Vec<Option<Cell>>,
}

impl PressureState {
    /// Creates smoother state for `logical_span` logical CPUs.
    ///
    /// Returns [`UtilizationError::ZeroCpus`] if `logical_span == 0`.
    pub fn new(logical_span: usize) -> Result<Self, UtilizationError> {
        if logical_span == 0 {
            return Err(UtilizationError::ZeroCpus);
        }
        Ok(Self {
            logical_span,
            cells: vec![None; GLOBAL_CELL_COUNT + logical_span * PER_CPU_CELL_COUNT],
        })
    }

    /// Clears every smoothed cell.
    pub fn clear(&mut self) {
        self.cells.fill(None);
    }

    fn cpu_cell(cpu: usize, offset: usize) -> usize {
        GLOBAL_CELL_COUNT + cpu * PER_CPU_CELL_COUNT + offset
    }

    fn clear_cpu(&mut self, cpu: usize) {
        let base = Self::cpu_cell(cpu, 0);
        self.cells[base..base + PER_CPU_CELL_COUNT].fill(None);
    }

    /// Smooths `input` into a cell. An unavailable input forgets the cell and reads 0; the first input
    /// is taken as is; a repeated or earlier timestamp returns the cell unchanged; otherwise the cell
    /// moves toward the input with `alpha = 1 - exp(-dt / tau)`, `tau` the attack constant when
    /// rising and the release constant when falling.
    fn smooth(
        &mut self,
        index: usize,
        input: f64,
        resolution: SignalResolution,
        evaluation_ns: i64,
    ) -> f64 {
        let cell = &mut self.cells[index];
        if resolution == SignalResolution::Unavailable {
            *cell = None;
            return 0.0;
        }
        let input = unit(input);
        let Some(previous) = *cell else {
            *cell = Some(Cell {
                value: input,
                at_ns: evaluation_ns,
            });
            return input;
        };
        let dt_ns = evaluation_ns.wrapping_sub(previous.at_ns);
        if dt_ns <= 0 {
            return previous.value;
        }
        let tau = if input >= previous.value {
            ATTACK_TAU_SECONDS
        } else {
            RELEASE_TAU_SECONDS
        };
        let alpha = unit(-(-(dt_ns as f64 / 1e9) / tau).exp_m1());
        let value = unit(previous.value + (input - previous.value) * alpha);
        *cell = Some(Cell {
            value,
            at_ns: evaluation_ns,
        });
        value
    }

    #[cfg(test)]
    fn values(&self) -> impl Iterator<Item = f64> + '_ {
        self.cells.iter().flatten().map(|cell| cell.value)
    }
}

/// Evaluates `sample` at `evaluation_ns`, updating `state`.
pub fn evaluate(
    sample: &IntervalHardwareSample,
    state: &mut PressureState,
    evaluation_ns: i64,
) -> HardwareUtilization {
    let span = sample.logical_span.min(state.logical_span);
    let effective = &sample.effective_cpus;
    let effective_count = effective.len();

    // Without a quota the scope may use every effective CPU.
    let quota_cpus = sample
        .quota_capacity_cpus
        .get()
        .filter(|quota| *quota > 0.0)
        .map_or(effective_count as f64, |quota| {
            quota.min(effective_count as f64)
        });
    let quota_cpu_usage = sample
        .productive_cpu_ns
        .rate()
        .filter(|_| quota_cpus > 0.0)
        .map_or(0.0, |rate| unit(rate / quota_cpus));

    let scope_wait_raw = rate(&sample.scope_scheduler_wait_ns);
    let scope_psi_raw = rate(&sample.scope_psi_stall_ns);
    let scope_reported_raw = gauge_ratio(&sample.scope_reported_scheduler_stall_ratio);
    let global_throttle_raw = rate(&sample.scope_quota_throttled_ns);
    let system_slow = &sample.system_slow_signals;

    let at = evaluation_ns;
    let scope_wait = state.smooth(
        CELL_SCOPE_WAIT,
        scope_wait_raw,
        sample.scope_scheduler_wait_ns.resolution(),
        at,
    );
    let scope_psi = state.smooth(
        CELL_SCOPE_PSI,
        scope_psi_raw,
        sample.scope_psi_stall_ns.resolution(),
        at,
    );
    let scope_reported = state.smooth(
        CELL_SCOPE_REPORTED,
        scope_reported_raw,
        sample.scope_reported_scheduler_stall_ratio.resolution(),
        at,
    );
    let global_throttle = state.smooth(
        CELL_GLOBAL_THROTTLE,
        global_throttle_raw,
        sample.scope_quota_throttled_ns.resolution(),
        at,
    );
    let system_thermal = state.smooth(
        CELL_SYSTEM_THERMAL,
        thermal_loss(system_slow.thermal_severity),
        system_slow.resolution,
        at,
    );
    let system_low_power = state.smooth(
        CELL_SYSTEM_LOW_POWER,
        low_power_loss(system_slow.low_power_mode),
        system_slow.resolution,
        at,
    );

    let mut per_cpu_pressure = vec![0.0; sample.logical_span];
    let mut per_cpu_throttle = vec![0.0; sample.logical_span];
    let mut per_cpu_stall = vec![0.0; sample.logical_span];

    for cpu in 0..span {
        let (Some(signals), Some(slow)) = (
            sample.cpu_signals.get(cpu),
            sample.cpu_slow_signals.get(cpu),
        ) else {
            state.clear_cpu(cpu);
            continue;
        };
        if !effective.contains(cpu) {
            state.clear_cpu(cpu);
            continue;
        }
        let cell = |offset| PressureState::cpu_cell(cpu, offset);

        let wait_raw = rate(&signals.scheduler_wait);
        let psi_raw = rate(&signals.psi_stall);
        let reported_raw = gauge_ratio(&signals.reported_scheduler_stall_ratio);
        let run_queue_raw = signals.runnable_per_capacity.get().map_or(0.0, |runnable| {
            unit((runnable - RUN_QUEUE_ONSET) / RUN_QUEUE_RANGE)
        });
        per_cpu_stall[cpu] = max(&[
            scope_wait_raw,
            scope_psi_raw,
            scope_reported_raw,
            wait_raw,
            psi_raw,
            reported_raw,
            run_queue_raw,
        ]);

        let scheduler = max(&[
            scope_wait,
            scope_psi,
            scope_reported,
            state.smooth(
                cell(PC_WAIT),
                wait_raw,
                signals.scheduler_wait.resolution(),
                at,
            ),
            state.smooth(cell(PC_PSI), psi_raw, signals.psi_stall.resolution(), at),
            state.smooth(
                cell(PC_REPORTED),
                reported_raw,
                signals.reported_scheduler_stall_ratio.resolution(),
                at,
            ),
            state.smooth(
                cell(PC_RUN_QUEUE),
                run_queue_raw,
                signals.runnable_per_capacity.resolution(),
                at,
            ),
        ]);

        let cpu_throttle = state.smooth(
            cell(PC_CPU_THROTTLE),
            rate(&signals.quota_throttle),
            signals.quota_throttle.resolution(),
            at,
        );
        let throttle = max(&[global_throttle, cpu_throttle]);
        per_cpu_throttle[cpu] = throttle;

        let external = max(&[
            state.smooth(
                cell(PC_STEAL),
                rate(&signals.steal),
                signals.steal.resolution(),
                at,
            ),
            state.smooth(
                cell(PC_EXTERNAL),
                gauge_ratio(&signals.external_contention_ratio),
                signals.external_contention_ratio.resolution(),
                at,
            ),
        ]);

        let capacity_raw = match (
            slow.available_capacity_units.get(),
            slow.nominal_capacity_units.get(),
        ) {
            (Some(available), Some(nominal)) if nominal > 0.0 => unit(1.0 - available / nominal),
            _ => 0.0,
        };
        let frequency_raw = match (
            slow.constrained_frequency_hz.get(),
            slow.nominal_frequency_hz.get(),
        ) {
            (Some(frequency), Some(nominal)) if nominal > 0 => {
                unit(1.0 - frequency as f64 / nominal as f64)
            }
            _ => 0.0,
        };
        let capacity = max(&[
            state.smooth(
                cell(PC_CAPACITY_LOSS),
                capacity_raw,
                pair(
                    slow.available_capacity_units.resolution(),
                    slow.nominal_capacity_units.resolution(),
                ),
                at,
            ),
            state.smooth(
                cell(PC_FREQUENCY_LOSS),
                frequency_raw,
                pair(
                    slow.constrained_frequency_hz.resolution(),
                    slow.nominal_frequency_hz.resolution(),
                ),
                at,
            ),
            state.smooth(
                cell(PC_THERMAL),
                thermal_loss(slow.thermal_severity),
                slow.resolution,
                at,
            ),
            system_thermal,
            state.smooth(
                cell(PC_LOW_POWER),
                low_power_loss(slow.low_power_mode),
                slow.resolution,
                at,
            ),
            system_low_power,
        ]);

        per_cpu_pressure[cpu] = max(&[scheduler, throttle, external, capacity]);
    }
    for cpu in span..state.logical_span {
        state.clear_cpu(cpu);
    }

    // Memory: the hard limit, else the high limit; `u64::MAX` reads as no limit.
    let memory = &sample.memory_signals;
    let limit = memory
        .hard_limit_bytes
        .get()
        .or_else(|| memory.high_limit_bytes.get())
        .filter(|limit| *limit != u64::MAX);
    let usage = memory.usage_bytes.get().unwrap_or(0);
    let inactive = memory.inactive_file_bytes.get().unwrap_or(0);
    let working_set = usage.saturating_sub(inactive);
    let memory_utilization = match limit {
        Some(0) => 1.0,
        Some(limit) => unit(working_set as f64 / limit as f64),
        None => 0.0,
    };
    let headroom = match limit {
        Some(_) => state.smooth(
            CELL_HEADROOM,
            (memory_utilization - HEADROOM_ONSET) / HEADROOM_RANGE,
            SignalResolution::Current,
            at,
        ),
        None => state.smooth(CELL_HEADROOM, 0.0, SignalResolution::Unavailable, at),
    };
    // In f64 throughout, so large limits over long intervals cannot overflow.
    let reclaim = &memory.cumulative_reclaim_bytes;
    let reclaim_raw = match (limit, reclaim.rate()) {
        (Some(limit), Some(bytes_per_ns)) if limit > 0 => {
            unit(bytes_per_ns * 1e9 / limit as f64 / RECLAIM_FULL_FRACTION)
        }
        _ => 0.0,
    };
    let reclaim_resolution = match limit {
        Some(limit) if limit > 0 => reclaim.resolution(),
        _ => SignalResolution::Unavailable,
    };
    let memory_domain = max(&[
        headroom,
        state.smooth(CELL_RECLAIM, reclaim_raw, reclaim_resolution, at),
        state.smooth(
            CELL_MEMORY_STALL,
            rate(&memory.memory_stall_ns),
            memory.memory_stall_ns.resolution(),
            at,
        ),
    ]);

    let io = &sample.io_signals;
    let latency_raw = io.operations_latency.mean_latency_ns().map_or(0.0, |mean| {
        unit((mean - IO_LATENCY_ONSET_NS) / IO_LATENCY_RANGE_NS)
    });
    let queue_raw = io
        .maximum_queue_depth
        .get()
        .map_or(0.0, |depth| unit((depth - IO_QUEUE_ONSET) / IO_QUEUE_RANGE));
    let io_domain = max(&[
        state.smooth(
            CELL_IO_STALL,
            rate(&io.stall_ns),
            io.stall_ns.resolution(),
            at,
        ),
        state.smooth(
            CELL_IO_LATENCY,
            latency_raw,
            io.operations_latency.resolution(),
            at,
        ),
        state.smooth(
            CELL_IO_QUEUE,
            queue_raw,
            io.maximum_queue_depth.resolution(),
            at,
        ),
    ]);
    let disk_io_bytes_per_second = io.productive_bytes.rate().map_or(0.0, |rate| rate * 1e9);

    for cpu in effective.iter().filter(|&cpu| cpu < span) {
        per_cpu_pressure[cpu] = max(&[per_cpu_pressure[cpu], memory_domain, io_domain]);
    }

    let cpu_throttle_ratio =
        if sample.scope_quota_throttled_ns.resolution() == SignalResolution::Unavailable {
            effective
                .iter()
                .filter_map(|cpu| per_cpu_throttle.get(cpu).copied())
                .fold(0.0, |max, v| if v > max { v } else { max })
        } else if effective.is_empty() {
            0.0
        } else {
            global_throttle
        };

    let per_cpu = |bytes: u64| match effective_count {
        0 => 0,
        count => bytes / count as u64,
    };
    let global_memory_pool = limit.unwrap_or(u64::MAX);
    HardwareUtilization::new(HardwareUtilizationParts {
        timestamp_ns: evaluation_ns,
        quota_cpus,
        quota_cpu_usage,
        period_ns: sample.quota_period_ns.get().unwrap_or(0),
        global_effective_cpus: effective.clone(),
        cpu_throttle_ratio,
        per_quota_cpu_throttle_ratio: per_cpu_throttle,
        per_quota_cpu_pressure: per_cpu_pressure,
        per_cpu_scheduler_stall: per_cpu_stall,
        global_memory_pool,
        per_cpu_memory_pool: if limit.is_some() {
            per_cpu(global_memory_pool)
        } else {
            u64::MAX
        },
        total_memory_utilization: memory_utilization,
        mem_per_cpu_usage_bytes: per_cpu(working_set),
        memory_usage_bytes: usage,
        inactive_file_bytes: inactive,
        disk_io_bytes_per_second,
        disk_io_pressure: io_domain,
    })
}

#[cfg(test)]
#[path = "../../tests/unit/monitor/pressure.rs"]
mod tests;
