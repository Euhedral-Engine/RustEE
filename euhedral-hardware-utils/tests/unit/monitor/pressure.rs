use super::*;
use crate::monitor::engine::SampleStateEngine;
use crate::monitor::sampling::{
    CpuIntervalSignals, CpuSlowIntervalSignals, FastHardwareSample, IoIntervalSignals,
    LatencyInterval, MemoryIntervalSignals, Signal, SystemSlowIntervalSignals,
};
use crate::util::CpuSet;

impl PressureState {
    fn values(&self) -> impl Iterator<Item = f64> + '_ {
        self.cells.iter().flatten().map(|cell| cell.value)
    }
}

const NOW: i64 = 1_000;

fn current<T: Copy + Default>(value: T) -> Resolved<T> {
    Resolved::new(value, NOW, SignalResolution::Current)
}

fn delta(delta: u64, elapsed: i64) -> CounterDelta {
    CounterDelta::interval(delta, elapsed, NOW, SignalResolution::Current).unwrap()
}

fn quiet_sample(span: usize, effective: CpuSet) -> IntervalHardwareSample {
    IntervalHardwareSample {
        observed_at_ns: NOW,
        logical_span: span,
        effective_cpus: effective,
        quota_capacity_cpus: Resolved::unavailable(),
        quota_period_ns: Resolved::unavailable(),
        productive_cpu_ns: CounterDelta::unavailable(),
        scope_quota_throttled_ns: CounterDelta::unavailable(),
        scope_scheduler_wait_ns: CounterDelta::unavailable(),
        scope_psi_stall_ns: CounterDelta::unavailable(),
        scope_reported_scheduler_stall_ratio: Resolved::unavailable(),
        cpu_signals: vec![CpuIntervalSignals::unavailable(); span],
        memory_signals: MemoryIntervalSignals {
            hard_limit_bytes: Resolved::unavailable(),
            high_limit_bytes: Resolved::unavailable(),
            usage_bytes: Resolved::unavailable(),
            inactive_file_bytes: Resolved::unavailable(),
            cumulative_reclaim_bytes: CounterDelta::unavailable(),
            memory_stall_ns: CounterDelta::unavailable(),
        },
        io_signals: IoIntervalSignals {
            productive_bytes: CounterDelta::unavailable(),
            stall_ns: CounterDelta::unavailable(),
            operations_latency: LatencyInterval::unavailable(),
            maximum_queue_depth: Resolved::unavailable(),
        },
        cpu_slow_signals: vec![CpuSlowIntervalSignals::unavailable(); span],
        system_slow_signals: SystemSlowIntervalSignals::unavailable(),
    }
}

fn close(actual: f64, expected: f64) {
    assert!((actual - expected).abs() < 1e-3, "{actual} != {expected}");
}

#[test]
fn composition_golden() {
    let mut sample = quiet_sample(1, CpuSet::range(0, 1));
    sample.quota_capacity_cpus = current(1000.0);
    sample.quota_period_ns = current(1000);
    sample.cpu_signals[0] = CpuIntervalSignals {
        scheduler_wait: delta(25, 100),
        psi_stall: delta(40, 100),
        quota_throttle: delta(30, 100),
        steal: delta(20, 100),
        runnable_per_capacity: current(2.5),
        ..CpuIntervalSignals::unavailable()
    };
    sample.cpu_slow_signals[0] = CpuSlowIntervalSignals {
        available_capacity_units: current(90.0),
        nominal_capacity_units: current(100.0),
        resolution: SignalResolution::Current,
        observed_at_ns: NOW,
        ..CpuSlowIntervalSignals::unavailable()
    };
    sample.memory_signals.hard_limit_bytes = current(1000);
    sample.memory_signals.usage_bytes = current(900);
    sample.memory_signals.cumulative_reclaim_bytes = delta(10, 1_000_000_000);
    sample.memory_signals.memory_stall_ns = delta(20, 100);
    sample.io_signals.stall_ns = delta(40, 100);
    sample.io_signals.operations_latency =
        LatencyInterval::new(delta(25_500_000, 100), delta(1, 100)).unwrap();
    sample.system_slow_signals.resolution = SignalResolution::Current;

    let util = evaluate(&sample, &mut PressureState::new(1).unwrap(), NOW);
    close(util.pressure(), 0.50);
    close(util.per_quota_cpu_pressure[0], 0.50);
    close(util.cpu_throttle_ratio, 0.30);
    close(util.total_memory_utilization, 0.90);
    close(util.disk_io_pressure, 0.50);
    assert_eq!(util.quota_cpus, 1.0);
    assert_eq!(
        (util.per_cpu_memory_pool, util.mem_per_cpu_usage_bytes),
        (1000, 900)
    );
}

#[test]
fn smoothing_attacks_fast_and_releases_slowly() {
    let mut state = PressureState::new(1).unwrap();
    let current = SignalResolution::Current;
    assert_eq!(state.smooth(0, 0.0, current, 0), 0.0);
    let up = state.smooth(0, 1.0, current, 1_000_000_000);
    close(up, 1.0 - (-1.0 / ATTACK_TAU_SECONDS).exp());
    let down = state.smooth(0, 0.0, current, 2_000_000_000);
    close(down, up * (-1.0 / RELEASE_TAU_SECONDS).exp());
    assert_eq!(state.smooth(0, 1.0, current, 2_000_000_000), down);
    assert!(!state.smooth(0, f64::NAN, current, 3_000_000_000).is_nan());
    assert_eq!(
        state.smooth(0, 1.0, SignalResolution::Unavailable, 4_000_000_000),
        0.0
    );
    assert_eq!(state.smooth(0, 0.7, current, 5_000_000_000), 0.7);
}

#[test]
fn usage_is_against_the_effective_cpus_without_a_quota() {
    let mut sample = quiet_sample(2, CpuSet::range(0, 2));
    sample.productive_cpu_ns = delta(100, 100);
    let util = evaluate(&sample, &mut PressureState::new(2).unwrap(), NOW);
    assert_eq!(util.quota_cpus, 2.0);
    close(util.quota_cpu_usage, 0.5);
    sample.quota_capacity_cpus = current(0.5);
    let util = evaluate(&sample, &mut PressureState::new(2).unwrap(), NOW);
    assert_eq!(util.quota_cpus, 0.5);
    close(util.quota_cpu_usage, 1.0);
}

#[test]
fn reclaim_over_a_large_limit_does_not_overflow() {
    let mut sample = quiet_sample(1, CpuSet::range(0, 1));
    let limit = 64 << 30;
    sample.memory_signals.hard_limit_bytes = current(limit);
    // 1% of the limit per second for 10 s: half of full reclaim pressure.
    sample.memory_signals.cumulative_reclaim_bytes = delta(limit / 10, 10_000_000_000);
    let util = evaluate(&sample, &mut PressureState::new(1).unwrap(), NOW);
    close(util.pressure(), 0.5);
    assert_eq!(util.global_memory_pool, limit);
}

#[test]
fn unknown_memory_limit_publishes_unlimited_pools() {
    let mut sample = quiet_sample(2, CpuSet::range(0, 2));
    sample.memory_signals.usage_bytes = current(600);
    sample.memory_signals.inactive_file_bytes = current(200);
    let util = evaluate(&sample, &mut PressureState::new(2).unwrap(), NOW);
    assert_eq!(
        (util.global_memory_pool, util.per_cpu_memory_pool),
        (u64::MAX, u64::MAX)
    );
    assert_eq!(util.mem_per_cpu_usage_bytes, 200);
    assert_eq!(
        (util.memory_usage_bytes, util.inactive_file_bytes),
        (600, 200)
    );
    assert_eq!(util.total_memory_utilization, 0.0);
}

#[test]
fn non_effective_cpus_are_cleared_and_read_zero() {
    let mut state = PressureState::new(2).unwrap();
    let mut sample = quiet_sample(2, CpuSet::range(0, 2));
    sample.cpu_signals[1].scheduler_wait = delta(50, 100);
    let util = evaluate(&sample, &mut state, NOW);
    close(util.per_quota_cpu_pressure[1], 0.5);
    let mut sample = quiet_sample(2, CpuSet::range(0, 1));
    sample.cpu_signals[1].scheduler_wait = delta(50, 100);
    let util = evaluate(&sample, &mut state, NOW + 1);
    assert_eq!(util.per_quota_cpu_pressure[1], 0.0);
    assert!(
        state.cells[PressureState::cpu_cell(1, 0)..]
            .iter()
            .all(Option::is_none)
    );
}

#[test]
fn throttle_falls_back_to_the_per_cpu_maximum() {
    let mut sample = quiet_sample(2, CpuSet::range(0, 2));
    sample.cpu_signals[0].quota_throttle = delta(10, 100);
    sample.cpu_signals[1].quota_throttle = delta(40, 100);
    close(
        evaluate(&sample, &mut PressureState::new(2).unwrap(), NOW).cpu_throttle_ratio,
        0.4,
    );
    sample.scope_quota_throttled_ns = delta(20, 100);
    close(
        evaluate(&sample, &mut PressureState::new(2).unwrap(), NOW).cpu_throttle_ratio,
        0.2,
    );
}

/// A transient counter failure holds pressure, and recovery does not drop it.
#[test]
fn transient_failure_holds_prior_pressure() {
    const SPAN: usize = 2;
    const PERIOD: i64 = 100_000_000;
    let mut engine = SampleStateEngine::new(SPAN, PERIOD).unwrap();
    let mut state = PressureState::new(SPAN).unwrap();
    let mut step = |at: i64, wait| {
        let mut sample = FastHardwareSample::unsupported(at, SPAN, CpuSet::range(0, 1));
        sample.scope_scheduler_wait_ns = wait;
        let interval = engine
            .process_fast(at, Some(&sample))
            .expect("engine published");
        evaluate(&interval, &mut state, at).per_quota_cpu_pressure[0]
    };
    let t1 = 1_000_000_000;
    let (t2, t3, t4) = (t1 + PERIOD, t1 + 2 * PERIOD, t1 + 3 * PERIOD);
    step(t1, Signal::valid(0, t1));
    let valid = step(t2, Signal::valid(50_000_000, t2));
    assert!(valid > 0.0);
    let failed = step(t3, Signal::transient_failure(t3));
    assert!(failed >= valid - 1e-9, "{failed} fell below {valid}");
    let recovered = step(t4, Signal::valid(100_000_000, t4));
    assert!(
        recovered >= failed - 1e-9,
        "{recovered} fell below {failed}"
    );
}

/// A small deterministic generator, so the property tests need no dependency.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn chance(&mut self) -> bool {
        self.next() & 1 == 0
    }

    fn resolution(&mut self) -> SignalResolution {
        [
            SignalResolution::Current,
            SignalResolution::Cached,
            SignalResolution::Baseline,
            SignalResolution::Unavailable,
        ][self.below(4) as usize]
    }

    fn counter(&mut self) -> CounterDelta {
        let elapsed = [1, 100, 1_000_000_000, i64::MAX][self.below(4) as usize];
        let delta = [0, 1, self.next() >> 34, u64::MAX][self.below(4) as usize];
        CounterDelta::interval(delta, elapsed, NOW, self.resolution()).unwrap()
    }

    fn double(&mut self) -> Resolved<f64> {
        let value = [0.0, 0.5, 1.0, 3.0, 1e300][self.below(5) as usize];
        Resolved::new(value, NOW, self.resolution())
    }

    fn long(&mut self) -> Resolved<u64> {
        let value = [0, 1, self.next() >> 20, u64::MAX][self.below(4) as usize];
        Resolved::new(value, NOW, self.resolution())
    }

    fn thermal(&mut self) -> ThermalSeverity {
        [
            ThermalSeverity::Nominal,
            ThermalSeverity::Fair,
            ThermalSeverity::Serious,
            ThermalSeverity::Critical,
            ThermalSeverity::Emergency,
        ][self.below(5) as usize]
    }

    fn sample(&mut self, span: usize) -> IntervalHardwareSample {
        let effective = (0..span).filter(|_| self.chance()).collect();
        let mut sample = quiet_sample(span, effective);
        sample.quota_capacity_cpus = self.double();
        sample.quota_period_ns = self.long();
        sample.productive_cpu_ns = self.counter();
        sample.scope_quota_throttled_ns = self.counter();
        sample.scope_scheduler_wait_ns = self.counter();
        sample.scope_psi_stall_ns = self.counter();
        sample.scope_reported_scheduler_stall_ratio = self.double();
        for cpu in 0..span {
            sample.cpu_signals[cpu] = CpuIntervalSignals {
                scheduler_wait: self.counter(),
                psi_stall: self.counter(),
                reported_scheduler_stall_ratio: self.double(),
                quota_throttle: self.counter(),
                steal: self.counter(),
                external_contention_ratio: self.double(),
                runnable_per_capacity: self.double(),
            };
            sample.cpu_slow_signals[cpu] = CpuSlowIntervalSignals {
                available_capacity_units: self.double(),
                nominal_capacity_units: self.double(),
                constrained_frequency_hz: self.long(),
                nominal_frequency_hz: self.long(),
                thermal_severity: self.thermal(),
                low_power_mode: self.chance(),
                observed_at_ns: NOW,
                resolution: self.resolution(),
            };
        }
        sample.memory_signals = MemoryIntervalSignals {
            hard_limit_bytes: self.long(),
            high_limit_bytes: self.long(),
            usage_bytes: self.long(),
            inactive_file_bytes: self.long(),
            cumulative_reclaim_bytes: self.counter(),
            memory_stall_ns: self.counter(),
        };
        sample.io_signals = IoIntervalSignals {
            productive_bytes: self.counter(),
            stall_ns: self.counter(),
            operations_latency: LatencyInterval::new(self.counter(), self.counter())
                .unwrap_or_else(LatencyInterval::unavailable),
            maximum_queue_depth: self.double(),
        };
        sample.system_slow_signals.thermal_severity = self.thermal();
        sample.system_slow_signals.low_power_mode = self.chance();
        sample.system_slow_signals.resolution = self.resolution();
        sample
    }
}

fn assert_unit(value: f64, what: &str) {
    assert!(
        value.is_finite() && (0.0..=1.0).contains(&value),
        "{what} = {value}"
    );
}

fn assert_outputs_in_unit(util: &HardwareUtilization, context: &str) {
    assert_unit(util.cpu_throttle_ratio, context);
    assert_unit(util.total_memory_utilization, context);
    assert_unit(util.disk_io_pressure, context);
    assert_unit(util.quota_cpu_usage, context);
    for values in [
        &util.per_quota_cpu_pressure,
        &util.per_quota_cpu_throttle_ratio,
        &util.per_cpu_scheduler_stall,
    ] {
        values.iter().for_each(|&value| assert_unit(value, context));
    }
    assert!(util.disk_io_bytes_per_second.is_finite() && util.disk_io_bytes_per_second >= 0.0);
}

#[test]
fn every_cell_and_output_is_finite_and_in_the_unit_interval() {
    let mut rng = Rng(0x5eed_1234_abcd_ef01);
    let mut state = PressureState::new(3).unwrap();
    let mut at = 1_000_000;
    for step in 0..5_000 {
        at += match rng.below(8) {
            0 => 0,
            1 => 1,
            2 => 1_000_000_000_000,
            _ => 1 + rng.below(2_000_000_000) as i64,
        };
        let util = evaluate(&rng.sample(3), &mut state, at);
        let context = format!("step {step}");
        state
            .values()
            .for_each(|value| assert_unit(value, &context));
        assert_outputs_in_unit(&util, &context);
    }
}

type Knob = fn(&mut IntervalHardwareSample, &mut Rng);

/// The generator seed a knob sees in its prepare call.
const PREPARE: u64 = 0x2545_f491_4f6c_dd1d;

/// The prepare call makes the counter live with its current value; the raise call increases it.
fn raise_counter(counter: &mut CounterDelta, rng: &mut Rng) {
    let elapsed = if counter.resolution().is_usable() {
        counter.elapsed_ns()
    } else {
        1_000_000
    };
    let delta = match rng.0 {
        PREPARE => counter.delta(),
        _ => counter.delta().max(rng.below(elapsed as u64 + 1)),
    };
    *counter = CounterDelta::interval(delta, elapsed, NOW, SignalResolution::Current).unwrap();
}

fn raise_double(gauge: &mut Resolved<f64>, rng: &mut Rng) {
    let value = match rng.0 {
        PREPARE => gauge.value(),
        _ => gauge.value().max(rng.below(1_000) as f64 / 100.0),
    };
    *gauge = Resolved::new(value, NOW, SignalResolution::Current);
}

/// Each knob makes one input live and worse, and must never lower an output.
fn knobs() -> Vec<(&'static str, Knob)> {
    vec![
        ("scope.wait", |s, r| {
            raise_counter(&mut s.scope_scheduler_wait_ns, r)
        }),
        ("scope.psi", |s, r| {
            raise_counter(&mut s.scope_psi_stall_ns, r)
        }),
        ("scope.throttle", |s, r| {
            raise_counter(&mut s.scope_quota_throttled_ns, r)
        }),
        ("scope.reported", |s, r| {
            raise_double(&mut s.scope_reported_scheduler_stall_ratio, r)
        }),
        ("cpu0.wait", |s, r| {
            raise_counter(&mut s.cpu_signals[0].scheduler_wait, r)
        }),
        ("cpu0.psi", |s, r| {
            raise_counter(&mut s.cpu_signals[0].psi_stall, r)
        }),
        ("cpu0.throttle", |s, r| {
            raise_counter(&mut s.cpu_signals[0].quota_throttle, r)
        }),
        ("cpu0.steal", |s, r| {
            raise_counter(&mut s.cpu_signals[0].steal, r)
        }),
        ("cpu0.reported", |s, r| {
            raise_double(&mut s.cpu_signals[0].reported_scheduler_stall_ratio, r)
        }),
        ("cpu0.external", |s, r| {
            raise_double(&mut s.cpu_signals[0].external_contention_ratio, r)
        }),
        ("cpu0.run_queue", |s, r| {
            raise_double(&mut s.cpu_signals[0].runnable_per_capacity, r)
        }),
        ("cpu0.thermal", |s, r| {
            let slow = &mut s.cpu_slow_signals[0];
            slow.resolution = SignalResolution::Current;
            if r.0 != PREPARE {
                slow.thermal_severity = slow.thermal_severity.max(r.thermal());
            }
        }),
        ("system.low_power", |s, r| {
            // Called once to prepare (live, off) and once to raise (on).
            let system = &mut s.system_slow_signals;
            system.low_power_mode = r.0 != PREPARE;
            system.resolution = SignalResolution::Current;
        }),
        ("memory.stall", |s, r| {
            raise_counter(&mut s.memory_signals.memory_stall_ns, r)
        }),
        ("io.stall", |s, r| {
            raise_counter(&mut s.io_signals.stall_ns, r)
        }),
        ("io.queue", |s, r| {
            raise_double(&mut s.io_signals.maximum_queue_depth, r)
        }),
    ]
}

#[test]
fn raising_one_input_never_lowers_pressure() {
    const SPAN: usize = 2;
    for (name, raise) in knobs() {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15
            ^ name.len() as u64
            ^ (name.as_bytes()[name.len() - 1] as u64) << 40);
        let mut strictly_raised = 0;
        for trial in 0..300 {
            let history: Vec<_> = (0..rng.below(4)).map(|_| rng.sample(SPAN)).collect();
            let mut base = if trial % 2 == 0 {
                quiet_sample(SPAN, CpuSet::new())
            } else {
                rng.sample(SPAN)
            };
            base.effective_cpus = base.effective_cpus.with(0);
            // Make the input live in both runs, so only its value differs.
            raise(&mut base, &mut Rng(PREPARE));
            let mut raised = base.clone();
            raise(&mut raised, &mut rng);
            let run = |last: &IntervalHardwareSample| {
                let mut state = PressureState::new(SPAN).unwrap();
                let mut at = 1_000_000;
                for sample in &history {
                    at += 100_000_000;
                    evaluate(sample, &mut state, at);
                }
                evaluate(last, &mut state, at + 100_000_000)
            };
            let (low, high) = (run(&base), run(&raised));
            let context = format!("{name} trial {trial}");
            assert!(
                high.cpu_throttle_ratio >= low.cpu_throttle_ratio - 1e-12,
                "{context}"
            );
            assert!(
                high.disk_io_pressure >= low.disk_io_pressure - 1e-12,
                "{context}"
            );
            for cpu in 0..SPAN {
                assert!(
                    high.per_quota_cpu_pressure[cpu] >= low.per_quota_cpu_pressure[cpu] - 1e-12,
                    "{context} cpu {cpu}"
                );
                assert!(
                    high.per_cpu_scheduler_stall[cpu] >= low.per_cpu_scheduler_stall[cpu] - 1e-12,
                    "{context} cpu {cpu}"
                );
            }
            if high.per_quota_cpu_pressure.iter().sum::<f64>()
                > low.per_quota_cpu_pressure.iter().sum::<f64>()
            {
                strictly_raised += 1;
            }
        }
        assert!(
            strictly_raised > 0,
            "{name} never raised pressure; the property would be vacuous"
        );
    }
}
