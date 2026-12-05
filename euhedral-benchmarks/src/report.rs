//! The benchmark's output: one line per iteration, and a summary over every measured iteration of every fork.
//!
//! A fork prints `setup` and `sample` lines; the driver prints them under the fork's number and ends with one
//! `summary` line carrying the mean and standard deviation of the measured iterations' throughput and time per
//! operation, the sources and the worker CPUs.

use crate::high_contention::{Isolation, Sample, mean_and_deviation};
use crate::latency::{Histogram, Quantiles};
use std::time::Duration;

/// The line a fork prints for its setup.
pub fn setup_line(sources: usize, isolation: &Isolation) -> String {
    let core = isolation
        .harness_core
        .map_or_else(|| "none".to_owned(), |core| core.to_string());
    format!(
        "setup sources={sources} harness_core={core} workers={}",
        isolation.workers
    )
}

/// The quantiles as `latency_n=.. p0=..` fields, in nanoseconds.
pub fn quantile_fields(q: &Quantiles) -> String {
    format!(
        "latency_samples={} p0={} p25={} p50={} p90={} p99={} p100={}",
        q.count, q.p0, q.p25, q.p50, q.p90, q.p99, q.p100
    )
}

/// The line a fork prints for an iteration.
pub fn sample_line(sample: &Sample) -> String {
    let mut line = format!(
        "sample phase={} index={} invocations={} seconds={:.3} ops_per_s={:.1} ns_per_op={:.4}",
        if sample.measured { "measure" } else { "warmup" },
        sample.index,
        sample.invocations,
        sample.elapsed.as_secs_f64(),
        sample.ops_per_second,
        sample.ns_per_op
    );
    if let Some(latency) = &sample.latency {
        line.push(' ');
        line.push_str(&quantile_fields(latency));
    }
    line
}

/// The line a fork prints at its end: the merged latencies of its measured iterations.
pub fn histogram_line(measured: &Histogram) -> String {
    format!("histogram {}", measured.to_sparse())
}

/// The histogram a `histogram` line carries.
pub fn parse_histogram(line: &str) -> Option<Histogram> {
    Histogram::from_sparse(line.strip_prefix("histogram")?.trim())
}

/// The iteration a `sample` line describes.
pub fn parse_sample(line: &str) -> Option<Sample> {
    let mut fields = line.strip_prefix("sample ")?.split_whitespace();
    let mut value =
        |name: &str| -> Option<&str> { fields.next()?.strip_prefix(name)?.strip_prefix('=') };
    let measured = match value("phase")? {
        "measure" => true,
        "warmup" => false,
        _ => return None,
    };
    Some(Sample {
        measured,
        index: value("index")?.parse().ok()?,
        invocations: value("invocations")?.parse().ok()?,
        elapsed: Duration::from_secs_f64(value("seconds")?.parse().ok()?),
        ops_per_second: value("ops_per_s")?.parse().ok()?,
        ns_per_op: value("ns_per_op")?.parse().ok()?,
        latency: None,
    })
}

/// The one-line summary of the measured iterations of `forks` forks; `latency` holds every measured fork's latencies.
pub fn summary_line(forks: usize, setup: &str, samples: &[Sample], latency: &Histogram) -> String {
    let measured: Vec<&Sample> = samples.iter().filter(|sample| sample.measured).collect();
    let (ops, ops_deviation) = mean_and_deviation(
        &measured
            .iter()
            .map(|s| s.ops_per_second)
            .collect::<Vec<_>>(),
    );
    let (ns, ns_deviation) =
        mean_and_deviation(&measured.iter().map(|s| s.ns_per_op).collect::<Vec<_>>());
    let mut line = format!(
        "summary forks={forks} iterations={} {setup} throughput_ops_per_s={ops:.0} +- {ops_deviation:.0} \
         average_ns_per_op={ns:.4} +- {ns_deviation:.4}",
        measured.len()
    );
    match latency.quantiles() {
        Some(q) => {
            line.push(' ');
            line.push_str(&quantile_fields(&q));
        }
        None => line.push_str(" latency=off"),
    }
    line
}

#[cfg(test)]
#[path = "../tests/unit/report.rs"]
mod tests;
