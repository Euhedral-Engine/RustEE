//! Measuring what a fixed amount of CPU work costs on this machine.

mod run;

use euhedral_hashing::hasher_api::BASE_SEED;
pub use run::{BENCHMARK_RUNS, cpu_work};
use std::time::Duration;

/// The median time [`cpu_work`] takes for `cycles` rounds, over [`BENCHMARK_RUNS`] runs. Zero for
/// zero cycles.
pub fn benchmark(cycles: u32) -> Duration {
    run::benchmark(BASE_SEED, cycles)
}

#[cfg(test)]
#[path = "../../tests/unit/utils/calibration.rs"]
mod tests;
