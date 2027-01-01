// verus: proven
#[cfg(verus_keep_ghost)]
use super::calibration_std::duration_order;
#[cfg(verus_keep_ghost)]
use super::clock::nanos;
#[cfg(verus_keep_ghost)]
use super::measurement::{Measurements, work};
use std::hint::black_box;
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

/// Number of timed runs used to compute the median.
pub const BENCHMARK_RUNS: usize = 1001;

/// A fixed amount of integer work: `cycles` rounds of mixing, starting from `seed`.
pub fn cpu_work(seed: u64, cycles: u32) -> (out: u64)
    ensures out == work(seed, cycles as u64),
{
    let mut value = seed;
    let mut i = 0u64;
    while i < u64::from(cycles)
        invariant i <= cycles, value == work(seed, i),
        decreases cycles - i,
    {
        value ^= 0x9e37_79b9_7f4a_7c15_u64.wrapping_add(i);
        value = value.wrapping_mul(0xbf58_476d_1ce4_e5b9).rotate_left(17);
        i += 1;
    }
    value
}

type Timings = (Vec<Duration>, Ghost<(Seq<u64>, Seq<Instant>)>);

fn measure(seed: u64, cycles: u32) -> (out: Timings)
    ensures
        out.0@.len() == BENCHMARK_RUNS,
        (Measurements { values: out.1@.0, starts: out.1@.1, times: out.0@ }).runs(cycles, seed),
{
    let mut value = black_box(seed);
    let mut times = Vec::with_capacity(BENCHMARK_RUNS);
    let ghost mut samples = Measurements {
        values: seq![seed], starts: Seq::empty(), times: Seq::empty(),
    };
    while times.len() < BENCHMARK_RUNS
        invariant
            times@.len() <= BENCHMARK_RUNS,
            samples.times == times@,
            samples.runs(cycles, seed),
            value == samples.values[times@.len() as int],
        decreases BENCHMARK_RUNS - times@.len(),
    {
        let start = Instant::now();
        value = black_box(cpu_work(black_box(value), black_box(cycles)));
        let time = start.elapsed();
        times.push(time);
        proof { samples = samples.append(cycles, seed, value, start, time); }
    }
    (times, Ghost((samples.values, samples.starts)))
}

} // verus!

#[verus_verify]
#[verus_spec(result =>
    with -> receipt: Ghost<Option<(Measurements, Seq<Duration>)>>
    ensures
        cycles == 0 ==> receipt@.is_none() && nanos(result) == 0,
        cycles > 0 ==> (receipt@ matches Some((samples, sorted))
            && samples.runs(cycles, seed)
            && samples.median(sorted, result)),
)]
pub(super) fn benchmark(seed: u64, cycles: u32) -> Duration {
    if cycles == 0 {
        proof_with! { |= Ghost(None) }
        Duration::from_nanos(0)
    } else {
        let (mut times, _samples) = measure(seed, cycles);
        proof_decl! { let ghost samples = Measurements {
            values: _samples@.0, starts: _samples@.1, times: times@,
        }; }
        proof! { duration_order(); }
        times.sort_unstable();
        proof_decl! { let ghost runs = Some((samples, times@)); }
        proof_with! { |= Ghost(runs) }
        times[times.len() / 2]
    }
}
