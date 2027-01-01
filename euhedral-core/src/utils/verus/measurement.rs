// verus: proven

use super::calibration::BENCHMARK_RUNS;
use super::clock::{elapsed, nanos};
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

pub open spec fn work(seed: u64, cycles: u64) -> u64
    decreases cycles,
{
    if cycles == 0 {
        seed
    } else {
        let i = (cycles - 1) as u64;
        let value = work(seed, i) ^ 0x9e37_79b9_7f4a_7c15_u64.wrapping_add(i);
        let product = value.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (product << 17) | (product >> 47)
    }
}

pub open spec fn measured(start: Instant, time: Duration) -> bool {
    exists|now: Instant| #![auto] time == elapsed(now, start)
}

pub ghost struct Measurements {
    pub values: Seq<u64>,
    pub starts: Seq<Instant>,
    pub times: Seq<Duration>,
}

impl Measurements {
    pub open spec fn runs(self, cycles: u32, seed: u64) -> bool {
        &&& self.starts.len() == self.times.len()
        &&& self.values.len() == self.times.len() + 1
        &&& self.values[0] == seed
        &&& forall|i: int| 0 <= i < self.times.len() ==> {
            &&& #[trigger] self.values[i + 1] == work(self.values[i], cycles as u64)
            &&& measured(self.starts[i], self.times[i])
        }
    }

    pub proof fn append(self, cycles: u32, seed: u64, value: u64, start: Instant, time: Duration)
        -> (next: Measurements)
        requires
            self.runs(cycles, seed),
            value == work(self.values[self.times.len() as int], cycles as u64),
            measured(start, time),
        ensures
            next.runs(cycles, seed),
            next.times == self.times.push(time),
            next.values == self.values.push(value),
            next.starts == self.starts.push(start),
    {
        let next = Measurements {
            values: self.values.push(value), starts: self.starts.push(start), times: self.times.push(time),
        };
        assert forall|i: int| 0 <= i < next.times.len() implies {
            &&& #[trigger] next.values[i + 1] == work(next.values[i], cycles as u64)
            &&& measured(next.starts[i], next.times[i])
        } by {
            if i < self.times.len() {
                assert(self.values[i + 1] == next.values[i + 1]);
            }
        }
        next
    }

    pub open spec fn median(self, sorted: Seq<Duration>, result: Duration) -> bool {
        &&& self.times.len() == BENCHMARK_RUNS
        &&& sorted.len() == BENCHMARK_RUNS
        &&& self.times.to_multiset() == sorted.to_multiset()
        &&& forall|i: int, j: int| #![trigger sorted[i], sorted[j]]
            0 <= i < j < sorted.len() ==> nanos(sorted[i]) <= nanos(sorted[j])
        &&& result == sorted[500]
    }
}

} // verus!
