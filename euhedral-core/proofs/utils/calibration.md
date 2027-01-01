# Calibration

[Integer work](../../src/utils/calibration/run.rs) starts with the supplied
seed and performs the requested number of wrapping mix and rotate rounds.
Zero rounds return the seed.

The [public entry point](../../src/utils/calibration.rs) passes the hashing
crate's base seed into the checked benchmark. Zero cycles return zero
duration without sampling. For a positive cycle count the
[measurement history](../../src/utils/verus/measurement.rs) pairs each
elapsed duration with its start reading and carries each work result into
the next run. The benchmark returns the middle of 1,001 sorted durations,
including duplicates. Verus checks that the sorted sequence contains the
same multiset as the samples.

The [standard library contracts](../../src/utils/verus/calibration.rs)
treat `black_box` as an identity and order durations by their nanoseconds.
Sorting uses the Verus standard library's permutation and order guarantees.
The proof makes no claim about optimization barriers, clock precision or
how long the work will take.
