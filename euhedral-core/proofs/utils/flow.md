# Flow measurements

## Unitless fixed-point measurements

[AverageFlow](../../src/utils/average_flow.rs) averages unitless fixed-point
measurements on the inclusive scale `0..=1_000_000`. It starts empty and
returns to that state on reset. A sample above the scale returns the rejected
value and leaves the average unchanged. The first valid sample sets the
average. Each later valid sample moves the average toward the sample by
one sixteenth of the distance, rounded down. Verus checks the arithmetic in
both directions, including absence of overflow, the bounds between the
previous average and the sample, and preservation of the scale. Error
formatting remains native.

## Worker demand

[FlowContext](../../src/utils/flow_context/mod.rs) uses one active flag and
four counters per thread. The checked slot starts inactive with zero
counters. Lookup returns its context precisely when active. Clearing hides
the context and zeros its counters. An outer callback can still hold a
reference and update the counters after a nested clear. Activating an
inactive slot therefore zeros all four counters again. Activating an
already active slot preserves every count.

Each counter operation borrows the [cell permission](../../src/utils/local_cell.rs)
for the matching field. Adding satisfied frames saturates at `u64::MAX`.
Setting original demand replaces it. Each change preserves all other
counters. Shared references use the same cell identities, with exclusive
permission to update the current values.

The trusted cell operations correspond to standard construction, read and
write for copyable values. Rust supplies [per-thread storage and callback
dispatch](../../src/utils/flow_context/local.rs). The proofs start at the slot methods and cover
individual operations. They rely on native thread isolation and sequential
access to each permission across nested callbacks.

## Recorder

[FlowRecorder](../../src/utils/flow_recorder/mod.rs) treats a zero window as
unbounded. The constructor checks the weight predicate before creating a
recorder. Only a weight outside `0 < alpha <= 1`, including NaN, can
reach the [native panic](../../src/utils/flow_recorder/weight_error.rs).
Its [transition contracts](../../src/utils/flow_recorder/verus/state.rs)
check the following behavior for each recording.

- The first recording saves the time and units, sets the count to one and
  starts the rolling sum. A time at or before the last recording changes
  nothing.
- The first positive time step seeds unit and interval averages and all
  extrema. The next step seeds the rate average. Later steps use the
  previous averages. Interval statistics use nanoseconds capped at
  `i64::MAX`.
- Once measured, a deviation from the average interval strictly greater
  than the window restarts the recorder. An explicit reset and a restart
  both forget the recording time, last interval and units, counts, sum,
  averages, variances and trends. Extrema stay hidden until reseeded.
- An accepted recording strictly past the window moves the count,
  including that recording, into the previous window and starts the
  current window at zero. The count must fit in `u64` before rollover,
  including any increment that precedes a restart. For an unbounded
  window the same limit applies between resets.

Effective count uses the current count for unbounded windows. A bounded
window returns zero past expiry and the previous count at zero elapsed
time. Before rollover, queries at or after the last recording use the
current count when elapsed time is positive and within the window.
Otherwise the remaining fraction of the previous count contributes to the
total, with a floor of one. Rolling average divides the decayed sum by
that count and returns zero for a zero count.

The [clock contracts](../../src/utils/verus/clock.rs) trust standard time
comparisons, duration conversions and saturated elapsed time. Clock
samples need not advance. The [numeric contracts](../../src/utils/flow_recorder/arithmetic.rs)
and [EWMA](../../src/utils/math.rs) trust floating-point arithmetic,
comparisons, casts and rounding.
Verus checks which arguments reach each calculation and where the results
go. Floating-point accuracy, invalid-weight panic behavior, derived trait
implementations and platform clocks remain native.
