# Floating-point atomics and striped counters

[AtomicDouble](../../src/atomics/atomic_double.rs) and the
[floating-point array](../../src/atomics/padded_atomic_double_array.rs) store all
64 bits of a value. An exchange compares encodings, so the signs of zero
and distinct NaN payloads matter. A successful callback update writes the
callback's exact result from that attempt. Arithmetic adds use the
existing weak exchange loop. The written value satisfies binary64
addition for the two actual operands. Operations that recompute a
returned sum apply the same arithmetic rules to the original operands.
Rust can choose a NaN encoding separately for each arithmetic operation.

The [integer adder](../../src/atomics/padded_long_adder.rs) and
[floating-point adder](../../src/atomics/padded_double_adder.rs) reduce logical
elements in increasing index order. Each read is acquire. Sum-and-reset
swaps zero into every logical element with sequential consistency and
reduces the previous values from those swaps. Reset publishes zero with
release ordering. Writers can continue during a reduction. The receipts
describe one observation or exchange per slot. Each fill and reduction
receipt connects the caller's starting view through every visited slot to
the final view. A traversal of an empty array leaves the view unchanged.

With [exclusive word permissions](padded-integer-atomics.md), the
[striped callers](../../tests/unit/atomics/ordered_adders.rs) derive the
minimum, maximum, wrapping sum returned by a reset, and zero sum afterward
from two earlier indexed writes. The reset proof reads each remaining
slot at its original value before replacing it. A one-stripe caller
recovers an arbitrary thread-selected addition. Another fills a stripe
with a NaN payload and derives a positive-zero sum and cleared word.
Shared reductions can still interleave with writers.

- The integer sum wraps, and its mean accumulates into an exact i128 sum
  before rounding the conversion and division.
- Floating-point reductions skip nonfinite observations. Sum and mean
  start from positive zero and add in binary64 order. The mean counts
  only finite slots. Sum-and-reset also clears ignored slots, and writes
  positive zero. Min and max return a selected finite operand at every
  step. A tie between signed zeros follows Rust's min or max operation.
- Random updates map one mixed word of the per-thread stream to a logical
  element. The proof checks the mixer and the mapping. It does not tie the
  word to the thread's previous state: that each call advances the stored
  state by one step is the trusted native step. Indexed updates follow the array's indexing mode.
  The existing bounds panics apply to out-of-range access and random
  selection from an empty adder.

## Dependencies and test coverage

The [binary64 contracts](../../src/atomics/verus/float_primitives.rs) relate
Rust's bit conversions to vstd's injective bit encoding. Three one-way
implications connect the native add, divide, and i128 conversion result
predicates to the [binary64 rounding relations](../../src/atomics/verus/float.rs).
Those relations use exact subnormal-size units, rounding to nearest with
ties to even, overflow and underflow, signed zeros, infinities, and NaNs.
The model permits any NaN for a NaN arithmetic result. Rust places
additional limits on the encodings the implementation can choose. The
min and max contracts apply to finite operands and allow either zero
encoding on a mixed-zero tie. Verus checks all arithmetic call sites,
the compare-and-exchange loops, and the reduction steps.

The first use of the [thread-local stream](../../src/atomics/thread_random/state.rs)
seeds its state through the standard library. The pinned TLS boundary
reads and advances that thread's state once. The proof ties the returned
word to the step's after-state and checks the mixer and the index selection.
The step's before-state is not tied to the thread's stored state. The
[source audit](../../../docs/verus/trust-checks.md) checks the single TLS call and
the recorded atomic and callback call sites in traversal and retry loops.
The [cold platform query](../../src/atomics/parallelism.rs) provides an optional
positive count within the padded layout limit. That bound is trusted and
no code checks it: it holds when the platform reports fewer than 2^30 CPUs.
The constructor returns the query result in an erased receipt. Verus
checks that the width equals the reported count on success and one on
failure. The source audit ties the receipt to the platform call and
checks that both default implementations delegate to this constructor. Fixed storage, element traversal, and atomics allocate no
additional memory in steady state.

The native boundaries include the platform query, TLS initialization,
arithmetic and bit conversion contracts, and panics on invalid indices.
The [array caller](../../tests/unit/atomics/ordered_arrays.rs) proves
bitwise comparison and replacement for arbitrary input encodings under
the bit conversion contracts.

The [native tests](../../tests/padding.rs) check signed zero, subnormal
addition, ties to even, overflow and an invalid sum. Invalid indices must
panic before invoking the update callback. A [thread-local stream
test](../../tests/unit/atomics/thread_random.rs) checks both the recorded
state change and stream output under Miri.
