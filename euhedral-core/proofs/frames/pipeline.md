# Step and pipeline frames

## Step frame

Execution returns the result of `execute_step`. On normal finalization,
the [action selector](../../src/frames/step/transfer.rs) uses the sampled
liveness value. A dead frame goes directly to the abandonment callback.
For a live frame, the selector passes the frame and action data returned
by the decision callback to the matching advance, park or finish callback.
The refusal check passes the exact value in `Err` to the refusal callback.
It returns directly for `Ok`.

Error finalization passes the supplied error to `failed` and uses its
return value to finish the step. The
[finish operation](../../src/frames/step/terminal.rs) extracts the frame
and report data, calls the recycling callback and passes the returned
report data to the reporting callback. It returns the recycling result
unchanged. Recycling passes the result of reset to the recycle callback.

## Pipeline frame

- [Payload](../../src/frames/pipeline/payload.rs) operations propagate an
  earlier error or rejection. Only an adjacent successful step consults
  the next filter. A missing input or predicate passes the filter. A
  transform requires input to succeed. Missing input and transform errors
  leave the output slot unchanged. Success stores the transformed value.
- [Stage selection](../../src/frames/pipeline/transition.rs) requires a
  valid current stage. Cancellation takes precedence over filtering.
  Otherwise the last stage succeeds and any earlier stage advances by
  one within bounds. Reset clears both disposition flags.
- [Placement](../../src/frames/pipeline/routing.rs) uses an explicit next
  policy when present. Without one, it selects the default if the previous
  stage had a policy and leaves placement unchanged otherwise. A routed
  stage is unordered. Stage offsets use wrapping addition.
  Rewind from a nonzero stage resets the index to zero and returns the
  root policy result and saved first hash. At zero it returns no update.
- [Reporting](../../src/frames/pipeline/report.rs) passes the outcome to
  the publication callback when a slot is present. It uses the optional
  completion returned by that call, or the original option when there is
  no slot. It invokes the callback only for a present value.

## Seed ordering proof handles

Verus callers import `euhedral_core::frame_ordering::{new_seed, draw_seed,
SeedDraw, ViewSeen}`. Initialization returns the initial timestamp and
history permission for the new seed word. A draw requires a matching
`AtomicPointsTo<u64>` and the caller's `ViewSeen`. It returns the sampled
seed and records a Relaxed load followed by a separate Relaxed store of
that sample plus the span, with wrapping addition.

The [`SeedDraw` receipt](../../src/frames/verus/ordering.rs) records the
location, the two timestamps and message views,
the sampled and stored values, and the thread views before, between, and
after the operations. The [ordering proof](../../src/frames/verus/ordering_client.rs)
checks the read and write as separate atomic accesses.
The receipt describes the accesses without granting history or view authority.
A draw makes no read-modify-write or seed uniqueness guarantee.

## Native boundaries

The checks describe individual operations on normal return. The
[step](../../src/frames/step.rs) and [pipeline](../../src/frames/pipeline.rs)
adapters supply the callback arguments and implement the trait methods.
The checks assume the callback contracts, including preservation of report
data and the optional completion. Stage code, chain access, header writes,
hash mixing, recycling internals and panic handling remain native.
