# Frame forms

The executor owns frame dispatch and completion. A batch borrows each child
for inline execution. Each child stays in the batch until the owner replaces
or drops the collection. A once frame consumes its pending continuation.
A callback frame stores its callback result and transfers the entire frame
to its receiver on normal completion when the result is present.

## Checked operations

- [Batch](../../src/frames/batch.rs) walks the production iterator and calls
  its step on each yielded item through a cursor that owns both operations.
  The first error or first `None` seals the cursor so it cannot advance again.
  Its receipt records the visited prefix and
  each step outcome. The first error, including cancellation, is returned
  unchanged. Every earlier step either skipped the child or succeeded. When
  the iterator supplies a Verus sequence model, the receipt specifies the
  exact visited prefix and complete coverage on success. Other iterators
  still use the same loop until the first error or first `None`.
- [Once](../../src/frames/once/continuation.rs) empties the continuation slot
  and passes the previous continuation to the invocation boundary exactly
  when the slot was occupied. Execution supplies `true`. Cancellation and
  normal finalization supply `false`.
- [Callback](../../src/frames/callback/result.rs) stores the result returned
  for the borrowed payload. Taking a result returns the previous value and
  empties the slot. Reset clears the slot. Normal finalization transfers the
  input frame to the receiver boundary when a result is present and to the
  return-to-pool boundary otherwise.
- [Runnable](../../src/frames/runnable/task.rs) invokes the supplied task
  on each execution.
- [Benchmark](../../src/frames/benchmark/routing.rs) preserves ordered
  routing by returning no seed for an ordered frame. An unordered frame
  uses the wrapping sum of the supplied seed and its index. Benchmark and
  dummy execution use the shared default frame operation.

## Native boundaries

[`execute_all`](../../src/frames/mod.rs) supplies the native liveness
observation and child execution to the checked batch operations. The
liveness gate precedes execution and skips a child observed dead. The
iterator yields mutable borrows, so the batch loop receives no child
ownership and has no child finalization operation. The adapters retain
their existing constructors, swaps and recycling operations.

Frame storage, type erasure, shared kill-switch observation, routing hash
mutation, recycler internals and virtual dispatch are native boundaries.
The proofs describe effects through the supplied callback contracts on
normal return. The callback result's presence is the finalization decision
input. The decisions of executors about which frames to start or skip are
outside these checks.

The [native frame tests](../../tests/unit/frames) cover batch ordering and
early errors, retention on recycling, continuation execution and
cancellation, callback forwarding and reset, task execution and benchmark
routing.
