# Frame forms

These guarantees apply on normal return. Each frame inherits the
[default methods](ownership.md#default-frame-methods) it does not override.

## Array and collection frames

The [batch loop](../../src/frames/base/batch.rs) borrows each child in iterator
order. It skips a child observed dead and calls the execution operation
once for a child observed alive. Execution leaves the children in the
batch and does not finalize them.

The first error, including cancellation, stops the loop and is returned
unchanged. Reaching the first end of iteration returns success, including
for an empty batch. The cursor cannot advance after either outcome.
The proof records the visited items and their results. Exact correspondence
with an input sequence requires the iterator's Verus sequence contract.

## Runnable and once frames

A [runnable frame](../../src/frames/base/runnable/task.rs) calls its task once
per execution and returns success on normal return.

A [once frame](../../src/frames/base/once/continuation.rs) takes its pending
continuation before invoking it. Execution supplies `true`. Cancellation
and normal finalization supply `false`. An empty slot makes no call.
Cancellation returns whether the slot was occupied.

## Callback frames

[Execution](../../src/frames/base/callback/result.rs) borrows the payload and
stores the function's result. Taking the result returns the previous value
and empties the slot. Recycling clears the slot. Normal finalization passes
the frame to the delivery callback if the slot is occupied and to the
recycling callback otherwise.

## Dummy and benchmark frames

Both use the default execution method. The
[benchmark seed](../../src/frames/base/benchmark/routing.rs) is absent for an
ordered frame. For an unordered frame it is the wrapping sum of the base
seed and the frame index.

## Native boundaries

The checks use the supplied callback contracts. Iterator implementations,
liveness observations, child dispatch, callback bodies, routing hash
updates and recycler internals remain native. The
[frame tests](../../tests/unit/frames) exercise concrete implementations.
