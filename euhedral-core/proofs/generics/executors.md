# Default executor proofs

Verus checks the operations used by the default `AbstractExecutor::run`
and `run_batch`. It does not verify an implementer's `execute` body,
custom hooks or overrides of those defaults. The checks assume the
supplied callbacks meet their contracts on normal return.

## Ownership and routing

The [default executor operations](../../src/generics/base/execution.rs)
use a single owning slot. A dead frame goes directly to the dead-frame
handler. For a live frame, the body borrows the frame in that slot.
The operation takes it out before passing its post-body value and result
to the finishing callback. The slot is empty on return. The
`dispatched` predicate relates a frame to its liveness observation,
mutable body transition and finishing arguments.

The [proof clients](../../src/generics/verus/executor.rs) check the
finishing callbacks for both dispatch modes. Success and cancellation
select normal finalization. Other errors go to the failure handler with
the same frame and error. A caught execution panic goes to the panic
handler with the frame and payload.

## Batches and unwinding

The [batch loop](../../src/generics/base/batch.rs) proves on normal return
that the input is exhausted and each position in the original remaining
sequence has a matching dispatch receipt in order. The proof requires the
iterator laws and a decreasing measure from Verus. Applying this guarantee
to a vector drain relies on its native iteration order and finite length.
The receipts are erased during compilation.

After an unwind the recovery operation takes the active frame if present
and passes it to the panic handler. With an empty slot it reports the
panic without dispatching another frame. Recovery leaves the slot empty
and selects continuation exactly for an unwind. The completion and
finalizer helpers pass caught payloads to their reporters through the
[same error handoff](../../src/frames/base/ownership.rs) as a refused offer.

## Native boundary

A diagnostic borrows its inputs. If formatting or the logger unwinds,
the adapter discards that panic without logging it. The error finalizer
still receives the original error. If disposing of a panic payload
unwinds, the adapter forgets the secondary payload to avoid another
unwind. The [executor tests](../../tests/executor_logging.rs) check
error identity, finalization counts and progress through the remaining
batch after a diagnostic panic.

The [adapter](../../src/generics/executor.rs) supplies liveness and
cancellation tests, timing, frame hooks, and the actual calls to
`catch_unwind`. The proofs check decisions given their results. They rely
on the slot and vector drain retaining their state across unwinding,
including removal of the current item and preservation of the suffix.
Panic capture, conversion, logging, payload disposal, allocation, vector
capacity and behavior during unwinding remain native. Callback guarantees
require normal return. No progress or unwind safety claim applies to
arbitrary hook implementations.

For attachment, [shared forwarding](../../src/generics/base/defaults.rs)
preserves the selected CPU, executor and pushed frame. The executor's
terminal passes `u64::MAX` to `request` when given an upstream handle.
How the source handles demand is outside the proof. A direct handle is
produced exactly when the supplied type test succeeds. CPU selection,
type identity, erasure, reference counting and wiring are native.
