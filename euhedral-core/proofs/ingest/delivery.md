# From delivery to dispatch

## Who runs the frame

An execution terminal passes its frame to the executor. Its default
single-frame path checks liveness before calling the body. With a dead
frame it invokes normal finalization on the original owner. The live
path takes the owner back from the active slot after the body returns.
The [dispatch proof](../../src/ingest/verus/delivery.rs) connects that
slot to the [default finishing decisions](../generics/executors.md) and
[default frame finalizers](../frames/ownership.md).

Success and cancellation send the post-body owner to the normal
finalizer. An ordinary failure sends the same owner and error to the
error finalizer. With the default frame methods, either finalizer
forwards that owner to recycling. A caught body panic sends the
post-body owner and payload to the panic handler. Panic conversion
and effects of the native recycler remain outside the proof.

## What a receipt means

A receipt records the postcondition of a checked operation on particular
arguments. A consumer can use one only with matching preconditions.
The proofs connect operations on those arguments. For instance,
a retained item cannot supply a position in the delivered prefix
from that visit. A later visit can deliver it.

Native source checks pin the adapter calls. Assumptions include the
mapping from a stored receiver to the selected callback, the frame and
header selected by native type erasure and the callback contracts on
normal return. An arbitrary receiver can buffer or forward the frame.
Execution by the default executor comes into scope only on a path
that selects that executor. Neither registration nor a successful offer
guarantees eventual execution.
