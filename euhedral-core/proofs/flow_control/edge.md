# Edge closure and notification

Each edge has separate one-shot flags for initiating closure and claiming a
receiver notification. The sequentially consistent swap returns success only
to the caller that changes the flag from false to true. Its proof uses the
atomic history to bind the initial false value to its unique timestamp, and
moves the matching transition right out of the invariant on success. The
acquire, relaxed, and sequentially consistent reads retain their runtime
orders.

The flag proof covers admission to the closure and notification branches.
Receiver installation, the fence pairing between attach and close, and the
receiver callback lie outside this proof.
