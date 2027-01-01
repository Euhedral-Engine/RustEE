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

# Link topology

Parent and downstream links must form acyclic paths within one registry.
Both link operations reject identical endpoint edges before publishing a
link. The downstream operation applies that check at each edge it visits.
Callers must prevent cycles involving distinct edges, including when wiring
links concurrently.

For custom nodes, topology reasoning assumes that repeated calls to `edge`
identify the same edge and that an override of `fast_node_erased` represents
the same node and edge. Built-in nodes supply these associations directly.
