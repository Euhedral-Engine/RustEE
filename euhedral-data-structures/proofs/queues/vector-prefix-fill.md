# Vector prefix fill

Concurrent queue fills consume input vector occurrences from front to back.
Each batch consumes only its reservation. A zero-item refusal leaves the
source intact. A partial fill leaves the ordered suffix with the caller,
in the same allocation and with the original capacity.

[The checked cursor](../../src/queues/vec_prefix.rs) bounds every move by the
remaining initialized suffix. The batch loop advances the cursor once at
each delivery and passes the original item at that index. Its result
preserves the source allocation and the borrow's final value relation.
The [ticket conversions](../../src/queues/queue_utils.rs) bound a
single-producer batch by its credit and input, and bound a positive
multi-producer request and its reserved item count by the available input.

The [source audit](../../../euhedral-hashing/tests/verus_trust/prefix_fill.rs)
pins the batch loop and its one callback per index and item. It also
pins both producer entries, the native fill loops, and
the multi-producer reservation dispatch. A normal reservation takes the
minimum of the outstanding request and room. A resize claims one item
from a nonempty request. The native loops connect these limits to each
checked batch. They also supply the slot publications. The checked
[producer credit](single-producer-credit.md) and
[reservation and resize](multi-producer-resize.md) cover their own protocol
obligations.

The [native fill loops](../../src/queues/core.rs) can stop with pending
items only when the single producer gets no room or the multi-producer
reservation reports full. Both outcomes require a bounded queue. A
producer may still see no free slot while a consumer publishes space or
if the consumer advances after the sample. The loop leaves the remaining
items in order. On an unbounded queue, a normal return consumes every item
and returns the original length. This follows from the audited loop exits
and the checked cursor contracts. Verus does not verify the complete
public loops or prove that retries terminate.

[Public tests](../../tests/queue_model.rs) call both producer operations
inside a drain callback before the consumer publishes its head. They
check the identity of a refused item, the order of the retained suffix
and unbounded acceptance across all four role combinations.

[The raw vector boundary](../../src/queues/vec_prefix/storage.rs) supplies
three reviewed transitions. Opening clears the logical length while the
guard exclusively holds the initialized buffer. Reading moves exactly
the initialized occurrence at the cursor and removes it from the owned
suffix. Closing restores the suffix at the front with at most one
overlapping copy, then sets the length without changing the allocation
or capacity. The destructor also restores the suffix on unwind. Rust
tests cover that path, empty and zero-sized inputs, and exactly-once
destruction of moved and remaining occurrences.
