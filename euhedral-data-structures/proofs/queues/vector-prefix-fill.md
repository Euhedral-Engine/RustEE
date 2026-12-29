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

The [single-producer entry](../../src/queues/queue/role_types/single_producer.rs)
and [fill loop](../../src/queues/core/assembly/single_producer.rs) prove
exact prefix consumption and an enqueue receipt for every accepted item.
[Producer credit](single-producer-credit.md) bounds the batch.

In the [single-producer caller](../../tests/unit/spsc_consumer_client.rs),
an unbounded queue takes one item and then an arbitrary vector. After the
consumer acquires the producer's publications, peek leaves the first item
at the front and poll removes it. A transfer into an empty vector returns
the entire original sequence. The next poll finds no additional item.
Matching tickets distinguish repeated values across chunk boundaries.

The [multi-producer entry](../../src/queues/queue/role_types/multi_producer.rs)
and [reservation and fill loops](../../src/queues/core/assembly/mp_reserve.rs)
prove a publication receipt for each original item in the accepted prefix.
The live proof starts with two units of counter credit per input item.
For a bounded queue with the consumer held, credit need only cover
the distance to the fixed limit. The runtime checks available space
for each reservation. See [counter limits](counter-limits.md).

The slot positions increase strictly with the input index. Other producers
may claim positions between batches. An ordinary reservation takes the
smaller of the requested count and the observed room. A
[resize](multi-producer-resize.md) reserves one item.

Both public contracts preserve the input vector's allocated capacity
and return the exact suffix
`final(items)@ == old(items)@.skip(moved as int)` under their respective
protocol preconditions. Only a bounded queue can return a short count.
A producer may observe no room while a consumer publishes space or
before the consumer frees a slot. On an unbounded queue, a normal return
consumes every item and returns the original length. The proofs do not
require an individual producer to win a retry race.

The [source check](../../../euhedral-hashing/tests/verus_trust/prefix_fill.rs)
pins the vector loop's one callback per moved index and item. It also
checks the multi-producer entry, fill loop and reservation dispatch,
including the strong tail comparison.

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
