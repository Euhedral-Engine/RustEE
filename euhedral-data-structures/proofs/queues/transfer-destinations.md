# Queue transfer destinations

A consumer can inspect the next item before sending it to a destination.
On success the transfer counts the item and records the destination's
change. On refusal the source restores the returned item to the front.
The [transfer contract](../../src/queues/queue/sink/spec.rs) requires a
refusing destination to return the same item. A custom implementation of
the public Rust trait must honor this rule. Its return type alone allows
it to return a different value.

The [built-in adapters](../../src/queues/queue/sink/trait_def.rs)
use the following operations in an ordinary build.

| Destination | Operation |
|---|---|
| Vector | [Append to the vector](../../src/queues/queue/sink.rs) |
| Double-ended queue | [Append at the back](../../src/queues/queue/sink.rs) |
| Plain queue | [Offer the item](../../src/queues/plain_queue.rs) |
| Single producer | [Offer through the producer handle](../../src/queues/queue/role_types/single_producer.rs) |
| Multi-producer | [Offer through the shared producer handle](../../src/queues/queue/role_types/multi_producer.rs) |

The verification build also passes a thread view. For a multi-producer
destination an adapter records the outcome of the offer in the producer's
proof state and returns that outcome. The other destinations call the
listed operations directly. The [source check](../../../euhedral-hashing/tests/verus_trust/sink_dispatch.rs)
checks the forwarding calls, arguments and returned results in both
builds. Selection of the concrete methods by the Rust compiler and the
erasure of proof arguments remain part of the trusted boundary.
