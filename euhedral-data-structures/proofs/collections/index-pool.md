# IndexPool

The [pool](../../src/collections/index_pool.rs) starts with every index available
and hands them out in ascending order. A release puts the index on top of the
free stack. No index appears twice on the stack and the occupancy bitset
tracks its complement. An exhausted acquire returns `None`. Out-of-range
and duplicate releases return false and leave the pool intact. Reset restores
the initial order.

A [verified caller](../../tests/unit/collections_client.rs) exhausts a two-index
pool and releases both indices. A duplicate and an out-of-range release
leave exactly two acquisitions available, in reverse release order.

The bounds and state transitions use the [stack and bitset proof](../../src/collections/verus/index_pool.rs).
Acquire, release, and reset keep both backing vectors at fixed lengths. The
proof relies on Verus's standard `Vec` specifications. The [native check](../../tests/unit/collections/index_pool.rs)
records the free vector's capacity, exhausts the pool, releases two
indices and checks their reuse in reverse order at the same capacity.
