# U32SlotMap

The [slot map](../../src/collections/u32_slot_map.rs) admits any 32-bit key and any
machine-word value. Its fixed table has at least twice the configured
entry limit. A replacement preserves the count, and a refused new entry
leaves the table unchanged. Lookup reaches every admitted key even when
its probe chain crosses the end of the table. Removal shifts displaced
entries backward to preserve those lookup paths. Clear empties the
table and keeps its capacity. Iteration returns each live pair once in
slot order, with an exact remaining length.

The [probe and shift proofs](../../src/collections/verus/u32_slot_map.rs) use a
[deterministic hash contract](../../src/collections/verus/u32_slot_map_support.rs).
Correctness holds for any collisions. A [verified caller](../../tests/unit/collections_client.rs)
stores zero and the largest key, replaces a binding at capacity, and
checks that the other binding survives removal and reuse. This argument
places no bound on the number of probes.

`U32SlotMap::MAX_ENTRIES` is a dual-mode
constant matching the open `maximum_entry_limit()` specification and verified at
compile time against the layout-derived table limit in the
[representation boundary](../../src/collections/u32_slot_map_support.rs), which
preserves slot order when converting the backing vector to a boxed slice.
The constructor contract covers invalid entry limits. Runtime checks
exercise allocation behavior and hash distribution.
