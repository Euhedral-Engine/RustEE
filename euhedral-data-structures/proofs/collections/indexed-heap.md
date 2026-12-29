# IndexedHeap

The [indexed heap](../../src/collections/indexed_heap.rs) stores at most one key
per reserved slot. The position table and heap agree on each live slot.
Insert, replace, and removal preserve the bindings of other slots and
restore heap order. Pop returns a minimum and peek returns the root.
Refused insertions and updates return the supplied key. Iteration follows
heap order and reports its exact remaining length.

A heap starts with an empty slot range or the exact requested capacity.
Explicit reservation grows that range, and cloning and clearing preserve
it. Cloning relates each key to the source key at the same slot. The clone
keeps heap order when cloning preserves key comparisons. The insertion proof uses the [vector capacity boundary](../../src/collections/vec_support.rs)
to keep mutations within reserved storage.

Operations that reorder keys need a well-formed, ordered heap and stable,
lawful comparisons that return normally. A [verified caller](../../tests/unit/collections_client.rs)
derives the ordering laws from the standard comparison contracts for
`u32`. It lowers a key, pops the new minimum, reuses the vacated slot,
raises another key and checks the remaining minima in order. Other key
types need their own `lawful_key_order` and `models_rust_comparisons`
evidence. For `Reverse` and `Instant`, vstd supplies no ordering contract.

The [heap ordering proof](../../src/collections/verus/indexed_heap.rs) checks the
lookup table and order after each mutation. Rust tests exercise allocation
reuse and the standard vector cleanup when a key destructor unwinds.
