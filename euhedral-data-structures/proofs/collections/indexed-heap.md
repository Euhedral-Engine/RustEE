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
to keep mutations within reserved storage. The proof assumes stable, lawful
`Ord` and `PartialOrd` comparisons that return normally. Every operation requires
`well_formed`, and one that reorders keys also requires `ordered`,
`lawful_key_order` and the key type's `models_rust_comparisons`. No verified
code calls the heap, so the caller supplies them for its key type. vstd has no
ordering spec for `Reverse` or `Instant` keys, so a verified caller using
either supplies `models_rust_comparisons` for it as an assumption.
The [heap ordering proof](../../src/collections/verus/indexed_heap.rs) checks the
lookup table and order after each mutation. Rust tests exercise allocation
reuse and the standard vector cleanup when a key destructor unwinds.
