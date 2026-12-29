# Padded integer atomics and array geometry

The [scalar](../../src/atomics/padded_atomic_long.rs) and
[integer array](../../src/atomics/padded_atomic_long_array.rs) prove which atomic
word each operation reads or writes, what it returns, and the exact ordering
passed to the native operation. Integer adds wrap. A strong exchange writes
exactly on a match. A weak exchange may fail on a match. Update and
accumulate calls return the old value or the callback's result from the
attempt that won the exchange. The receipt links each attempt's load,
callback input and result, and exchange at the same word. It carries the
failed attempts in order and identifies the observation that the winning
attempt used. The verified caller must supply a callback
that accepts every possible observed value. The proof covers completed
calls. Contention and spurious failure can extend a retry indefinitely.

The [layout](../../src/atomics/padded_index.rs) and
[storage](../../src/atomics/padded_slots.rs) proofs apply to both array types.
Logical mode addresses the cache-spaced elements. Physical mode can read
and write any slot in the backing allocation. The constructors expose
which spacing they selected, the physical extent, and the resulting index
bounds. Spacing starts at the requested width and shrinks only as needed
for the extent to fit. Mapping a raw index uses a
mask for power-of-two lengths and the Euclidean remainder after signed
32-bit truncation otherwise. The existing bounds panics precede any
callback or atomic mutation. Verified callers establish bounds and use
nonempty arrays for raw mapping.

Every integer physical slot starts at zero. The receipt of each load on a word or a slot
holds the word's history, which records the initial value at the word's first timestamp. A load
returns the initial value only when a caller shows that it read that timestamp, or that the
history holds no other timestamp. A fill visits each logical
element once in order, and a distinct padding namespace prevents the
fill from writing padding. The slot methods borrow from fixed storage
and the atomic operations themselves allocate no memory. A caller's
callback can allocate or unwind. The separate owned-update operations
perform a relaxed load followed by a release store and require a
single writer for the slot.

The proofs use the [weak-memory layer](../../../euhedral-weak-memory/PROOFS.md)
and the proven [cache-padding wrapper](../../src/atomics/padding.rs)
(`new`, `Deref`, `DerefMut`, `Default`, and `padded_inner`). The atomics return
proof receipts recording their actual native orderings, with witness types and
spec predicates re-exported from [`atomics`](../../src/atomics/mod.rs) for
external verified callers. The weak-memory model
explains the acquire and release consequences of sequentially consistent
operations. The [scalar tests](../../tests/padded_atomic_long.rs) and
[array tests](../../tests/padded_atomic_long_array.rs) exercise the plain Rust
entry points and matching results. Tests for both arrays exercise writes
to physical padding across fills, including signed zero and a NaN payload
in the floating-point array.
