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

Every integer physical slot starts at zero. A shared word records the
initial message in its history. A later read identifies the message
actually observed. Another writer may have changed the word.

For a sequence of operations with one owner, the constructor can instead
issue an exclusive proof permission for each physical word. The atomic
invariant ties its timestamp and value to the newest message. An operation
must present that permission and a thread view covering its timestamp.
A load can observe nothing earlier, and no later message exists. A store
or successful exchange advances the permission. A failed exchange keeps
it unchanged. These choices and permissions erase before execution.

The [scalar caller](../../tests/unit/atomics/ordered_words.rs) derives
the returned values after construction, release, a mismatched comparison,
a successful replacement, and arithmetic across both signed endpoints.
A [physical array caller](../../tests/unit/atomics/ordered_arrays.rs)
writes a marker into padding, fills two logical elements, then increments
one of them. It recovers the marker, the wrapped value, and the unchanged
neighbor from the actual array. The fill trace covers one store per
logical element in order. The prefix proof preserves permissions for
padding and every logical element still to visit.

The slot methods borrow fixed storage. Atomic operations allocate no
memory themselves. A caller's callback can allocate or unwind. The owned
updates use a relaxed load followed by a release store. Their native
single-writer requirement remains the caller's responsibility.

The proofs use the [weak-memory layer](../../../euhedral-weak-memory/PROOFS.md)
and [cache padding](../../src/atomics/padding.rs). Verified callers import
the receipt types and predicates from [atomics](../../src/atomics/mod.rs).
The receipts record native orderings. The memory model uses the acquire
and release consequences of sequential consistency.

The [padding tests](../../tests/padding.rs) exercise the compiled scalar
and array entry points and cache-line alignment. The
[layout tests](../../tests/unit/atomics/padded_slots.rs) check oversized
lengths without allocating a backing array.
