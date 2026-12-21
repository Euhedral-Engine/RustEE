# Queue sizing and indexing

The [queue helpers](../../src/queues/queue_utils.rs) prove the following bounds and
equivalences for release builds.

- For a positive chunk size, the rounded size is the least power of two that
  fits it, capped at `MAX_SIZE`.
- A ring layout provides both the length used for allocation and the mask
  used for indexing. The mask wraps an element counter to the same slot as
  dividing by two and taking the remainder by the ring size. The index is
  smaller than the layout's length.
- Seed routing returns the high half of the unsigned product. For any positive
  number of partitions, the result is a valid partition index.

The proof relies on Verus's standard leading-zero specification and arithmetic
lemmas. The [plain tests](../../tests/queue_utils.rs) also check that the Rust entry
point rejects zero by panicking.

Concurrent queues accept signed positions. The masking operation uses the
same slot as Euclidean division of the signed position by two, followed by
the remainder modulo the ring length. A negative position's unsigned bit
pattern adds a whole number of ring rotations, so crossing the sign
boundary preserves physical indexing in every supported ring.
