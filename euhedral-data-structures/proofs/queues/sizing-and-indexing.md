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

## Idle queue size

At rest, the [size calculation](../../src/queues/core.rs) samples the
committed head and tail. Let `B` be the queued item count, `P = 2^64` the
counter period and `W` the configured credit window in counter units.
A bounded queue has `2 * B <= W`, within the nonnegative signed range.
An unbounded queue reports the exact count when `2 * B < P - W`.

The wrapping unsigned counter difference is then `2 * B`. If the signed
difference is negative, it equals `2 * B - P`, which is strictly below
`-W` under the bound. The unbounded path therefore uses that unsigned
value and divides it by two. At the endpoint `2 * B = P - W`, the signed
difference is `-W` and the calculation reports zero. The same clamp
handles concurrent single-producer publication where the consumer can
retire items before the producer commits the tail.

The idle cutoff for a 1024-slot ring needs at least `ceil((P - W) / W)`
live chunks. Their separately allocated slot arrays total about 9.23 EB
at one byte per slot. Ordinary 64-bit user address spaces cannot hold that
backlog. [Multi-producer storage example](multi-producer-resize.md#storage-and-head-visibility)

The two-byte limit also follows for any supported unbounded ring. If a ring
has `C` payload positions, it has `C + 1` slots and `W = 2 * C`. For
`n` live chunks the backlog is at most `n * C`. Fitting two-byte slots in
`P` bytes gives `n * (C + 1) <= P / 2`. Reaching the idle cutoff would
also require `B >= P / 2 - C`, which forces `n <= C`. Then `B <= C^2`,
below the cutoff since `C < 2^30`.

During concurrent activity, head and tail can describe different times.
The count is an estimate, and item readiness follows from the individual
slot observations.
