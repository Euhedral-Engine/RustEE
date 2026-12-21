# Chunk reuse

The queue keeps a bounded number of retired chunks for later allocation.
The queue consumer returns chunks and the producer that grows the queue takes
them. The configured limit caps occupancy. A power-of-two allocation lets
the ring address its cells with a mask. A limit of zero allocates no cells
and retains no chunks.

## Verified arithmetic

The [production helpers](../../src/queues/chunk/reuse.rs) round a positive
limit to the smallest representable power of two that can hold it. An
unrepresentable limit is rejected before allocating cells. A logical
position maps to its cell by masking the unsigned counter, including across
wraparound. The logical cap controls admission even when the rounding adds physical cells.

The [window proof](../../src/queues/verus/chunk_reuse.rs) shows that under a
coherent head sample and the returning side's previous capacity bound, an
accepted push leaves enough room for the new entry. Its cell differs from
each occupied cell's index. With a coherent tail sample, the allocating
side advances only when the sample covers the current head. Exclusive
teardown can walk the remaining positions with the same wrapping increment.

A head and tail sampled from one idle state give the exact count. While
reuse is in progress, each count candidate is accepted only if it is
within the configured limit. A first sample outside that range triggers
one further tail read. If that sample is also outside the range, the
observer returns zero. The position counters and arithmetic here are
unsigned and independent of the queue's signed item tickets.

## Native access proofs

The [cursor and cell operations](../../src/queues/chunk/access.rs) used by
the pool have checked contracts for the relaxed and acquire observations,
release publication, and box ownership transfer. Each receipt records the
order used by its atomic operation. Staging preserves the cell identity,
adds the relaxed pointer write to its history, and retains the original
box lease. A relaxed read with that lease and the required view returns
the same pointer and lease at the write's timestamp. Recovery consumes that
lease to restore the original box. The cursor and cell wrappers preserve the
native atomic sizes and alignments. The Loom build uses the same ring
with instrumented accesses.

## Composition obligations

The [pool](../../src/queues/chunk.rs) publishes the cell pointer with a
relaxed store before the tail release. The allocating side acquires the
tail before reading the pointer. Its head release follows the pointer
read. The returning side acquires the head before deciding that the cell
can be overwritten. Rejection destroys the input box. The allocating side
recovers a box from the original pointer after returning the cell to the
ring. Exclusive teardown starts at the current head and frees the boxes
up to the current tail.

The [callers](../../src/queues/core.rs) supply exclusive operation rights
and preserve each side's observations across handoff. A single queue role
owns its corresponding side. Multi-consumer claims serialize returns, and
the resize claim serializes allocation among multiple producers. The queue
also supplies a uniquely owned retired chunk with empty slots and a null
successor. The pool's native shells still have to connect the position and cell
histories, supply the role view at each access, and discharge every live
lease at teardown. Existing native tests exercise the zero limit, rounded
capacity, FIFO order, and cleanup. The Loom model exercises concurrent
custody transfer and publication visibility.
