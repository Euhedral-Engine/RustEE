# Automatic queue and pool cleanup

Dropping a queue or object pool attempts each stored item's destructor even
after another item has panicked. Each concurrent queue chunk contains its
own item destructor panics. The chain owner can continue through subsequent
chunks, and partitioned queues use the same cleanup in every partition.
PlainQueue contains panics as it consumes its remaining items in queue order.
SinglePool also destroys the items in its reserved local buffer. When a
successful reset is followed by refused automatic return, a `Pooled` guard
contains the rejected box's destructor panic.

Explicit `PlainQueue::clear` still propagates the first item destructor panic.
Its cleanup guard empties the remaining queue before that panic continues.
If a `SinglePool::clear` destructor panics while clearing the local buffer,
the buffer cleanup completes and resumes that same panic before clearing the
return queue. Explicit concurrent queue clear and drain preserve their
callback and item ownership rules. A `Pooled` reset failure still follows
the [reset policy](../pool/object-pools.md).

The [checked cleanup loops](../../src/cleanup.rs) destroy items in place so
large values stay in their existing storage. The vector cleanup owns the
initialized slots until their destructors finish. PlainQueue restores each
consumed head from the ring's vacant slot and advances its bookkeeping
before propagating an explicit clear panic. The
[native boundary](../../src/cleanup/native.rs) captures one unwinding
destructor panic per item and contains a panic from dropping that panic's
payload. It forgets the final secondary payload to
avoid another destructor call. The boundary relies on Rust's unwind and
destructor dispatch and allocates no storage on the successful path. Rust's
panic hook still runs for caught panics. Automatic concurrent queue destruction
uses the native chunk chain and one in-place scan per chunk. The source audit
pins that dispatch and the native panic operations. It also
pins that `clear_remaining` discards the remaining items before it resumes: `resume`
requires only a caught payload, so a caller that skips the discard is refused by that
rule, not by the proof. A disposal receipt names the value it was made for; a second,
equal value is not told apart from it.

A new concurrent queue Core has a single adoption permission bound to its
actual head-chunk cell and a fresh lifecycle location. The ordinary queue
constructor moves that Core into its owning Arc, then records adoption in
erased proof state and consumes the permission. The recording step returns an
[evidence value](../../src/queues/core/assembly/arc_adoption/published.rs)
that only the open phase can create, after the adoption fraction was parked in
it, and names the Core's head chunk and the consumed permission, so a recording
step that did nothing does not verify. The evidence does not stop a body from
setting the phase back to local after it was minted in the same open; only the
pinned text of that body does. A standalone Core stays in the
local phase. The native batch-setting path can mutate only the configuration
inside a unique Arc. The Core destructor consumes the erased lifecycle state
once before visiting the first allocation. The consumed state records whether
the same Core went through Arc adoption. The final owning Arc must also provide a
receiving view that covers its earlier owners' completed accesses. Local
retirement needs its own exact permissions and view.

Exclusive bounded recovery consumes the original chunk right held by the Core.
The checked recovery reads the actual head cursor, reconstructs the same Box,
and proves that its Relaxed successor read returns null. The recovered Box
contains the original slot sequence. The caller must already hold a view
covering initialization.

The [bounded scan clients](../../tests/unit/queues/chunk/terminal_scan.rs)
consume the exact terminal permissions for the recovered slot sequence. Their
single pass checks tagged and compact disposal in place, visits every slot,
and accounts for each current publication or vacancy without unwinding.
Automatic Core destruction still needs to transfer the actual quiescent slot
state and its matching unclaimed reader to that scan. Final visibility must
cover the recovered allocation's initialization, the reader's clear history,
and each remaining publication's recorded Release view. The receiving view
belongs to the same adopted allocation and is used only during destruction.
Each link in a growing queue needs its own allocation custody.

The [compiled regressions](../../tests/automatic_cleanup.rs) check exact
destructor calls across chunks, partitions, and the object pool's separate
storage during normal drop and an active unwind. They also check preservation
of the first explicit-clear panic and explicit boxed return behavior. The
[worker-stack cases](../../tests/automatic_cleanup.rs) exercise empty
containers and large populated items alongside unwind cleanup. The
[pointer slot test](../../tests/unit/queues/chunk.rs) checks cleanup across
multiple compact-pointer chunks. The [last-producer regression](../../tests/unit/pool/recycler.rs)
checks that a recycler gets its original refused box while its final producer
releases a queue with a panicking destructor. CI runs the worker-stack cases
natively and the other cleanup cases under Miri.
