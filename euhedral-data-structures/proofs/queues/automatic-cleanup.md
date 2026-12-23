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
pins that dispatch and the native panic operations.

A new concurrent queue Core has a single adoption permission bound to its
actual head-chunk cell and a fresh lifecycle location. The ordinary queue
constructor moves that Core into its owning Arc, then records adoption in
erased proof state and consumes the permission. A standalone Core stays in the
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
Each slot's disposal returns the `Dropped` receipt of the value it destroyed,
and the whole pass returns a map from ticket to receipt whose domain is
exactly the full tickets of the terminal state. Both scan clients prove that
the map equals the window's recorded rights, each ticket with its value: the
installed state carries the items of the packed rights, and the packed rights
are the window's. The scan accounts for no held front and no reservation, and
a vacancy is the empty word, so a link word cannot occur in a slot. After a
caught panic a receipt still means that the destructor ran, though perhaps not
to its end. A slot function that skipped
a payload could not produce its receipt. The same holds for the bounded ring:
a refused push returns the receipt of the box it destroyed, and the ring's
teardown returns receipts for exactly the entries between the taker and
returner positions, each with the value of the lease the window held for that
ticket.
Automatic Core destruction still needs to transfer the actual quiescent slot
state and its matching unclaimed reader to that scan. Final visibility must
cover the recovered allocation's initialization, the reader's clear history,
and each remaining publication's recorded Release view. The receiving view
belongs to the same adopted allocation and is used only during destruction.
Each link in a growing queue needs its own allocation custody.

`quiesce` takes the slot custody out of the bounded invariant once the
producer right is returned and no reservation is held. What it returns,
`TaggedQuiescent` or `CompactQuiescent`, says that every slot holds a current
publication or is vacant, so no slot is unknown, and that the reader is
unclaimed. `into_terminal` turns that state and the final receiving view into
the terminal scan's input, and requires the view to cover the allocation's
initialization, the reader's clear history and each publication's Release
view. Still assumed by the caller: the parked reader is supplied as an input,
and no production caller of `quiesce` exists until the cleanup hook is wired.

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
