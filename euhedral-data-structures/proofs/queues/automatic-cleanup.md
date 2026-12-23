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
publication or is vacant, so no slot is unknown, and that a reader is present
and unclaimed. The reader is either the parked one, taken back with its
parking receipt, or the unparked one the caller withdrew from the consumer
flag; exactly one of the two is given. The state exports the item of every
remaining publication, equal to the payload each right of the window holds,
the window's first ticket (the reader's ticket) and its end (the producer's
end), and the views of the producer and the reader. A final view that covers
those two views is enough: `covered_by` follows, because the producer's view
covers every remaining publication and the reader's covers the initialization.
`into_terminal` turns that state and the final receiving view into the
terminal scan's input and keeps the items. The proven clients in
`terminal_scan.rs`, one per payload kind, go from these inputs through
`quiesce_slots`, `quiescent_covered_from_views` and `terminal_of_quiescent` to
the scan and conclude that the dropped tickets are exactly the window's.

The state also keeps the publication journal and its match with the window
(`active_matches` is part of `valid`), and exports the registry the
publications were offered under. For a publication that was offered under that
registry at a ticket in the window, `offered_is_item` proves the item kept for
the ticket is the item that was offered. The clients take such an offer and
conclude that the receipt dropped for its ticket holds the offered value, not
only that some item with that ticket was dropped. The offer is the
`TaggedOffer` or `CompactOffer` that wraps the record the registry returns
with each accepted push (`record_released`); the push path hands that record to
its caller and nothing keeps it, so wrapping one is a proof-side step for
whoever holds it, and only the clients and `teardown_bounded` take an offer.

`teardown_bounded` (one per payload kind, beside the payload's physical state)
composes these steps for a Core that owns its protocol: it takes the bounded
protocol out of the Core, quiesces it, joins the final view, installs the
terminal packet in the original first chunk and returns that chunk, whose plain
destructor then runs the scan once. It is proven, with no trusted body. Its
contract: the chunk comes back terminal-ready, with the protocol's slots, and
its remaining items are exactly the tickets from the reader's ticket to the
writer's end; for an offer of the same registry at a ticket in that range, the
item installed for the ticket is the offered item. The first chunk's all-vacant state is carried from the initial
allocation, so the install needs no extra assumption. The one new
`requires` about visibility is that the final view contains the initial
allocation's view, the writer's view and the reader's view; for a Core that
came from an `Arc`, the last handle's release followed by the acquire fence is
what supplies it, and that fence is the reviewed native assumption, not
something the proof derives. An exclusive read of the role flag cannot supply
the view instead: the weak-memory atomic has no exclusive read, because no
rule of the underlying model has the premise it would need.

`teardown_bounded` takes the two role flags as `FreeRoles`, which
`QueueClaim::withdraw_free_roles` (in `queues/consumer_claim/teardown.rs`)
returns: the flag's shared invariant is taken out (the flag is no longer
`ready()`), opened, and its parked writer and reader come back with whether a
handle still held the flag and the view of the last write. The conversions to
the physical writer and reader need the destructor's view to include the flag's
last write (and, for the startup case, the construction-time view).

Still assumed by the caller (open premises, stated as `requires`, never as
assumptions):
- Both flags are free: `!producer.locked()` and `!consumer.locked()`, and the
  final view contains each flag's last write (`visible_in`). Informally: when
  the last `Arc` drops, every handle that held one has released its flag and
  the dropping thread sees it. That is the owner's statement, not a fact in the
  proof; a leaked handle leaks the Core. The writer and reader the flags hold
  must be the protocol's (`writer_id`, `reader_id` equalities), which is the
  link between the flags' enrollment and the protocol.
- A queue with a multi role has no enrolled reader or writer in the flag
  (`reader_head` and `writer_head` are `None` and the enrollment is empty), so
  `withdraw_free_roles` yields no role for it and there is no bounded protocol
  to quiesce. Such a Core takes the plain path (nothing was ever published
  through a bounded protocol) and `teardown_bounded` does not apply.
- The way to reach the two `QueueClaim`s from `&mut Core` needs a wrapper in
  `role_access.rs`, which this change does not edit; until it exists the
  accessor has no production caller.
- The final view's provenance (the last `Arc` drop's acquire).
- A front the reader still holds claimed at the last drop (peek, drop the
  handle, drop the queue) is not covered: `quiesce` takes an unclaimed reader.
  The claimed cell would count as ticket first minus one, with its item from
  the parked packet's readable right, and the terminal state would be the
  window plus that cell. That needs a terminal preparation for a claimed
  reader in the bounded physical state and the final contract of the parked
  front packet; neither exists yet.
- No production caller of `teardown_bounded` exists until `Drop for Core`
  dispatches to it for bounded queues.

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
