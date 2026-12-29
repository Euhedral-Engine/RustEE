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

## Bounded teardown

The exclusive owner withdraws the two free roles before recovering the
original allocation. The writer must have finished its reservation. The
consumer supplies its physical reader with no outstanding word loan.
Together their views cover the initialization of the slots, prior clears
and every remaining publication's Release view.

An idle reader leaves every item in the publication window. After a compact
peek, the claimed front sits one ticket before that window. Its slot still
holds the published word, but the reader has moved the only readable lease
into the queue's parking slot. The consumer flag carries a receipt for that
slot. Teardown checks the receipt against the reader, flag and parking
identity and recovers the claim and lease. The claim identifies the
original enqueue in the registry. The lease stays under the destructor's
receiving view until the scan reaches its slot.

The [bounded scan clients](../../tests/unit/queues/chunk/terminal_scan.rs)
check the terminal permissions for the recovered slot sequence. Every slot
has a word permission and either a vacancy or a publication. At the claimed
ticket the scan checks the exact word history, timestamp and publication
view and uses the held lease. It takes all other payload rights from the
window. Each step removes one slot and its right. After the final slot
there are no remaining rights or held lease.

The scan returns a map from ticket to `Dropped` receipt. Its domain runs
from the published consumer head to the producer end, excluding the end.
The compact client passes an accepted enqueue for the claimed ticket
through `teardown_bounded` and checks the receipt's value against that
enqueue. A receipt records a destructor invocation even if the destructor
panicked and cleanup caught the panic. The bounded ring likewise accounts
for each remaining lease and returns a drop receipt for a refused box.

## Connection to automatic destruction

`RoleFlags::withdraw_free_roles` takes the flag invariants apart and returns
the roles with their enrollment identities. Each role keeps its handback
view private. The checked client assumes `visible_in` for both roles.
Withdrawal alone does not establish that the destructor sees those views.
`teardown_bounded` uses those roles to install the terminal permissions in
the original first chunk. The checked client scans the chunk explicitly
and returns the empty allocation. The native `Drop for Core` path still
needs a verified connection to role withdrawal, the scan and final
deallocation.

The caller must establish that both flags are free and their roles belong
to the protocol. A parked compact claim also needs the flag and parking
identities. The caller's view must cover the last writes to both flags,
startup views where present, and the initial allocation. The proof does
not derive those facts from the last `Arc` release and acquire fence.
Tagged teardown accepts an unclaimed reader. Multi-role queues without
enrolled single roles do not use this bounded protocol. Each link in a
growing queue needs its own allocation custody.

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
