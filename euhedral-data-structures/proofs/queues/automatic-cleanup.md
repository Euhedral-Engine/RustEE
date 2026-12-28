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
follows the chunk chain and uses one in-place scan per chunk. The source
audit pins the destructor dispatch and the native panic operations. It
also checks that `clear_remaining` discards the remaining items before
resuming the panic. The contract of `resume` requires only a caught
payload. A disposal receipt records a value and cannot distinguish two
equal values on its own.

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

An idle reader leaves every item in the publication window. A peek can
park a claim without advancing the published head. The
[bounded withdrawal](../../src/queues/chunk/retirement/verus/bounded.rs)
recovers that claim from the shared cursor for both tagged and compact
slots. The lease belongs to the ticket immediately before the remaining
window. The recorded publication, slot word and ticket must agree.

A separate compact read path parks the readable in a dedicated slot
and leaves a receipt in the consumer flag. The receipt identifies the
reader, flag and parking slot. This case excludes a second lease on the
shared cursor. Either way the lease stays under the final owner's view
until the scan reaches its slot.

The [bounded clients](../../tests/unit/queues/chunk/terminal_scan.rs)
start a two-place queue, offer two arbitrary values and peek. Both
offers succeed. The peek must return the first value. With the claim
parked, withdrawal recovers both values at their original tickets,
even when they compare equal. For an arbitrary interval the scan takes
one word and either a vacancy or a payload at each step. At the claimed
ticket it checks the word history, timestamp and publication view and
uses the held lease. The remaining payloads come from the window.

The scan returns a map from ticket to `Dropped` receipt. Its domain runs
from the published consumer head to the producer end, excluding the end.
The compact client passes an accepted enqueue for the claimed ticket
through `teardown_bounded` and checks the receipt's value against that
enqueue. A receipt records a destructor invocation even if the destructor
panicked and cleanup caught the panic. The bounded ring likewise accounts
for each remaining lease and returns a drop receipt for a refused box.

## Walking the last owner's chain

The [cleanup loop](../../src/queues/core/storage/reclamation.rs) starts
at the consumer's actual cursor. The last owner supplies the cursor
permission, one allocation and successor word per position, the matching
slot permissions and a view covering them. Each iteration recovers the
original box, reads its successor with Relaxed ordering and advances to
that address. The view excludes every earlier successor write. Before
the box leaves scope, the loop installs the terminal permissions for
its slots. The record of reads preserves the slot sequence, entry and
successor locations, and the ticket and value of each pending item.
The last read returns null. Only the loop's local pointer advances.

The [two-chunk caller](../../tests/unit/queues/core/raw_chunk_retirement.rs)
allocates both chunks, creates the consumer cursor and writes the
successor through the queue's staging operation. It checks the recorded
addresses, the exact recovered chunks, the timestamp of the staged
write and the final null read. The exclusive successor permissions
also prove that different positions name different successor cells.
Staging the successor is sufficient for this exclusive walk. An active
consumer must first observe the corresponding link marker.

## Unread publications across growth

For a growing multi-producer queue, the
[withdrawal proof](../../src/queues/chunk/retirement/verus/chain.rs)
starts at the generation named by the consumer and follows each
committed handoff to the producer's current allocation. The consumer
supplies its share of the first allocation. Later generations still
hold the shares reserved for a reader. Each successor is the next
generation in publication order even when the numbers have gaps.

The [final owner](../../src/queues/chunk/retirement/verus/generation.rs)
has the returned reader, the settled tail and the offers between them.
Every reserved ticket in that interval needs a publication. Acquiring
the last tail covers the installation of each successor and its incoming
link. The claim intervals identify which chunk owns each ticket. If a
consumer restored an item after a sink refused it, the consumer's view
covers that later publication. The sink must return the item it received.

Each [slot](../../src/queues/verus/growing_physical/cleanup.rs) contributes
its allocation share and either the stored item or a vacancy. A link
supplies its post-publication word and its vacant payload right. It
never contributes an item to the scan.

The [caller](../../tests/unit/queues/core/raw_chunk_retirement.rs)
connects those rights to the cleanup loop. Each publication at or
after the logical consumer position occurs in exactly one recovered
chunk, in its original generation and with its original value. Every
item prepared for cleanup corresponds to such a publication. Distinct
tickets remain distinct even when values compare equal. The
[constructor cases](../../tests/unit/queues/core/mp_live.rs) recover
one empty allocation and a pair of linked allocations after two offers.
The latter case acquires the tail in the caller to establish visibility.
It checks the original head, the successor, the null terminator and the
value of each ticket in its own chunk. In a four-slot bounded queue,
a fifth offer reuses the first physical slot after four removals.
The terminal packet for that allocation contains only the fifth ticket
and its value. A
[linked chunk](../../tests/unit/queues/chunk/growing_boundary.rs) with
a pending item and a marker yields one disposal receipt for the item.

## Growing single-producer cleanup

A single producer and a single consumer each return a cursor when
they release their role. The last owner takes the role flags apart
using the enrollments on the same Core. When both flags are free and
their last releases are visible, the [two returned views](../../src/queues/verus/growing_spsc/cleanup.rs)
cover every unread publication. The reader can supply a later release
when a refused transfer restored the front item.

The [chain proof](../../src/queues/chunk/retirement/verus/single_chain.rs)
starts with the consumer's half of the current allocation. Each
committed link supplies the other half and the reader's half of the
successor. The writer still owns its half of the last allocation.
A link has no payload. The first item in the successor uses that
ticket. If a peek parked the front, the [slot proof](../../src/queues/chunk/retirement/verus/single.rs)
returns the loan to the scan of the consumer's current chunk.

The [cleanup caller](../../tests/unit/queues/core/raw_chunk_retirement.rs)
connects these permissions to the same loop. Every ticket from the
published head up to the producer end occurs in exactly one recovered
chunk. An accepted offer for any such ticket identifies its value.
A fresh two-slot queue with three offers forces a link. Peeking before
cleanup leaves the first value in the first chunk and the third ticket
in a later chunk.

## Connection to automatic destruction

`RoleFlags::withdraw_free_roles` takes the flag invariants apart and returns
the roles with their enrollment identities. Each role keeps its handback
view private. The checked client assumes `visible_in` for both roles.
Withdrawal alone does not establish that the destructor sees those views.
`teardown_bounded` uses those roles to install the terminal permissions in
the original first chunk. The checked client scans the chunk explicitly
and returns the empty allocation. The native `Drop for Core` calls the
checked walk. The source audit checks that it calls the walk after
lifecycle retirement and that no recovered box is forgotten. Rust's
implicit destructor calls and deallocation remain native. The walk
establishes what each destructor receives. The in-place scan verifies
the disposal receipts when called with those permissions. The native
boundary still has to supply the last owner's view and recover the
permissions from the shared queue.

For enrolled single roles, the flag withdrawal identifies the queue's
writer and reader. The caller must establish that the flags are free
and cover the last writes to both flags, the startup views where present,
and the initial allocation. The separate compact path also relies on
matching flag and parking identities. The last `Arc` release and acquire
fence are outside this proof. Multi-role queues without enrolled single
roles use a different protocol.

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
