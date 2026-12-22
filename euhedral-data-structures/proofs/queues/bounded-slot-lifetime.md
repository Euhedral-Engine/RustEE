# Bounded slot lifetime and publication

## The original allocation

A bounded queue uses the slot array allocated by its constructor for its
whole lifetime. Its initial permissions identify that allocation, both
physical chunk cursors, and each slot's initialized history. Registering
the owning Arc preserves those identities. The consumer reads the head
chunk through its owned cursor. The producer reads the tail chunk with
Relaxed. Both resolve to the original pointer, including its provenance.
A slot reference borrows the Core, so removing the owning Arc cannot
end the allocation while the reference is still in use. See the
[bounded slot loans](../../src/queues/core/assembly/bounded_loan.rs).

The bounded SPSC constructors install the slot protocol before sharing
the Core. The sealed storage code uses the original slot permissions
for either tagged or compact items. The startup proof retains the
original full pointer and ties the initial reader and writer to the
installed protocol. Construction with handles puts the original reader
in the initial consumer. Construction without handles leaves it in the
free consumer flag. The [constructor clients](../../tests/unit/queues/bounded_activation.rs)
check both storage types and the detached startup used by a queue with
a multi-producer role.

## Publishing to the rear

The producer's cached head observation establishes room for a specific
ticket. Its mapped slot must be vacant in the producer's view. On a
later turn through that slot, the head Release that passed the previous
ticket carries the view of the prior EMPTY write. The producer must
have acquired that head message before it can reuse the slot.

For compact items, the conversion stages custody before the shared
invariant opens. The pointer Release writes one word at the selected
slot. Its receipt identifies the physical history entry and the
original item placed in the FIFO. A consumer Acquire can observe that
publication or an earlier EMPTY allowed by its view. A reader can
return its progress permission after finishing any front claim.

For tagged items, reserving the rear lends the producer only the original
uninitialized value cell. The tag and its EMPTY history stay available
to the consumer during the value write. The producer's FULL Release
then installs ownership of the initialized item in the FIFO. Its receipt
identifies the exact append after the prior EMPTY, the existing tag, and
the view carried by the new FULL write. Teardown requires the reservation to have finished so all slot permissions are
back in the invariant.

See [rear admission](../../src/queues/verus/bounded_physical/rear.rs)
and the [tagged](../../src/queues/chunk/tagged_payload/bounded_release.rs)
and [compact](../../src/queues/chunk/compact_payload/bounded_release.rs)
publication paths.

## Observing the front

The bounded reader's initial view covers the head word, the original chunk
allocation, and the slot histories. The reader tracks the advertised head
separately from completed physical slot operations. The role flag returns
the reader to the next consumer only at the advertised position, with an
unclaimed front. The flag's Release carries its current view.

The [bounded front reader](../../src/queues/chunk/bounded_read.rs) uses
the reader's advertised position to sample the actual head word with
Relaxed. The signed sample selects the same physical slot as the logical
ticket, including across counter rollover. The subsequent slot Acquire can
observe EMPTY or the matching FULL publication. Both reads carry their
original word, physical location, timestamp, and before and after views.
A FULL receipt pairs the original tag byte or compact pointer with the
exact publication message. EMPTY leaves reader and slot custody intact.
The native adapters require exclusive access to the stationary consumer
cursor for the duration of the read. The same-Core [checkout clients](../../tests/unit/queues/consumer_release.rs)
exercise this path for both storage types.

## Checked callers and public dispatch

The [bounded slot proof clients](../../tests/unit/queues/chunk/typed_terminal.rs)
construct a real Core, attach the original slot permissions, and
register the owning Arc. They exercise the original slot loans, tagged
and compact Acquire, publication, tail commit, and reader handback.

The bounded tail commit uses the queue's existing Release after the slot
publication. It advances the advertised tail and leaves the FIFO's
published end fixed. The tagged and compact clients each check both
operations on the same adopted Core.

The checked bounded offer uses the writer owned by the current producer
handle. The public constructor or a successful checkout gives the handle
that writer for the original slot protocol. The receiving view must
cover the writer's progress and the allocation's initialization.
The [producer clients](../../tests/unit/queues/bounded_activation.rs)
exercise successive tagged and compact offers with this custody.

Each offer reads tail and epoch with Relaxed, in that order. When the
epoch is exhausted, the head Acquire either confirms the existing floor
or grants credit from a later head message. The invariant remembers the
exact message until the Relaxed epoch store records the new floor in the
cache. A refusal returns the original item and retains the old cache and
writer progress. No slot is borrowed on that path.

An admitted offer uses the same physical ticket calculation after signed
counter wrap. Its receipt identifies the selected cell, the preceding
EMPTY write, and the exact tag or pointer write made by the slot Release.
For a compact slot it retains the full pointer, including provenance, and
the logical item. The following tail Release carries the publication view.

[Bounded producer ownership](bounded-producer-ownership.md) follows the
writer through startup, the flag's Release, and successful Acquire.
The public offer and the checked bounded path share the same
[producer slot selection](../../src/queues/core/assembly/producer_slot.rs)
after admission. The leaf proves that the Relaxed cursor sample identifies
the live allocation and selects its slot. The public Core caller still
needs to establish that custody and carry the producer rights through
admission, publication, and tail commit.

A checked bounded poll takes the enrolled reader from the current consumer
handle. The Relaxed head sample selects the actual slot for its next ticket.
An Acquire that observes EMPTY preserves the same reader and front ticket.
A successful poll takes the original payload, writes EMPTY, and releases the
exact next head. Both outcomes keep the reader eligible for the existing
role Release, using the view reached by the operation. The capacity-one [tagged](../../tests/unit/queues/chunk/tagged_reuse.rs)
and [compact](../../tests/unit/queues/chunk/compact_reuse.rs) clients carry
that head publication into credit renewal and reuse the original physical
slot after its EMPTY write. The publication registry starts at ticket zero.
Each typed Release issues exactly the next FIFO ticket and advances the
registry and the window end together by one. Each successful claim removes
the original record for its front ticket, carrying its exact payload and
Release stamp. Ordered [tagged](../../tests/unit/queues/consumer_poll/tagged_fifo.rs)
and [compact](../../tests/unit/queues/consumer_poll/compact_fifo.rs) handle
clients prove that the first offer succeeds and the ensuing poll returns that
item. They compare the original enqueue with the claimed ticket, then return
the reader under the reached view. The compact client also proves the exact
acquired and reloaded pointer and carries that read into the EMPTY write.
The [compact front loan clients](../../tests/unit/queues/chunk/front_loan.rs)
retain the original FIFO claim while lending the word permission for a shared
borrow. Every ticket the producer can reach maps to a different physical
slot. With the original publication visible in the receiving thread,
the client peeks twice and takes the same item through the native slot
methods. An EMPTY Acquire leaves the entire slot protocol intact.

Public poll and peek still need this custody through the Core slot loop.
Peek also needs to preserve the readable permission across the returned
reference's lifetime and carry its receiving view through role handback.
Final cleanup needs the returned reader and visibility of any retained
front payload on the same allocation.
