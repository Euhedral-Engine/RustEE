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

The bounded SPSC constructor with handles installs the slot protocol
while it still owns the Core. The sealed storage code uses the original
slot permissions for either tagged or compact items. The startup proof
retains the original full pointer and ties the initial reader and
writer to the installed protocol. The returned handles share the same
adopted Core. The [constructor clients](../../tests/unit/queues/bounded_activation.rs)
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

## Checked callers and public dispatch

The [bounded slot proof clients](../../tests/unit/queues/chunk/typed_terminal.rs)
construct a real Core, attach the original slot permissions, and
register the owning Arc. They exercise the original slot loans, tagged
and compact Acquire, publication, tail commit, and reader handback.

The bounded tail commit uses the queue's existing Release after the slot
publication. It advances the advertised tail and leaves the FIFO's
published end fixed. The tagged and compact clients each check both
operations on the same adopted Core.

The checked first offer starts with the producer returned by the public
constructor. It reads tail and epoch with Relaxed, in that order, using
the same load as an ordinary offer. The original word permissions prove
that the cached epoch grants room. Both storage types then borrow slot zero
from the original allocation, publish the item, and commit the tail. The
producer's receipt identifies the original cell, its preceding EMPTY write,
and the exact tag or pointer write added by the slot Release. For a compact
slot it retains the full pointer, including provenance, and the logical item.
The ordered tail write carries the slot publication's view. The
[public producer clients](../../tests/unit/queues/bounded_activation.rs)
check these facts and the preserved role and entry cache.

General public dispatch still needs to carry these permissions through role
handoff, later offers and credit renewal, and the consumer's take and clear.
Final cleanup needs a completed reader handback and a receiving view that
covers the retained payloads.
