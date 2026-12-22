# Reading a bounded queue

A producer can reserve a position before its item is ready. The consumer
checks the slot itself. An EMPTY observation leaves the front in place,
so a later call can try again without skipping an item.

## Selecting the front

At startup the reader can see the head counter, the original chunk and
the initial state of each slot. It tracks both the head advertised to
producers and the slots it has already processed. These can differ while
a drain is in progress.

The [bounded front reader](../../src/queues/chunk/bounded_read.rs) reads
the head with Relaxed ordering. Even across signed counter rollover, that
value selects the physical slot for the next FIFO ticket. The consumer
holds the head cursor steady while it reads the slot with Acquire ordering.
It can see EMPTY or the publication for that ticket. The proof identifies
the exact write behind each read, including the tag byte or compact pointer
and the view published with it. The [checkout proofs](../../tests/unit/queues/consumer_release.rs)
exercise both slot types on the same queue that issued the reader.

## Poll and reuse

A successful poll takes the item, writes EMPTY, then publishes the next
head with Release ordering. When poll observes EMPTY, the reader keeps its
current ticket. In both cases the reader can return to the role flag once
it reaches the advertised head with no outstanding claim. The flag's
Release passes the reader's view to the next successful Acquire.

The capacity-one examples use two physical slots. After two offer and
poll pairs, the third offer wraps back to the original slot. The
[tagged](../../tests/unit/queues/chunk/tagged_reuse.rs) and
[compact](../../tests/unit/queues/chunk/compact_reuse.rs) proofs follow
the head publication through credit renewal. The producer sees the EMPTY
write before it reuses the cell.

The queue records each publication under the next FIFO ticket, starting
at zero. Publishing advances both the registry and the end of the occupied
interval by one. A successful claim removes that ticket's original record,
including the payload and the timestamp of its Release. The ordered
[tagged](../../tests/unit/queues/consumer_poll/tagged_fifo.rs) and
[compact](../../tests/unit/queues/consumer_poll/compact_fifo.rs) examples
prove that the first offer succeeds and a subsequent poll returns that
item. The compact example checks that the pointer reloaded before clearing
the slot matches the one the consumer acquired.

## Compact peek

The [compact front loan clients](../../tests/unit/queues/chunk/front_loan.rs)
retain the original FIFO claim while lending the word permission for a shared
borrow. While the reader holds the front, no ticket in the current
producer window can select that slot. With the original publication visible in the receiving thread,
the client peeks twice and takes the same item through the native slot
methods. An EMPTY Acquire leaves the entire slot protocol intact.

The [shared slot proof](../../src/queues/verus/bounded_physical/front_loan/shared.rs)
lets a reader borrow the pointer word without holding the queue invariant
open during the borrow. It removes the permission for one slot and records
its index and history. The rest of the queue retains its permissions.
Returning the word requires the same reader and the matching record.
A record from another queue cannot restore it.

The [shared peek client](../../tests/unit/queues/chunk/shared_front.rs)
starts with a claimed front, the reader enrolled in the owning Arc, and
the slot in the original allocation. It checks that the native reference
points to the item from the original enqueue. The reference's last use
precedes the return of the word permission.

## Public calls and cleanup

For a compact bounded SPSC queue, `bounded_with_handles` attaches the
slot protocol and moves its idle parking receipt into the initial reader
before Arc adoption. Attachment requires two single roles. Release
returns the idle receipt with the reader. A marked receipt carries the
view of the original compact publication through the flag's Release
and the next successful Acquire.

The [public poll](../../src/queues/queue/spsc.rs) calls `Core::sc_poll`.
The bounded clients exercise `poll_bounded_checked`. The public loop
still needs to carry the same slot custody through its native poll path.

The public peek result must borrow the consumer for the lifetime of the
returned `&T`. The checked shared peek client ends its local borrow before
returning the word loan. The public path must keep both that loan and
the readable permission in the consumer's custody until the receiver
borrow ends. A repeated peek still samples the advertised head and
acquires the same slot.

The public peek proof still needs to install the shared front invariant
from the compact Core's owned initial slot state before Arc adoption.
The reader must take the corresponding front custody. Producer admission
and publication must use that same invariant and prove they preserve the
withdrawn front while its slot lies outside the producer window. The
consumer must return the loan after the borrow and before clearing the
slot or returning its role. Final cleanup separately needs the returned
reader and visibility of the remaining items in the same allocation.
