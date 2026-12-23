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

The compact Core's physical invariant lends the exact word permission
for the claimed slot. Its tracked map loses that row until the reader
returns it. The invariant records the slot index and the exact history
alongside the reader's authority. The loan exposes a shared borrow of the
word history. The reader returns the permission before clearing the slot
or handing back its role. Restoration puts the row back while preserving
any producer progress made during the loan.
[Physical invariant](../../src/queues/verus/bounded_physical.rs),
[front loan](../../src/queues/verus/bounded_physical/front_loan.rs).

The producer still takes its rear permission from the tracked map.
Admission distinguishes the rear from the claimed front. Both Release
paths preserve the withdrawn row's recorded history while updating the
rear slot.
[Rear admission](../../src/queues/verus/bounded_physical/rear.rs),
[tagged publication](../../src/queues/chunk/slot_link/tagged_release.rs),
[compact publication](../../src/queues/chunk/compact_payload/bounded_release/transition.rs).

The [checked Arc client](../../tests/unit/queues/chunk/shared_front.rs)
starts with an enrolled reader and visibility of a publication at the
advertised head. It loads that head and claims the original slot with
Acquire. The registry ties the claim to the enqueue at that ticket.
While holding the word loan, it reads the advertised head again and
acquires the same physical cell, pointer, timestamp, and message view.
The native borrow returns a reference to the enqueued item. The client
finishes using the reference and restores the word before returning.
[Advertised head read](../../src/queues/core/assembly/bounded_loan.rs).

The checked first compact peek records the Relaxed advertised-head read
and the selected slot's Acquire, including the view carried from one
to the other. An EMPTY result identifies the actual vacancy observed.
A receiving view that covers an ordered publication rules out that
miss. Both outcomes preserve the advertised head, reader identity,
role stamp, and idle parking receipt.

On a hit, the claimed word and readable permission move into the
consumer's erased custody. The claim belongs to the installed
registry for the original slot. The reference borrows the receiver
and its retained word together. Another checkout refuses while the
consumer holds the role.
[Receiver borrow](../../src/queues/queue/role_types/bounded_peek.rs),
[busy checkout client](../../tests/unit/queues/consumer_peek.rs).

## Public calls and cleanup

For a compact bounded SPSC queue, `bounded_with_handles` attaches the
slot protocol and moves its idle parking receipt into the initial reader
before Arc adoption. Attachment requires two single roles.

On release with a held front, the checked drop body restores the word,
retains the reader's view and stores the typed publication. Each transition
opens and closes its own invariant before the next step. The flag's Release
then returns the reader with a marked parking receipt. Its history records
one mark per free write, including an empty mark for an idle reader.

The [handoff client](../../tests/unit/queues/consumer_peek.rs) uses the
ordinary constructor at any valid capacity. It offers and peeks the first
item, then takes the queue's exclusive checkout permission with the
producer handle still live. After the checked release, public
`try_consumer` succeeds and returns the same reader, published ticket
and claim under a fresh stamp. The client also checks a second path.
The new consumer releases without resuming, passes the exact mark on, and
the next checkout again succeeds. On both paths, `resume_front_checked`
and the next checked poll return the original enqueue's item and advance
the reader once. An idle release records no mark.

Shared callers borrow the permission. A successful checkout that reads
the same Release recovers the same mark. A later checkout after another
release may see a different front.

A separate path parks a whole reader without an outstanding claim in
the physical slot protocol. Both `return_compact_bounded_reader` and
`return_tagged_bounded_reader` issue a `ParkedReceipt` bound to that
protocol's parking identity, reader and full parked progress.
`unpark_reader` consumes this receipt and restores the same progress
with the parked bit cleared. The claim flag does not carry that receipt.
Its compact front receipt tracks the claimed item while the flag itself
holds the reader.

The [public poll](../../src/queues/queue/spsc.rs) calls `Core::sc_poll`.
The bounded clients exercise `poll_bounded_checked`.
When the handle holds a compact front from a peek, the same checked poll
takes that front and its credit (ghost parameters only), repeats the front's
Acquire and returns exactly the held item; the handle then holds no front and
its lease is home again. `BoundedRead::held_ready` and `held_item` state this
for each slot type: the tagged slot lends no front, so none is ready. A client
peeks, peeks again, polls the held item and polls normally; the second poll
reads the next ticket. The public loop
still needs to carry the same slot custody through its native poll path.

The [public peek](../../src/queues/queue/spsc.rs) calls `Core::sc_peek`.
`Core::sc_peek` calls `sc_slot` without proof arguments; only proof clients
call `peek_first_bounded`.
The checked first-peek adapter installs the receiver custody for a
selection at the published head, and the slot loop proves that selection
for bounded queues only: its LINK follower states `requires false`, so the
growing successor step is not proven.

For a compact queue a held front carries the Acquire that selected it and the
reader's claim. `repeat_compact_front` selects it again through the same
adapter, with the held point as the retained front, and proves that the second
selection names the same slot and leaves the reader and the held front
unchanged. The second selection also yields an observation that matches the
held front. The tagged adapter keeps no front or loan: its peek borrows, and a
repeated tagged selection claims again.

A held front is given back and taken again by two ghost transitions. `restore`
returns its word to the shared custody through the front loan (the reader is
no longer loaned, and keeps its claim), and `reissue` withdraws the word again
for a later peek of the same front; the same-claim history ties the returned word
to the same point. The compact poll takes an optional held front with the credit
that restores it: it repeats the front's Acquire, restores the word, and
consumes exactly that front, ending with the reader at the next ticket and no
claim or loan. With no held front it claims as before.

`Consumer::peek_again_bounded` is the caller of `repeat_compact_front`. It
opens the loaned reader lease with `ReaderLease::into_held`, repeats the
selection, and closes the lease again with the same reader progress, parking
receipt and held front; the item it returns is the held front's item. The lease
keeps `held_idle_valid`: its reader is loaned and any parking receipt is idle.

The growing slot loop is not covered.

The slot loop's contract needs the slot's key to match the protocol and the
window cells to equal the link-location view of the slots.
`compact_selection_facts` and `tagged_selection_facts` derive both from the
vacancy and payload word facts. The first compact peek uses the compact
lemma through `Core::select_bounded_front`, which samples the head, checks
the ring index and calls the slot loop. The tagged lemma has no checked
client yet, and the first poll of either representation still reaches the
slot through `bounded_front_slot` rather than `select_bounded_front`.

Final cleanup requires the returned reader and visibility of the
remaining items in the same allocation.
