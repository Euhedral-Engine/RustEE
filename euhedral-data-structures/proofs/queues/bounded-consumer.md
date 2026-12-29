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

The compact example uses one thread view for both roles. It borrows
each item from the claimed front and then polls that same item. At
the third borrow the view covers the first clear's complete writer
view and the new publication's Release. The new publication has a
later timestamp even when the two items have the same pointer value.
A handoff between roles must preserve the reader's view separately.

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

The [public single-consumer API](../../src/queues/queue/spsc.rs) (`poll`,
`peek`, `drain`, `drain_all`, `drain_while`, `clear`, `drain_to`,
`drain_to_inspect`, `size_long`, `is_empty`) and
[QueuedBatch](../../src/queues/queue/batch.rs) call the verified unified
paths in [single_consumer.rs](../../src/queues/core/assembly/single_consumer.rs)
and [slot_selection.rs](../../src/queues/core/assembly/slot_selection.rs) across
both `TaggedSlot<T>` and `PointerSlot<T>` and both bounded and growing SPSC
queues.

`Core::sc_slot_spsc` performs the bounded two-iteration slot selection loop
(at most one `LINK` hop to the successor chunk via `Core::sc_advance_chunk_spsc`,
followed by observation in the successor chunk), retiring the predecessor chunk
to the recycler and proving termination without `requires false`. On an
unpublished front, slot observation mints an authenticated
`EmptyObservation` / `SpscEmptyFront` witness from the publication registry's
recorded empty views (and growing generation invariants guarantee every
successor publication view covers its predecessor's `LINK` release view).
Calling `SpscEmptyFront::excludes_visible` against any `SpscEnqueue` receipt
whose `published_view()` is covered by the caller's pre-call `ThreadView`
derives a contradiction, ruling out vacuous `None` or zero-progress outcomes on
`poll`, `peek`, `drain`, `drain_all`, `drain_while`, `clear`, `drain_to`,
`drain_to_inspect`, and `QueuedBatch::next`.

Both `Core::sc_poll` and `Core::sc_peek` reuse `Core::sc_slot_spsc` and track
any peeked front in `SpscActiveFront` custody across `peek -> peek -> poll` and
`peek -> release_claim -> try_consumer -> received_spsc_release -> attach_spsc_from_queue -> poll`.
For compact queues (`PointerSlot<T>`), a held front carries the Acquire that
selected it, the reader's claim, and the borrowed word permission; `restore`
returns the word on poll or role release and `reissue` withdraws it again on
reattachment. For tagged queues (`TaggedSlot<T>`), `SpscActiveFront` carries
the held item claim and slot custody in the same uniform state, so repeated
peeks and release/re-checkout handoff preserve `spsc_ticket()`,
`spsc_held_peek()`, `spsc_front_ready()`, and the exact front item on both
representations.

`Core::sc_drain` and `Core::sc_transfer` batch head publication through
`HeadCommit::finish` (with an unwind-only destructor in
[trusted_drop.rs](../../src/queues/core/trusted_drop.rs) to commit already-removed
items on callback panic). `Consumer::{drain, drain_all, drain_while}` return
ghost callback traces (`SpscConsumeTrace<T, F>` and `SpscDrainTrace<T, F, G>`)
recording `call_ensures` for every delivered item and every checked `stop`
predicate element (including the stopped element held at the front via
`spsc_held_peek()` and `spsc_held_item()`). Likewise,
`Consumer::drain_to_inspect` returns `SpscInspectTrace<T, I>` proving
`call_ensures` on `inspect` for every transferred item and for any refused
front item. Because the pinned Verus toolchain does not support closures capturing a
mutable reference, Verus clients that accumulate into a `Vec<T>` or `VecDeque<T>`
use `Consumer::drain_to` directly (which proves exact FIFO append), while
`drain*` and `drain_to_inspect` record the callback postconditions on the
reported inputs and results. These `call_ensures` facts alone cannot rule out
an extra call whose result is discarded. The [partitioned drains](partitioned-queues.md)
exercise the shared slot operation with a stateful predicate.

On sink refusal during `sc_transfer`, the refused item is republished into the
front slot, `QueueWord::sc_restore` restores the consumer's head cursor, and
`Consumer::spsc_front_ready()` remains true so the immediate next `poll()` or
`peek()` unconditionally yields that refused item.
[Sink](../../src/queues/queue/sink.rs) uses a single blanket `Sink<T>` impl for
`K: SinkPush<T>` under Verus ([trait_def.rs](../../src/queues/queue/sink/trait_def.rs))
and proves exact FIFO append/advance and publication-receipt preservation for
`Vec<T>`, `VecDeque<T>`, `PlainQueue<T>`, `Producer<T, Single, S>` (via
`Producer::enqueued_ticket`, `Producer::borrow_enqueue`, and
`producer_transfer_published_views`), and external custom `Sink<T>`
implementations such as `RefusingSink<T>` in
[spsc_consumer_client.rs](../../tests/unit/spsc_consumer_client.rs).

Final exclusive `Core::drop` cleanup still requires the returned reader and
visibility of the remaining items in the same allocation.
