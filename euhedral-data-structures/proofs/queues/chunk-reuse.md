# Chunk reuse

The queue keeps a bounded number of retired chunks for later allocation.
The queue consumer returns chunks and the producer that grows the queue takes
them. The configured limit caps occupancy. A power-of-two allocation lets
the ring address its cells with a mask. A limit of zero allocates no cells
and retains no chunks.

## Verified arithmetic

The [production helpers](../../src/queues/chunk/reuse.rs) round a positive
limit to the smallest representable power of two that can hold it. An
unrepresentable limit is rejected before allocating cells. A logical
position maps to its cell by masking the unsigned counter, including across
wraparound. The logical cap controls admission even when the rounding adds physical cells.

The [window proof](../../src/queues/verus/chunk_reuse.rs) shows that under a
coherent head sample and the returning side's previous capacity bound, an
accepted push leaves enough room for the new entry. Its cell differs from
each occupied cell's index. With a coherent tail sample, the allocating
side advances only when the sample covers the current head. Exclusive
teardown can walk the remaining positions with the same wrapping increment.

A head and tail sampled from one idle state give the exact count. While
reuse is in progress, each count candidate is accepted only if it is
within the configured limit. A first sample outside that range triggers
one further tail read. If that sample is also outside the range, the
observer returns zero. The arithmetic proof covers the individual count
candidates. The checked native observation binds the tail, head, and
optional retry to the actual acquire loads and cursor histories. A
checked caller holding both idle rights and their covering view gets the
exact count. Concurrent callers get a bounded estimate from those same
loads. The position counters here are unsigned and independent of the
queue's signed item tickets.

## Concurrent reuse

The [native ring operations](../../src/queues/chunk/ring.rs) use one
[shared interval](../../src/queues/verus/chunk_window.rs). The head and tail
histories relate each release's exact atomic timestamp to its logical position.
Each side holds a linear right and remembers its latest peer sample. The
thread's view covers that sample, so a later read cannot use an older position.

An admitted return stages its Box lease at the cell selected by the tail.
It has a distinct physical index from every live entry. A tail release then
extends the published interval. An allocator that acquires a tail covering
the current head can read the exact cell, take the original Box lease, and
release the head. The head release comes after the pointer read and before
Box recovery. Between those atomic steps, the staged tail and the
read-but-unreleased head have distinct states. A full or disabled return
drops its input box before any raw conversion. Checked push and pop
callers receive proof receipts for the logical ticket and exact cell lease.
The receipts tie the input and recovered Box values to that lease.
[Bounded FIFO custody](../../src/queues/verus/bounded_fifo.rs) moves the
lease into the vacant rear ticket and returns the exact right at the front.
The invariant's fixed payload predicate holds for every staged or published box.
A return also covers any view required by that payload. The ring retains that
floor at its exact cell write. An allocator that acquires the published tail
imports the floor before taking the matching box.

Verus checks these operations on the native atomic path. The native path
uses the same relaxed cell accesses and release/acquire cursor accesses as
the Loom path. The shared Rust ring body uses instrumented atomics under
Loom. Both native wrapper sizes and alignments match the original atomics.

## Construction, handoff, and teardown

The [pool constructor](../../src/queues/chunk/assembly.rs) computes the
rounded capacity and calls the [ring constructor](../../src/queues/chunk/ring.rs).
The ring initializes the head and tail to zero and each cell to null. Its
proof binds the interval to those exact atomic locations and returns both
idle side rights and the view that covers their initialization. The
[boxed-slice conversion](../../src/queues/chunk/boxed_storage.rs) is the
narrow native boundary. Its audited contract preserves the initialized
cells in order.

The [cold consumer handoff](../../src/queues/core/assembly/growing_handoff.rs)
borrows the original predecessor while following its acquired LINK.
The [sealed slot clear](../../src/queues/chunk/link_clear.rs) checks the
same physical slot and appends a Relaxed EMPTY write to its history.
The consumer then clears the successor pointer, installs the successor
as head, and publishes entry. All predecessor borrows end before the
consumer returns the original allocation to the pool. The
[return operation](../../src/queues/chunk/assembly/recycling.rs) recovers
the predecessor from its allocation right and checks the recorded null
reset against the successor read. If the ring has room, it stages the
recovered box. The allocator recovers that occurrence using the pointer
and lease from the ring cell. A subsequent raw conversion issues the right
for the pointer it returns. The checked box conversions establish the
same chunk value across recovery and staging. Equality of the pointer
before recovery and after restaging would require an additional fact
about the intervening box.

The [queue callers](../../src/queues/core.rs) must supply exclusive
operation rights and preserve each side's view across a handoff. The
consumer role or multi-consumer claim must carry the return right. The
producer role or resize claim must carry the allocation right. The
[Core constructor](../../src/queues/core/assembly.rs) returns the original ring,
its two distinct idle rights, and their initialization view to checked callers.
Public growing queue construction still needs to assign those rights to their
roles. The recycler's predicate is the live one: the ring accepts a chunk only
if it has the queue's slot count and carries a sealed vacancy packet. The
packet holds the latest EMPTY history and uninitialized payload of every slot
of the chunk, the null successor history and the chunk's original entry marker,
all seen at the view recorded with the seal. The marker belongs to no producer
or to the queue's head counter, which is what the entry reset needs. The
recycler's predicate also carries the queue kind, chosen where the queue is
built. A multi-producer queue never resets an entry marker, so its predicate
requires the packet's marker to start entered, and the consumer shows that
from its own predecessor right when it returns a chunk. A single-producer
queue accepts any marker it may reset. The recorded start of an entered marker
is only the position its next owner gives it, and a ghost step sets it. The kind
is fixed once, where the pool is built (`starts_recycler(P::MULTI, ..)`), and the
producer-side pop takes it from that statement. The consumer's handoff contract
says only that the pool's predicate equals `live_accepts` for some kind: the
consumer does not know the producer type, and a caller cannot pick the kind,
because the equation has to hold for the pool it already holds. If the consumer
path later needs the kind itself, it must be carried in the recycler custody,
not read from that existential. The
consumer builds the packet when it retires the predecessor, and the pop hands the
chunk out with the view it was sealed at, so the allocator can recover the
packet for that exact chunk. Allocation itself is proven (see below); the
resize caller is not composed yet, and the growing slot loop that calls the
allocator and `Core::link` in production is not built. The return and
allocation roles must retain their side rights through handoff and final
cleanup.

The linked handoff fixture (`growing_boundary/linked_handoff.rs`) runs the real
`allocate_chunk` for a single-producer queue, the real `Core::link`, the real
acquire observation of the LINK word and the real `sc_advance_chunk`. The
advance's whole readiness comes from those calls: the staged successor, the
publication, the link handoff, the tag and successor words after the link, the
vacant remainder and link cell, and the successor chunk's entry right (the one
the allocator returned and `Core::link` named as the activation). The fixture
runs the producer and the consumer on two views. The consumer's view grows only
through its own head sample, the LINK acquire (whose message carries the
producer's view) and the ring; it never shares the producer's. The consumer
advances only on the read that returns LINK: it already sees the vacancy stamp,
and the link adds the one write after it, so that read is the release.

Inputs the fixture takes, each stated as a requirement: the old chunk's lease,
successor word and `SlotRight` (see the supplier below; the fixture still holds
them across the link, which the slot ledger will end); the old chunk's own
entry right and the consumer's head word, cursor, head chunk pointer and view
of the head word; the recycler ring and its two side rights; the producer
tickets; and that no chunk the ring accepts has the active entry marker. The
allocator takes only that last fact, not the active marker's right. The queue-naming
premises (head chunk id, head counter location, ring slot count) are
requirements on those inputs, not a built queue. The raw chunk retirement
fixture still takes the whole readiness as its own requirement. The native
`follow_selected_link` caller stays vacuous until a proven consumer slot loop
supplies the same inputs.

Exclusive teardown consumes both idle rights and takes the exact head and
tail snapshot while preserving the physical ring. Its wrapping distance is
the exact number of live entries. Each disposal step consumes the matching
active cell's lease and recovers the original pointer. These steps require
a view covering the last operations of both sides. The checked native
traversal walks the interval in wrapping order and exhausts the detached
lease map. The source-audited destructor dispatches to that traversal.
Its caller must supply both idle rights and their covering view. Existing
native tests exercise the zero limit, rounded capacity, FIFO order, and
cleanup. The Loom model exercises concurrent custody transfer and
publication visibility.

Chunk allocation for a growing queue is proven in `core/assembly/chunk_allocation.rs`.
Both forms return the pointer with a fresh lease, a chunk with exactly the ring's
slot count, a view containing the lease's initialization, and a vacant-chunk
packet: the recycled path from the pool's proven handoff, the fresh path from
`Chunk::with_consumer_entry`, whose slots come from the same empty-slot
initialization. The entered form leaves the entry marker as it is and requires
an empty ticket state (every multi-producer chunk keeps that entry state). The
other form restages the marker: it requires the producer's staged tickets and
that no chunk the ring accepts has the ticket state's active marker, so the
recycled marker differs from the active one. No right to the active marker
crosses the call, because the consumer may be entering that chunk while the
producer allocates. The unproven single-producer caller must supply the ticket
state with `positions().head` at the head counter's word. The weak-memory
right-separation check also ensures that the checked right is unchanged; the
allocator no longer calls it.

### One right per slot

A vacant chunk's `Initialization` splits per slot. `Sealed::VacantSlot` is the
vacant right of one slot: for the tagged layout the payload permission, the
latest empty state word and the view it is seen under, for the compact layout
the empty link word and that view; it is exactly one entry of the
initialization's map. `Sealed::take_slot(slots, full, index)` takes the right
of one slot out of a vacant chunk and returns the remainder, which satisfies
`slots_vacant_but` at that index with the same view. `Sealed::assemble_but(slots,
vacant, seen, index)` is the converse: the vacant rights of every slot but one
(a map keyed by slot, with exactly those keys, each satisfying `slot_vacant`
under the view of `seen`) form that remainder. Both live in the sealed trait
in `chunk/empty_slots.rs`; the entries are checked by `tagged_entry_vacant` and
`compact_entry_vacant`.

### Linking at a vacant slot

`Core::link` (`core/assembly/chunk_link.rs`) is proven. It takes the chunk's
lease, the fresh chunk's lease, the old chunk's successor word at its empty
history, the view, the entry right for a single-producer restage, and one
`SlotRight`. The slot right is the link cell (the payload permission), the
link-word permission with the stamp of its latest empty write, and the
`Initialization` remainder that satisfies `slots_vacant_but` at that slot's
index; `vacant_at(chunk, index, stamp)` states it. It returns the staged
successor, the LINK publication and the released-successor receipt. The slot
reached is `slot_index(position)`, and the receipt's successor write names the
slot's physical cell, so the receipt names chunk, slot and position.

`S::link` is gone from the slot trait; `S::publish_linked` (tagged: the byte
tag's `publish_link`; compact: the pointer tag's `publish_link` with the
marker `null_mut().with_addr(LINK_ADDRESS)`) is the proven dispatch. The
receipt types have plain stand-ins in `boxed_storage.rs`.

From item "One right per slot": `Sealed::slot_parts` turns one `VacantSlot` into
its cell, link word and stamp; `slot_right` builds the `SlotRight` from a
remainder and a vacant slot, and `slot_right_seen` carries the latest-write and
message-view facts to any later view. The entries of a vacant chunk now record
that the view they are seen under contains the message view of the latest empty
write, which `Core::link` needs and `complete_vacancy` now requires.

OPEN: no proven or trusted code mints a `SlotRight` for the live tail slot.
`sp_make_room` stays native and unproven. The supplier is the growing slot loop
for a single-producer queue (its ledger cuts the right from the chunk's
`Initialization` with `take_slot` or `assemble_but`) and the producer link for a
multi-producer queue.
