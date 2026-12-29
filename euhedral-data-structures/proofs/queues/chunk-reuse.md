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
[boxed-storage boundary](../../src/queues/chunk/boxed_storage.rs) allocates
zeroed slot slices (`Box::new_zeroed_slice` + `assume_init`, guarded by
`assert!(EMPTY == 0)`) for tagged and compact chunks and converts initialized
recycler cell vectors in order.

The [tagged retirement proof](../../src/queues/chunk/retirement/verus/mod.rs)
starts with a matching Acquire read of LINK at the reader's position.
Given the physical chunk state and a view covering the other slots' EMPTY
writes, it recovers every other vacant payload with its latest EMPTY tag.
It leaves the LINK tag and its uninitialized payload separate for the clear.
Each vacancy and publication carries its slot's share of the allocation.
The LINK record and all other vacancies yield exactly the shares needed
to restore the lease together with the consumer's share. This uses only
the predecessor's slots.

The [two-slot single-producer fixture](../../tests/unit/queues/chunk/growing_boundary.rs)
publishes LINK while the first item is unread, takes and clears that item,
then follows LINK at the same logical head. One branch holds the first
slot of the successor across return of the predecessor and borrows the
successor through that slot afterward. This claim starts after following
LINK. On growing SPSC queues, `Core::sc_slot_spsc` and
`Core::sc_advance_chunk_spsc` now supply these rights end-to-end; concurrent
MP admission remains separate.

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
its two distinct idle rights, and their initialization view to checked callers,
and SPSC growing construction assigns the allocation right to the single
producer (`ProducerCursor`) and the return right to the single consumer
(`ConsumerCursor`). The recycler's predicate is the live one: the ring accepts a chunk only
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
not read from that existential. The consumer builds the packet when it retires the predecessor, and the pop hands the
chunk out with the view it was sealed at, so the allocator can recover the
packet for that exact chunk. Single-producer growth (`Growing::sp_grow`) and
single-consumer `LINK` retirement (`Core::sc_advance_chunk_spsc`) are composed
and verified end-to-end; multi-producer resize composition and exclusive
`Core::drop` cleanup remain separate obligations.

The linked handoff fixture (`core/linked_handoff.rs`) uses the unbounded
receiver returned by `Core::growing`. For a drained predecessor it runs one
single-producer allocation and link, one consumer acquire of the LINK word,
and, if that acquire reads LINK, the consumer's `sc_advance_chunk`. The
producer and consumer keep separate views. The consumer already sees the
vacancy stamp, and the link adds the only later write. Reading LINK therefore
acquires the producer's release, including the successor's initialization
and entry reset. The consumer installs the exact linked chunk, publishes
the boundary and retires the predecessor. This changes the chunk pointer
and the publication stamp while the logical head stays put. Only consuming
a payload advances that head.

The fixture starts with the predecessor lease, successor word, vacant
`SlotRight`, entry right, exhausted producer tickets, consumer head word
and cursor, head chunk pointer, and both sides of the recycler. The consumer
also holds the remaining slot vacancies and sees them in its own view.
It keeps them separately until it acquires LINK and retires the chunk.
The [shared LINK invariant](../../src/queues/chunk/successor/verus/exchange.rs)
owns the vacant tag before allocation. After staging the successor,
`Growing::link` releases the producer's claim at a view covered by the
LINK store. That store deposits the claim with its exact publication and
tag history. A tagged Acquire that reads the vacancy leaves the exchange
intact. Reading LINK transfers the tag and claim once. The consumer uses
its own entry token and the acquired view to retire the marker. Only
then does the fixture compare both witnesses to the physical write.

The store proof covers both tag representations, and `Core::sc_slot_spsc` with
`Core::sc_advance_chunk_spsc` composes both byte-tag and compact-pointer `LINK`
handoffs while earlier payloads may be live, retrying the same head at most once
after advancing to the successor chunk.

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

A recycler hit gives the allocator exclusive ownership of the popped
chunk and the view needed to recover that chunk's own vacancy. A miss
permits fresh allocation. A full or disabled recycler drops a refused
chunk. No particular retired chunk has to come back. Both allocation
paths produce a live lease and a vacant packet for the queue's slot count.

The same constant that selects the allocator path selects the recycler
predicate. Single-producer growth uses the resetting form. Multi-producer
resize uses the already-entered form.

A single producer presents its exhausted tickets and borrows a claim on
the active marker's location and reset stamp. An invariant holds the active
entry right. On either allocation path, opening the invariant compares
that right with the candidate's exclusive right and proves that the marker
words differ. A reused marker can then be reset for a new activation. A
multi-producer queue keeps every marker entered and uses no single-producer
tickets.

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

`Growing::link` takes the predecessor and successor leases, the empty
successor word, and a right to the vacant link slot. For single-producer
growth it also takes the successor's entry right. It stages the successor,
then publishes LINK through the tagged byte or the compact pointer sentinel.
The publication names the physical cell selected by `slot_index(position)`.
Ring positions can map to the same cell. The publication alone does not
identify a unique logical position.

The checked call returns the staged successor and LINK publication. Its
staged link has no producer cursor source. The call neither binds that cursor
nor establishes a released-successor receipt for advancing the producer.

The producer's slot right covers only the selected payload cell and its
LINK word. Earlier payloads can remain unread when the producer links.
Their permissions stay with the live slots. Retirement requires the
consumer to collect every other vacancy and see the corresponding
writes by the time it follows LINK. The one-step handoff starts with
those vacancies already available to the consumer.
