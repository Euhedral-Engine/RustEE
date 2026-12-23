# Size-class pool admission and slot ownership

The capacity check includes entries reserved by in-flight pushes. A push can
reserve an entry before the entry is visible to a pop. A return publishes the
slot to the allocation bitmap before restoring its capacity credit. Capacity
credits and bitmap bits are fungible. An earlier reservation can claim a
newly returned bit while the corresponding credit is still pending.

The [accounting model](../../src/pool/size_class_pool/available_slots/credits/verus/model.rs)
partitions capacity among available credits, unclaimed reservations, pending
credits, and held slots. The [count proof](../../src/pool/size_class_pool/available_slots/credits.rs)
connects acquisition and return receipts to a machine-issued call right and
one read-modify-write. The caller can issue distinct reserve and return
rights from the startup receipt before dispatching operations. A return
right has no slot until the bitmap release supplies that slot's pending
credit. Each count transition consumes one right and advances the
machine's timestamp to the same new message as the atomic. A zero-to-zero
CAS confirms exhaustion in the count's modification order. Returning a
credit consumes the pending return for the same slot. [Class admission](../../src/pool/size_class_pool/available_slots.rs)
checks the class before taking a credit and passes the rejected value back
unchanged. A valid class without capacity returns the full receipt. Successful
admission carries both the reservation receipt and ownership of the claimed slot.

In the [bitmap word proof](../../src/pool/size_class_pool/available_slots/credits/physical_word.rs),
return publishes the previous owner's view. Each remembered timestamp is the
last transition that set that slot's bit from zero to one, or the initial
timestamp before its first return. The next claimant acquires at least that
view through the word's RMW chain and receives an exclusive, proof-only slot
lease. A return also supplies a persistent publication receipt. The lease
and any receipt for the same pool and slot establish that the acquired view
contains the return's view. The accounting model relates those capabilities
through the slot's current publication, which cannot change while a lease
is held. This handoff works even before the count reflects the return.
The [bit operations](../../src/pool/size_class_pool/available_slots/bits.rs)
exclude the unused tail bits from the initial bitmap.

A read-only sweep can miss a word. A fallback sweep samples each word at its
actual latest RMW point. Verus checks the visited range and the contradiction
between a stable missed sweep and the reservation's free-bit obligation.
Per-location observation receipts tie failed strong CAS results to strictly
later observations, even when a failed CAS may read a historical entry. A
miss requires a zero observation on the same word. When the initial sample
was nonzero, the zero receipt follows the sample in modification order.
The three retry loops use the [audited partial-correctness exceptions](../../../docs/verus/trust-checks.md).
The progress argument uses those observations and the scheduling condition
that an executing operation takes steps. In a stable interval a word retry
cannot keep failing and a complete fallback sweep finds a free slot. Under
interference the retry evidence establishes other operations changing the
count or bitmap. Verus checks the safety contracts and the evidence used by
this argument. The argument from that evidence to lock-free progress is manual.

## Construction

Construction rejects unsupported limits before asking for shared banked
storage. A storage failure returns the requested limit. On success, all
classes start empty and refer to the same link directory. The proof keeps
the original full map of link permissions outside the heads. Each head
returns the exact map, including the case with zero classes. The
constructor then passes the map to the slot bitmap and carries forward the
covering view. It takes each slot actor and its idle raw-pin right from
the shared banked catalog and parks them with the slot. The startup
receipt holds the remaining banked metadata readiness and the admission
issuer at call zero.

The class heads remain an inline fixed array. The
[array initializer](../../src/pool/size_class_pool/construction/native.rs)
uses the standard library's ordered calls and supplies a proof transcript
of each callback and its exact returned head. The
[checked constructor](../../src/pool/size_class_pool/construction.rs)
composes the step contracts into the final ownership, view, and array facts.
The source audit pins the adapter, the checked step, and the predicates that
connect them.

The constructor binds one actor-roster right to each physical head in
class index order. Every roster starts empty, and its selector refers to
the pool's shared banked storage and link namespace. The checked lookup
binds a class index to that selector. The startup receipt retains the
shared actor census for the head operations.

## Physical values

Every entry has a preallocated Relaxed atomic value word. Construction
initializes each word to zero, then puts its exclusive permission in the
allocation bitmap while its bit is free. Each bit also receives the link
permission for the same index from the empty stack's startup owner map.
The bitmap's initial messages cover both initialized words. Allocation
reserves the bitmap before reserving the values.

Claiming a bit transfers both permissions with the exclusive slot lease.
The same acquire reserves the actor for that slot and transfers its idle
raw-pin right. Actor phases name the physical slot while actor keys
identify the matching raw-pin right. The acquire observes the last return's
view or, on first use, the initialization view. The slot owner writes through the physical word
permission and records the new value, timestamp, and publishing thread's
view. Loading through that same permission in a view that covers the
write returns exactly the recorded value. No other write can intervene
while that permission is held. The value write hands the same link
permission, reserved actor, and idle right onward with the published
value lease. Recycling requires both permissions for the same index in
the same pool directory, together with a returning actor for that slot
and its idle right. The release switches the actor to outside and parks
the custody at the free bit. Its message covers the last writes, including
when draining a detached slot without reading its value during unwinding.

The [physical value operations](../../src/pool/size_class_pool/value_slots.rs)
are shared by push, pop, and drain. The remaining
[class stack](banked-lifo.md) obligation is to move the exact published
value lease together with the link for its index. Push takes both at
insertion. Pop returns both once with a view covering their writes. Detach
transfers each pair to the detached chain exactly once. The drain guard
holds each pair until it is returned, including if the callback unwinds.
These obligations also apply when the head changes representation while
an operation is delayed.

## Paired custody

The [pair chain model](../../src/pool/size_class_pool/proof/verus/custody.rs)
holds the published value lease and the link permission of one index as a
single pair, one pair for each index of a stack or detached chain. Both
parts are held at the chain's view, and the link's successor is the next
index of the chain. Pushing a pair requires that its link names the
previous top as successor and installs it as the new top. Popping gives
back exactly the top pair, held at the popper's view, and the remaining
chain no longer holds that index. Detaching moves the whole chain, in
order, and leaves the stack empty. No step splits a pair or yields it
twice.

The [pop and drain proofs](../../src/pool/size_class_pool/settle.rs) take the
pair and its returning actor from the class stack. A pop reads the value
recorded in the pair's lease, then returns the slot with the next preissued
right. One drain step takes the top pair of the detached chain, reads its
value, loads its successor through the pair's link permission, and returns
the slot, in that order. The callback runs after the step, so the cursor
already names the next pair when the callback runs. Each step returns the
receipt for the slot it popped, and the remaining chain keeps its other pairs.
Plain pop and drain call these proofs in place of the same operations in the
same order.

The [drain walk](../../src/pool/size_class_pool/settle.rs) repeats the drain
step while the cursor names a pair. Every pair of the detached chain is
read and returned once, in chain order, and each return leaves its receipt.
The proof assumes the callback may be called with every value; a plain
closure meets this. The cursor already names the next pair when the
callback runs, so it always names the first pair not yet returned.

The unwind walk, in the same file, is what the drain guard runs when the
callback unwinds. It starts at the first pair not yet returned and returns
each remaining pair once, in chain order: load the successor through the
pair's link, then return the slot with the next right. It reads no value
and runs no callback. The guard's `Drop` is one call to it; the custody
the call needs is the chain's remaining pairs, the actors and the rights,
and the plain guard cannot hold them.

A refused push holds no slot. The [slot admission](../../src/pool/size_class_pool/value_slots.rs)
states that an error returns the pushed value itself. A class out of range
leaves the pusher's view unchanged and hands back its reserved call, and a
full pool leaves a receipt of the refusal. Neither grants a checkout, and
the value write and the class stack push both need one, so a refused push
publishes nothing. The public push calls the class stack, which is not yet
proven, so that composition is the plain `?` after the admission and is not
proven as a whole.

The class stack's functions are not yet proven, and a proven function
cannot call them. The model therefore states what it needs from them:

- Push consumes the pair and the reserved actor of the index, and the
  stack's published view then contains the pusher's view and the previous
  chain's view.
- Pop acquires and detach acquires and releases. The returned view
  contains the stack's published view, and the pair returned for an index
  is the pair stored for that index.
- The stack carries the pair as an opaque per-index payload beside its link
  owner. Detach returns the payloads in chain order, and each index's actor
  arrives as returning, ready for the checked slot return.

## Drain return rights

The caller uses the startup issuer to preissue a batch of independent
return rights. The batch holds one right for each call ID between its
cursor and its end. An empty path can return the whole batch unchanged.
A single-slot caller can use its existing return call as a one-entry batch.
[Return rights](../../src/pool/size_class_pool/proof/verus/mod.rs)

The checked slot return takes the next right along with the slot's
published value, link owner, returning actor, and idle raw-pin right.
It runs the existing bitmap release and credit update, then returns the
receipt for that slot and call ID with the untouched suffix of rights.
The detached-chain walk and its unwind guard supply the slot custody
when those operations are composed with this return.
[Slot return proof](../../src/pool/size_class_pool/return_slot.rs)
