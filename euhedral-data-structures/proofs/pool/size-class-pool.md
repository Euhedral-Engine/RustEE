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

A full receipt requires more issued calls than the initial capacity plus any
still-unspent issued calls. Each grant spends one call and one credit.
Restoring a credit spends another call. Twice the number of grants plus
outstanding calls and available credits cannot exceed the initial capacity
plus issued calls. Two grants against one initial slot require at least
three calls, or at least four when an earlier invalid-class call remains
unspent.

The [admission clients](../../tests/unit/pool/size_class_pool/admission.rs)
start from the real constructor. Invalid limits fail construction before
admission runs. With two independent class arguments and two reserve calls,
a valid first call gets an in-range slot, and a valid second call gets a
distinct in-range slot when either the first class was invalid or capacity
exceeds one. An invalid class is rejected before touching credits, including
every class in a pool with no heads, leaving its issued call unspent so a
following valid call still succeeds on a single-slot pool and a third valid
call refuses when capacity is one. All refusals return the input unchanged.
A separate client writes the same payload into two simultaneously held slots
and reads it back from both distinct published slots. Neither value has
reached a class head yet.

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

## Admission progress

For each snapshot, let `g` count granted pushes, `f` count confirmed full
refusals and `r` count completed credit returns. The timestamp starts at
the atomic's actual initial store. Every later credit update advances
the timestamp once, including a successful zero-to-zero comparison.
There are `g + f + r` updates. Returning a credit consumes the pending
right for a previously granted slot. Hence `r <= g`. A worker stopped
between the bitmap release and the credit update has already changed
the bitmap but has not advanced `r`.

The number of bitmap edits plus the number of held slots plus twice
the unclaimed reservations is exactly `2*g`. A claim clears one bit.
A release sets one bit. A current sample uses a zero-mask RMW and
leaves this count unchanged. Each failed strong comparison consumes
a later observation of a different value. The
[physical read histories](../../src/pool/size_class_pool/available_slots/credits/verus/history.rs)
allow a stale observation. A single worker cannot spend a change twice
in the same retry sequence. Multiple workers may lose to the same edit.

An initial read-only scan can miss a free bit. The fallback scan holds
a reservation and samples each word at a current RMW. If every sample
comes from one unchanged bitmap, the reservation guarantees a nonzero
word. A failed claim on such a word must reach a later zero, spending
at least one bit change. During interference a bit can move between
words and every initial sample can be zero. The ordered snapshots
then cannot all have the same edit count. In either case the edit
count at the end of the failed sweep strictly exceeds the count at
its first current sample. A new sweep opens at or after its predecessor's
last snapshot. The count therefore bounds the whole prefix, including a
caller that has yet to claim a slot.

Each grant or confirmed refusal opens one pending decision in the
[credit history](../../src/pool/size_class_pool/available_slots/credits/verus/model.rs).
A valid push records its answer only after closing the matching
invocation with the actual result. Doing so consumes the decision's
unique right. A caller that pauses before the comparison has no
decision yet. Once it wins the comparison it counts exactly once,
even if it stops before claiming a slot or publishing. An invalid
class does not reach the credit counter.

At every lost credit or word comparison and every failed sweep,
the [prefix proof](../../src/pool/size_class_pool/available_slots/credits/proof/verus/mod.rs)
counts decisions as pending plus answered. Let `W` bound unanswered
credit decisions at the measured read and let `d` count all answers
recorded in this credit history by then. A push can close its actor
entry first and still owe the credit answer. Counting only unfinished
actor entries would miss that interval. A bound on all outstanding
public calls including reentry also bounds unanswered decisions.
A push can record an answer and pause before its public return.

Each of these three loops can retry at most `2*(W+d)` times in one
execution of that loop. A further failure requires either a larger
pending population or another recorded answer. Earlier pushes on any
class can contribute to `d`. No external receipt list is needed.
The separate check against supplied calls still identifies the
physical decision missing from an incomplete list.

The [two workers](../../tests/unit/pool/size_class_pool/admission.rs)
hold separate rights. One pauses after claiming a slot. The other
publishes and returns. The credit history at a later read while the
first worker still holds its right has exactly two decisions, one
pending and one answered. The publication also carries the earlier
credit counts sampled when that worker recorded its answer. These
reads and the head transfer sample need not be simultaneous.

The public admission counts project the state when sampled, which
can include activity since the named credit event. A fresh default
pool's first valid push forces one decision and one credit update.
The public one-slot client records a returned slot before its next
admission after the drain. At each real callback handoff that slot
has already been returned. A reentrant push can therefore use the
same credit ordering while the drain still occupies its execution
slot. The execution supplies the overlap. The two receipts establish
the physical order without identifying the callback's return time.

The three retry loops use the
[audited partial-correctness exceptions](../../../docs/verus/trust-checks.md).
The [banked stack argument](banked-lifo-progress.md) relates these
finite prefixes to system progress.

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

The [custody model](../../src/pool/size_class_pool/proof/verus/custody.rs)
has two sides. The class stack carries the published value of each index
as an opaque payload beside its own link owner; the payload holds no link
owner, because the stack already holds that one. Pushing a payload requires
that it records the value just written and that the index is not already in
the chain; it becomes the new top. Popping gives back exactly the top
payload, seen at the popper's view. Detaching moves the whole chain, in
order, and leaves the stack empty. After a pop or detach the pool joins each
payload with the link owner handed out for the same index, which forms a
pair: the value lease and the link permission of one index, both held at the
chain's view, with the link's successor naming the next index. The pool
holds pairs, one for each index of a detached chain, and the stack never
does. No step splits a pair or yields it twice. The chain-level join (a
whole payload chain with the stack's whole link chain) is not modeled; the
pool's proofs start from the joined chain.

The [pop and drain proofs](../../src/pool/size_class_pool/settle.rs) take the
joined pair and its returning actor, which the pool forms from the class
stack's payload and link owner. A pop reads the value
recorded in the pair's lease, then returns the slot with the next preissued
right. One drain step takes the top pair of the detached chain, reads its
value, loads its successor through the pair's link permission, and returns
the slot, in that order. The callback runs after the step, so the cursor
already names the next pair when the callback runs. Each step returns the
receipt for the slot it popped, and the remaining chain keeps its other pairs.
Plain pop and drain call these proofs in place of the same operations in the
same order.

The [drain walk](../../src/pool/size_class_pool/settle.rs) returns one
slot per iteration. It advances the cursor before delivering that slot's
value. The delivery helper appends one entry to the callback history and
establishes the callback postcondition for the delivered value. On normal
return the history equals the detached chain's value sequence, including
repeated values. Each entry corresponds to a separate slot and return
receipt. Callers can use the length of `DrainReceipt::delivered` as the
callback count.

Verus checks the history updates, the values and the order. A mutable
closure's postcondition alone cannot distinguish two identical calls.
The [source check](../../../euhedral-hashing/tests/verus_trust/rules.rs)
requires a single invocation inside the helper, one delivery immediately
after each slot return, and forwarding of the original closure to the
walk. The callback must accept every value.

The unwind walk, in the same file, is what the drain guard runs when the
callback unwinds. It starts at the first pair not yet returned and returns
each remaining pair once, in chain order: load the successor through the
pair's link, then return the slot with the next right. It reads no value
and runs no callback. The guard's `Drop` is one call to it. Two steps of
this are not proven and rest on plain code: the handoff from an unwinding
drain walk to the guard (the walk consumes the chain, the actors and the
rights and states no postcondition for an unwind, so the guard's cursor
`next` and its continued custody are not tied to the walk), and the start of
the guard's walk in `Drop`, which reads the guard's cursor as the first pair
not yet returned.

A refused push holds no slot. The [slot admission](../../src/pool/size_class_pool/value_slots.rs)
states that an error returns the pushed value itself. A class out of range
leaves the pusher's view unchanged and hands back its reserved call, and a
full pool leaves a receipt of the refusal. Neither grants a checkout, and
the value write and the class stack push both need one, so a refused push
publishes nothing.

## End-to-end public operations and value vault

The [dispatch module](../../src/pool/size_class_pool/dispatch.rs) verifies
the full public `SizeClassPool` entry points: `new`, `Default::default`,
`push`, `pop`, and `drain_class`. Only `Display`, `Error`, `Debug`, and
static assertions remain in
[pool operations](../../src/pool/size_class_pool/operations.rs), while the
unwind `Drop` for `DrainGuard`, `panic_default_pool`, and the erased native
proof aliases live in the pinned trusted file
[drain guard](../../src/pool/size_class_pool/drain_guard.rs).

To keep `BankedLifo` free of any dependency on `SizeClassPool`, the banked
stack carries only a generic per-slot
[attachment receipt](../../src/pool/banked_lifo/dispatch/proof/verus/attachment.rs)
(`SlotAttachment`) tagged with an optional attachment instance ID and the
owning head's `actor_ordinal` (class index). `BankedLifo::push`,
`BankedLifo::pop`, and `BankedLifo::detach` (across both the tagged path
and cohort rollover/retry) preserve per-slot attachment isolation per head.

Inside `SizeClassPool`, the
[value vault](../../src/pool/size_class_pool/proof/verus/vault.rs) holds an
objective invariant coupling the pool's `slot_attachment` instance,
per-slot `PublishedValue` storage (`vault_storage`), and a publication and
withdrawal history (`value_history`):

- `push` reserves a slot, writes the physical `u64` value, deposits the
  `PublishedValue` into the vault to mint a linear `SlotAttachment` for
  `(slot, class)` and a persistent `ValuePublication` (carrying a unique
  publication stamp), and pushes `(slot, attachment)` onto `heads[class]`.
- `pop` pops `(slot, attachment)` from `heads[class]`, withdraws the exact
  `PublishedValue` for `(slot, class)` from the vault together with an
  exclusive linear `WithdrawnEntry` for that stamp, reads the value through
  the published lease, and recycles the slot with one preissued return right.
- `drain_class` detaches the full chain from `heads[class]`, withdraws
  every detached slot's `PublishedValue` and `WithdrawnEntry` in chain order
  to form a `PairChain`, and runs `drain_walk` so every detached value is
  read, recycled, and passed to the callback `f` in chain order.
- Each `WithdrawnEntry` is backed by a unique stamp token in `value_history`,
  so two distinct withdrawals (`pop` or `drain_class`) have distinct stamps
  (`WithdrawnEntry::distinct_from`) and every withdrawal matches its
  originating push's `(class, value, slot, stamp)` (`agrees_with_publication`).
- The constructor issues one `SizeClassPoolAccess` permission paired with
  the private head roster counts and live per-class slot map. In private
  mode, `SizeClassPoolAccess` tracks the exact live slots and values per
  class, proving empty pop, class isolation, full-capacity refusal
  (`live_bound`), slot reuse, and duplicate-value draining. Calling
  `SizeClassPoolAccess::share` permanently transitions the permission into
  shared concurrent mode, where distinct withdrawals still prove distinct
  publication stamps and exact class/value agreement. Those permissions can
  be cloned without limit. They cannot return to private mode.

- `SizeClassPool::MAX_ENTRIES` is a dual-mode constant equal to the open
  specification `SizeClassPool::supported_entries()`, so external callers can
  prove `with_max_entries` rejects `0`, `usize::MAX`, and any request above
  `MAX_ENTRIES` with `SizeClassPoolCapacityError { requested }`.
- `Availability` tracks exact credit conservation across grants, refusals, and
  completed return timestamps. `pop` and `drain_class` establish
  `credit_seen` on each return timestamp, and `push` records every earlier seen
  return before its admission timestamp, letting callers prove slot reuse past
  initial capacity via `return_recorded`, `distinct_return_timestamps`,
  `recycled_refusal_bound`, and `unspent_recycled_refusal_bound`. In private
  mode, `drain_class` requires only `access.class_count(class)` return rights.

`Default::default` retains the same startup permission as `new` in an
erased field. A verified owner can take it once with
`take_default_startup`. The pool's storage, ledger and initial view stay
bound to that permission.

[External public clients](../../tests/unit/pool/size_class_pool/public_clients.rs)
start strictly from public constructors (`with_max_entries`, `new`, `default`)
with only public imports from `crate::pool::size_class_pool` and prove
capacity-limit rejection (`0`, `usize::MAX`, `req > MAX_ENTRIES`),
private round-trip across two classes (`0u64` and `u64::MAX`), invalid-class
refusal, full-capacity refusal (`max_entries == 1`), zero-class behavior
(`CLASSES == 0`), true 1-slot reuse after both `pop` and `drain_class`,
duplicate-value draining on the default pool, and three equal values
withdrawn by two pops and a drain. Those three stamps are distinct and
together equal the original three publication stamps. The caller also
checks a second class and both final empty results. A separate client
with three shared handles checks distinct stamps for successful concurrent
withdrawals.

## Joining workers

A private owner can call `start_scope` and issue any number of independent
permissions with `fork` or `fork_many`. Each belongs to one group and one
participant. `join` takes them back in reverse issuance order. `join_all`
takes a map of every outstanding participant. `finish` recovers private
access only when all participants have returned. Losing one permission
prevents recovery. These operations erase from native builds.

A participant records signed changes so it can take a value published
by another participant. For each class, the head roster counts available
slots at successful head updates. The vault counts deposited values and
also records one unit per exact slot, publication stamp, class and value.
Each count equals the owner's balance plus all outstanding changes. A
successful push adds one, a successful pop subtracts one and a drain
subtracts every detached occurrence. A refusal or empty result leaves
the permission unchanged.

These two counts can differ during a call. A writer deposits before the
head update. A reader acquires the head before taking its payload. The
permission stays with that call through completion, including normal
callback delivery. Its class changes must agree again before the caller
can join it. With no outstanding workers, the summed occurrence counts
identify exactly the vault's live map, and the roster agrees with its
class sizes. An idle drain therefore returns every remaining occurrence
of that class once, preserving the others.

The constructor clients use different worker permissions to publish
equal values, then join before checking two positive pops and a positive
drain. A separate writer, reader and drainer account for one publication
across their public calls and a final idle drain. Their combined removal
count is exactly one, with the same stamp and value.

## Order within a class

A successful atomic head update installs the entry above every entry
already present. A stamp distinguishes occurrences, including equal values
and slot reuse. Its number records when the payload entered the vault.
Two writers can reach the head in the opposite order.

The [head proof](banked-lifo.md) keeps the available slots of each class
in stack order. Private access records this order directly. Finishing a
worker group recovers the current order from the same head permissions.

At each successful change to an available order, the participating worker
records its identity and the orders before and after the update. The
revision counts these changes across all classes in this group. A failed
attempt leaves it unchanged. Each worker contributes its own edit count
on joining. The latest revision equals the sum of those contributions
when all workers have returned. Adjacent revisions agree on the order
between updates. A worker can use `follow` to pass knowledge of a completed
call to another worker without transferring any edits.

A pending pop can take a newly installed tip. A push therefore proves
that its slot was absent from the previous available order and that this
order remains a suffix. If the slot is still available immediately after
the push, it must be first.

For a scoped pop the tagged update identifies the previous first slot.
A cohort pop checks the head again while it owns the removed link. The
check records the revision in `checked` and adds no edit. A link owner is
exclusive, so the available suffix at that check cannot contain the
removed slot. This also holds after closure, when the suffix is empty.

If the check sees the admission revision, the same exclusion applies to
the suffix that admission left available. Every check is bounded by the
current revision. Once all workers return, the latest joined edit has
that revision, so its check cannot have seen a later edit.

For example, a sole worker can pop once from a known pair and rejoin.
On success the check and admission both have revision one. The older
slot remains on top, so the pop took the newer slot and its stamp.
If the worker pops twice before joining, the first check precedes the
second edit. On two successes the checks saw revisions one and two.
Conservation gives the older slot to the second pop. These results hold
even when the payloads agree. During overlapping operations a later
check revision leaves room for a push to overtake an admitted pop.

At a private operation, each slot in the order carries an attachment that
agrees with its live publication in the vault. The order has no duplicates
and its length matches the class population, so it covers the whole class.

A successful private push prepends its slot. A positive pop removes the
first slot and its exact publication. A drain receives the whole sequence
and delivers each corresponding value in order. The other classes keep
their orders. The constructor clients check two arbitrary values in both
the pop and drain paths. Two workers can compare their installation
receipts at join to identify the latest of two pushes. With handoffs,
three equal values installed in sequence give the third stamp on the
first pop, the second on the next pop and the first on the final drain.

The [two-pop client](../../tests/unit/pool/size_class_pool/public_clients.rs)
also starts from any ready private class holding a known pair in that
order. Both pops succeed with the expected slots, stamps and values.
The client places no bound on earlier calls and uses the same contract
for a class that has already switched to cohort mode.

The [system bound](banked-lifo-progress.md) relates cohort retries to
returned banked operations given complete execution prefixes. The runtime unwind
handoff into `DrainGuard::drop` remains outside the current Verus model.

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
