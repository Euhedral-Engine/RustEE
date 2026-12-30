# Queue ingestion

## Checked operations

The [queue operations](../../src/ingest/queue/transfer.rs) run on the
partitioned pointer queue. The proofs quantify over its compact pointer
payload. Core uses FrameBox. They require matching checked-out handles,
dispatch histories, weak-memory views and the producer's reservation budget.

- A closed entry leaves immediately. On an open entry an invalid partition
  balances the guard and returns the item. Refusal preserves the input,
  dispatch history and producer session. Success retains one entry and
  supplies a receipt for the same item at a position on the selected
  partition. A directed offer selects the given index. A seeded offer uses
  the high half of the seed times the partition count.
- A pull or request needs positive demand, an open observation and a receiver.
  A pull checks closure before the caller's stop predicate. Closing after a
  negative check permits that handoff. Each scan visits partitions from zero
  in order, carrying the remaining budget forward. The receipt records each
  FIFO prefix, the callback results and any retained stop item. A stop ends
  that visit. A scan with credit left visits every partition. A discard uses
  the maximum budget without a stop predicate.
- A delivery preserves the active claim. Given an entry guard, releasing a
  drain leaves exactly the held count and empties the guard. The claim
  returns the same consumer state with a release followed by a sequentially
  consistent fence.
- Graceful finish tries to close after an empty delivery. Exhaustion also
  tries after a nonempty delivery. Both require the finish signal. The
  conditional close succeeds exactly on an open, empty count. A held entry
  rules it out. Forced close closes publication, fences, resets demand and
  returns the completion callback's result. A post-publication check that
  sees closure invokes its notification callback. A close witness rules
  out later publication from a view containing that witness.
- [Demand accounting](../../src/ingest/queue/demand.rs) uses unsigned
  saturating addition and subtraction over all 64 bits of the padded word.
  The successful exchange records both orderings and the previous and next
  values. A completed observation reports zero even after late credit.
  Request settlement debits the held entries, leaves that many and empties
  the guard. Both the normal request path and its unwind guard use this
  operation.

The [proof clients](../../tests/unit/ingest/queue/admission.rs) exercise
graceful close with a held entry and forced close followed by late credit
and an offer through an independent producer view. A third client holds
one counted entry across forced close, checks the publisher notification
decision and settles that entry without subtracting below zero.

## Drain signals

[Signal operations](../../src/ingest/queue/signal.rs) use the weak-memory
Boolean history and claim events. The initial check after posting a request
or clear cannot read an older timestamp. A positive check tries to claim
the consumer. A successful claim returns an active guard for that cell.
Taking a pending signal uses one sequentially consistent exchange. Each
exchange acquires the preceding message and records both values.

After releasing a claim the holder fences, runs the supplied release
callback and checks the signal again. The callback includes the request
owner's lifecycle work where applicable. A positive recheck retries the
claim. The [handoff lemmas](../../src/ingest/queue/verus/handoff.rs) give
two conditional results about these events.

- If a publisher's failed claim read precedes the holder's release in
  modification order, that holder's recheck cannot predate the publication.
  A later reset may already have taken the signal.
- If the release is the final free state in a common claim history and
  that history covers the retry, a positive recheck wins the claim.

These results require the stated ordering or common history. The queue
adapter does not yet construct such a history across every owner call.
A cancellation publisher signals before notifying its owner. The owner's
weak upgrade, claim attempt and any later retry are separate operations.
The proof does not join that entire path through the dynamic owner.

## Entry transfer

The [partition escrow](../../../euhedral-data-structures/src/queues/verus/partitioned/credits.rs)
holds one linear count entry for each payment a consumer has yet to
redeem. Starting it requires the whole initial budget and exclusive
[reservation meter](../../../euhedral-data-structures/proofs/queues/counter-limits.md).
The count must have fewer than `2^63 - 1` live entries before each
increment. The queue's per-observation distance limits still apply.

A successful counted offer spends two reservation units on the selected
partition. Other partitions keep their budgets. The guard stays armed
through selection and reservation. Once the producer owns the slot,
it deposits its entry and receives permission for one release.
The release cannot unwind. Refusal hands back the input and leaves
the entry. Startup may also deposit an entry before reserving.

Payment order can differ from FIFO order. Each slot release consumes
one payment. The published set includes every redeemed position, so
taking the next published item proves that at least one unredeemed
entry remains. Frame identity comes from the queue's authenticated
receipt. A second use of that receipt or one from another partition
cannot advance the cursor. No producer return is needed.

The [clients](../../tests/unit/ingest/queue/admission.rs) cover
renewal between successful offers and redemption after polling a funded
pointer. A held entry rules out an empty close until it is released.

## Native boundaries

The [adapter checks](../../../euhedral-hashing/tests/verus_trust/ingest_queue.rs)
compare dispatch bodies and pin the longer native methods for review. They
detect changes to the calls, arguments, unwind cleanup and ordering. They
do not establish the behavior of those methods. The checks also cover
registration through the completion hook, firing, the completion transition
and its acquire read. Registration may race receiver attachment. No order
between the registered callback and a late receiver notification is assumed.

The owner decision uses the supplied owner when present and otherwise
requests local closure. Weak upgrades, receiver lookup, completion
notification, frame liveness and effects of user callbacks remain native.
Callback postconditions describe normal returns. Tests cover panic handling,
claim retries, pending requests, clearing and notification of a publisher
racing cancellation. The proofs do not guarantee progress or rule out a
lost wakeup across these loops.

A single authenticated removal can redeem its entry. The drain callback
proof still takes an entry guard as input. Connecting each batch callback
to its removal receipt, initial batch acceptance and global equality
between the count and all outstanding items remain open. The [core proof boundaries](../../PROOFS.md) apply throughout.
