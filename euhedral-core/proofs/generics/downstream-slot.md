# Receiver publication and completion

The [publication protocol](../../src/generics/downstream_slot/publication.rs)
has separate one-shot claims for attachment and completion. A successful
attachment claim takes the only writer permission. Publishing requires that
permission. A true Acquire sample of the live flag carries the publication
timestamp and sees the message of the initial installation. An older sample
can describe an earlier state of the slot.

The writer publishes with a SeqCst store, then rechecks completion with a
SeqCst load. If complete, it tries to clear the live flag with a strong
SeqCst compare-exchange. The completion winner swaps the flag to false
with SeqCst. Only a clear that reads true takes the notification permission.
The invariant gives out this permission at most once.

## Crossing attachment and completion

Verus clients use `generic_ordering::downstream`. A `Post` records the
publication, recheck, observed completion bit, optional clear and published
view. A `Finish` records the completion claim, optional swap and any
acquired live message. Live accesses retain their history snapshots.
Only the notifying operation returns the slot's unique `Notice`.

Installation fixes the slot's persistent `Stamp` to the stored timestamp
and release view. The publisher, each true Acquire observation and a
notifying completion receive copies. Given two such receipts,
`order::acquired` proves their stamps agree. Both kinds of readers see
the installer's original view because the release view includes it.
This visibility result is independent of the SC ranking.

The [ordering proof](../../src/generics/downstream_slot/verus/order.rs)
uses the actual SC events of a completed publication and a successful
completion. The caller supplies a ranking consistent with SC program order
and the last preceding write to each flag. Each read takes its source
timestamp from the event. For a successful update this is the predecessor
of the written timestamp. A read and its source write agree on the history
entry at that timestamp. The ranking and common history are explicit
memory-model premises. The weak-memory access rules alone do not supply
them.

The completion recheck returns false exactly at the initialization
timestamp. Each clear reads its Boolean from the live history at the
source timestamp. The order relates only events and histories, leaving
both return values to be derived from the operation receipts.

If the writer misses completion, its recheck precedes the completion
claim, so the swap reads the published flag. If the writer sees completion,
the order determines whether the swap or the writer's compare-exchange
reads true. `notification_owner` derives that exactly one result calls
for notification and carries the corresponding permission.

## Native boundaries

The [slot](../../src/generics/downstream_slot.rs) routes a second attachment
to the error callback. If completion is already visible before installation,
it calls the incoming receiver directly. The crossing proof concerns the
installed path. It assumes both operations return. It gives no progress
guarantee for code that panics or stops between operations.

The adapter initializes the receiver and dispatch target before publication
and retains both until drop. Raw cell access, reference lifetimes, receiver
selection, upstream registration, callback execution and panic containment
remain native. The completion hook has a separate registration and firing
protocol.
