# Pipeline runner

## Chain admission

The [admission word](../../src/ingest/pipeline_runner/admission.rs) counts
accepted chains and cancellation attempts that have not finished. Its high
bit closes admission. Each successful read-modify-write extends a contiguous
history. Once an update sets the bit, all later updates preserve it.

Two bounded ghost resources account for capacity and active chains. Entry
trades one unit of capacity for one completion right. A refusal keeps the
capacity. Finishing consumes the right, restores capacity and requests
completion exactly when the prior word was closed with one entry left.
The completion receipt records the consumed credit. These units are
fungible within a gate. The prepared root and the slot's unique
publication grant identify a submission.
Graceful close also requests completion when it observes zero entries.
Repeated close can reach completion again. Callback registration and
once-only notification belong to the downstream lifecycle.

Cancellation sets the kill switch, reserves a count even if already closed,
and closes admission. Its reservation rules out an empty close. It calls
source close, enables cancellation, calls discard and releases the reservation,
including when callbacks return captured panics. The native adapter runs the
final completion when indicated, then propagates a captured panic. A drain
that observes cancellation enabled tries discard again.

The [cancellation flag](../../src/ingest/pipeline_runner/cancellation.rs)
starts false. Every subsequent write publishes true. Given a view that
includes initialization, a publisher's own sequentially consistent recheck
sees cancellation. The publisher records the store and that recheck in
thread order.

The [pull client](../../tests/unit/ingest/pipeline_runner/submission.rs)
starts with an active guard on a shared claim cell. It links publication,
the publisher's check and claim attempt, and separately the holder's
release, full fence, check and conditional claim. If the publisher's failed
claim reads a state before the release, the holder sees cancellation.
Otherwise a snapshot of the claim history shows either a holder or a
later release. A failed retry after the fenced check also has one of
these two explanations.

A successful discard claim resets the [late publication signal](queue.md)
and checks it again after releasing the claim. The retry cannot read a
signal older than that reset. A positive check either obtains an active
claim for this cell or finds evidence of a holder or a later release.

These checks use the claim cell's event operations and two local event
orders. They do not reconstruct those orders across the native owner
callbacks, identify the last holder in a sequence of retries, or establish
eventual removal of every published frame. The queue's partition scans
and this retry protocol have separate proofs.

The caller supplies one free unit for each possible increment, including
concurrent cancellation reservations. There must be fewer than 2^63 - 1
outstanding entries before an increment. This is an environmental bound.
The runtime has no capacity check. The open-word compare-exchange loop
proves safety for any number of retries. No progress bound or fairness is
assumed for a contended submitter.

## Roots and reports

[Submission](../../src/ingest/pipeline_runner/submission.rs) returns the
original input on invalid partition or closed admission. The directed paths
check the partition before checking out a slot or a frame. Each admitted
input prepares one root with the same reporter. Running uses no reporter.
Submitting gives the caller the slot used to report that chain's outcome.
The default, seeded and directed paths delegate to the corresponding
[queue operation](queue.md). If the queue closes after admission, the
runner drops the returned root and still reports successful admission.

The [submission client](../../tests/unit/ingest/pipeline_runner/submission.rs)
checks counted offers and close before publication with a fresh or
exclusively reset slot. The [chain proof](../../src/ingest/pipeline_runner/verus/chain.rs)
links an admitted input to its prepared root, original slot and switch,
the counted offer and the completion credit. A visible close forces
refusal, leaves the queue history unchanged and balances the entry.
Disposal reports cancellation directly. A run without a slot follows
the same counted refusal with random routing and reaches completion
on disposal. A closed admission returns the input and retains its
free unit.

## Frame handoff and disposition

An accepted offer can remain queued when the consumer stops or
exhausts its demand. For a delivered item, the proof matches its
partition, session and FIFO position to the publication in the
submitted prefix. The claimed drain charges the same count, tests
the prepared root without stopping and hands it to the consumer.
The frame's initial view must include the publication view recorded
by that item's dequeue. This allows the consumer to keep draining
the partition after handoff. The proof ties that view to the counted
offer and shows that the frame's Acquire sample of the runner switch
preserves it. A dead frame is abandoned. A live frame follows the
stage's cancellation and filter flags. Otherwise it succeeds on
the last stage or advances one stage.

An advance hands the same owner to the next stage with its routing
hash and optional placement. An ordered stage uses the identity hash.
Other stages combine that hash with a nonzero mix of the stage seed.
A new policy overrides the old one. Leaving a routed stage restores
the default policy, and a change of policy carries the supplied CPU
origin. The slot grant and active count remain available at handoff.

For a terminal step, retirement passes the result and original handles
through recycling. The report publishes that result to the original
slot and invokes completion. The report writer must carry the frame's
view after sampling. The sole reader then observes the admission,
offer and frame sample. Its take returns the reported outcome. Completion returns a unit of capacity to the same admission
word.

The cancellation proof matches the runner's SeqCst store of true to
the frame's Acquire sample on the same switch history. Reading that
write imports its writer view. A reader that already covers the write
cannot read an older value. This requires later writes to keep the
switch set. A concurrent reader may still see an older live state.
The close callback closes the source count and resets demand. The
cancellation-ready flag has a separate history and local event order.

## Outcome ownership

Each fresh [slot](../../src/ingest/pipeline_runner/outcome.rs) issues one
publication grant. Its writer and one successful reader acquire exclusive
[access](../../src/ingest/cell.rs) to the cell. Each release publishes
the updated permission and thread view.

The proof distinguishes two uses of the same atomic operations. A sole
reader carries the claim and a thread view that includes publication.
The acquire load must see the set state and the compare-exchange must
succeed. Competing readers instead share the claim through the invariant.
At most one can take a value, and that value is exactly what the publisher
supplied. An acquire observation alone does not reserve the value. A reader
without a view covering publication has no guarantee of immediate visibility.

The empty state after a take has no publication grant. Exclusive reset
creates a fresh protocol and grant. The native pool reuses an allocation
only after obtaining exclusive access through Arc::get_mut.

## Boundaries

[Source checks](../../../tests/verus_trust/pipeline.rs)
guard the native bindings, routing, callback order, panic handling,
control delegation and slot reuse. The verified operations rely on the
frame manager and chain to attach the supplied slot, report exactly once
on termination or disposal, and return one completion right per admitted
chain. Each chain holds its completion callback until termination or disposal.
The callback retains the shared owner so that a pull releasing the queue after
cancellation can still upgrade the weak owner and discard the remaining chains.
The source itself keeps only a weak owner. As before, callers must complete
the runner before dropping it because queued frames retain their sink.

The chain proof matches the shared operations' return receipts. Native
callbacks must preserve the prepared root, keep its switch and slot,
supply the stage flags, route, nonzero mixer, CPU and outcome mapping,
and report abandonment on disposal. Handoffs require matching histories,
permissions and thread views. Callback internals, pool reuse, unwinding,
cross-callback SC order and eventual delivery or disposal are outside
these guarantees.
