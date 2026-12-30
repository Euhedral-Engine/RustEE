# Core proofs

## Ingest

Run `cargo verus focus --locked --release -p euhedral-core --features verus`.
With ghost state enabled, the [proof module](src/verus/mod.rs) loads the
production operations by path. Native builds load them through their adapters.
[Source checks](../tests/verus_trust/ingest.rs) compare the
native adapter bodies and module declarations with the reviewed dispatch.
The checks cover the calls, arguments and handling of results. They do not
prove the behavior of the native callbacks.

- [Queue](proofs/ingest/queue.md)
- [Single-use source](src/ingest/single_use/slot.rs). The atomic history links
  the available state to full permission for the cell containing the original
  frame. Claim and close acquire that permission only from the available state.
  A stopped pull restores the same frame or takes it back for disposal if
  completion intervened. A pull delivers at most one frame within demand.
  Delivery requires a negative stop result. A push requires positive demand
  and a receiver. Close claims the slot before notification and passes the
  untaken frame, if any, to disposal. The first close has no earlier closed
  event in the history. Later closes preserve closure and any recorded
  arrival. Status uses an acquire load of this history. A held frame alone
  does not signal closure. The registered callback waits for frame release and
  the first closer's receiver notification. Notifications delivered by concurrent
  or late attachments are independent.
  [Dispatch clients](tests/unit/ingest/single_use/dispatch.rs) exercise zero
  demand, a missing receiver, both stop decisions, repeated requests and
  repeated close. An exclusive cursor carries the last atomic state and the
  caller's memory view through uncontended calls. Fresh requests with a
  receiver and unstopped pulls succeed with positive demand, including after
  refusal or restoration. Closing first reserves the frame for disposal.
  Interleaving the holder and the first closer at the atomic transitions
  checks both arrival orders. Only the second arrival spends the cursor's
  permission to signal completion. The disposal callback borrows the result
  of releasing the frame before that result passes to the unwind handler.
  Shared calls retain separate exclusive rights to release and notify without
  assuming the absence of interference.
  Tests check both arrival orders, reentrancy and unwinding through disposal.
- [Fixed batch](src/ingest/array/batch.rs). Given a positive maximum, the
  chunk size is the batch length clamped to one through that maximum. Offers
  to partition zero follow the input order. A refusal returns the failed
  offer's result after the accepted prefix. Success covers the whole input
  and calls finish, including for an empty batch. The constructor relies on
  a fresh, open, single-partition queue accepting each offer.
- [Dead letters](src/ingest/dead_letter/dispatch.rs). A successful send requires
  a live frame and an accepted wrapper. A refusal returns the original frame,
  assuming the sink returns a rejected wrapper intact and recovery inverts
  wrapping. Execution empties the letter and hands the original frame and
  reason to the handler on a positive liveness check. Giving up a frame passes
  it to disposal unless a live send succeeds.
- [Pipeline runner](proofs/ingest/pipeline_runner.md)

## Boundaries

The [file list](verus-files.toml) identifies the proven operations and pins
the [erased permission alias](src/ingest/access.rs), the [crate root](src/lib.rs)
and the [proof module declarations](src/verus/mod.rs). The proofs use Verus and
its standard library, the [data structures](../euhedral-data-structures/PROOFS.md)
and [weak memory](../euhedral-weak-memory/PROOFS.md) contracts.

The results above concern normal returns. The single-use proof requires the
stop guard to return the original frame. The native synchronization trait
implementation relies on exclusive cell access under the verified protocol.
Frame storage, downcasts, kill switches, routing metadata, dynamic receiver
dispatch, downstream completion and callback registration remain native.
Tests cover concrete dispatch, reentrancy, destructor behavior and panic
containment. No proof guarantees scheduling, completion of user callbacks or
eventual execution of a queued letter.
