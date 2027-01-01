# Single-use source

The [slot's atomic history](../../src/ingest/single_use/slot.rs) links the
available state to full permission for the cell containing the original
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

[Dispatch clients](../../tests/unit/ingest/single_use/dispatch.rs) exercise zero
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

The stop guard must return the original frame. The native synchronization
trait relies on exclusive cell access under the verified protocol.

## Stop, retry and terminal delivery

The [request proof](../../src/ingest/verus/single_use.rs) follows the
exclusive cursor from construction through a positive stopped pull and
a positive request. With a live execution terminal, the pull leaves
ownership in the source and the request delivers the original frame
to the terminal's executor. The live read acquires the installer's
published view. This requires the native lookup to return the handle
stored by the successful installer.

The request completes the slot and invokes both the receiver completion
operation and the release callback. If completion wins the downstream
slot, the [publication order](../generics/downstream-slot.md) identifies
exactly one notification owner given compatible sequentially consistent
events. A notification permission does not establish what the receiver
does with the notification.
