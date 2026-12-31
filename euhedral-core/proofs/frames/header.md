# Frame header

The header records identity, routing, placement and cancellation state.
A direct change to the policy or origin survives placement restoration.

## Placement

The [placement flags](../../src/frames/base/header_flags.rs) encode the current
and saved policies and separate marks for policy and origin. Placement
preserves the lent-switch bit. Writing the policy clears only its mark.
Writing the origin clears only the origin mark.

Restoration selects the saved policy only if its mark remains set. It
returns the saved CPU only if the origin mark remains set. When either
mark is present, restoration clears both marks and the saved policy and
resets the saved CPU to the absence sentinel. With neither mark, it
leaves the flags and saved CPU unchanged. The
[placement proof](../../src/frames/verus/header.rs) checks that a direct
write to either field leaves the other eligible for restoration.

## Origin and routing

The [origin encoder](../../src/frames/base/header_values.rs) clamps CPU, core
and socket to their representable ranges. The CPU range excludes the
absence sentinel. Decoding returns no origin exactly for that sentinel
and widens each stored component without loss otherwise.

Randomizing the routing hash leaves the identity hash unchanged. The
routing hash is the identity hash XOR the supplied mix. A nonzero mix
guarantees a different hash.

## Cancellation

Lending a switch succeeds when the slot is empty or already holds a lent
switch. Success installs the supplied switch and sets the lent bit.
Refusal preserves the slot and flags. Returning a lent switch empties the
slot and clears the bit. Returning any other slot leaves it unchanged.
Detaching replaces a lent switch and clears the bit. These operations
preserve all other flags.

An absent switch means the frame is alive and causes no atomic load or
store. With a switch, liveness is the negation of its sampled bit from one
Acquire load. Killing a frame with a present nonlent switch makes one
Release store of `true`. Killing a frame with a lent switch installs a
fresh switch initialized to `true` and leaves the old atomic untouched.

## Ordering proof handles

Verus callers import `euhedral_core::frame_ordering::{sample_liveness,
stop_shared, new_stopped_switch, SwitchRead, SwitchWrite,
acquire_observes_release, ViewSeen}`. The native methods use the same
[checked operations](../../src/frames/base/header_values.rs).

An absent switch yields no receipt and preserves the thread view and
any supplied history permission. Construction yields the
new location's history authority, initialization timestamp, and initial
view. Reading or writing a supplied switch requires a caller-provided
`AtomicPointsTo<bool>` for that location and the caller's `ViewSeen`.
Pass a tracked optional history reference to `sample_liveness` and a
tracked mutable optional history to `stop_shared`. Any other writes to the
switch must be accounted for in that history. Receipt values describe an
operation. They do not grant access to the history or a thread view.

The [receipts](../../src/frames/verus/ordering.rs) `SwitchRead` and
`SwitchWrite` expose location, timestamp, message view,
exact ordering, and the thread views before and after the operation.
`acquire_observes_release` establishes visibility of the released view when
the Acquire read observes the Release write. The
[ordering proof](../../src/frames/verus/ordering_client.rs) matches the
location and timestamp in a common history that still records the write.
Other writes may appear in that history. Reading the same Boolean value
alone does not identify the write or imply freshness.

## Native boundaries

The [header methods](../../src/frames/base/header.rs) supply topology lookup,
policy conversion, field assignments and hash mixing. Debug builds check
the origin range before encoding. Allocation and reference counting
remain native. The [Boolean interface](../../../euhedral-weak-memory/PROOFS.md#standard-boolean-atomics)
binds the checked effects to the standard atomic calls.
