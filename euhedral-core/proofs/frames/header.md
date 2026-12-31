# Frame header

The header records identity, routing, placement and cancellation state.
A direct change to the policy or origin survives placement restoration.

## Placement

The [placement flags](../../src/frames/header_flags.rs) encode the current
and saved policies and separate marks for policy and origin. Placement
preserves the lent-switch bit. Writing the policy clears only its mark.
Writing the origin clears only the origin mark.

Restoration selects the saved policy only if its mark remains set. It
returns the saved CPU only if the origin mark remains set. When either
mark is present, restoration clears both marks and the saved policy and
resets the saved CPU to the absence sentinel. With neither mark, it
leaves the flags and saved CPU unchanged.

## Origin and routing

The [origin encoder](../../src/frames/header_values.rs) clamps CPU, core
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

An absent switch means the frame is alive. With a switch, liveness is the
negation of the sampled stop bit. The stop operation for a shared switch
passes that switch to the store callback when present.

## Native boundaries

The [header methods](../../src/frames/mod.rs) supply topology lookup,
policy conversion, field assignments and hash mixing. Debug builds check
the origin range before encoding. Killing a frame with a lent switch
installs a separate stopped switch. Allocation, reference counting and
the acquire load and release store remain native.
