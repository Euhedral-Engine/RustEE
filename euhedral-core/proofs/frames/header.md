# Frame header

The header keeps identity, routing, placement, and cancellation state alongside
each frame. An owner write supersedes the corresponding placement mark. A
borrowed cancellation switch can be replaced or returned independently of the
frame's routing state.

## Checked operations

- Placement packs both routing policies and the two independent owner marks
  into the executable flag byte. It preserves the lent-switch bit.
- Owner writes clear their respective marks and preserve the other fields'
  bits. Restoration selects the saved policy only when the policy remains
  marked, then clears the saved policy and both marks. The composition client
  checks that an owner policy edit leaves the origin eligible to restore,
  and that an owner origin edit leaves the saved policy eligible to restore.
  The checked restoration operation returns the saved owner CPU for the
  resolver exactly while the origin mark remains set. With neither mark,
  restoration leaves the flag byte and saved CPU intact.
- The compact origin encoding clamps CPU, core, and socket to their respective
  ranges. The CPU cap reserves the sentinel for absence. Decoding yields
  absence exactly for the sentinel and widens every present component exactly.
- Identity stays immutable. The routing hash produced by XOR differs from
  the identity exactly when the supplied mix is nonzero. The production
  assignment requires a nonzero mix, supplied by the existing hashing API.
- Lending preserves the exact owned switch and flags on refusal. Success
  installs the supplied switch and sets the lent bit. Returning preserves
  an owned switch and clears a lent one. Detaching replaces the lent slot
  with the supplied replacement and clears the lent bit. These operations
  preserve the remaining flag bits.

## Native boundaries

The executable contracts reside in `src/frames/header_flags.rs` and
`src/frames/header_values.rs`, called from `src/frames/mod.rs`.
The flag composition client is `tests/unit/frames/header_proof.rs`.

The header wrapper invokes the caller's topology resolver with the CPU selected
by the checked restoration operation. Its assignments to the original header
fields and its conversion between routing policy variants and their numeric
levels remain native. Debug builds still check the origin range before calling
the encoder.

Arc allocation, reference counting, and atomic operations remain native.
Lent kill constructs a new stopped switch before detaching. Owned kill issues
a release store to the retained switch. Liveness samples a present switch with
an acquire load and reports alive for an absent switch. The verifier checks the
switch slot and flag operations, the callback handoff to the selected switch,
and the liveness result from that sample independently of the atomic effects.
