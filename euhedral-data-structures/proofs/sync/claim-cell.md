# ClaimCell

A successful strong compare-and-exchange from free to claimed returns the
exclusive guard token. The token belongs to one flag and records the claim's
write timestamp. A refusal carries no guard token. Its read can come from an
older claimed modification.

A [new cell](../../src/sync/claim_cell/guard.rs) or its default retains the
initial value for an ordered caller. The caller takes a linear cursor and
view with `take_initial`. A free cursor identifies the exact flag write,
payload and release view. The flag invariant holds the matching authority.
With that view a failed read would have to identify a newer claimed write,
which the cursor excludes. Success gives the recorded value and turns the
cursor into a receipt for that claim. Explicit release returns a new free
cursor with the guard's final value. A separate `UnsharedClaimCell` also
supports sharing or a mandatory first claim. `is_claimed` returns a receipt
for the observed flag history entry.

Giving up the cursor with `share_access` enables concurrent claims. A caller
carrying a previous release and its view can still identify the value on the
immediately following successful claim. Failure or a later successful claim
gives evidence for the intervening claim at the very next timestamp. The
[handoff client](../../tests/unit/sync/claim_cell/handoff.rs) checks the
identity of that middle claim as well as the immediate handoff. The client
moves a guard to a helper. Rust synchronization for moves across threads is
part of the native boundary.

The free flag invariant holds the payload's permission at its release
view. Acquiring the flag transfers that permission and its cell identity
with the same exclusive claim token. The guard carries a type invariant over that
permission and exposes it through verified `Deref` and `DerefMut` implementations
that delegate to the raw shared and mutable borrows. A mutable borrow updates the
permission's record of the value, which the guard returns at release.

The invariant identifies the latest flag modification. Each older free write
has a claimed write at its immediate successor. A successful compare-and-
exchange needs a fresh immediate successor, so it can acquire only the
current free write. The weak-memory rules give the acquire and release effects
of the successful sequentially consistent operation.

Release consumes the corresponding guard token and creates a new free write
after the claim. Each successor's message view contains the preceding
message view. The claim token records the acquired message view, which the
holder maintains through release. Explicit fenced release puts an actual
sequentially consistent fence after that write. Dropping the guard calls the release
transition alone. A migrated guard begins a fresh local event sequence on
the releasing thread.

A checked caller can supply its acquired view to fenced release on the
same thread. The native guard adapter supplies a local view when the live
guard reaches a releasing thread by Rust synchronization, including when
that thread drops it. The reviewed boundary binds initialization, the
native `UnsafeCell` references, and Rust destructor dispatch to the
points-to permission and its lifetime.

For a shared cell created with `new_for_view`, the caller proves a
payload predicate at the initial view. A successful claim records its
immediate predecessor. When that predecessor is the initial state or a
`release_seq_cst_event_with_view` publication, the acquired view contains
a view at which the acquired value satisfies the predicate. The caller can
lift that fact to the acquired view if its predicate is monotone.

A publication requires the predicate for the guard's final value at the
releasing thread's supplied view. The release freezes the permission at a
view containing that view. The next successful compare-and-exchange acquires
the permission from that same write. Its guard token identifies the release
by the cell's ownership instance and the immediately preceding timestamp.
An earlier receipt still proves visibility but cannot identify the value
after an intervening claim or an exclusive edit.

Ordinary releases, including implicit drops, carry no publication mark.
A proof relying on the predicate must establish the marked predecessor
for each handoff. The claim result describes the payload at acquisition
only. Mutating the guard requires a new proof before publication.

A free cursor and its view also let an exclusive owner take back the
payload permission and suspend the flag invariant. Lending that permission
again installs the current value and view as the new starting point. Earlier
release receipts cannot establish the value across an exclusive edit. The
public `get_mut` and `into_inner` wrappers call trusted native storage
operations. Their contracts currently give no payload equality.
The [native cases](../../tests/unit/sync/claim_cell.rs) edit and extract the
owned value and check that a guard dropped on another thread releases
its changes to the next claimant.

The [weak-memory proof guide](../../../euhedral-weak-memory/PROOFS.md)
describes the assumptions about actual atomic events, allocation identity,
and read-from timestamps.
