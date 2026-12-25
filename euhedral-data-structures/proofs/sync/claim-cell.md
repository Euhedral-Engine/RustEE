# ClaimCell

A successful strong compare-and-exchange from free to claimed returns the
exclusive guard token. The token belongs to one flag and records the claim's
write timestamp. A refusal carries no guard token. Its read can come from an
older claimed modification.

Under `not(loom)`, all public [`ClaimCell`](../../src/sync/claim_cell/guard.rs)
operations (`new`, `default`, `try_claim`, `is_claimed`, `get_mut`, `into_inner`)
and [`ClaimGuard`](../../src/sync/claim_cell/guard.rs) operations (`release_seq_cst`,
`Deref`, `DerefMut`) are verified directly in `proven` code. A freshly constructed
`UnsharedClaimCell` retains exclusive unshared mode until its owner either shares
it into a `ClaimCell` or takes `claim_first`, proving that the first claim succeeds
and observes the initial payload value. `is_claimed` returns a `FlagRead` receipt
tying the observed Boolean to an entry in the flag's atomic history.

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
points-to permission and its lifetime. The Loom
configuration keeps the modeled atomic operations.

The [weak-memory proof guide](../../../euhedral-weak-memory/PROOFS.md)
describes the assumptions about actual atomic events, allocation identity,
and read-from timestamps.
