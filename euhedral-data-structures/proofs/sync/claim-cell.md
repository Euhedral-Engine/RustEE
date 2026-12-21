# ClaimCell

A successful strong compare-and-exchange from free to claimed returns the
exclusive guard token. The token belongs to one flag and records the claim's
write timestamp. A refusal carries no guard token. Its read can come from an
older claimed modification.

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

The Rust boundary supplies the releasing thread's claim view when it has
the live guard. This relies on Rust's ownership and synchronization in the
handoff, including when the receiving thread drops the guard. Verus checks the
flag and the exclusive claim token. The native `UnsafeCell` borrow and Rust
destructor dispatch remain part of the reviewed boundary. The Loom
configuration keeps the modeled atomic operations.

The [weak-memory proof guide](../../../euhedral-weak-memory/PROOFS.md)
describes the assumptions about actual atomic events, allocation identity,
and read-from timestamps.
