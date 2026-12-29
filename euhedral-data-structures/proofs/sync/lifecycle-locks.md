# Lifecycle locks

[`LifecycleMutex` and `LifecycleRwLock`](../../src/sync/lifecycle/locks.rs) construct
and return the actual native guard, borrow, or owned value, including on poison recovery.
Their `Default` implementations are verified directly over the specified constructors,
and `HotScope::{enter, leave, active}` carry Verus specifications so verified callers can
bracket cold paths without leaving proof mode.
`try_lock` reports contention through the native result. A verified caller
holding an actual mutex guard can prove that a second try on the same native
mutex returns `None`. The [checked callers](../../tests/unit/sync/lifecycle/guards.rs)
also distinguish a poisoned acquisition from contention. They recover
the guard carried by the poison error, read back a mutation through a
live guard and use live readers and writers to establish which locks
must be distinct. Verified guard access relates `Deref`
and `DerefMut` to the guarded value, and the owner-only `get_mut` proof describes
the initial and final values of the actual native borrow.
All public lock receipts and guard-value specifications are re-exported from
[`sync`](../../src/sync/mod.rs) under `#[cfg(verus_keep_ghost)]`.

The [native lock boundary](../../src/sync/lifecycle/verus/specifications.rs) supplies
standard-library construction, acquisition, exclusion, guard identity, access, poison
ownership, and hot-scope entry and exit specifications. Continuity across
released acquisitions remains a native obligation. The [runtime tests](../../tests/unit/sync/lifecycle.rs)
exercise native mutex acquisition and read-write guard access through the
write and re-lock case. Other cases cover poison recovery, contention, and
debug hot-scope checks, including inactive scopes. Miri selects poison recovery by the exclusive owner.
