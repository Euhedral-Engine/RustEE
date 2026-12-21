# Lifecycle locks

[`LifecycleMutex` and `LifecycleRwLock`](../../src/sync/lifecycle/locks.rs) return the
actual native guard, borrow, or owned value, including on poison recovery.
`try_lock` reports contention through the native result. A verified caller
holding an actual mutex guard can prove that a second try on the same native
mutex returns `None`. Live shared and exclusive guards obey the native
read-write lock's compatibility rules. Verified guard access relates `Deref`
and `DerefMut` to the guarded value, and the owner-only `get_mut` proof describes
the initial and final values of the actual native borrow.

The [native lock boundary](../../src/sync/lifecycle/verus/specifications.rs) supplies
standard-library acquisition, exclusion, guard identity, access, and poison
ownership. A value observed within one guard or borrow has no proof of continuity
across released acquisitions. The [runtime tests](../../tests/unit/sync/lifecycle.rs)
exercise re-locking after a write, poison recovery, and debug hot-scope checks.
Miri selects native contention, poison recovery, and re-locking.
