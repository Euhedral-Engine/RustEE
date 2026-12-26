# Waiters

[`Waiters`](../../src/sync/waiters.rs) keeps at most one registration per thread. Nested
waits share that registration while it is live. Returning or unwinding from a
nested wait preserves the outer registration. A wake drains the current set and
unparks each thread in that snapshot once. A wait that continues after a drain
registers again.

The [checked list transitions](../../src/sync/waiters/registrations.rs) verify
`Waiters::new`, `Default`, and every registration mutation using the actual
mutex guard and record its final state before unlocking. Storage draining uses
`core::mem::replace`, and exact removal uses generic `vec_remove` from
[`vec_support`](../../src/collections/vec_support.rs) while proving unique-thread
preservation directly. Removal authority belongs
to the registration that created it. Exact cleanup preserves unrelated entries.
A drain releases the lock before notifying, and each native notification consumes
one obligation for the exact removed entry. The source trust check requires one
acquisition and one consuming wake operation at the public entry. Public receipt
and observation types are re-exported from [`sync`](../../src/sync/mod.rs) under
`#[cfg(verus_keep_ghost)]`.

Each [parking attempt](../../src/sync/waiters/attempt.rs) checks its registration, calls
the supplied predicate, and observes membership after that call. Timed attempts
use the remaining duration from their own clock observation. The predicate runs
without the list lock. The [parking loops](../../src/sync/waiters/wait.rs) prove that
an untimed wait returns after observing a true predicate. A timed wait can also
return after observing the deadline. Progress depends on scheduling and on
callers publishing the condition and waking waiters as needed.

The proof relies on native clock and parking operations, live `Arc` allocation
identity, the vector storage operations, and Rust destructor dispatch during
unwind. The pinned verifier handles by-value predicate calls. Verified closures
with mutable-reference captures are outside that support. The
[registration tests](../../tests/unit/sync/waiters/registrations.rs) exercise nested
cleanup, allocation identity, unwinding, and re-registration after a wake.
Miri runs these cases alongside the public wake and deadline tests.
