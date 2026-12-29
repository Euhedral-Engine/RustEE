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
For each registration, the checked result identifies the requesting thread
and the matching entry in the locked list. Only a missing thread creates an
entry. A membership check carries the snapshot used for its decision. A
cancellation identifies the removed entry or establishes its prior absence.
A drain releases the lock before notifying. Each native notification consumes
one obligation. The sequence of thread identities and registration generations
in the calls matches the drained snapshot. Continuity between separate
acquisitions depends on the [native lock handoff](lifecycle-locks.md).
The source trust check requires one
acquisition and one consuming wake operation at the public entry. Public receipt
and observation types are re-exported from [`sync`](../../src/sync/mod.rs) under
`#[cfg(verus_keep_ghost)]`.

The [parking loops](../../src/sync/waiters/wait.rs) evaluate the predicate
before registering. Each [attempt](../../src/sync/waiters/attempt.rs) then
registers, evaluates the predicate outside the lock and checks membership
before parking. A timed attempt uses the remaining duration from its own
clock observation. After parking, the loop checks the predicate again.
An untimed wait can return only on a true result. A timed wait can also
return after observing its deadline.

On normal return the [cleanup receipt](../../src/sync/waiters/exit.rs) records
the number of predicate calls and registration attempts. A true first
result needs one predicate call and no registration. Each attempt adds
one or two calls. If the wait still owns the final registration, cleanup
either removes precisely that entry or finds it already absent. The
receipt identifies the allocation, thread and generation and preserves
the order of every other entry. These snapshots describe the list at
cleanup under the lock. A new registration can follow immediately.

The [verified callers](../../tests/unit/sync/waiters/completion.rs) check
both immediate success paths and the deadline required for a false return.
Progress depends on scheduling and on callers publishing the condition
and waking waiters as needed.

The proof relies on native clock and parking operations, live `Arc` allocation
identity, the vector storage operations, and Rust destructor dispatch during
unwind. The pinned verifier handles by-value predicate calls. Verified closures
with mutable-reference captures are outside that support. The
[registration tests](../../tests/unit/sync/waiters/registrations.rs) exercise
nested and peer registration cleanup during unwind and re-registration
after a nested wake. Miri runs the nested unwind case.
