# Exclusive source access

The [gate](../../src/generics/source_cell/claim.rs) starts with a zero word
and one stored access permission. A strong SeqCst compare-exchange from zero
to a nonzero thread token takes the permission. A failed attempt reads a
nonzero holder, reports whether that sample equals the caller's token and
leaves the history unchanged. A zero already claimed has a successor in the
history, so a successful claim must read the latest zero.

Verus clients use `generic_ordering::source`. The checked claim returns an
`Attempt` containing the read, history change and optional `Permit`. The
permit identifies the gate and the claim timestamp. `retain_claim` preserves
the release precondition when the caller's thread view grows. A release
requires this permit and a view covering the claim. Its Release store
publishes the holder's view and returns the permission to the invariant.
The fenced release also returns an actual SeqCst fence event and a view
covering the store. The word operations expose their exact orderings.
They supply no global SC event order or guarantee of wakeup.

## Native boundaries

The [cell and guard](../../src/generics/source_cell.rs) obtain the nonzero
token from thread-local storage. Token equality classifies a refusal by the
entering thread. The guard can move, and the comparison cannot identify
its current thread after a move. The claim protects access independently
of this diagnostic.

The guard represents the permit in native code. Construction after a
successful claim, rejection and panic routing, references through
`UnsafeCell`, guard auto traits, and the choice between drop and explicit
release rely on the Rust adapter. The proof checks the claim and return
of exclusive permission. It does not model the contents of the borrowed
value, prove destructor execution, or establish that a caller releases
a forgotten guard.
