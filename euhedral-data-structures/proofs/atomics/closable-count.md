# ClosableCount

`ClosableCount` starts open at zero. **Every call to `enter()` adds one, even when it returns
`false`.** The return value tells you whether the count was open when you entered. Either way,
you owe the count one `leave`. You can leave directly or give that responsibility to a
`Leaving` guard.

Verus checks the [count and guard](../../src/atomics/closable_count.rs)
against a [state machine](../../src/atomics/verus/closable_count.rs) that tracks each entry separately.
The proof covers all interleavings allowed by the [weak-memory model](../../../euhedral-weak-memory/PROOFS.md),
subject to the assumptions below.

## Closing and reading the count

- `close()` closes the count permanently. It leaves existing entries in place.
- `close_if_empty()` returns `true` exactly when this call changes the count from open and
  empty to closed. If the count was already closed or had any entries, the call returns
  `false` and changes nothing.
- Once a thread has observed the close, subsequent calls on that thread see `true` from
  `is_closed()` and `false` from `enter()`.
- `count()` reports the number of outstanding entries at some point in the count's history.
  A concurrent update can make that number stale. If a caller holds three entries and
  has seen all three increments, for example, it must read at least three.

`ClosableCount::new` returns a proof that the count's first logged state is open with zero entries.
`Default::default` cannot return that proof, because the trait fixes its signature: a caller that needs it uses `new`.
Each `count()` returns a proof of the state it sampled, with its timestamp. The sample is never before
that first state, never before a close the thread had already seen, and never before an entry the
caller holds. Two proofs of states at one timestamp are proofs of one state, and a state that is open
is earlier than any state that is closed.

A caller that holds entries and samples a state whose timestamp is at least theirs reads at
least as many as it holds (`sample_counts`). For example, a thread that has seen `is_closed() == true`
and then samples `count() == 0` holds no entry. The count can still rise again if another thread
calls `enter()`. That call will return `false`.

The proof uses the atomic orderings in the release build. The accounting works even with
relaxed operations. A caller that uses the count to publish other data needs a separate
proof that readers can see those writes.

## Who owns each entry

A verified caller gets a proof token for each entry. Only `enter` creates these tokens.
`leave(n)` consumes exactly `n` tokens for this count, so a caller cannot leave twice for the
same entry. A guard starts empty and can take over entries from the caller.
The proof does not guarantee that a caller eventually leaves.

| Guard operation | Who is responsible for the entries afterward? |
| --- | --- |
| `add(n)` | The guard takes responsibility for `n` more entries. The count stays the same. |
| `held()` | The guard keeps its entries and reports how many it holds. |
| `leave_now()` | The guard subtracts all its entries from the count and becomes empty. |
| `keep()` | The caller takes the entries back. The guard becomes empty and the count stays the same. |

Rust calls `leave_now()` when it drops the guard, including during unwinding. Verus checks
`leave_now()` itself. The [plain Rust tests](../../tests/closable_count.rs) exercise the drop path,
including unwinding, and check that a guard can move between threads (`Send`) but cannot be
shared by reference across threads (`!Sync`).

## Consecutive calls

The [verified callers](../../tests/unit/atomics/closable_count.rs) begin at
zero and keep a linear cursor for the newest timestamp, close bit and count.
The atomic invariant binds that cursor to the actual latest modification.
The caller carries a view that has reached that modification, so a load or a
failed compare-and-exchange cannot select an older message. The cursor
advances on each successful write. Giving up the cursor enables independent
callers and retains the history evidence for reads after an observed close.

One caller enters, fails to close a busy count, checks the unchanged state,
leaves and spends the returned right to close the empty count. It then
checks a repeated close, an entry that returns `false`, the outstanding
one, and the closed zero after leaving. Another closes with a live entry.
A shared caller gives an entry to a guard and observes one departure
followed by zero on a second explicit release.

## Using the count in another proof

Proof arguments and results disappear from the compiled program. Verified callers use
`proof_with!` to pass the extra arguments listed under `with` and receive the proof results.

- The last proof argument of `new` selects ordered access. The result carries
  the initial state, view and optional cursor. Pass the view and cursor by
  mutable reference across count operations. To switch to sharing, pass the
  cursor and an invariant credit to `share`. Choosing shared access at
  construction or using `Default` also supports ordinary concurrent use.
  Shared callers establish `shared_access` for their view and pass an
  empty cursor. A `Leaving` guard requires this mode because it may release
  entries implicitly on another thread.
- Get one right from `enter_right()` for each call to `enter()`. A failed `close_if_empty()`
  returns the right obtained from `close_if_empty_right()` so the caller can try again.
- Keep the evidence of a close returned by `close`, a successful `close_if_empty`, or a read
  that sees the closed state. Pass it along with the thread's view to prove later reads
  cannot precede the close. Pass the tokens for entries the thread has seen and still
  holds to prove a lower bound on `count()`.
- Rights, receipts and observations of the count can go in an `ObjectiveInvariant`.
  The collection of entry tokens (`CountMachine::entries_multiset`) is a separate type
  from the individual `entries` token. Keep the collection outside that invariant or
  give it to a guard.

Verus uses a namespace to prevent a call from reopening an invariant the caller has open.
Choose three distinct namespaces for `ClosableCount::new` and a fourth for `Leaving::new`.
`Default` uses 0 for the count, 1 for the authority to close and 2 for issuing rights.
Keep any outer invariant in a namespace outside the set the call can open.

| Operation | Namespaces it can open |
| --- | --- |
| `enter`, `leave`, `count`, `is_closed`, `close_if_empty` | Count |
| `close` | Count and authority |
| `enter_right`, `close_if_empty_right` | Issuer |
| `Leaving::new` | None |
| `add`, `held`, `keep` | Guard |
| `leave_now` | Guard and count |

The executable methods in the table cannot unwind under their preconditions.
`ClosableCount::new` and `Default::default` give no such guarantee.

## What the proof assumes

- **Caller discipline.** Plain Rust callers have no proof tokens. They must account for each
  entry at most once, including entries handed to a guard. The debug check in `check_left`
  catches a subtraction larger than the total count. It cannot tell who owns an entry.
- **Capacity.** The high bit records the close. The proof assumes each increment fits in
  the remaining 63 bits. The count has no runtime overflow check.
- **Drop.** Verus requires a verified destructor to open no invariants. Leaving needs the
  count's invariant, so the proof relies on Rust running the destructor once when the guard
  goes out of scope, including during unwinding. Verus rejects an implicit drop of this
  guard in a `no_unwind` function in this crate, but can accept it in another crate.
- **Dependencies.** The proof relies on the weak-memory rules and the token operations generated
  by `tokenized_state_machine!` (`CachePadded` and `padded_get` are proven). The workspace also
  trusts `euhedral-hashing`. Verified code needs an explicit specification to call into it.
- **Compilation.** The proof relies on `verus_spec` compiling the verified method body
  without its proof code. The [trust checks](../../../docs/verus/trust-checks.md) reject
  executable code exclusive to the plain build in a proven file. They allow the macro's
  unchecked stub only alongside its verified method.

The [capacity assumption, helper functions and destructor](../../src/atomics/closable_count/trusted.rs)
are reviewed by hand. Run the [guard and count tests](../../tests/closable_count.rs) from the
workspace root to exercise the compiled code.

```sh
cargo test -p euhedral-data-structures --test closable_count
```
