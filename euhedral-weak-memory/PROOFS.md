# What the weak-memory proof assumes

Two threads can read the same atomic value and still have different guarantees about
other writes. A thread's *view* records which writes it has seen. If an acquire load
reads a value published by a release store, the reader gains the view published with
that value. A relaxed load alone gives no such guarantee. Fence synchronization
is outside the proof API.

[Verus](https://github.com/verus-lang/verus) checks callers against these rules. The
rules themselves need manual review.

## What Verus checks

- The [view lemmas](src/thread_view/verus/proofs.rs) follow from the axioms in
  [the thread model](src/thread_view.rs).
- An [`ObjectiveInvariant`](src/invariant.rs) can hold only values whose meaning is
  independent of the thread's view. For example, a thread cannot store its own view
  in the invariant and let another thread claim to have seen the same writes.
- A `NamespacedCell` keeps a value and its proof state together on one thread. The
  creator specifies a condition they must satisfy and chooses a namespace for the
  invariant that enforces it. `get` takes a shared reference to the cell's proof handle
  and returns a copy of the value it records. The cell's value and ghost state stay
  unchanged. `replace` returns the old pair and preserves the condition for the new
  pair. Both methods open only the cell's namespace and cannot unwind, so the caller
  can keep an invariant in another namespace open during either call.

## What needs manual review

**Atomic operations.** The [atomic specifications](src/atomic_weak.rs) define what each
operation can read and how it changes a thread's view. For `SeqCst`, the proof uses
only the corresponding acquire and release guarantees. It makes no use of a single
global order of sequentially consistent operations.

The model assumes RC11's restriction on load buffering. On AArch64, rustc and LLVM
do not guarantee that restriction. Proofs involving relaxed accesses on that target
depend on this assumption.

**Views and permissions.** The proof relies on the view axioms and on the
[`Objective` implementations](src/thread_view.rs) and [auto trait](src/objective_auto.rs)
classifying types correctly. A raw permission to access a non-atomic cell depends on
the thread's view. A permission tied to a specific view through `ViewAt` can be shared
as proof state because a reader must establish that view before using the permission.

For a state machine, [`objective_tokens!`](src/objective.rs) asks the Rust compiler to
check both the state and the instance before marking the named tokens as objective.
The [audit list](../scripts/verus/objective-audit.txt) records the classifications
that reviewers have approved.

## What the probes test

The [probe cases](probes/cases/) are small programs with an expected outcome on the
first line. Some must verify. Others must fail for a specific reason. A passing suite
shows that the verifier draws these distinctions in the examples. It cannot establish
that the model describes every behavior of the hardware.

- [Atomics](probes/cases/atomic_weak/). A failed compare-exchange reports the value
  it read and uses the failure ordering. A stale read cannot establish the latest
  value. The proof that a read-modify-write sees the newest write requires a
  history with no gaps, which a plain store can break. Other cases check acquire
  and relaxed loads and try to derive a contradiction from ordinary operations,
  including `SeqCst`.
- [Invariants](probes/cases/invariant/). The wrapper rejects a thread's view and a
  raw cell permission. Callers can open the invariant through `inner()` but cannot
  access its private field directly.
- [State machines](probes/cases/state_machine/). The macro accepts plain values
  and permissions wrapped in `ViewAt`. It rejects a raw permission.
- [Trust checks](probes/cases/trust/). Verus accepts a raw `vstd` atomic invariant.
  The workspace's source checks prevent proven code outside this crate from
  using it directly.

From the workspace root, with the [pinned Verus release](../scripts/ci/verus-version)
on your path, run the following checks.

```sh
python3 -I scripts/verus/probes.py
python3 -I scripts/verus/objective_audit.py
cargo test -p euhedral-hashing --test verus_trust
```

The runner uses `--no-cheating` except when a state machine must verify. In those cases,
the macro generates assumptions and unchecked functions. The runner checks Verus's
intermediate representation (VIR) against the [approved list](probes/cases/machine-vir-trusted.toml).
It also rejects cases expected to verify if their source names `Objective` or `verifier`
directly.

The [file manifest](verus-files.toml) lists the proven files and pins each trusted
file by its SHA-256 digest. The [workspace trust checks](../docs/verus/trust-checks.md)
explain how to update the manifest after reviewing a change.
