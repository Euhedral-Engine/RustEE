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

Load, store, and update receipts record the exact ordering argument sent to
Rust. A compare-and-exchange receipt records both orderings and distinguishes
strong and weak exchanges. Verified callers can check these fields against
the required orderings while reasoning about the acquire and release effects.

**Initialization and access.** The gpfsl rules `AtomicPtsTo_CON_from_na` and
`AtomicPtsTo_CON_from_na_rel` in `atomic_preds.v` start the concurrent history from
an initialized location. The access rules need an observed history fragment and
authority over the concurrent history. The Rust specifications assume that a live,
safely initialized reference carries an observation of the initial write and its
view for the lifetime of that atomic. They also assume that `AtomicPointsTo` holds
exclusive history authority at a hidden view. A load or failed compare-exchange
leaves the history intact while that hidden view can grow. Shared borrows of the
token assume that this bookkeeping can be serialized while exclusive mutation is
excluded. The Rust reference and borrowing interpretation is a manual assumption.

**Permission separation.** The local `AtomicPointsTo::disjoint` axiom adds
`*final(self) == *old(self)` to the upstream location inequality. This
trusted preservation rule lets a caller compare two exclusive permissions
and retain the original location, history and view observations. The
operation compares proof permissions only. It performs no atomic access
and supplies no synchronization.

**Updates.** Dang's thesis *Scaling Up Relaxed Memory Verification with Separation
Logics* (Definition 3.22, OM-UPDATE) and gpfsl's `AtomicSeen_CON_CAS_int` support the
successful compare-exchange history rule. At the event level, a native
read-modify-write reads an old value and writes its operation's result at the same
location in one step. This uses the successful compare-exchange rule with that old
value as the expected value and the operation's result as the desired value. The
event keeps its ordering, reads-from edge, and place in modification order. The
gpfsl `AtomicSeen_CON_XCHG_aux_int` rule describes an exchange loop with a
preliminary load. The native update relies on the event correspondence and the
primitive's value semantics, including wrapping arithmetic modulo `2^width`
and min/max comparisons with the type's signedness.

A spurious weak compare-exchange failure, including one that reads the expected
value, is a load under the failure ordering. It follows the AT-READ-SN or
AT-READ-SN-ACQ rule (Dang, Figure 10.3).

**Target assumption.** The model relies on RC11's requirement that program order and
reads-from together are acyclic (Dang, Definition 2.14). On AArch64, rustc and LLVM
do not guarantee the resulting restriction on load buffering. Proofs involving
relaxed accesses on that target depend on this assumption.

**Views and permissions.** The proof relies on the view axioms and on the
[`Objective` implementations](src/thread_view.rs) and [auto trait](src/objective_auto.rs)
classifying types correctly. A raw permission to access a non-atomic cell depends on
the thread's view. A permission tied to a specific view through `ViewAt` can be shared
as proof state because a reader must establish that view before using the permission.

For a state machine, [`objective_tokens!`](src/objective.rs) asks the Rust compiler to
check both the state and the instance before marking the named tokens as objective.
The [audit list](../scripts/verus/objective-audit.txt) records the classifications
that reviewers have approved. It matches direct exclusions by qualified type name.
Verus builds also compile a Rust trait check for each inherited exclusion.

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
