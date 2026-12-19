# Proofs: euhedral-weak-memory

The crate holds specifications: Verus checks code against them but not the specifications themselves.

## Proved

- `NamespacedCell` (`invariant.rs`) is a cell whose value keeps a predicate, kept in a local invariant at a namespace
  its creator picks. `replace` opens only that namespace and does not unwind, so a caller with an invariant of its own
  open in another namespace can call it. It is built from vstd's `PCell` and `LocalInvariant` with no trusted step.

## Trusted

- The atomics' specifications (`atomic_weak.rs`): what each operation and ordering gives a thread's view. A `SeqCst`
  access is specified as the matching release/acquire ordering, so it proves only what that ordering proves. They follow
  the RC11 memory model, which forbids load buffering; rustc and LLVM do not promise that on AArch64, so every
  `Ordering::Relaxed` in verified code is counted as trusted.
- The views and their axioms (`thread_view.rs`).
- Which types are objective, that is, do not depend on one thread's view: the impls in `thread_view.rs` and
  `objective_auto.rs`, each classified in the workspace's objective audit list. A value can enter an `ObjectiveInvariant` only if its
  type is objective, so the compiler rejects a type that holds a permission or a view. Other crates get `Objective` only
  from `objective_tokens!`, which checks first that the machine's state holds no permission or view.

## How the trust is checked

The workspace's trust checks (the source scan with the axioms of proven code, the VIR inventory and the objective
audit) are described in `docs/verus/trust-checks.md`; they hold the lists of this crate's trusted items too.

## Checked by the probes

The cases in `probes/cases/` must verify or fail as their first line says (`python3 scripts/verus/probes.py`, with
`--no-cheating`, except for a case that defines a machine and expects to verify: Verus refuses the external bodies and
assumptions the macro emits under the flag, so the script checks that case's VIR instead, against the trusted items
pinned for it in `probes/cases/machine-vir-trusted.toml`, and refuses a case that verifies and names `Objective`):

- `atomic_weak/`: an acquire load has seen the view of the message it read and a relaxed one has not; a compare-exchange
  maps its failure ordering on its own; a stale read is not the latest; the "an RMW reads the newest write" lemma needs
  every write to be an RMW; ordinary use, `SeqCst` included, does not prove `false`.
- `invariant/`: a thread's view and a non-atomic permission cannot enter an `ObjectiveInvariant`; its vstd invariant is
  private and opens only through `inner()`.
- `state_machine/`: `objective_tokens!` accepts a machine that stores plain values or view-wrapped permissions and
  refuses one that stores a permission.
- `trust/`: vstd's own `AtomicInvariant` takes any value; only the trust scan keeps it out of code outside this crate.
