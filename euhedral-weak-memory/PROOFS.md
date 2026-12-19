# Proofs: euhedral-weak-memory

The crate holds specifications: Verus checks code against them but not the specifications themselves. The proofs that
rest on them are in [`euhedral-data-structures/PROOFS.md`](../euhedral-data-structures/PROOFS.md).

## Trusted

- The atomics' specifications (`atomic_weak.rs`): what each operation and ordering gives a thread's view. A `SeqCst`
  access is specified as the matching release/acquire ordering, so it proves only what that ordering proves. They follow
  the RC11 memory model, which forbids load buffering; rustc and LLVM do not promise that on AArch64, so every
  `Ordering::Relaxed` in verified code is counted as trusted.
- The views and their axioms (`thread_view.rs`).
- Which types are objective, that is, do not depend on one thread's view: the impls in `thread_view.rs` and
  `objective_auto.rs`, each classified in `objective-audit.txt`. A value can enter an `ObjectiveInvariant` only if its
  type is objective, so the compiler rejects a type that holds a permission or a view. Other crates get `Objective` only
  from `objective_tokens!`, which checks first that the machine's state holds no permission or view.

## How the trust is checked

- `tests/verus-trusted.toml` lists every trusted item by source file and spelling, with its reason, and pins the hash of
  each file derived from Verus. The workspace test `verus_trust` (`cargo test -p euhedral-hashing --test verus_trust`)
  scans every source of the workspace and fails on a use not listed, on a count that differs and on a listed use that
  is gone, and on any use outside this crate of the names only it may use.
- `tests/verus-vir-trusted.toml` lists the same trust by module, as Verus saw the code after macro expansion and name
  resolution. The CI `verus` job verifies each crate with `--log vir` and runs `scripts/verus/vir_trust.py` on the logs,
  which counts every external body, external specification, `assume`, `Objective` impl, relaxed ordering and view made
  from nothing, and fails on any difference from the list or on a missing or empty log. A renamed import, a macro or an
  attribute-style function cannot hide a use from it. It cannot see the body of a function Verus does not check (an
  `assume` inside an external body), code Verus does not read at all, or which item of a module a use belongs to.
- `scripts/verus/objective_audit.py` checks that every vstd and workspace type that can hold a permission or a view is
  classified in `objective-audit.txt`, and that no crate but this one writes an `Objective` impl by hand, under any
  imported name. It reads type declarations by pattern, so it is a review aid: the compiler's `Objective` bound is the
  guard.
- The Cargo manifests may tell cargo-verus only `verify = true` (`verus_trust` checks it): its `trusted_crates`
  setting would build a crate without verifying it.

This file is not read by Verus. Verus has no file that states what a crate proves or trusts: cargo-verus (the release
pinned in `scripts/ci/verus-version`) reads only the `[package.metadata.verus]` and `[workspace.metadata.verus]` tables
of the Cargo manifests (its `cargo-verus/src/metadata.rs`), whose settings say which crates to verify and which to
trust unverified. What is trusted is what the checks above count.

## Checked by the probes

The cases in `probes/cases/` must verify or fail as their first line says (`python3 scripts/verus/probes.py`):

- `atomic_weak/`: an acquire load has seen the view of the message it read and a relaxed one has not; a compare-exchange
  maps its failure ordering on its own; a stale read is not the latest; the "an RMW reads the newest write" lemma needs
  every write to be an RMW; ordinary use, `SeqCst` included, does not prove `false`.
- `invariant/`: a thread's view and a non-atomic permission cannot enter an `ObjectiveInvariant`; its vstd invariant is
  private and opens only through `inner()`.
- `state_machine/`: `objective_tokens!` accepts a machine that stores plain values or view-wrapped permissions and
  refuses one that stores a permission.
- `atomics/closable_count/`: the closable count's specification does not prove `false` after a close, and a thread that
  has not seen the close cannot conclude it.
- `trust/`: vstd's own `AtomicInvariant` takes any value; only the trust scan keeps it out of code outside this crate.
