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
  `objective_auto.rs`, each classified in `objective-audit.txt`. A value can enter an `ObjectiveInvariant` only if its
  type is objective, so the compiler rejects a type that holds a permission or a view. Other crates get `Objective` only
  from `objective_tokens!`, which checks first that the machine's state holds no permission or view.

## How the trust is checked

- `tests/verus-trusted.toml` lists every trusted item by source file and spelling, with its reason, and pins the hash of
  each file derived from Verus. The workspace test `verus_trust` (`cargo test -p euhedral-hashing --test verus_trust`)
  scans every source of the workspace and fails on a use not listed, on a count that differs and on a listed use that
  is gone, and on any use outside this crate of the names only it may use. It also counts every `verus_keep_ghost` and
  `feature = "verus"` cfg. Code only a plain build compiles is refused when it holds a `fn` (wherever its verified
  twin is), when it is a module of more than `type X = ();` aliases, a whole file, a statement or any item but a `use`,
  module, impl, trait or macro call, and in any `cfg_attr` or `cfg!` of Verus; each other such item is listed by its
  header in a `[[plain_only]]` table, with its reason.
- `tests/verus-vir-trusted.toml` lists the same trust by module, as Verus saw the code after macro expansion and name
  resolution. The CI `verus` job verifies each crate with `--log vir` and runs `scripts/verus/vir_trust.py` on the logs
  (of every crate the list names, every crate logged and every workspace crate whose manifest sets `verify = true`; one
  with no row fails), which counts every external body, external specification (of another crate's function too, under
  the crate that wrote it), `assume`, `Objective` impl, relaxed ordering and view made from nothing, per module and
  per item that holds it (`Objective` impls per module only: the VIR names them by number), and fails on any
  difference from the list or on a missing or empty log. A renamed import, a macro or an attribute-style function
  cannot hide a use from it. Items are keyed by their path below the module (`impl&%2::enter`), so a new impl ahead
  of others renumbers rows. What it cannot see, the text scan counts per file: a trusted spelling inside an external
  body (every token of a file is counted, a relaxed ordering only in a file Verus reads, which a file with an external
  body is), and the type of each `Objective` impl (an `[[objective_for]]` table per type, so swapping one type for
  another fails).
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
