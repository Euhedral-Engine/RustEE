# How the trust is checked

Each Rust file of a crate with Verus code says on its first line what it is:

- `// verus: proven`: Verus verifies the whole file.
- `// verus: trusted`: the file is checked by hand; anything may be in it. Every opt-out (an unchecked body, an axiom,
  an external specification, glue Verus does not verify) lives in a trusted file.
- no label: the file is plain and holds no Verus code.

The workspace test `verus_trust` (`euhedral-hashing/tests/verus_trust.rs`, run by
`cargo test -p euhedral-hashing --test verus_trust`) checks every workspace file against its label. Each failure names
its rule. The check reads tokens and lines: it accepts a small allowed set and refuses the rest. It guards against
honest mistakes and proof shortcuts; hiding something on purpose is review's to catch.

| Label | What the check requires |
| --- | --- |
| proven | The only `#[verifier::...]` attributes are ones that switch nothing off (`rlimit`, `opaque`, `type_invariant`, `spinoff_prover`, `loop_isolation`, `accept_recursive_types`, `reject_recursive_types`); no `axiom` or `external...` attribute (rule "unchecked code"); no `assume` or `admit` (rule "assumption"); the only build switch is a positive `#[cfg(verus_keep_ghost)]`, so nothing is compiled by the plain build alone, and the only `cfg_attr` is `cfg_attr(not(doc), allow(...))`, a lint setting (rule "build switch"); no `#[path]` or `include!` (rule "other source"); the test-only module at the end of a file may use the paired `#[cfg(test)]` and `#[path]` to mount its corresponding test from `tests/unit/`; what only Verus compiles (a file in a `verus/` folder, or an item under the switch) is `spec` or `proof` code or inside `tokenized_state_machine!`, and a module under the switch is declared `mod name;`, never inline (rule "Verus-only code"); outside `euhedral-weak-memory/src/`, each `vstd` path is one on an exact list, written whole with no brace group or glob but `vstd::prelude::*`, and neither `struct_with_invariants` nor `atomic_with_ghost` is used, so vstd's raw invariants and sequentially consistent atomics stay out (rule "vstd name"). |
| trusted | Nothing inside; the file's SHA-256 is in its crate's list, so any edit shows in the list's diff. |
| plain | No `verus!`, no `verifier::` attribute, no `verus_keep_ghost`, no Verus crate (`vstd` and the like). |
| any | The label is the exact first line; a misspelled label, or the marker on another line, is refused (rule "label"). |

The two parking methods in `euhedral-data-structures/src/sync/waiters/wait.rs` may use
`#[verifier::exec_allows_no_decreases_clause]`. A caller can wait for a condition that never becomes
true, and the OS can wake it spuriously. Their loop isolation setting lets each exit carry
its checked observation to the return contract. Verus checks the loop bodies, invariants, and
return contracts. The token check accepts this attribute combination only on those methods
and only under `verus_keep_ghost`.

The token check permits `#[verifier::prophetic]` on the listed collection and
queue specifications and on the exact `Owned::write_transition` declaration.
The marker lets these specifications refer to the value at the end of a borrow
or to a callback or iterator observation. Verus still checks their bodies.

The public `Waiters::wake_all` entry acquires and consumes one list lease. The
source check rejects a second acquisition or wake in that wrapper. Verus proves
the acquired snapshot is drained and one unpark obligation is consumed per entry.
The native guard drops before the notifications through Rust destructor dispatch.

A crate with labelled files depends (in `[dependencies]`) only on path crates with labelled files or on Verus's own
crates, each non-path one at an exact `=` version (rules "crate dependency", "loose version"); the workspace root has no
`[patch]` or `[replace]` for any of them (rule "patch").

The PlainQueue callback boundary also checks the executable shape of its two
[invocation helpers](../../euhedral-data-structures/src/queues/plain_queue/callbacks/invocation.rs).
Verus verifies their callback preconditions, results, and trace updates.
The source rule requires exactly one executable invocation per recorded
transition, since the verifier's callback contract does not count calls.
The source check also pins the entire callback owner, including
construction and receipt finalization. This covers the executable
guarantee that the original closures stay attached to their tracked
history through finalization. Verus still verifies the owner. Review
changes to the owner and its SHA-256 pin together.
[Callback owner](../../euhedral-data-structures/src/queues/plain_queue/callbacks.rs).

**The lists.** Each crate with labelled files has a `verus-files.toml` beside its `Cargo.toml`: its proven files, and
its trusted files with the SHA-256 of each. The same test writes them: run normally it fails when a committed list
differs from what the labels give; run with `VERUS_FILES_UPDATE=1` it rewrites them:

```sh
VERUS_FILES_UPDATE=1 cargo test -p euhedral-hashing --test verus_trust
```

A changed list is reviewed with the change that caused it.

**What Verus confirms.** The CI `verus` job verifies with `--release` and `--log vir`, and `scripts/verus/vir_trust.py`
reads each crate's log: every function of a proven file was verified, none has an unchecked body, an assumption or an
external specification, and none was compiled without being verified. It accepts what Verus's own macros write in a
proven file: the stub `#[verus_spec]` writes beside each verified function, the token methods
`tokenized_state_machine!` writes in the machine's module, and the `const _` of `objective_tokens!`. A crate whose
manifest sets `[package.metadata.verus] verify = true` with no log fails. Only the release build is proven; what a
debug build adds under `cfg(debug_assertions)` is out of scope.

`scripts/verus/check_verified.py` checks the output of the verify step itself: it fails unless Verus printed a
`verification results` line with a nonzero count and no errors for vstd and each crate. The checker also rejects
diagnostics about automatic quantifier trigger selection. A run that only compiles the crates exits 0 and verifies
nothing, so the exit status alone proves nothing. On the Gitea runner's image this
happened: the image's `rustup` is a `sh` script, and `sh` drops the environment variables with a hyphen in their name,
which are how `cargo verus` tells `rust_verify` to verify a crate. The Gitea job puts the image's own rustup binary
first on `PATH`.

`scripts/verus/objective_audit.py` checks that every vstd and workspace type that can hold a permission or a view is
classified in `scripts/verus/objective-audit.txt`, and that no crate but `euhedral-weak-memory` writes an `Objective`
impl by hand. The labels do not say which types are objective; the compiler's `Objective` bound is the guard.

A trusted file may hold anything (a relaxed ordering, a view made from nothing, a raw `AtomicInvariant`): it is
reviewed as a whole, and its hash marks each change for review. A proven file outside `euhedral-weak-memory/src/`
names no raw `AtomicInvariant` and no sequentially consistent vstd atomic (rule "vstd name").
