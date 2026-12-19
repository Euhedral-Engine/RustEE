# euhedral-weak-memory

Specifications that let [Verus](https://github.com/verus-lang/verus) prove code that keeps its release/acquire and
relaxed atomic orderings. The proofs in `euhedral-data-structures` are written in this vocabulary. In a normal build
the crate compiles to the standard library's atomics with the caller's ordering and nothing else: every proof
object is erased.

It adds to the `vstd` crate and does not replace it:

- `thread_view`, `atomic_weak`: a thread's view of memory and the `PAtomicWeak*` atomics, which take and give views.
  A `SeqCst` access is specified as the matching release/acquire ordering, so it proves only what that ordering
  proves.
- `invariant`: `ObjectiveInvariant`, an atomic invariant that only values that do not depend on one thread's view can
  enter, opened with vstd's `open_atomic_invariant!` on its `inner()`.
- `objective`: `objective_tokens!` marks the tokens of a tokenized state machine as such values, after checking that
  the machine's state holds no permission or view.

A value can enter an `ObjectiveInvariant` only if it implements the `Objective` auto trait, so the compiler rejects a
type that holds a permission or a view. The listing in `objective-audit.txt` (made by `scripts/verus/objective_audit.py`) is a
review aid, not the guard: it reads type declarations by pattern and cannot see types declared by a macro.

The specifications are trusted: Verus checks code against them but not the specifications themselves. The workspace
test `verus_trust` lists every other trusted item in `euhedral-weak-memory/tests/verus-trusted.toml`, and the probes in `probes/` hold cases that
Verus must accept or reject.

## Thread safety

The crate has no state of its own. `PAtomicWeak*` are as thread safe as the standard library atomics they wrap.

## Licenses

The crate is Apache-2.0 and MIT: `thread_view.rs`, `atomic_weak.rs` and `objective_auto.rs` derive from Verus's MIT
sources (see `LICENSE-MIT` and each file's header).
