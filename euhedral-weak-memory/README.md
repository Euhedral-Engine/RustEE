# euhedral-weak-memory

Specifications that let [Verus](https://github.com/verus-lang/verus) prove code that keeps its release/acquire and
relaxed atomic orderings. In a normal build the crate compiles to the standard library's atomics with the caller's
ordering and nothing else: every proof object is erased.

It adds to the `vstd` crate and does not replace it:

- `thread_view`, `atomic_weak`: a thread's view of memory and the `PAtomicWeak*` atomics, which take and give views.
  The ordinary `SeqCst` access rules use the matching release/acquire ordering.
  The full-fence proof API also checks Boolean publication and retry protocols
  that use actual SC accesses and fences.
- [Standard Boolean atomics](PROOFS.md#standard-boolean-atomics) support fresh initialization,
  acquire loads and release stores through `atomic_weak::std_bool`. Each access needs the
  matching location history in the proof build.
- `invariant`: `ObjectiveInvariant`, an atomic invariant that only values that do not depend on one thread's view can
  enter, opened with vstd's `open_atomic_invariant!` on its `inner()`.
- `objective`: `objective_tokens!` marks the tokens of a tokenized state machine as such values, after checking that
  the machine's state holds no permission or view.

[PROOFS.md](PROOFS.md) says what the crate trusts, how the trust is checked and what its probes show.

## Thread safety

The crate has no state of its own. `PAtomicWeak*` are as thread safe as the standard library atomics they wrap.

## Licenses

The crate is Apache-2.0 and MIT: `thread_view.rs`, `atomic_weak.rs` and `objective_auto.rs` derive from Verus's MIT
sources (see `LICENSE-MIT` and each file's header).
