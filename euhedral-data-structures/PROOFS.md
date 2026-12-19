# Proofs: euhedral-data-structures

The closable count (`ClosableCount` and `Leaving`) is checked with [Verus](https://github.com/verus-lang/verus) on the
orderings the code uses, not on sequentially consistent atomics. The weak-memory layer it is written in, and what that
layer trusts, is in [`euhedral-weak-memory/PROOFS.md`](../euhedral-weak-memory/PROOFS.md).

The properties below do not depend on the strength of the orderings: they verify with every ordering relaxed, because
the count carries no data. The orderings matter to callers that hang data on the count, which is outside the proof. The
layer does tell the orderings apart (its probes accept an acquire load that reads a message view and reject a relaxed
one), so a proof that needed them would fail without them.

## Proven

Each public method has one specification. A verified caller passes the ghost arguments named after `with` and takes
the ghost results with `proof_with!`; a plain caller calls the same method with no ghost arguments, which a plain
build does not have. The probe `probes/cases/atomics/closable_count/verified_caller_PASS.rs` shows each call. For
every thread interleaving:

1. Once closed it stays closed. A caller that holds proof of the close (from `close`, `close_if_empty`, `is_closed` or
   `count`) reads `true` from `is_closed` and `false` from `enter`.
2. `enter` returns `true` exactly when the count it joined was open, and an `enter` that returns `false` still counts
   until its `leave`. Each `enter` spends one right to enter from `enter_right()`, and a method cannot make one for
   itself (making one opens an invariant no count method may open).
3. `count` returns the number of entries the count held at one point in its history, which is below 2^63. That point
   is no older than any entry the caller holds and has seen: given those entry tokens, `count` returns at least their
   number. Given proof of a close the caller has seen (from `is_closed`, say), that point is closed too, so a drain
   that holds no entry and reads `is_closed()` and then `count() == 0` saw every entry gone after the close
   (`drain_after_close_PASS.rs`; without the proof the claim fails, `drain_without_close_FAIL.rs`).
4. `close_if_empty` returns `true` exactly when this call closed the count, which it does only from open and empty; a
   `false` means this call closed nothing, and it hands the caller's right to close if empty back. It never closes
   while the caller holds an entry or a proof of the close.
5. `leave`, `Leaving::add` and `Leaving::leave_now` take off exactly the entries whose tokens the caller hands over, and
   only an `enter` makes those tokens, so leaving more than entered is impossible.
6. A guard holds exactly what was added to it: `held` returns that number, `leave_now` takes all of it off once and
   leaves the guard empty, and `keep` hands the entries back to the caller and leaves the guard empty, so its drop
   takes nothing off.

Each method declares the invariants it may open and is `no_unwind`, except `ClosableCount::new`, whose trusted callees
(`PAtomicWeakI64::new` of the weak-memory layer and `CachePadded::new`) do not claim it. A caller can call them while
it holds an invariant of its own open, in another namespace (probes `nested_in_own_invariant_PASS.rs` and
`nested_same_namespace_FAIL.rs`). A count's invariants are in the namespaces it is built with (three distinct ghost
arguments of `new`), and a guard's in the one `Leaving::new` takes. The count's methods open only its count namespace
(and `close` also its authority namespace); `enter_right` and `close_if_empty_right` open only its issuer namespace; a
guard's methods open only its own (and `leave_now` also the count's), through the verified `NamespacedCell` of
`euhedral-weak-memory`.

The tokens a verified caller keeps (rights to enter, proofs of the close, states, receipts and rights to close if
empty) are objective, so they can be kept in an `ObjectiveInvariant`.

## Trusted, not proven

- The body Verus checks is the body a build runs. Verus checks each public method under the name
  `__VERUS_VERIFIED_<name>` and compiles it, without its ghost code, under the plain name; this rests on Verus's
  `verus_spec` attribute. In Verus builds a stub under the plain name, marked `external_body`, stands in for unverified
  callers (`scripts/verus/vir_trust.py` accepts it in a proven file only beside its verified twin); no build runs it.
  That a plain build compiles the same code is checked, not trusted: a proven file has no code only the plain build
  compiles (see the trust checks below).
- `euhedral-hashing` is a trusted crate: a pure function with no concurrency and no dependencies, whose proof would
  check only its arithmetic. Verus refuses a call to it from verified code unless a trusted file gives it a
  specification.
- `Leaving`'s `drop` calls the verified `leave_now`, and the compiler runs it once, also when the holder unwinds. Verus
  does not check it: it accepts only a `Drop` that opens no invariant ("a `Drop` implementation must be marked
  `opens_invariants none`"), and leaving opens the count's. `leave_now` is `no_unwind`, so the drop cannot unwind.
- Verus refuses a `no_unwind` function of this crate that drops a `Leaving` ("this may drop a `Leaving`, whose `Drop`
  impl is not verified, in a `no_unwind` function"), but accepts one in another crate. The probe
  `drop_in_no_unwind_PASS.rs` pins that gap, so a Verus that closes it fails the probe.
- `check_left` (`external_body`): the debug check that a plain caller left no more than it entered. Its specification
  requires what the proof already shows, so in verified code it never fires.
- The caller's rules for plain callers, which pass no tokens: `leave` takes off at most what it entered (debug builds
  check it), and a guard is given only entries its holder entered, once each.
- Axiom `axiom_fewer_than_max_entries`: fewer than 2^63 entries are in the count at once. It is a time bound, not
  provable: with `keep` an entry holds no memory, and 2^63 enters take centuries.
- `padded_get` (`external_body`): `CachePadded` hands back the value it wraps.
- The code `tokenized_state_machine!` writes for the count's state machine, which Verus trusts by design.
- `Leaving` is `Send` and not `Sync` in every build: it rests on vstd's invariant type, which is not `Sync`
  (Verus accepts neither `Cell` nor vstd's marker as a field type without a trusted type specification). A compile
  check in `tests/closable_count.rs` pins it.
- Entry tokens (`CountMachine::entries_multiset`) are not objective: they are a vstd type, and only vstd or this
  crate's own types can be given the marker. A caller keeps them outside an `ObjectiveInvariant`, or in a guard.

The trusted items above live in trusted files: `src/atomics/closable_count/trusted.rs` (the axiom, `padded_get`,
`check_left` and the `drop`), `src/atomics/verus/padding.rs` (the specifications of `CachePadded`), and
`src/atomics/mod.rs` and `src/lib.rs`, which mount the Verus-only modules. The proven files are
`src/atomics/closable_count.rs` and `src/atomics/verus/`. [`verus-files.toml`](verus-files.toml) lists both, with
each trusted file's SHA-256; after a reviewed change to a trusted file or a label, rewrite it with
`VERUS_FILES_UPDATE=1 cargo test -p euhedral-hashing --test verus_trust`. What each label requires is in
[`docs/verus/trust-checks.md`](../docs/verus/trust-checks.md).

## Kept as tests, not proven

Nothing. The tests in `tests/closable_count.rs` still run each promise on the plain build, also with unwinding guards
(`a_guard_leaves_when_it_unwinds`).

## Checking the proofs

Install the Verus release named in `scripts/ci/verus-version` and run the following. The proofs cover the release
build: Verus checks the code as it compiles there, and code only a debug build compiles (under
`cfg(debug_assertions)`, such as the `debug_assert!` in `leave`) is not checked.

```sh
cargo verus verify --locked --release -p euhedral-weak-memory -p euhedral-data-structures --features verus
python3 scripts/verus/probes.py
```

The probes in `probes/cases/atomics/closable_count/` are verified callers in another crate, run with
`--no-cheating`: the must-pass ones call every public method, also from inside an invariant of their own, and the
must-fail ones try to forge entry tokens, leave without entering, give the count two equal namespaces, open the
count's namespace around a call, read the count without a view, overclaim from `count`, claim a drain without a
close, leave through a kept guard,
or prove false from it.
