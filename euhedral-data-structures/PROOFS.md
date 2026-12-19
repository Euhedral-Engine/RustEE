# Proofs: euhedral-data-structures

The closable count (`ClosableCount` and `Leaving`) is checked with [Verus](https://github.com/verus-lang/verus) on the
orderings the code uses, not on sequentially consistent atomics. The weak-memory layer it is written in, and what that
layer trusts, is in [`euhedral-weak-memory/PROOFS.md`](../euhedral-weak-memory/PROOFS.md).

The properties below do not depend on the strength of the orderings: they verify with every ordering relaxed, because
the count carries no data. The orderings matter to callers that hang data on the count, which is outside the proof. The
layer does tell the orderings apart (its probes accept an acquire load that reads a message view and reject a relaxed
one), so a proof that needed them would fail without them.

## Proven

The public methods of `ClosableCount` and `Leaving` carry their proved specifications: a verified caller passes the
ghost arguments a method names after `with` and takes its ghost results with `proof_with!` (the probe
`probes/cases/atomics/closable_count/verified_caller_PASS.rs` shows each call). The methods named `*_proved` are the
same code with every ghost argument spelled out (a known view, a witness to take or return), public where Verus builds
the crate. For every thread interleaving:

- Once closed it stays closed. A caller that holds proof of the close (from `close`, `close_if_empty`, `is_closed` or
  `count`) reads `true` from `is_closed_proved` and `false` from `enter_proved`; the public `enter` and `is_closed` take
  no such proof, so they state only what they saw.
- `enter` returns `true` exactly when the count it joined was open, and an `enter` that returns `false` still counts
  until its `leave`. Each `enter` spends one right to enter from `enter_right()`, and a method cannot make one for
  itself (making one opens an invariant no count method may open), so a method that entered twice for one call does
  not verify.
- `count` returns the number of entries the count held at one point in its history, which is below 2^63, so it is never
  negative and does not include entries that had left by that point.
- `close_if_empty` returns `true` exactly when this call closed the count, which it does only from open and empty; a
  `false` means this call closed nothing, and it hands the caller's right to close if empty back. It never closes while
  the caller holds an entry or a proof of the close, and it cannot take a second right for itself.
- `leave`, `Leaving::add` and `Leaving::leave_now` take off exactly the entries whose tokens the caller hands over, and
  only an `enter` makes those tokens, so leaving more than entered is impossible.
- Each method declares the invariants it may open, and the proved ones (and the public ones except `leave` and
  `Leaving::leave_now`) are `no_unwind`, so a caller can call them while it holds an invariant of its own open, in
  another namespace (probes `nested_in_own_invariant_PASS.rs` and `nested_same_namespace_FAIL.rs`). A count's
  invariants are in the namespaces it is built with (`new_proved` takes three distinct ones; `new()` uses 0, 1 and 2),
  and a guard's in the one `Leaving::new` takes, distinct from the count's. The count's methods open only
  `count_ns` (and `close` also `authority_ns`); `enter_right` and `close_if_empty_right` open only `issuer_ns`; a
  guard's methods open only `held_ns` (and `leave_now` also `count_ns`), through the verified `NamespacedCell` of
  `euhedral-weak-memory`. `leave` and `leave_now` are not `no_unwind`: the debug check that a plain caller left no more
  than it entered can panic.
- The tokens a verified caller holds (entries, rights to enter, proofs of the close, states, receipts and rights to
  close if empty) are objective, so they can be kept in an `ObjectiveInvariant`.

## Trusted, not proven

- The plain build compiles the bodies Verus verified, without their ghost code: `#[verus_spec]` hands a plain build its
  function unchanged. Where Verus builds the crate it also writes, for each public method with a `verus_spec`, a copy
  under the plain name marked `external_body` whose body is `requires(false); unimplemented!()`, for unverified code
  that names the method; the verified body is renamed `_VERUS_VERIFIED_<name>` (Verus's `attr_rewrite.rs`,
  `rewrite_unverified_func`). No verified caller can call such a copy, and no build runs it. They are the
  `external_body` rows of `atomics::closable_count` in `verus-vir-trusted.toml`.
- The caller's rules for plain callers, which pass no tokens: `leave` takes off at most what it entered (debug builds
  check it), and a guard is given only entries its holder entered, once each.
- Fewer than 2^63 entries are in at once.
- `CachePadded` hands back the value it wraps, and a dropped guard runs `drop` once.
- The code `tokenized_state_machine!` writes for the count's state machine, which Verus trusts by design.

Every trusted item is listed with its reason in `euhedral-weak-memory/tests/verus-trusted.toml` (by source file) and
`euhedral-weak-memory/tests/verus-vir-trusted.toml` (by module, as Verus checked the code).

## Kept as tests, not proven

- `count` includes every entry still in (`tests/closable_count.rs`: `entries_count_in_and_out`, and
  `close_keeps_the_entries_and_leaving_them_stays_closed`, which are single-threaded). A concurrent read of the count can
  be older than what the caller has seen, and the proof does not rule that out. Callers that drain with
  `is_closed() && count() == 0` rest on this part.
- A guard leaves exactly the entries it holds, once, also when its holder unwinds, and none after `keep`
  (`a_guard_leaves_what_it_holds_once_when_dropped`, `a_guard_leaves_when_it_unwinds`,
  `a_guard_leaves_early_once_and_a_kept_guard_leaves_nothing`). The proof checks only that what a guard hands back for
  its entries is what it returns; it does not tie that to the entries added.

## Checking the proofs

Install the Verus release named in `scripts/ci/verus-version` and run:

```sh
cargo verus verify --locked -p euhedral-weak-memory -p euhedral-data-structures --features verus
python3 scripts/verus/probes.py
```

The probes in `probes/cases/atomics/closable_count/` are verified callers in another crate, run with
`--no-cheating`: the must-pass ones call the public and proved methods, also from inside an invariant of their own, and
the must-fail ones try to forge entry tokens, leave without entering, give the count two equal namespaces, open the
count's namespace around a call, read the count without a view, or prove false from it.
