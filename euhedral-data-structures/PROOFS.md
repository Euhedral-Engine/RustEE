# Proofs: euhedral-data-structures

The closable count (`ClosableCount` and `Leaving`) is checked with [Verus](https://github.com/verus-lang/verus) on the
orderings the code uses, not on sequentially consistent atomics. The weak-memory layer it is written in, and what that
layer trusts, is in [`euhedral-weak-memory/PROOFS.md`](../euhedral-weak-memory/PROOFS.md).

The properties below do not depend on the strength of the orderings: they verify with every ordering relaxed, because
the count carries no data. The orderings matter to callers that hang data on the count, which is outside the proof. The
layer does tell the orderings apart (its probes accept an acquire load that reads a message view and reject a relaxed
one), so a proof that needed them would fail without them.

## Proven

For a verified caller, which calls the methods that take and return proofs (`new_proved`, `enter_proved`,
`leave_proved`, `close_proved`, `close_if_empty_proved` with a right from `close_if_empty_right`, `is_closed_proved`,
`count_proved`, `Leaving::add_proved` and the rest named `*_proved`, public where Verus builds the crate), for every
thread interleaving:

- Once closed it stays closed. A caller that holds proof of the close reads `true` from `is_closed` and `false` from
  `enter`.
- An `enter` that returns `false` still counts until its `leave`; `enter` returns `true` exactly when the count it
  joined was open.
- `count` returns the number of entries the count held at one point in its history, which is below 2^63, so it is never
  negative and does not include entries that had left by that point.
- `close_if_empty` returns `true` exactly when this call closed the count, which it does only from open and empty; a
  `false` means this call closed nothing. It never closes while the caller holds an entry or a proof of the close.
- `leave` takes off exactly the entries its caller shows the tokens of, and only an `enter` makes those tokens, so
  leaving more than entered is impossible. The plain `leave` and `Leaving::add` require `false` of verified code in any
  crate, so no verified caller can reach them to leave entries it has no tokens for.
- A count's invariants are in the namespaces it is built with (`new_proved` takes three distinct ones; `new()` uses 0,
  1 and 2), so a caller that opens invariants of its own builds its count in other namespaces and calls it from inside
  them.
- The tokens a verified caller holds (entries, proofs of the close, states, receipts and rights to close if empty) are
  objective, so they can be kept in an `ObjectiveInvariant`.

The public methods are verified too: each calls its proved method and opens only the invariants that method opens, so
`close_if_empty` cannot close a count that has entries in.

## Trusted, not proven

- The results of the public methods: `enter` and `close_if_empty` return a `bool`, `is_closed` a `bool` and `count` a
  `u64` below 2^63 that no proof ties to the state the call read, as they return no token to name it. A verified caller
  uses the proved methods instead. `enter` returning the opposite of what it saw, or `close_if_empty` returning the
  opposite of what it did, still verifies; the tests `entries_count_in_and_out`, `close_if_empty_closes_only_at_zero`
  and `a_refused_entry_is_not_undone_and_the_count_stays_closed` in `tests/closable_count.rs` cover them.
- The caller's rules for the plain `leave` and `Leaving::add`: it leaves at most what it entered (debug builds check
  it), and adds to a guard only entries it entered, once each.
- Fewer than 2^63 entries are in at once.
- A proved method's specification does not rule out an extra entry made inside it: the tokens of an entry can be
  dropped unseen. The code has no such entry. Likewise `close_if_empty` may issue a right to close that it drops
  unused; an unused right changes no state, so no test can see it.
- The guard's methods name no invariants they open: the vstd cell that holds its entries declares none.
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

The probes in `probes/cases/` are verified callers in another crate, run with `--no-cheating`: the must-pass ones use
the proved methods, and the must-fail ones try to forge entry tokens, leave without entering or give the count two
equal namespaces.
