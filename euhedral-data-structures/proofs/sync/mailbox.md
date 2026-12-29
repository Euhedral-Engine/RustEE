# Mailbox

The latest atomic write owns the slot. A publication installs a boxed value,
and a successful take installs null. Each swap removes the exact immediately
preceding slot contents. The exclusive box permission carries the value and
its pointer's provenance. Each new write has its own timestamp
even when two zero-sized boxes have equal pointers. The writer drops the
displaced value, the consumer receives the value it takes, and exclusive
teardown consumes the last slot permission before dropping its value.

A replacement publishes the new box with release ordering and acquires the
box it removes. Taking first reads with Acquire and can return immediately on
an empty observation. The AcqRel swap transfers ownership. Each operation's
ticket records its actual empty read or swap predecessor. Teardown detaches
the original slot authority before reading the pointer, and disposal retains
the occurrence's value witness.

All public [`Mailbox`](../../src/sync/mailbox/operations.rs) operational methods
(`new`, `default`, `replace`, `replace_seq_cst`, `take`, `is_empty_seq_cst`) are
verified directly in `proven` code with ghost/tracked receipt contracts, and
their public proof types are re-exported from [`sync`](../../src/sync/mod.rs)
under `#[cfg(verus_keep_ghost)]`.

Both constructors issue proof-only access to the initial empty slot. The
[ordered caller](../../tests/unit/sync/mailbox/publication.rs) keeps that
access across two replacements and two takes. Each swap advances the caller's
cursor to the exact write. Carrying the observation from one operation to the
next rules out a stale empty read. The second replacement disposes of the
first value. The first take returns the second value and the next take reads
empty without a swap.

A caller can give up the cursor to share the mailbox. In this mode a take
that carries a publication's view can observe a later write. If it misses the
publication, the history identifies the first intervening swap and proves
that the swap removed that very publication. An unordered empty observation
alone makes no such promise.

The [stop protocol checks](../../src/sync/mailbox/protocol.rs) are standing theorems
stated directly over public `&Mailbox<T>`, `&ClaimCell<S>`, and `ClaimGuard<'_, S>`:
running code does not call them, so the caller supplies every condition. `release_and_recheck`
requires a well-formed shared mailbox and slot, an active guard on that slot whose custody matches, and the
slot's `valid` and `valid_release` conditions for the guard's payload. `check_stop_release`
requires the same, and also the stop publication with its event, the failed-claim witness, and
their order: the publication and the failed claim lie in one execution, which is the full-fence
execution, and the publication is sequenced before the failed claim.

The stopping publication and the consumer's recheck use the native SeqCst
pointer operations. If the stopping publisher failed its claim, an ordered
recheck after the final claim release must read at or after that publication.
At a free cut whose last claim write is the release being checked, the retry
cannot fail. The sampled claim history certifies that cut and names the actual
unlock. An intervening claimant participates through its own release
and recheck. If the stop publication has no
superseding publication before the recheck, a completed handoff means a take
removed the stop value. The checked publisher also covers a successful claim
by carrying its publication view into its own take. This proof concerns the
mailbox and claim protocol. The handoff result requires a correctly ordered lifecycle and normal return
from the participating operations.

The trusted boundaries implement Box allocation and reconstitution, native
pointer operations, and exclusive access through the mailbox destructor's
mutable reference. A disposal receipt is issued after the native destructor
returns. The slot invariant is closed before disposal, so the value's destructor
can open invariants of its own or unwind. Relaxed debug inspection reads the pointer and leaves
ownership in the slot.
