# CompletionHook

A registration owns its callback until it installs it in the slot, runs it
after firing, or returns it untouched. The slot is accessed under a
[claim](claim-cell.md). Taking the stored callback empties the slot before the
callback is invoked.

The firing thread invokes a stored callback when it claims the slot.
Any overlapping registration that wins its retry can invoke the stored
callback, including a registration that is refusing its own callback.
The firing call can return before that invocation. The deterministic race test holds
that registration's claim while a different thread calls `fire`.

The native registration paths pass the acquired view through the slot
access and release. The verified slot operations preserve the identity of
the refused callback and of the callback they take. Invocation consumes
the taken callback once after release. A callback panic propagates on the
invoking thread. The refusal and delivery contracts describe normal returns. The monotone fired-flag history establishes
that reading false identifies the initialization write. A swapping fire
that reads false is the unique first publication and writes at the next
timestamp. These rules are checked against the native Boolean swap and load.

A failed claim supplies a persistent witness to the true write it read.
Opening that claim's invariant at a later cut recovers membership of the
write in the same history. For a failed firing claim, the full-fence
implication requires that source to be older than the unlock on the
rechecking thread. Under
those premises the recheck sees the first fire or a later modification. At
a free cut whose latest claim write is that unlock, an SC failure after
its fence cannot read any earlier claim. A successful retry instead adds
a claim timestamp later than the unlock. Either outcome excludes a final
registration unlock at that cut if the registration's recheck saw the fire.

A successful fire releases the slot with a message that contains its
publication view, even when the slot was empty. The release gives a
persistent witness to that exact message. A later claim from the same
slot includes the message when its claim timestamp follows the release.
The registering thread retains that view through its unlock, fence and
recheck, so the recheck observes the publication or a later write. At a
free cut that still ends at the actual registration unlock, the firing
release has to precede the registration claim. The unlock token identifies
the acquired message and proves there were no writes between the claim
and unlock. The retry outcome then rules out that free cut.

The native fire and registration recheck paths record the local order
edges on their actual atomics. Each operation keeps a pending token through
its atomic steps and until any callback that it takes has returned. The
operation ledger retains pending rechecks, retries, fire claims, and
invocations. A normal return consumes the token. Each submission also
gets its own permit, which follows the actual callback into and out of
the slot. A submission stays in the submitting operation's hand, the
slot, or the taking operation's hand until invocation or refusal resolves
it. The slot token moves with the guard and records the same identity as
the payload when the slot is released.
Two equal callback values still represent separate submissions.

The operation journal retains normally completed firing and rechecking
receipts. Its key binds the fired allocation and the slot's allocation and
claim instance. The terminal observation samples the journal and slot
invariants together. A one-shot site token ties each native registration
release to its normally completed receipt. A firing call that returns
true carries a persistent receipt for its completed journal entry. The
terminal observation uses it to recover that call's publication and
claim trace. If the observed slot is free and no operations are pending,
the slot is empty and every submission has resolved. The proof excludes a
final registration release using its recorded recheck and uses tracked
ownership to rule out a remaining callback elsewhere.

## What a caller can derive

These are the statements of the verified generic protocol (`Hook::register`,
`Hook::fire`, `sample_terminal`). Each is an `ensures` that a mutation of the
body breaks.

- A refusal has a reason. A refused registration returns its callback
  unchanged together with evidence of one of two things: the slot held another
  callback (its permit is the occupant), or the registration's claim failed and
  a recheck then read the unfired initial value. A registration that sees the
  hook fired is never refused; it runs the callback.
- "Already fired" is a fact. A registration or recheck that reports fired
  carries a persistent claim to the one first publication. All claims of one
  hook agree on the same operation id, and only a call that swapped false
  to true holds the first-fire receipt.
- An invocation is exported, and it needs a real call. The step that records an
  invocation requires the postcondition of the runner call on that callback, so
  a path that skips the runner cannot record one. Each run returns an `Invoked`
  token for the operation that owned the callback, and the machine's `invoked`
  holds an id exactly when its outcome is recorded as run. A call that is not
  the first fire returns no callback and no invoked token.
- The terminal cut is tied to the machine. Every operation id below
  `issued` is exactly one of `active` and `completed`. The decision and
  first-fire receipts a caller presents belong to completed operations. When
  `active` is empty, the unresolved callbacks are exactly the one the slot
  holds, or none.
- Hence a caller that holds one accepted registration and one true fire, and
  samples the terminal cut with no operation active and the slot observed,
  derives that the accepted callback's recorded outcome is "ran". The caller
  must supply "no operation active" itself: the cut ties `active` and
  `completed` to the operations started, but a caller holding only its own two
  receipts cannot show that no other operation is running. This hypothesis is
  open.

## What is not derived

- The public `CompletionHook::register` and `fire` hand out no receipts. Their
  callback type is `Box<dyn FnOnce() + Send>`, which Verus cannot see (a dyn
  with two traits), so no verified function can wrap them without a trusted
  body. A proven caller reaches the guarantees through the generic `Hook`
  with a runner it can prove, not through the public type. The native public
  functions are the reviewed boundary: they pass `|callback| callback()` and
  drop the receipts.
- A call that reports "already fired" is shown to have read a later write than
  the first publication, and one that does not is shown to have written the
  first. The proof does not say which operation was first, beyond the
  first-fire claim every such call carries.
- The Rust guard lifetime and the boxed dispatch are part of the reviewed
  boundary. The checked client `check_delivery` is dead code that only
  exercises the shapes of the generic functions.
