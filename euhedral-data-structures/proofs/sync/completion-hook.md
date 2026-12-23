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

The target: a callback that a registration accepts runs exactly once, after
the first fire, on whichever call finds it, and a refused callback comes back
unrun. These are the statements of the verified generic protocol
(`Hook::register`, `Hook::fire`, `sample_terminal`); each is an `ensures` that
a mutation of the body breaks. The caller that derives the target is
`check_delivery`, which calls `register` and `fire` twice, returns the
decision, the `Invoked` tokens and the first-fire receipt, and states its
`ensures` over them and over the terminal cut. A "proven caller" can only be
inside this module: `Hook` is `pub(super)`, and the public `CompletionHook`
hands out no receipts.

- A refusal has a reason. A refused registration returns its callback
  unchanged together with evidence of one of two things: the slot held another
  callback (its permit is the occupant), or the registration's claim failed and
  a recheck, sequenced after that claim, read the unfired initial value. A
  registration that sees the hook fired is never refused; it runs the callback.
- An accepted registration is accounted for. It either ran its own callback
  (the id and value it offered), or its own id was placed in the slot.
- "Already fired" is a fact. A registration or recheck that reports fired
  carries a persistent claim to the one first publication. A `fire` that
  reports an earlier fire returns that fire's claim and its own write: the
  sequentially consistent swap on the hook's publication location, at a
  timestamp after the first publication's. A first-fire receipt is unique: two
  cannot exist for one hook.
- An invocation is exported, and the exported set must match the call. The
  step that records an invocation requires the postcondition of the runner
  call on the entry that was taken, the entry's own submission and the first
  fire's claim. That step alone does not prove the runner is the operation's
  own: it accepts any runner and any entry. What binds it is the per-operation
  set of ids the machine ran. Each recorded invocation adds the callback's id
  to that set, `finish` exports it as a persistent `Runs` token, and `register`
  and `fire` ensure that its value is exactly the set of ids they return in
  `called` (empty when `called` is none). A path that drops a taken callback,
  runs it with a different runner and reports none, or invents an entry, makes
  the exported set differ from `called` and fails the contract. A callback
  cannot leave the machine without being recorded, because `finish` requires
  no callback outstanding. The `Invoked` token is unique per callback: two for
  one callback cannot exist, so a callback runs at most once. A call that is
  not the first fire returns no callback and no invoked token. A registration
  that returns an invoked token also returns the first fire's claim. A dropped
  `Invoked` token fails the `invoked.is_some() == called.is_some()` clause.
- The terminal cut is tied to the machine. Every operation id below
  `issued` is exactly one of `active` and `completed`. The decision and
  first-fire receipts a caller presents belong to completed operations. When
  `active` is empty, the unresolved callbacks are exactly the one the slot
  holds, or none.
- Hence a caller that holds one accepted registration and one true fire, and
  samples the terminal cut with no operation active and the slot observed free,
  derives that the accepted callback's recorded outcome is "ran" (the machine
  records a run exactly when an `Invoked` token exists). Of the three calls
  it makes, at most one runs a given callback. If the registration is refused,
  none of the three calls runs its callback: the refusal and a run record
  opposite outcomes for one operation, and the machine rules out both. A run
  by the registration call comes with evidence that the hook had fired; a run
  by a fire call implies that call was the first fire. Two fires cannot both be
  first.

## Hypotheses the caller still supplies

- No operation is active at the cut. The cut ties `active` and `completed` to
  the operations started, but a caller holding only its own receipts cannot
  show that no other thread is inside `register` or `fire`.
- The terminal outcome is stated for the first fire's receipt. A caller whose
  fires were both not first has no receipt to present and derives nothing
  about the outcome from the cut.
- The slot is observed free (the cut holds its payload). A claim is held only
  inside an operation, so this follows from the first hypothesis in the
  running code, but the claim cell does not record which operation holds a
  claim, so the contract cannot derive it.

## What is not derived

- Trusted boundary in `completion_hook.rs` (`// verus: trusted`). Production
  code: `Hook::new(Ghost::assume_new())` builds the hook with an assumed ghost
  slot namespace. It is harmless because the ghost value is erased in native
  builds and the proof of `Hook::new` takes the namespace as a free
  parameter, so the assumed value is never relied on beyond its being some
  integer. Test-only code: the native test entry `register_claimed` and the
  test read `load_fired` assume a fresh `ViewSeen` token, because they have no
  caller view to pass on. The first-fire claim that `register_with_view` hands
  to `finish_registration` is the real one that `finish` returns, not an
  assumed value.

- The public `CompletionHook::register` and `fire` hand out no receipts. Their
  callback type is `Box<dyn FnOnce() + Send>`, which Verus cannot see (a dyn
  with two traits), so no verified function can wrap them without a trusted
  body. A proven caller reaches the guarantees through the generic `Hook`
  with a runner it can prove, not through the public type. The native public
  functions are the reviewed boundary: they pass `|callback| callback()` and
  drop the receipts.
- A call that reports "already fired" is shown to have made a later write (its own
  swap) than the first publication, and one that does not is shown to have written the
  first. The proof does not say which operation was first, beyond the
  first-fire claim every such call carries.
- The Rust guard lifetime and the boxed dispatch are part of the reviewed
  boundary. `check_delivery` is verified but never run: native code does not
  call it.
