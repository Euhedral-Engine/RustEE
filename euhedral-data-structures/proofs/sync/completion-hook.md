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

The native API delegates to the same checked registration and firing
functions. Its callback dispatcher invokes the supplied box when given
ownership. A normal registration records the disposition of its exact
submission. A refusal consumes that permit and returns the original
callback. An acceptance can still be awaiting delivery. The checked
terminal caller connects its registration and first-fire receipts to the
simultaneous cut and recovers one normal invocation for that submission.
The Rust guard lifetime and boxed dispatch are part of the reviewed
boundary.
