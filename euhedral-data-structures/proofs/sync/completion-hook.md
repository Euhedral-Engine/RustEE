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

If the fire acquired an empty slot earlier, the release/acquire claim chain
carries its publication view forward. The recheck then reads at or after
the publication if its registration claim read from that unlock or a
later free write and its view contains the acquired message.

The native fire and registration recheck paths record the local order
edges on their actual atomics. Applying the final-cut implications to a
whole execution still needs the identification of the final holder and of
the matching modification history. The Rust guard lifetime and boxed
callback dispatch are part of the reviewed boundary.
