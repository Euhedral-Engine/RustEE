# CompletionHook

A registration owns its callback until it installs it in the slot, runs it
after firing, or returns it untouched. The slot is accessed under a
[claim](claim-cell.md). Taking the stored callback empties the slot before the
callback is invoked.

The firing thread invokes a stored callback when it claims the slot.
A registration that holds the slot during a concurrent fire can invoke the
stored callback while rechecking after release. The registration can be
refusing its own callback at that point. The deterministic race test holds
that registration's claim while a different thread calls `fire`.

The verified slot operations preserve the identity of the refused callback
and of the callback they take. Invocation consumes that callback once, after
the guard releases the slot. The monotone fired-flag history establishes
that reading false identifies the initialization write. A swapping fire
that reads false is the unique first publication and writes at the next
timestamp. These rules are checked against the native Boolean swap and load.

For a failed firing claim, the full-fence implication requires its actual
claim source to be older than the unlock on the rechecking thread. Under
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
