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
and of the callback they take. The monotone fired-flag history establishes
that reading false identifies the initialization write. A swapping fire
that reads false is the unique first publication and writes at the next
timestamp. These rules are checked against the native Boolean swap and load.

For a failed firing claim, the full-fence implication requires its actual
claim source to be older than the unlock on the rechecking thread. Under
those premises the recheck sees the first fire or a later modification. At
a free cut whose latest claim write is that unlock, an SC failure after
its fence cannot read any earlier claim. The no-missed-wakeup argument
still needs a client proof that relates the last holder and its retry to
this cut, including the case of a firing thread that acquired an empty
slot before registration. The Rust call's transfer and invocation of a
boxed callback remain part of the reviewed boundary.
