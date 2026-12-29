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
true carries a unique receipt for its completed journal entry. The
terminal observation uses it to recover that call's publication and
claim trace. If no operations are pending, the slot is free and empty, and
every submission has resolved. The proof excludes a final registration
release using its recorded recheck and uses tracked ownership to rule out a
remaining callback elsewhere.

## What the fire result proves

On a normal return from the generic `Hook::fire`, the caller gets the
sequentially consistent write from that call's swap on this hook. The
timestamp is relative to the initial false write on the same allocation.

- `true` means this call wrote at the initial timestamp plus one. Its
  unique first-fire receipt names this operation.
- `false` means this call wrote at a strictly later timestamp. It ran no
  callback and carries the first publisher's claim. That claim names a
  different operation, which may still be running.

The operation starts with one publication permit. The swap spends it to
record the event under that operation's id in the hook's ledger. The
returned publication token, the journal entry and the operation's `Runs`
all use that id. The journal records the same event the caller gets.
These guarantees need no terminal observation or other thread's receipt.

Every normal fire returns a tracked view that includes its publication.
A caller can start with no previous view. To prove what happens on a
repeat, the caller passes the returned view to the next generic fire on
the same hook. The swap must read at least the timestamp in that view
and write at the next timestamp after its read. Its write is therefore
strictly later than the previous call's write, so it returns false. No
other caller has to finish in between.

The [verified clients](../../tests/unit/sync/completion_hook/publication.rs)
construct an [unshared hook](../../src/sync/completion_hook/registration.rs).
The unshared token excludes every first publication until sharing or
`fire_first`. The latter consumes the token and proves that it won. The
repeat call carries the first publication view and proves that it lost.
The writes and operation ids differ, and the later claim names the first
publisher.

## Delivery with ordered access

A caller can retain a linear cursor at construction with `with_access`.
The cursor starts with the empty slot. The flag's unshared token excludes
a prior fire, and the cursor and its view require the slot claim to
succeed. The registration writes the accepted callback and returns the
updated cursor. If another callback is offered while the first is pending,
registration observes the occupant, preserves its value and id, and
returns the second value untouched. Neither registration invokes a runner.

The first fire and later shared calls use the same
[fire operation](../../src/sync/completion_hook/registration.rs).
The [swap](../../src/sync/completion_hook/fired.rs) that writes the
fired flag also exchanges the exclusive proof permission for shared
access. On that first call the cursor forces a successful claim. The
shared delivery path runs exactly the callback the cursor identified. The client checks acceptance, refusal,
the identity and unique run of the winner, and an empty repeat. This proof
needs no assumption about a later snapshot. Distinct submissions can
carry equal values.

With the firing view, `register_after` takes the same registration path
and runs the offered callback inline. A second client registers again
from inside that runner on the same hook and checks the nested invocation.
The view supplies the ordering needed for the first fired-flag load.

## Delivery with overlapping calls

A registration may leave its callback for a different call to run.
`Progress::deliver` requires the first fire's claim. The
`accepted_ran_once_refused_never` lemma uses the offered value, its
decision and offer receipts, the first fire's receipt, and a completed
operation's invocation record. These identify the hook and the callback
independently of the thread that ran it.

- For an accepted registration, a snapshot with no active operations
  identifies the one finished operation that ran its callback. The
  supplied invocation record names that operation exactly when it
  reports the offered value and submission id.
- For a refused registration, no completed operation can report running
  its callback. This result also holds with active operations.

A callback is named by the id of the registration that offered it. `called` in
the result of `register` and `fire` gives the id together with the value the
runner was called with, and the `Runs` of the call holds exactly that id.

- One operation per call. `register` and `fire` open a ghost right that is
  idle. Beginning an operation makes the right busy with that operation, and
  only finishing that operation makes it done. `register_call` and `fire_call`
  must return the right done with the operation that their `Runs` name, and an
  operation can finish only when it holds no callback. So a body that takes a
  callback and abandons the operation does not verify. A body could still open
  a second right on purpose and abandon an operation begun with that one. That
  operation stays active, so the premise that no operation is active never holds
  again on that hook, and the lemma then concludes nothing false.
- An id names one value. Beginning a registration hands out a fresh id and
  binds it, in the same transition, to the value offered. No other transition
  binds an id, and a binding never changes. The persistent `Offer` token states
  the binding. The slot's contract requires it of the callback stored there, so
  it travels with the callback to whichever call runs it, and two `Offer`
  tokens for one id name equal values.
- A refusal has a reason. A refused registration returns its callback
  unchanged together with evidence of one of two things: the slot held another
  callback (its permit is the occupant), or the registration's claim failed and
  a recheck, sequenced after that claim, read the unfired initial value. A
  registration that finds the slot occupied is refused even when its recheck
  then sees the hook fired. In that case it may run the callback it found.
- An accepted registration is accounted for. It either ran its own callback
  (the id and value it offered), or its own id was placed in the slot.
- A run is recorded where the runner is called. `Progress::deliver` calls the
  runner it was given on the entry it was given, and it is the only user of
  the private step that records a run. The step requires the postcondition of
  that call, the entry's own submission and the first fire's claim. It adds
  the callback's id to the set of ids the operation ran, and finishing the
  operation exports that set as the persistent `Runs` token. The submission is
  used up, so a callback runs at most once.
- The machine keeps every recorded run in the set of exactly one operation,
  active or finished. With no operation active, a callback whose outcome is
  "ran" is therefore in the `Runs` of a finished operation.
- Only an active operation holds the claim. Beginning an operation hands it one
  visit, a claim leaves the visit in the slot until the release returns it, and
  finishing the operation takes the visit back. The slot's mirror counts the
  visits, and the machine keeps that count equal to the number of active
  operations.
- The terminal cut is tied to the machine. Every operation id below `started`
  is in exactly one of `active` and `completed`. The decision and first-fire
  receipts a caller presents belong to completed operations. When `active` is
  empty, the slot is free and the unresolved callbacks are exactly the one it
  holds, or none. With the first fire's receipt there is none.

## Hypotheses the caller still supplies

The generic caller passes a well-formed hook, as returned by construction,
and a runner whose precondition holds for every callback. The publication
and delivery contracts cover normal returns. For the shared terminal delivery
guarantee the caller also needs the following evidence.

- No operation is active at the cut. The cut ties `active` and `completed` to
  the operations started, but a caller holding only its own receipts cannot
  show that no other thread is inside `register` or `fire`.
- A fire returned true, and the caller holds its receipt. A caller whose fires
  all returned false has no receipt to present and derives nothing about the
  accepted callback from the cut.

## Panic and native dispatch

The runner receives the extracted value after slot release. If it panics,
the exception propagates on that thread. The proof records a run only after
the runner returns. A panic therefore supplies neither a completion receipt
nor evidence that the operation left the active set. The delivery result
for normal returns cannot establish completion of a panicking callback.

- Trusted boundary in `completion_hook.rs` (`// verus: trusted`).
  `CompletionHook` holds only `protocol: registration::Hook<Callback>`
  and forwards `new`, `register`, `fire`, and `Default::default` directly to
  `registration::Hook`. `Hook::new(Ghost::assume_new())` supplies an arbitrary
  ghost slot namespace; this is erased in native builds and `Hook::new` quantifies
  universally over the namespace parameter. `verus_trust` pins the
  struct field, the three forwarding methods, `Default::default`, and the single
  `assume_new` site. White-box interleaving helpers live in
  `tests/unit/sync/completion_hook.rs` rather than in production source.
- The public `CompletionHook::register` and `fire` hand out no receipts. Their
  callback type is `Box<dyn FnOnce() + Send>`, which Verus cannot see (a dyn
  with two traits), so no verified function can wrap them without a trusted
  body. A proven caller reaches the guarantees through the generic `UnsharedHook`
  and `Hook` (re-exported under `#[cfg(verus_keep_ghost)]`) with a runner it can
  prove. The native wrappers pass `|callback| callback()` and return the generic
  decision or Boolean while dropping the receipts. The boxed fire supplies no
  previous view. The view and the publication evidence are erased in native
  builds. Native tests exercise the first and repeated returns, callback identity,
  reentrancy, panic propagation and racing calls.
- The Rust guard lifetime and the boxed dispatch are part of the reviewed
  boundary.
