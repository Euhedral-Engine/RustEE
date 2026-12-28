# Tagged head and rollover

A fast head carries the top index, a bank and a stamp. A pop enters that
bank's reader count, reads the head again, and keeps the reader count
through the CAS that uses the successor. Push and drain use the index in
the successful CAS. Push writes the link of its own slot. Drain detaches
its chain before reading links.

The terminal CAS publishes its operation and freezes the resulting head.
Only the terminal winner closes its old bank. Other callers can activate
a closed bank whose reader count is zero. Acquire-release transitions on
the bank impose the close-before-reopen handoff. Taking a reader count
before the fresh head read prevents another rollover from repeating that
bank's stamps while the reader can still act on them. If neither bank
can reopen, an operation can install the permanent fallback. The winner
of the terminal CAS can stay paused without preventing that transition.

Verus checks the [live bank counter](../../src/pool/banked_lifo/gate.rs)
on its actual acquire-release atomics. Entering issues one reader lease
tied to the gate and its incarnation. A refused entry or reopen returns
the gate word it read, tied to the gate's history. Leaving consumes the
lease and returns a receipt that names the admission it consumed and the
one decrement of the gate word. Reopening issues one activation receipt
only at a closed, zero-reader gate. Closing consumes the activation
receipt and returns a receipt for that activation: the update that set the
closed bit and the message it stored. A reader admitted after reopening
acquires the view published by the previous close. The
[gate model](../../src/pool/banked_lifo/verus/gate.rs) relates the physical
count to the exact set of readers and prevents two incarnations from
holding live reader leases concurrently. A rejected refresh consumes
its lease through the checked leave operation. The native guard shim
discards the consumed guard to avoid invoking its destructor a second
time. The decrement is private to the guard module, which contains both
the checked consuming release and native drop. Rust invokes the destructor
once for each guard that still carries a lease, including during unwinding.

The [packed head arithmetic](../../src/pool/banked_lifo/word.rs) checks
stamp advancement without overflow and preserves the bank on each
nonterminal step. The [fallback encoding](../../src/pool/banked_lifo/encoding.rs)
checks decoding, state bounds, and the reserved sentinel at full logical
capacity. The 64-bit row layout has a monotone bounded lookup when the
count and snapshot ID exceed the widths of the ordinary packed layout.

The [physical tagged head](../../src/pool/banked_lifo/tagged/selector.rs) checks
the actual Acquire observations and strong acquire-release CAS. It
bounds the index of every recorded head word, distinguishes a historical
observation from a latest RMW, and identifies the most recent word a
successful CAS replaced. The
[rollover operations](../../src/pool/banked_lifo/fast.rs) transfer a
new bank's receipt only on a successful activation CAS. A losing
activator retains its receipt and closes its unused bank. A successful
activation consumes the unused receipt and records the publication. Any
later activation of that bank uses a strictly larger generation. A successful
terminal CAS takes the old receipt and closes that bank. A permanent
fallback consumes the head's right to publish further tagged words.
Each physical head message carries a logical mutation identity. A no-op
sample repeats that identity. Each active bank, generation and stamp
identifies one mutation, and an Acquire load issues a persistent receipt
for the message it read. A successful dependent CAS replaces the same
mutation if its load receipt and reader lease identify the same incarnation.
The terminal CAS supplies a persistent retirement witness for its tagged
head and bank. Reopening and reader admission acquire the view containing
the freeze. A reader's lease remembers the bank's preceding retirement,
even if its own generation closes while it still holds the lease. The
fresh Acquire load reuses that view. A matching bank observation has the
admitted generation because the physical history rules out earlier
publications at or after their retirement, and the live lease rules out
later generations. The
[guarded retry loops](../../src/pool/banked_lifo/banks.rs) return
a live reader and a matching observation, or an observation of the
permanent fallback. The guarded CAS uses that observation and checks
the identity of the mutation it replaces. The
[physical successor links](../../src/pool/banked_lifo/link.rs) keep
their actual relaxed ordering and record the observed or stored history
message. Each message holds a valid slot index or the end sentinel. The
links retain their atomic layout. The tagged pop loop carries its head
observation across the physical link load into the guarded CAS. Its
success receipt gives the installed successor and the mutation it
replaced. The tagged invariant owns one write authority per published
slot. Each head observation names the top link's publication, and
acquiring the head gives the view that covers the publication. A
successful guarded CAS checks that its observation names the current
logical mutation. The existing top owner and the acquired view then
bound the actual relaxed read from both sides. The installed successor
is the one written by the removed slot's publisher, and the caller gets
that slot's unique write authority.

Tagged pop and detach return an empty result only with a receipt for a
matching latest head sample. The Acquire RMW records that sample in the
same head's history. Its timestamp is newer than the invocation's entry
view, and the view at return covers it.

Verified tagged construction covers full and empty initial chains.
The physical blind push writes the reserved link to the observed top.
Its winning CAS returns a receipt for the actual mutation, including
the exact link publication acquired by the new head. The receipt binds
the old and new head marks to the physical update and places it within
the call's entry and exit views. Guarded pop returns the same kind of
mutation receipt together with the observed successor and its owner.
A failed push attempt returns the write authority for retry, and a
transition to cohort passes it to the cohort path. Tagged detach transfers
the full chain on the winning CAS.

The tagged invariant holds one available slot actor per linked entry.
Each actor carries its own idle raw-pin right. The winning push parks
the reserved actor at the selected head. The winning pop gives an actor
the returning phase for the exact slot it removes. Detach hands out the
entire actor roster with the detached chain. Its receipt records the
head ordinal, selector history, and successful update's revision. A
failed comparison leaves the head roster intact and returns any incoming
actor and right. Rollovers and samples preserve the roster.

The link constructor collects one write authority per allocated slot and a
view covering its initial write.

Verus checks the bank switch that the admission loops run. A frozen head
or a saturated gate runs an attempt to move the head before resampling it.
`change_bank` tries bank 0 and then bank 1, and takes the permanent
fallback only with a refusal from both banks, each showing a gate word that
is not closed. Its result says which tag won. An activation names the
compare-and-exchange that reopened the gate. A win on the head is tied to
that reopening: the published mark carries its generation. A loss on the head
returns the later head word that made it lose and the closure of the bank
that was activated but not installed. That closure is ordered after the
reopening and carries the generation that the reopening set. Advancing
past the last tag returns the closure of the gate it leaves, and its
generation is the retirement the frozen mark recorded. `guard_current` and
`current_tagged` return, in their ghost result, the attempts they made
(each a `change_bank` or a fallback, settled on the head as above), each
inside the interval of that call. The list can be empty, and a missing
entry is not detected: the statement is that each listed attempt is settled
and belongs to the call, not that every attempt is listed. `replace_guarded`
returns the closure of `advance`. These outcomes stop at those three
functions: their callers drop them, so no caller-level result states which
switch ran. A receipt can be copied, so it proves that the event happened,
not that it happened once.
A closed-bank observation
can come from old history. The latest head sample acquires the current
active publication, including the preceding gate reopening. A subsequent
observation of a closed gate for that incarnation requires a later head
transition. A refreshed head with different parity or a terminal tag
also requires a later head transition. [Progress](banked-lifo-progress.md)
uses the opening timestamp in the published selector message and
the count observations on failed comparisons. Interpreting these
observations across all active callers uses the physical execution.

Deterministic tests cover rollover with a paused reader and the handoff to
the permanent fallback. [Banked stack tests](../../tests/unit/pool/banked_lifo.rs)
