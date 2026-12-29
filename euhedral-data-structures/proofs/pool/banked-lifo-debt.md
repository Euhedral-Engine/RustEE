# Predecessor debt

When a push extends a counted cohort root, its successful comparison
publishes the new root and transfers the former root's availability and
structural references, plus the caller's pin, into the new record's
predecessor debt. The push can return after the comparison because the
committed debt owns those references. The commitment identifies the
predecessor's exact publication birth and the new record's physical
publication. Immutable root samples retain that commitment with the
head's capacity and registered record and epoch directories. A push
into an empty cohort initializes the debt word to `NO_DEBT`. The permanent
inline predecessor has no counted references. [Cohort roots](banked-lifo-root.md)

A later push, pop removal, or clear can help pay the debt. A raw pin or a
pending membership keeps the new record live while the helper reads its
debt word. A relaxed read that sees a predecessor issues one exchange
right. The acquire-release exchange consumes that right and records
its exact previous value. The helper whose exchange clears a counted
predecessor takes the original references and the obligation to release
them. The exchange refreshes one of the helper's references with the new
view. A membership keeps its backing until completion or promotion.
Competing helpers can observe an empty debt word as soon as the exchange
commits. The checkout stays active until the original references are
decremented and, for a final decrement, the bitmap return completes.
An exchange for the permanent inline record carries no counted
predecessor to release.
[Debt settlement](../../src/pool/banked_lifo/custody/settlement.rs)

## Observing a winner

Each publication creates one unpaid ticket for its reference counter and
birth. The commitment holds that ticket until a helper exchanges the
predecessor for `NO_DEBT`. The winning exchange consumes the ticket and
acknowledges the same birth. A losing exchange or a relaxed read of the
later empty value can recover the acknowledgment. An initially empty
word carries no evidence of an exchange.
[Reference history](../../src/pool/banked_lifo/verus/refs_model/mod.rs)

A push or removal can use this receipt when sampling the record bitmap
before proposing a replacement. If the root still names the same
publication, the committed references have left the outstanding debt.
The winner may still be paused before the decrement. Its actor holds
the payment position in the backing registry until the checkout ends.
A reused index has a different birth and the earlier acknowledgment
cannot settle its debt.
[Allocation census](../../src/pool/banked_lifo/tagged/cohort/sample.rs)

## Evidence carried by Clear and Remove

The receipt starts at the operation's incoming view. A counted record's
receipt records the actual relaxed debt read. A read that sees a predecessor
leads to the exchange, whose previous value determines whether the helper
reads the installed birth field and releases counted references. That birth
read identifies the release amount and the predecessor commitment identifies
the exact publication. The count decrement consumes those references and
supplies the evidence that completes the checkout. The decrement folds the
released references' views into the count message. The last decrement covers
the newest debt stamp, and reuse acquires that view through the bitmap.
[Ordered settlement trace](../../src/pool/banked_lifo/custody/settlement/trace.rs)

Clear carries this receipt through cursor adoption and its root comparison,
which follows settlement. On success, Clear drops the root's structural
reference. All four counted call paths retain a pin or membership until
after Clear returns. The record release contract supplies the exact bitmap
sample if its decrement reaches zero, and the Clear receipt preserves that
conditional evidence separately from predecessor settlement.
[Clear](../../src/pool/banked_lifo/cohort_clear.rs) |
[Record release](../../src/pool/banked_lifo/custody/retirement.rs)

Remove settles before scanning for a
replacement record. An allocation miss, a successful replacement, and a
lost comparison all carry the same settlement evidence from before that
scan. When predecessor release reaches zero, the receipt retains the tracked
bitmap return for that predecessor's exact occupation.
[Remove](../../src/pool/banked_lifo/cohort_remove/operation.rs)

## Live-record accounting

The returned bitmap sample establishes vacancy at its own revision. The
same index can later hold a new occupation with a fresh birth. The cohort
RMW reads the debt ledger in one step with the roster and record bitmap.
A checked-out payment, or a commitment with its discharge, supplied to the
sample is found in that ledger. The sample counts a predecessor only while
the bitmap at that sample contains its exact inventory, index, and birth.
A checked-out payment stays counted after its last decrement until the
bitmap return.
[Predecessor census](../../src/pool/banked_lifo/tagged/cohort/sample/proof/verus/predecessors.rs)

When a helper takes a counted predecessor, debt custody holds the
helper's actual actor until discharge. The census projects that actor's proposal
position only while the payment is checked out, the actor belongs to the
sampled roster's catalog, and the predecessor's exact bitmap occupation
remains live. The stored actor right establishes that the actor is outside
the parked roster. Discharge returns the actor before Push or Remove reserves a proposal.
[Payment position](../../src/pool/banked_lifo/verus/quota.rs)

The last admitted pop supplies its own actor and keeps its idle right
while Clear settles the predecessor. A drain lends one actor from the
nonempty roster issued by its successful close comparison. After
settlement, Clear returns the actor to the pop or to its original drain
roster, along with the caller's live membership.
[Clear after admission](../../src/pool/banked_lifo/cohort_clear_admitted.rs)

A push that encounters a closed root uses its reserved actor. A pop
retry uses the actor from its original admission and keeps its direct
membership and retained epoch lifetime. For a counted root, each caller
pays through the actor that owns the revalidated raw pin, then releases
that pin and receives the same actor's idle right. An inline root has no
counted pin or predecessor payment, so the idle right stays with the
caller throughout. The raw pin's release receipt identifies its exact
record occupation and carries a bitmap sample if the decrement is final.
[Clear after a raw pin](../../src/pool/banked_lifo/cohort_clear_pinned.rs)

A counted retry's charge belongs to its direct membership, while its
retained epoch lifetime holds the live reference. When the physical
record read matches the retained epoch index, the proof checks both live
references against the same epoch count. This identifies the exact
incarnation and reset. Clear adopts the cursor before the root
comparison. Whether the comparison succeeds or loses, the adoption
receipt and the strict cursor timestamp survive the raw pin release and
support the detached pop.

A nonempty push settles its predecessor before reserving a replacement.
Settlement keeps the push's reserved actor and any counted raw pin and
returns both with the exact payment receipt.
[Push extension](../../src/pool/banked_lifo/cohort_push/extension_debt.rs)

Before checkout, the census can name a payer when its caller lends a live
raw pin held by a reserved push actor for the sampled open root, or a
live admitted membership for its
sampled closure. The reference or membership must name the exact root
incarnation. The actor must be outside the parked roster at the same RMW,
and the predecessor must still occupy its sampled bitmap index and birth.
A full cohort can have unpaid debt with every actor parked. The debt is
still visible without a payer position.
[Outstanding sponsor](../../src/pool/banked_lifo/tagged/cohort/sample/proof/verus/outstanding.rs)

At full availability the head's roster contains every slot actor. The
successful pop admission grants an actor from that roster. A sampled
root's debt follows the matching publication through admission and into
settlement. When Remove pays the final references, the first bitmap
sample of a bounded miss follows the exact return receipt. That birth
cannot be present at the later sample, even if the same index has been
reserved again.
[Bitmap occupation history](../../src/pool/banked_lifo/free_ids/verus/inventory/history.rs)

Debt checkout places the actual paying actor in shared backing custody.
Its ticket names the predecessor's exact bitmap occupation and debt key.
The cohort sample can charge that first position while the occupation is
live. If the final decrement has returned the bitmap slot, the position
stays booked until discharge, and that birth is no longer billable.
Discharge consumes the ticket and returns the original actor.
[First-position custody](../../src/pool/banked_lifo/verus/backings/first_positions.rs)

The successful record bitmap reservation books a proposal in the same
backing position. Installation spends its ticket at the winning root
comparison. Rejection or retirement spends it when the record's release
evidence returns the original actor. A returned bitmap slot can stop
contributing to the census before its proposal ticket is collected. The
cohort RMW checks both ticket kinds against the same backing snapshot,
so a proposal and a checked-out payment cannot charge the same position.
[Proposal custody](../../src/pool/banked_lifo/verus/proposal_custody.rs)

A later cohort RMW can confirm which actor paid an earlier predecessor.
The caller lends the committed debt and the discharge receipt from
settlement. The sampled ledger checks the same debt key and records
that the actor's payment position has ended. After a final decrement,
the receipt's bitmap sample also establishes a lower bound on this
RMW's bitmap revision, so the proof can rule out the paid birth at its
old index even after reuse.
[Historical payment](../../src/pool/banked_lifo/tagged/cohort/sample/proof/verus/payment_history.rs)

A nonfinal decrement can leave a raw pin or an earlier admitted member
holding the predecessor. The later cohort sample matches the recorded
payment to the exact live bitmap occupation. It can charge a raw
position when the sampled lane names the same publication and bitmap
occupation. The raw pin records the occupation when acquired. Its lane
remains charged until the reference is released or converted to ordinary
ownership. A final rejected release keeps the lane charged until the
bitmap return. Rejected records and surviving raw pins draw their charge
from that same lane, so one second position identifies one occupation.
A caller can also lend a live counted membership, its admitted actor,
and the actor's idle raw right. This excludes both raw-backed charges in
that member's second position at the sample.
[Surviving references](../../src/pool/banked_lifo/tagged/cohort/sample/proof/verus/survivors.rs)

An actor returned to the Remove caller is distinct from actors in
payment custody while the caller holds it. An installed record
retains its selected role, an actual outstanding predecessor obligation,
or a surviving member or raw reference. A paid unit requires its own
debit or matching winning discharge. A later reservation of the same
physical index has a different birth. These assignments let the
[allocation guard](../../src/pool/banked_lifo/verus/quota.rs)
count the occupied records without charging a member twice.
[Snapshot records and reference counts](banked-lifo-records.md)
