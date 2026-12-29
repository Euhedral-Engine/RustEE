# Snapshot records and reference counts

The [physical snapshot reference count](../../src/pool/banked_lifo/references.rs)
checks each native acquire-release pin and decrement. The positive count
matches its weighted reference units for a single publication. A final
decrement hands a unique zero-count receipt to the reclaimer. The
counter records the physical history of each observation. With capacity
N, a record starts with at most N+1 references and each of the N slot
actors can own one speculative pin. A successful root replacement can
transfer one pin to predecessor debt during that record's lifetime.
The count therefore stays within 2*N+2 at every recorded timestamp.
A successful increment deposits the actor's unique permit for the
registered record and birth. A failed increment returns the same permit.
Decrement returns the permit with its exact raw reference, including a
release that also pays the ordinary root budget. The successful
replacement spends its predecessor's one escrow right and returns the
actor permit while preserving the count. Debt refresh preserves the
reference's actor and birth when it acquires the newer view.

Republishing consumes that receipt and requires a view covering the final decrement.
The count proof distinguishes historical zero samples from the positive
frontier. A successful pin acquires the view of the publication that
created its units. The checked record constructor installs one matching counter and zero
receipt per snapshot in the bitmap. The record writer's Release
publication covers the actual stores of the slot, birth budget, epoch,
and predecessor debt. The bitmap transfers the current zero receipt at
the claim and release RMWs for a registered record ID. A successful
claim acquires the complete publication view for that receipt. A return
receipt identifies the physical word and the prior clear bit, with the
actual Release update and its publication view. A startup permit leaves
allocation before any claim is enabled. Starting the allocator consumes
that permit and publishes its exact word and metadata-key directories.
Each record's immutable key includes its index and this startup identity.
A claim and count publication carry the matching directory witness.
The claim also issues an exclusive occupation identified by the bitmap
inventory, slot index, and claim revision. The record or epoch keeps
that occupation until the bit becomes available again. The same Release
RMW consumes the occupation and records its claim revision in the
inventory. A sweep snapshot identifies the live occupations at its
observed revision.

The field writer's linear handle agrees with the physical histories.
Publication binds to the fresh final stamp of each of the four stores.
A later write changes the handle and prevents an earlier stamp from
satisfying the publication contract. Pin and decrement receipts bind
their results to the physical transitions, including an unchanged
counter on a failed pin. Reference publication takes the bitmap lease
and writer for the snapshot. Each count is permanently registered with
its record's writer ID, so a successful pin authenticates the full
record key before any root comparison. A speculative pin confirms a zero observation with an RMW and retries a
failed increment on an observed count change. If the second cohort sample matches, the held reference
and the current head authenticate the same count birth at that sample.
A mismatch releases the exact birth acquired by the speculative pin,
even if it belongs to a different class or never became the head.

Every counted reference carries the epoch allocator's startup witness.
This identifies the correct epoch during final cleanup without using a
head observation. The final record decrement returns the lease and
writer with the zero receipt. Recycling uses directory agreement to
identify the original bitmap word and bit. Slot and epoch reads can
use a raw reference or the reference held by an enrolled member. Both
identify the exact published incarnation and its acquired view. The
epoch read carries the actual record counter for subsequent validation
and can also use the retired record's zero receipt and exclusive lease.
The inline cohort retains its original selector tip and publication
stamp after later root changes, so its slot read uses the immutable
frozen selector.

Release verification covers the underlying sample, pin, and cleanup
operations. At a zero count confirmation the pin proof obtains a
later selector message. A still-selected occupation would retain its
structural reference. The selector identity comparison includes the
occupation and publication even if the same word reappears.
[Root sampling and revalidation](../../src/pool/banked_lifo/tagged/cohort/sample.rs)

When a discarded proposal has a surviving speculative pin, the rejection
consumes the publication's unused escrow right at the decrement. At that
birth, the positive reference count stays bounded by the number of current
raw holders. The decrement receipt identifies a holder from the exact
post-decrement membership. It remains a historical observation as the current holders change.

The shared backing proof associates a rejected record with its counter
birth and exact bitmap occupation. A winning raw pin or nonfinal decrement
updates the holders during the physical count RMW. The final decrement
carries the count machine's exact zero receipt, which identifies any
rejected birth and the raw actor whose release reached zero. The zero
receipt carries the retiring row token through epoch cleanup. The shared
backing registry keeps the actor's raw right occupied during cleanup.
The bitmap's Release RMW consumes the row token and withdraws that right.
The enclosing record release then returns the right to the actor in the
idle state. The bitmap receipt identifies the backing registry, counter
birth, occupation, and actor. That receipt authorizes publishing the
vacancy for reuse. The original rejection authority stays in the backing
after retirement. The rejecting decrement publishes a
persistent receipt for the same occupation and count stamp. The caller
uses it to recover the proposing actor. The actor catalog records one
raw lane for each occupied raw right. Pin, decrement, escrow, and final
bitmap return update that census within their physical transitions.

A cohort sample reads the rejected rows, raw lanes, pending proposals,
and parked actors in one step with both bitmap inventories. A raw right,
rejected row, or sponsored proposal supplied to the sample is found as its
own row there. The sample proves no more about those tables. The bitmap
snapshot keeps the original physical claim while each occupation is
live. A sponsored record claim puts the slot actor and its single-use claim
right into bitmap custody at the successful comparison. The proposal
loan names the inventory, the exact occupation birth, and the original
actor. Remove recovers that actor through a successful installation,
an authenticated handoff to a surviving raw holder, or the exact bitmap
return. The proposal sample seals the actual book identity and the captured
rows together with the exact bitmap revision. The cohort census keeps
that packet and projects only the live positions from its captured rows. A rejected row contributes a separate raw payer
while its exact occupation remains live.

A running member, a departing Pop, and a completed Remove or Drain
keep their record rows until release. Each counted row has an enrolled
actor. While the sampled bitmap still contains the same occupation,
its publication and occupation determine that actor's second position.
No raw lane can occupy that position while the actor is enrolled. A
later birth at the same index is a different occupation.

The physical decrement issues a receipt for the member key, its
departing or completed state, and its record units. A removal can release
the member's units together with the old root's remaining units. The
receipt requires the decrement to include the member's units from that
publication. If the count stays positive, that receipt suffices to
settle the row. At zero the bitmap must also show the return of the
same occupation. A completed row without a record can settle directly.

A [head sample with a release right](../../tests/unit/pool/banked_lifo/tagged/cohort/sample/completed.rs)
for a record-bearing member identifies the completed row and proves
that at least one actor is enrolled under its key. An inline release
right carries no record and gives no such actor guarantee. The proof
requires both the census and the matching release right.

A [first removal](../../tests/unit/pool/banked_lifo/cohort_remove/attempt.rs)
uses its settled key to send the enrolled actor to its slot. A Drain
batch shares a single settled key. On a counted retry the actor retains
the epoch, releases its member record, and leaves enrollment before
using its idle raw lane. If the new head names an available record and
the pin succeeds, the actor reads that record's epoch. When the index
matches, the two live references establish the same epoch generation.
Removal uses the publication and predecessor debt that the pin
revalidated. A changed epoch moves the retained pop to its detached
path. The same actor and lifetime return to the next attempt after
a failed comparison. The [billing rules](banked-lifo-debt.md) account
for the predecessor and surviving references.

A [nonempty push](../../src/pool/banked_lifo/cohort_push/extend.rs)
uses the predecessor revalidated after pinning. The earlier availability
sample can name another occupation of the same numeric index. The live
unit identifies the revalidated record by publication and birth, and
excludes a simultaneous proposal claim on that record. A winning comparison
installs the reserved slot above the revalidated tip. Its debt records the
exact predecessor publication for a counted record. The inline predecessor
needs no counted unit.

A record miss leaves the link unchanged. A lost comparison leaves the
reserved actor with the new link write. At the proposal decrement, either
the bitmap recovers the proposal's occupation or surviving raw pins cover
the remaining references. On either retry the caller also releases its
predecessor pin and recovers its idle right. The bitmap recovers that
predecessor occupation exactly when the decrement leaves zero references.

A winning Push or Remove checks that its candidate still owns the
same bitmap occupation. The comparison borrows the census token from
the live candidate count and checks the token in the inventory opening
that installs the claim. Push parks its sponsoring actor and Remove
recovers its sponsoring actor during that comparison. The bitmap's
Release RMW withdraws the installed claim for that generation. A
later claim at the same index has a fresh generation. The same-revision
sample captures the installed roles with the proposal book. The
guarded census checks each selected assignment and tracks displaced
charges through member and predecessor payments or raw custody.
[Candidate installation](../../src/pool/banked_lifo/tagged/cohort/verus/candidate_install.rs)

The actual guarded [quota calculation](../../src/pool/banked_lifo/verus/quota.rs)
accounts for every occupied record in that revision. All three
record allocation paths use the resulting bound. A miss establishes
a selector conflict or a bitmap change. The [system bound](banked-lifo-progress.md)
counts those changes over all invocations sharing the inventory.
[Shared rejected record coverage](../../src/pool/banked_lifo/verus/rejected_records.rs)
