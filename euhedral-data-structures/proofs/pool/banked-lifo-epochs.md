# Detached epochs and their charges

The [epoch reference count](../../src/pool/banked_lifo/epoch_count.rs)
matches its native count to a set of unique charges. A retain requires a
current epoch pin and a new charge from the same finite budget. Checking
charge uniqueness under the counter invariant proves that the
increment has room. The backing registry binds each counted charge to
its record generation or direct epoch membership. The last decrement
proves that the retired generation has no live membership and issues the
sole zero receipt for that incarnation.

The [epoch bitmap charge ledger](../../src/pool/banked_lifo/verus/epoch_anchors.rs)
holds one charge for each occupied epoch ID. Claiming the bitmap bit
places the charge in the inventory before count publication. The claim
returns a number witness tied to that exact occupation. Count publication
uses the witness to start the first pin. Later retains account for their
own charges in the count ledger and check uniqueness against the charge
held in the inventory.

If a nonfinal decrement releases the pin whose charge is in the inventory,
it exchanges that charge for the charge of another live pin. A final
decrement transfers its number witness with the zero receipt and keeps
the charge in the inventory. The bitmap return recovers the exact charge
while making the ID available. The inventory uses the same occupation
birth across claim, charge exchange, and return. A paused operation before
count publication or after the last decrement still accounts for the ID.

The [epoch cursor and suffix](../../src/pool/banked_lifo/epoch.rs) keep
separate atomic histories with dense timestamps after each reset.
Reset needs the exclusive field writer and the last count's zero
receipt. Each reset store records its own fresh `INIT` stamp. The
count publication checks that both stamps are still the latest field
messages, records them in the new incarnation's receipt, and takes
the writer into shared custody. The last decrement returns the
writer. The inline first epoch starts with verified `INIT` messages
and keeps its permanent writer. An operation on a counted epoch
borrows the writer through a pin for its current incarnation. Actual
RMWs extend the corresponding dense history and their receipts
identify the word used by a successful CAS. A failed CAS may see
an earlier message from that incarnation. These checks bind the
field operations and reset to the epoch incarnation. Counted publication
creates a fresh admission ledger whose identity and link directory are
stored with the reset stamps. The first inline epoch has a matching
ledger. Record publication and both retain paths preserve that exact
epoch registration.

Once a closed root transfers the chain and admission ledger into the
cursor, their invariant partitions the pending prefix from the drain
suffix. A successful cursor CAS consumes one admission and returns the
owner of the observed first link. The suffix install authenticates its
walk against the sealed chain. One drain entitlement takes the suffix
owners. A competing helper acquires the existing cursor publication
for that same epoch and reset. The [root cleanup](../../src/pool/banked_lifo/cohort_clear.rs)
uses the adopted cursor receipt to clear the head. Its successful CAS
releases the old structural reference and retains the caller's raw or
admitted reference. A counted admission keeps its backing reference
until completion or promotion to a retained epoch pin. An inline
admission can carry no counted reference. The detached pop checks the
cursor loop, exact link ownership, and return of its direct charge
permit. Terminal checkout restores the counted permit before releasing
its epoch pin. The physical release returns the charge to the shared
inventory. Checkout then consumes the recovered actor ticket and
carries the exact slot into Returning. An inline admission retains its
ticket through checkout without withdrawing a charge.
[Detached pop](../../src/pool/banked_lifo/cohort_detached/pop.rs)
[Terminal checkout](../../src/pool/banked_lifo/cohort_detached/finish.rs)

The [record storage](../../src/pool/banked_lifo/custody.rs) retains a
counted epoch before writing its ID into a record. Each record publication
keeps that epoch's identity and owns a pin for it. The inline first epoch
has a permanent identity and needs no count update. Speculative record pins
and debt exchanges preserve the record's epoch ownership. A continuing pop
can retain the epoch from its recorded incarnation before releasing its
admission reference. The retain borrows the pin protected by that live record
reference and checks the exact epoch key alongside the acquire-release
count increment. The record's last reference withdraws its original pin.
Each record ID has a fixed charge in
the registered catalog. A free record holds it in its bitmap entry with the
zero receipt and field writer. An inline record keeps the charge. A
counted record gives it to its epoch pin. Last release finishes epoch
cleanup and publishes the record charge with the same bitmap return.
A claimant withdraws all of that custody together. Startup allocates a
disjoint range of charges for direct epoch pins.

In the [direct charge inventory](../../src/pool/banked_lifo/verus/epoch_charges.rs),
position 2*N+i belongs to slot actor i. Each position holds its unused
charge or the actor's unique ticket. A shared caller exchanges the ticket
for the charge and recovers the ticket only with the same budget and
position. A push suspends its idle raw-pin right for the ticket and must
recover that right to publish. A pop receives its ticket at admission so
it can still pin records while retaining the epoch. Both forms of admitted pop
checkout require the ticket. A drain receives none.

The [pop loop](../../src/pool/banked_lifo/cohort_remove/retry.rs)
carries the lifetime and admitted actor through retries and into
terminal checkout. A detached pop takes its entry from the pending
prefix. The [drain](size-class-pool.md) receives the suffix and its
return rights. Unwinding across a callback relies on native cleanup.
