# Cohort roots and predecessor debt

The fallback uses immutable head snapshots and detached epochs. Admission
consumes one of the available entries and its snapshot reference. When
availability reaches zero, the admitted pops own the remaining prefix.
A drain's CAS simultaneously commits outstanding pops and detaches the
unreserved suffix. A helper can initialize the detached cursor and clear
the closed head before the actor that closed it resumes. Cursor and suffix
initialization are one-time publications. Competing late helpers only read
atomic links, bound their traversal, and import the winning publication
before dependent reuse. A closed head can be replaced by an empty head
and a fresh list while the old prefix or drain suffix is still outstanding.

The tagged history keeps the same permanent cohort mark in all later
samples. The push, pop, and detach paths forward the actual observation
of that mark and the acquired publication view to the cohort boundary.
The bounded link walk records the actual relaxed read at each visited
index. A caller with ownership of the frozen chain and its publication
view can prove the walk returns that chain's exact order and length.
The [first cohort CAS](../../src/pool/banked_lifo/tagged/cohort/start.rs) checks that
walk against the still-owned frozen chain and moves its exact authorities
to shared cohort custody. An invalid speculative walk confirms the root
with an AcqRel RMW. The ownership proof rules out a miss while the root
remains uninitialized. The winning CAS issues a persistent readiness
receipt. A losing contender or a later reader obtains that receipt from
its observation of the initialized root. The witness records the first
packed word and the precise transferred chain, including its authority
map. The cohort invariant binds that witness to shared custody. Sampling
the current cohort root requires the witness, which excludes the
uninitialized sentinel from the latest sample. After initialization
every root word fits the cohort encoding. The physical primitives
distinguish a latest RMW from a failed CAS's historical observation and
expose the actual replaced word on success.

The Release store that publishes a record issues one affine root
publication right tied to its exact count birth and physical metadata.
Speculative pins receive the observation of that publication. When two
positive holdings open the same count invariant, the ledger identifies
their common birth and publication. A successful cohort CAS that installs
a new record deposits its right and publishes the exact registered record
incarnation and acquired publication view. A lost CAS hands the right
back unchanged. Each successful CAS carries two immutable messages
indexed by its actual load and store timestamps. Both messages identify
the registered record, its count birth, and the physical message view.
A cohort read obtains its own immutable record message at the acquire
RMW timestamp. The message decodes to the observed word and remains
valid if the numeric record ID is later reused. Each nonempty receipt
identifies the first link's actual write stamp and directory entry, and
a counted receipt ties its slot to the recorded epoch generation.
A counted root holds its available count plus one
structural reference. The structural reference keeps the root's epoch
charge registered. Admission transfers one reference and drain transfers
the remaining availability into the same membership registry, at the
physical root CAS. A clearing or removing CAS returns the former root's
structural reference with any unreserved units. A pushing CAS transfers
these references and the caller's pin to the new record's predecessor
debt. A failed comparison returns the proposed inputs.
Dependent comparisons borrow the caller's positive references and the
root's references through the same registered count invariant. A winning
comparison therefore identifies the exact protected birth, including
after a numeric record ID recurs. Blind admission and drain transfer
the references of the root selected by their own CAS.
The same CAS updates custody of the rooted chain. Publication records the
actual first link's stamp for each root incarnation. A guarded comparison
uses that link only after confirming the sampled incarnation with live
references. Push gives the chain one slot owner. Removal consumes a
pending admission and returns the observed first slot's owner. A failed
comparison returns the proposed inputs intact. Blind admission issues a
pending membership for the actual root. The last admission closes the
root with a zero-length suffix. Closing for drain issues an entitlement
for exactly the remaining unreserved suffix. These proofs operate
at the root RMW. The head roster has one actor per unreserved entry.
The first cohort CAS preserves that roster as it takes the frozen chain.
A winning push parks its actor and idle right in the roster. Admission
grants one actor for the new membership ticket. Drain grants the
remaining roster for its exact suffix entitlement. Clear and removal
preserve the unreserved roster. A failed CAS preserves the roster and
hands back the proposed actor and any raw pin.

The first cursor CAS takes the rooted chain and its
actual membership ledger. Release verification covers these operations.
An isolated last-admission fixture checks the membership and exact
predecessor through adoption and cleanup when an available direct charge
is supplied. The enclosing retry loops remain open.

A record's predecessor debt is committed at the successful root CAS.
The commitment identifies the predecessor's exact publication birth and
the new record's own physical publication. Root samples carry the
commitment in their immutable history, tied to the head's capacity and
the registered record and epoch directories.

A relaxed debt precheck observing a predecessor issues one exchange
right. The acquire-release exchange consumes that right and records
its exact previous value. The claimant takes the original predecessor
references together with their release obligation. The count decrement
consumes those references and supplies the evidence used to settle the
checkout. The last decrement also requires the bitmap return for the
same occupation. The settlement receipt identifies the predecessor
generation, the birth read, and that return. The release evidence retains
a tracked copy of the bitmap revision that callers can recover for later
inventory proofs.
A raw pin or a pending membership covers the debt operations.
The exchange updates one of the updater's references with the new view.
A membership keeps its backing until it completes or is promoted.

A decrement folds the views of its released references into the count
message. The last decrement covers the newest debt stamp. Reuse
acquires that view through the bitmap. The root comparison and removal
proofs identify this custody on their actual success and failure paths.

[Cohort admission](cohort-admission.md) and [cohort removal](cohort-removal.md)
cover the checked physical operations and their receipts.
