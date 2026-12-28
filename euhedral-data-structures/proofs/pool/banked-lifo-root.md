# Cohort roots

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
The [cohort push loop](banked-lifo-storage.md) preserves each failed
attempt and the winning publication. Pop and detach preserve admission
failures across retries. A retained pop also accounts for its later
physical removal attempts. The [retry bound](banked-lifo-progress.md)
counts both phases.

The installed record can carry the former root's references for a later
helper to release. [Predecessor debt](banked-lifo-debt.md)

[Cohort admission](cohort-admission.md) and [cohort removal](cohort-removal.md)
cover the checked physical operations and their receipts.
