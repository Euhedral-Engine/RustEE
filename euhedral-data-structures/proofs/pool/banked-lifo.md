# Bounded pool stacks

Free-index and size-class pools share a linked stack implementation. The
free-index pool owns each index's checked-out bit. The size-class pool owns
each slot's reservation and its value. The stack takes an exclusively held
index on push and hands it back on pop or drain. An unpublished push holds
the slot out of circulation until publication.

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

The stack reserves at most two snapshot slots and three epoch slots per
physical entry. Snapshot availability ranges narrow as more entries are
available to a caller. A push, admitted pop, or drain must account for
each retained snapshot, debt, and cleanup with its still-unreleased
physical slots. A failed proposal never pays its speculative predecessor
debt. A pop revalidates the current counted head before comparing its
epoch to the epoch of its admission. Slot recycling happens after all
of the operation's metadata cleanup.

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

Republishing
consumes that receipt and requires a view covering the final decrement.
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

The field writer's linear handle agrees with the physical histories.
Publication binds to the fresh final stamp of each of the four stores.
A later write changes the handle and prevents an earlier stamp from
satisfying the publication contract. Pin and decrement receipts bind
their results to the physical transitions, including an unchanged
counter on a failed pin. Reference publication takes the bitmap lease
and writer for the snapshot. Each count is permanently registered with
its record's writer ID, so a successful pin authenticates the full
record key before any root comparison. A speculative pin confirms a
zero observation with an RMW and retries a failed pin on an observed
count change. If the second cohort sample matches, the held reference
and the current head authenticate the same count birth at that sample.
A mismatch releases the exact birth acquired by the speculative pin,
even if it belongs to a different class or never became the head.

Every counted reference carries the epoch allocator's startup witness.
This identifies the correct epoch during final cleanup without using a
head observation. The final record decrement returns the lease and
writer with the zero receipt. Recycling uses directory agreement to
identify the original bitmap word and bit. Slot and epoch reads can
use a raw reference or the reference held by an admitted member. Both
identify the exact published incarnation and its acquired view. The
epoch read carries the actual record counter for subsequent validation
and can also use the retired record's zero receipt and exclusive lease.
The inline cohort retains its original selector tip and publication
stamp after later root changes, so its slot read uses the immutable
frozen selector.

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
at the root RMW. The first cursor CAS takes the rooted chain and its
actual membership ledger. Native callers still need to carry the
acquired membership and predecessor debt through cleanup.

A record's predecessor debt is committed at the successful root CAS.
The commitment identifies the predecessor's exact publication birth and
the new record's own physical publication. Root samples carry the
commitment in their immutable history, tied to the head's capacity and
the registered record and epoch directories.

A relaxed debt precheck observing a predecessor issues one exchange
right. The acquire-release exchange consumes that right and records
its exact previous value. The claimant receives the predecessor's
reference budget and releases it using the record's published birth
field. The settlement receipt identifies the predecessor generation,
the birth read, and the bitmap return when the last reference falls.
A raw pin or a pending membership covers the debt operations.
The exchange updates one of the updater's references with the new view.
A membership keeps its backing until it completes or is promoted.

A decrement folds the views of its released references into the count
message. The last decrement covers the newest debt stamp. Reuse
acquires that view through the bitmap. The fallback callers still need
to carry the debt observation and discharge receipts through the
operation's retry and retirement paths.

The [epoch reference count](../../src/pool/banked_lifo/epoch_count.rs)
matches its native count to a set of unique charges. A retain requires a
current epoch pin and a new charge from the same finite budget. Checking
charge uniqueness under the counter invariant proves that the
increment has room. A release returns its exact charge, and the last
decrement also issues the sole zero receipt with the retired
incarnation's publication. Publication consumes that receipt and
starts a new incarnation. The backing registry binds each counted
charge to its record generation or direct epoch membership. The last
count release proves that the retired generation has no live
membership. The actor ledger must still account for the bitmap's occupied
records and epochs at the sampled revision.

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
admission can carry no counted reference. The outer pool operations
still need to compose the admission receipts with detached pops and
drain cleanup.

Positive availability rows admit the required prefix of snapshot IDs
and the permanent transition ID. The zero row also contains the empty
code. This layout fits into 64 bits at the largest logical capacity
(`u32::MAX - 1`). The constructors check the target's array layouts and
can refuse insufficient storage. All operation storage is reserved before
construction succeeds.

The [storage constructor](../../src/pool/banked_lifo/custody.rs)
checks each array's physical byte bound before allocation. A
successful construction returns the original link owners, the
unused metadata startup permits, and the complete epoch charge
budget. Head construction transfers the exact initial chain into
the tagged head. An empty head returns every original link owner
for its caller's slot or index accounting. Its permanent epoch
has its own verified cursor and suffix initialization.

An emptiness query records the latest tagged observation from the actual
head. If the head has entered the fallback, the query acquires its cohort
readiness and checks the decoded availability from a fresh cohort RMW.
The receipt includes the selector's physical Acquire update and its
completed view. The cohort observation starts after that view and
decodes its sampled word at the stack's capacity.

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
disjoint range of charges for direct epoch pins. Caller proofs still need
to associate those charges with pending operations and carry the head's
inline identity into each record publication.

The [metadata bitmap](../../src/pool/banked_lifo/free_ids.rs) reserves the
full word vector up front and checks the mask of each initial word.
Record and epoch bits share that allocator. Their registered keys
identify which zero receipt and field writer each bit holds. An epoch
claim takes its exact vacancy, resets the cursor and suffix, and
publishes the bit lease and writer in the epoch count. The last
decrement returns those resources with the zero receipt. Releasing
an epoch pin returns its charge and identifies the actual decrement.
If the count drops to zero, the release also requires the actual
bitmap publication to the same bit before returning the charge.
A bitmap acquisition returns a unique ID lease below the requested
bound or a latest masked-zero receipt for each word in the prefix.
Each receipt ties the Relaxed RMW to the allocator's shared revision
and exact occupied IDs. The word's inventory position follows its atomic
timestamp, so an earlier receipt cannot account for a later transition.
Successful AcqRel claims and Release returns advance the common revision
at their bit transitions and return authenticated revision receipts.
A successful claim acquires the view published when its bit most
recently became free. Each physical word operation opens only its bitmap
word and shared inventory invariants. Callers invoke the enclosing scan and
return outside open invariants because the standard library specifications
for indexing and trailing-zero counting leave their invariant masks open.

A sweep that stays at one revision proves that every ID in the requested
prefix was occupied at that revision. A sweep that spans revisions
identifies the earlier and later observations and the physical bit
transition recorded at the later revision. The transition identifies its
physical word in the allocator directory and can fall anywhere within
the allocator's capacity. A zero-length prefix uses the initial inventory.

The [quota proof](../../src/pool/banked_lifo/verus/quota.rs) counts one
authenticated bitmap revision. With capacity N and A excluded slot
actors, each of the other N-A actors can account for two records. One
additional record can belong to the structural root. For A greater than
zero, this leaves room in the actual record search below 2*(N-A+1).
The zero-availability row searches below 2*N. Its requester needs an
unused position, or both positions unused when the structural record is
present. Epoch charges occupy 2*N record positions and N direct
positions. A requester holding its unused direct charge leaves room
below 3*N. The caller supplies the injective accounting for the same
revision. A sweep that observes a revision change can still miss.

Verus checks the [live bank counter](../../src/pool/banked_lifo/gate.rs)
on its actual acquire-release atomics. Entering issues one reader lease
tied to the gate and its incarnation. Leaving consumes that lease.
Reopening issues one activation receipt only at a closed, zero-reader
gate. Closing consumes the activation receipt. A reader admitted after
reopening acquires the view published by the previous close. The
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

Verified tagged construction covers full and empty initial chains.
The physical blind push writes the reserved link to the observed top.
Its winning CAS returns a receipt for the actual mutation, including
the exact link publication acquired by the new head. The receipt binds
the old and new head marks to the physical update and places it within
the call's entry and exit views. Guarded pop returns the same kind of
mutation receipt together with the observed successor and its owner.
A failed push attempt returns the write authority for retry, and a
transition to cohort passes it to
the cohort path. Tagged detach transfers the full chain on the winning
CAS. The link constructor collects one write authority per allocated
slot and a view covering its initial write. Public constructors, drain
callbacks, and mutations of the initialized cohort still need to carry
these authorities through their interfaces.

Verus checks the admission loops on return. A failed strong admission
CAS observes a changed gate word. A frozen or saturated path attempts
an actual head transition before resampling it. A closed-bank observation
can come from old history. The latest head sample acquires the current
active publication, including the preceding gate reopening. A subsequent
observation of a closed gate for that incarnation requires a later head
transition. A refreshed head with different parity or a terminal tag
also requires a later head transition. The progress argument uses
physical modification order and remains manual. The checked [size-class bitmap](size-class-pool.md)
supplies slot ownership and release views independently. The fallback
protocol and pool contracts still need executable proofs of snapshot and
epoch accounting, per-class linearization, acquired views of values and
successors, and lock-free progress. Rollover, drain and paused-participant
interleavings have deterministic coverage in the
[stack tests](../../tests/unit/pool/banked_lifo.rs).
