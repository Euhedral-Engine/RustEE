# Metadata storage and availability

The stack reserves at most two snapshot slots and three epoch slots per
physical entry. Snapshot availability ranges narrow as more entries are
available to a caller. A push, admitted pop, or drain must account for
each retained snapshot, debt, and cleanup with its still-unreleased
physical slots. A failed proposal never pays its speculative predecessor
debt. A pop revalidates the current counted head before comparing its
epoch to the epoch of its admission. Slot recycling happens after all
of the operation's metadata cleanup.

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

Each constructor assigns the logical head ordinal to its actual selector
history. A full head installs all initial actor and idle-right pairs in
the head roster. An empty head starts with an empty roster. Once every
selector is registered, the shared census owns the parked-actor map.
At each winning head operation the census and that head's roster change
together. This fixes which actors a head excludes from a quota argument.
Deriving the quota also needs the record occupations at the sampled
allocator revision, with each live occupation assigned to an exact
actor or structural role.

An emptiness query records the latest tagged observation from the actual
head. If the head has entered the fallback, the query acquires its cohort
readiness and checks the decoded availability from a fresh cohort RMW.
The receipt includes the selector's physical Acquire update and its
completed view. The cohort observation starts after that view and
decodes its sampled word at the stack's capacity.

The [metadata bitmap](../../src/pool/banked_lifo/free_ids.rs) reserves the
full word vector up front and checks the mask of each initial word.
Record and epoch bits share that allocator. Their registered keys
identify which zero receipt and field writer each bit holds. An epoch
claim takes its exact vacancy, resets the cursor and suffix, and
publishes the bit lease and writer in the epoch count. The occupation's
birth is the revision that claimed the bit. Epoch allocation links that
birth to the counted publication. The last decrement returns the
resources with the zero receipt. Releasing a pin returns its charge and
identifies the actual decrement. If the count drops to zero, the return
also identifies the same occupation in the bitmap publication before the
charge becomes available again.
A bitmap acquisition returns a unique ID lease below the requested
bound or a latest masked-zero receipt for each word in the prefix.
Each receipt ties the Relaxed RMW to the allocator's shared revision
and exact occupied IDs. The word's inventory position follows its atomic
timestamp, so an earlier receipt cannot account for a later transition.
Successful AcqRel claims and Release returns advance the common revision
at their bit transitions and return authenticated revision receipts.
Each claim pairs its occupation lease with a census ticket for the same
allocator, index, and birth revision. The bitmap consumes both at return.
A successful record claim records the proposer in that revision and puts
its actual slot actor in the candidate loan. Failed word comparisons and
missed sweeps return the same actor. The claim identifies the original
proposer for that occupation. Each occupied generation remains in the
proposal book, enters the installed register or carries an authenticated
handoff to raw holders. A handoff survives until its bitmap return.
A later occupation of the same index has a different birth revision.
A successful claim acquires the view published when
its bit most recently became free. Physical word operations open the bitmap word and
shared inventory invariants. A record retirement also opens the backing
invariant to release the exact retiring occupation at the bitmap RMW.
Callers invoke the enclosing scan and return outside open invariants because the standard library specifications
for indexing and trailing-zero counting leave their invariant masks open.

A [cohort head sample](../../src/pool/banked_lifo/tagged/cohort/sample.rs)
records the actual root history message, the head's actor roster, and both
bitmap revisions. Its receipt is issued in the root's atomic observation.
Both pool constructors give the actor census a namespace distinct from
the head, the two inventories, the backing registry and the debt ledger.
For a [push](../../src/pool/banked_lifo/cohort_push/sample.rs), the
reserved actor belongs to the pool and is absent from the parked map
at this observation. A full roster would contain every actor. The decoded
availability is therefore below capacity, even if another operation
changes the head before the push proposes its replacement.
The bounded sweep carries the corresponding bitmap revision into its first
word confirmation. Equal revisions identify the same occupied IDs and the
same occupation birth for each ID.

A word scan retries after a failed strong comparison or a confirmation
that sees a different masked value. The scan authenticates the actual
load in either operation against the word's immutable history. Each
retry identifies a strictly later value-changing write in that history.
A confirmation's same-value store cannot supply that evidence. A
Relaxed load can start in a historical prefix, so this write can
predate the scan. After the last conflicting write at a location, each
remaining retry spends a separate timestamp from the finite prefix
that ends at that write. Every word scan completes when left to run
without conflicting writers.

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
below 3*N. The first physical confirmation in the epoch sweep records an
injective assignment of occupied IDs to charges at that same revision. The
requester still owns its charge during the confirmation, so this charge
is absent from the assignment. A miss therefore carries a strictly later
revision observed by the sweep and identifies its physical mutation.

Immutable record and epoch registrations survive direct-charge withdrawal
and return. A stable occupied sweep can only rule out allocation failure
once the caller supplies the accounting for that exact revision. Record
allocation assigns live proposals and payments to the first position
and rejected records to raw holders in the second position. Installed
records still need coverage of structural roots and retained references.
Epoch allocation applies the
charge assignment at its first confirmation to rule out a stable miss.
The [epoch retry](../../src/pool/banked_lifo/epoch_allocate.rs) keeps the
same unused charge and uses the last observation of each failed scan as
the next scan's revision floor. It checks first and last physical word
observations and records a strictly later registered change on each miss.
Success returns the epoch started with that charge, the view entering
the successful scan, and the accumulated observations. Verus checks
each entry and its revision order. The [source audit](../../../docs/verus/trust-checks.md)
pins the loop and return so the caller receives every recorded miss.
The [first push into an empty cohort](../../src/pool/banked_lifo/cohort_push/first.rs)
obtains that charge from the reserved actor before requesting a record.
A record miss restores the idle pin right immediately. A successful
claim starts the epoch and writes the reserved link and record. Releasing
the initial epoch pin restores the actor's charge before the head
comparison. A winning comparison installs the reserved slot as the tip
with the exact link write marking the end of the chain. A losing comparison
returns the link, actor and idle pin right. If the decrement reaches zero,
the rejected record returns to the bitmap. Otherwise raw pins cover the
record at that decrement. Their holders can release them immediately.

The [cohort push retry](../../src/pool/banked_lifo/cohort_push/retry.rs)
takes the prepared selector, its marker, startup registrations, the
head's actor census, and a reserved slot with an idle pin right. Each
[attempt](../../src/pool/banked_lifo/cohort_push/attempt.rs) starts with
a fresh census. A failed pin keeps the reservation. A zero count on the
revalidated head triggers a clear and another sample. A record miss uses
the initial census as its revision floor. A lost comparison leaves the
latest link write with the reservation. Each retry begins with exactly
the previous attempt's returned slot custody and view. A normal return
carries the successful installation above the observed empty root or
the revalidated tip, along with the preceding attempts.

[Free-index push](free-index-stack.md) connects bitmap return and
selector rollover to the retry loop. Size-class payload ownership still
needs this handoff. System-wide progress needs an
argument that accounts for every occupied record at a stable miss and
for activity across retries.
[Startup registrations](../../src/pool/banked_lifo/verus/startup.rs)
