# View identity and lifetime

A cell allocation has a process-wide epoch. Slot indices can be recycled.
A recycled slot gets a fresh epoch before a new cell is returned. Retirement
publishes an empty slot with epoch zero and uses no new identity. The
allocator attaches each successful relaxed compare-and-exchange to the tip
of its atomic history. The successor advances by exactly one. At the
maximum, allocation refuses without changing the history. Earlier history
entries have strictly smaller identities. A successful allocation also
returns an erased receipt for that identity. Two receipts in the same
allocator domain prove their identities distinct.

The authoritative slot store maintains matching lengths for the value and
epoch arrays. A slot is vacant exactly when its index appears in the free
list, where each vacant index appears once. Allocation removes the last
free index or appends a new slot at the old array length. Retirement
clears the slot, returns the old owner, and appends the index to the free
list. Both preserve every other slot. A lookup rejects an out-of-range
index or a mismatched epoch.

A full reader borrows the entry array until its callback returns. Borrowing
the array prevents mailbox drain from replacing entries. Both full read
paths invoke their callback under the guard for the selected snapshot.
A thread exiting after its TLS is unavailable instead owns a snapshot
taken under the store lock and uses it without a RefCell guard. A
populated full entry couples its data pointer to the strong reference in the same entry.
Mailbox drain installs an entry at the selected index and takes ownership
of the displaced entry. A full read returns the value for its matched
epoch or requests the cold path if no matching entry exists.

Light and cold reads keep strong references in a cache owned by the
callback. The cache keys references by epoch, so a new allocation can be
read while a borrow from the previous allocation remains valid. The cache
proof establishes that lookup finds the first matching epoch and that an
append preserves all previously retained owners. On drop, the inline
prefix is drained in order, and each initialized owner is moved out once.
A nested read can promote the reader in place. An outer light read resolves a
populated full entry by cloning its strong reference into the outer cache.
The slot proof checks that publication preserves allocation identity and a
light read either pins the same allocation or returns the expired weak holder.

## Publication and guarded reads

Each cell holds the persistent type fact issued with its epoch. The store
keeps those facts in the allocator domain used to create the cells. A
write checks the cell's epoch and agrees on its type before installing
and publishing the owner. Initial snapshots, mailbox entries, and
promotion retain the publication facts. A matching full read derives
the concrete type by comparing the live cell fact with the historical
publication fact. The projection borrows the strong snapshot owner for
the lifetime of the returned reference.

Light and cold reads each have a sealed contents permission. A shared
light lookup uses the current RefCell guard. A cold lookup moves the Cell
contents under a stack guard and restores them before projecting. It
restores them before starting a registry fetch on a miss. The unwind
guard restores moved owners if a cache operation panics. The shared get
drivers thread the permissions through lookup, fallback, and insertion.
Both cache histories preserve all owners held before a read.

## Native boundaries

- Native TLS code selects the live reader and its allocator domain, owns
  the snapshot through dispatch, observes dirty and evicted flags, and
  schedules mailbox delivery and teardown. The checked snapshot borrow
  requires the selected native array to satisfy the same invariant as
  snapshot creation, guarded installation, and promotion.
- The native callback invokes the public view on the calling thread.
  The verified get drivers accept and return the corresponding cache
  permissions. Reference lifetimes tie returned values to the actual
  cache or snapshot reference.
- Standard reference counting, RefCell guard continuity, Cell movement,
  Any projection, and payload destructors supply their native semantics.
  The weak-reference duplication wrapper calls standard Weak::clone and
  preserves the referenced allocation identity.
  Placement replacement requires synchronized exclusive access. Both
  callback paths borrow the current policy and use the selected CPU set,
  with lazy fallback for an absent set. Registry CPU publication and
  user policy effects remain native.
