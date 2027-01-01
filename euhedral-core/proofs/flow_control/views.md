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

## Native premises

- The authority that installs values associates each epoch with the concrete
  type of its invariant cell. Publisher and mailbox delivery preserve that
  association across snapshot creation, drain, promotion, and reuse. The
  full-read proof requires this typed entry invariant at the reader boundary.
- The thread-local registry selects the correct incarnation, keeps snapshot
  ownership on its reader thread, and observes dirty and evicted flags.
  Registration, reentrant callbacks, mailbox ordering, and reader teardown
  remain native.
- A callback owns its retained cache until its borrows expire. Light and cold
  lookup and insertion preserve the strong owner behind each returned
  pointer. In the native callback, that owner stays in the cache through
  typed projection and use of the reference.
- Standard Arc and Weak reference counting, RefCell guard exclusion,
  Any projection, and payload destructors supply their native semantics.
  Placement replacement requires synchronized exclusive access. Both
  callback paths borrow the current policy under that premise and invoke
  the callback with the selected CPU set. The fallback is used when the
  view returns no CPU set. The registry's CPU publication and the effects
  of the user policy remain native.
