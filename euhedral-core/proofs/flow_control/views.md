# View identity and lifetime

A cell allocation has a process-wide epoch. Slot indices can be recycled.
A recycled slot gets a fresh epoch before a new cell is returned. Retirement
publishes an empty slot with epoch zero and uses no new identity. The allocator attaches each successful relaxed compare-and-exchange to the
tip of its atomic history. The successor advances by exactly one. At the
maximum, allocation refuses without changing the history. Earlier history
entries have strictly smaller identities.

A full reader borrows the entry array until its callback returns. Borrowing
the array prevents mailbox drain from replacing entries. A populated full
entry couples its data pointer to the strong reference in the same entry.
The epoch match selects the type of the cell that installed the value.

Light and cold reads keep strong references in a cache owned by the
callback. The cache keys references by epoch, so a new allocation can be
read while a borrow from the previous allocation remains valid. A nested
read can promote the reader in place. An outer light read resolves a
populated full entry by cloning its strong reference into the outer cache.

Reference counting and dynamic type erasure, thread-local reader access,
borrow and destructor behavior, and placement publication remain native
boundaries. Placement replacement requires exclusive access during
the write, followed by synchronization with later readers.
