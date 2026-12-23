# Free-index stack bitmap

The [bitmap proof](../../src/pool/free_index_stack.rs) checks the physical
atomic words used by the stack. A full stack initializes all bits clear.
An empty stack initializes one set bit per valid index. Zero capacity
allocates no words, and padding bits in the final word stay clear.
Construction binds each word's initial atomic message and index owners
to its position in the allocated bitmap.

A checked-out bit holds its exclusive link owner, slot actor, and idle
raw-pin right. At the Release update, checkout recycles a returning actor
and deposits all three resources. At the Acquire-Release update, return
takes those resources, reserves the actor for the index, and acquires its
published link view. The actor's phase carries the physical index. The
actor ID identifies its raw-pin right. An
out-of-range return reaches no bitmap word. A duplicate return observes
a clear bit, acquires no owner, and leaves the word's value unchanged.
The stack adapters bind each update to its physical word, index,
invocation and return views, ordering, and position in the word's
history. Checkout deposits the exact linked owner at the store view.
Return withdraws the owner resident at the observed bit and carries its
link publication from the load view to the caller's return view. Each
physical word update opens its own invariant. The adapters use the
standard vector indexing contract and require callers to invoke them
outside open invariants.

[Construction](../../src/pool/free_index_stack.rs) keeps the linked stack
head and bitmap on the same link directory. A full stack gives every
initialized link owner to the head in ascending pop order. Its startup
receipt carries the available actors and their idle raw-pin rights for
that physical selector. The empty constructor binds an empty roster to
its selector and installs each slot's link owner, actor, and idle raw-pin
right at the eligible bitmap bit. The padded head
contains the head produced by construction. The bitmap allocation checks
that its word count fits the layout on the target. A constructor requests
linked storage exactly when the capacity and bitmap layout checks pass,
including at zero capacity. Successful construction returns the requested
capacity, the physical selector's identity, and a structural invariant
relating each bitmap word to the linked stack's directory. This relation
remains available across operations. Every failure returns the requested
capacity in its error and publishes no stack or startup custody.

The pinned allocation specification allows a reservation to fail even
when its requested length is zero. The admission proof covers the request
for linked storage at zero capacity. The native tests check that both
zero-capacity constructors succeed and yield empty stacks.

The public emptiness check uses the linked stack's actual observations.
The receipt identifies the physical selector and its history, and the
cohort word when the selector chose the cohort path. It binds the
observed words, Acquire order, and timestamps to this invocation. The
result reflects the selected observation under concurrent updates.

The [shared tagged operations](../../src/pool/banked_lifo/dispatch.rs)
bind the physical head and link directory to that same stack. A successful
push publishes the reserved slot above the previous top. Rollover hands
back the current link owner, the same reserved actor, and the same idle
raw-pin right. The owner covers any link writes from failed attempts.
Rollover can also occur before the first write. A successful pop returns
the owner of the exact slot it removed and installs its successor. An
empty result carries the latest empty head sample.

The [public push](../../src/pool/free_index_stack.rs) takes its proof
rights from either constructor. The startup receipt identifies the
physical selector and supplies storage registrations and the actor
census. The caller's view covers inline epoch initialization. Those
rights remain available after a call.

Each constructor also issues one [private bitmap permission](../../src/pool/free_index_stack/verus/access.rs).
Each word invariant holds the matching token for that word's current
bits. Checkout and return advance the token at the physical update. In
the private phase the permission and the tokens agree on all bits. A
valid first push therefore succeeds on an empty stack and fails on a
full stack. A second push of that index fails until a checkout sets the
bit again. Other indices retain their prior bits.

The owner can surrender the private permission immediately or after
private calls. This gives two shared permissions. Each can split again,
so concurrent updates need no private owner. A shared permission and a
private permission for the same bitmap cannot coexist. A shared caller
uses the bit observed by its own update. Two returns of the same index
can both succeed if a checkout intervenes.

The bitmap observation is absent for an invalid index. For an in-range
index the observed checkout bit determines acceptance. Only an accepted
reservation reaches the selector. On rollover, preparation carries that
same reservation and stamped selector observation into the
[cohort retry loop](banked-lifo-storage.md). The successful CAS on either
path identifies the installed index. A concurrent pop can consume the
publication before push returns.

[Checked clients](../../tests/unit/pool/free_index_stack/dispatch.rs)
construct either kind of stack and call the public push with private or
shared permissions. Separate clients check tagged push and pop through
rollover preparation and
successful pop through bitmap checkout. The public pop still needs
composition through its fallback loop.

The existing native integration tests exercise construction, word
boundaries, duplicate and invalid returns, LIFO order, and concurrent
index reuse.
