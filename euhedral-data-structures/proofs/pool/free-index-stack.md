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

A [checked client](../../tests/unit/pool/free_index_stack/dispatch.rs)
composes bitmap return with tagged push and tagged pop with bitmap
checkout using the constructor's actor census. On rollover, both paths
prepare the cohort from the exact observed marker. Preparation keeps
the stamp and any push reservation visible in the resulting view and
returns readiness for that selector history. The
[public mutation paths](../../src/pool/free_index_stack/stack.rs) still
need a proof that carries those resources through the fallback loops
and returns the exact result on both paths.

The existing native integration tests exercise construction, word
boundaries, duplicate and invalid returns, LIFO order, and concurrent
index reuse.
