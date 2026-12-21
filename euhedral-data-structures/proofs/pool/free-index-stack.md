# Free-index stack bitmap

The [bitmap proof](../../src/pool/free_index_stack.rs) checks the physical
atomic words used by the stack. A full stack initializes all bits clear.
An empty stack initializes one set bit per valid index. Zero capacity
allocates no words, and padding bits in the final word stay clear.
Construction binds each word's initial atomic message and index owners
to its position in the allocated bitmap.

A checked-out bit holds the exclusive link owner for its index. Checkout
deposits that owner at the Release update. A return takes the owner at
the Acquire-Release update and acquires its published link view. An
out-of-range return reaches no bitmap word. A duplicate return observes
a clear bit, acquires no owner, and leaves the word's value unchanged.
Each update checks the physical word, the previous and resulting values,
the actual ordering, and its position at the end of the word's history.

[Construction](../../src/pool/free_index_stack.rs) keeps the linked stack
head and bitmap on the same link directory. A full stack gives every
initialized link owner to the head in ascending pop order. An empty
stack gives every owner to its corresponding bitmap bit. The padded head
contains the head produced by construction. The bitmap allocation checks
that its word count fits the layout on the target. A constructor requests
linked storage exactly when the capacity and bitmap layout checks pass,
including at zero capacity. Successful construction returns the requested
capacity. Every failure returns that capacity in its error and publishes
no stack or startup custody.

The pinned allocation specification allows a reservation to fail even
when its requested length is zero. The admission proof covers the request
for linked storage at zero capacity. The native tests check that both
zero-capacity constructors succeed and yield empty stacks.

The [public mutation adapter](../../src/pool/free_index_stack/stack.rs)
still depends on the linked stack contracts. A pop must supply the exact
index owner for checkout, and a push must consume the owner acquired by
the successful bitmap return.

The existing native integration tests exercise construction, word
boundaries, duplicate and invalid returns, LIFO order, and concurrent
index reuse.
