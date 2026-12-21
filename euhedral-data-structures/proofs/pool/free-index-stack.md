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

The proof transfers the same [link owner](banked-lifo.md) that the stack
uses. Composition with the [public stack adapter](../../src/pool/free_index_stack/stack.rs) is pending. That
boundary must supply the exact index owner on pop and consume it on
push. Construction must supply the initialized link owners to the
bitmap for an empty stack and to the LIFO for a full stack.

The existing native integration tests exercise construction, word
boundaries, duplicate and invalid returns, LIFO order, and concurrent
index reuse.
