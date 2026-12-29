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

Each constructor also issues one [private access permission](../../src/pool/free_index_stack/verus/access.rs)
paired with the head's ordered roster. A set bit holds the unique link
permission for that index. The selector holds the links in the chain, so
none of those indices can have a set bit. The private order contains each
available index exactly once. Its length plus the number checked out
equals the capacity.

- An initially full stack yields indices in ascending order starting with
  zero. An empty stack, including one with zero capacity, yields `None`.
- An in-range push succeeds exactly when the index is checked out. The
  head update puts that index first and preserves the previous order
  behind it. A refused push leaves the order unchanged.
- A successful pop returns the first index, preserves the order of the
  remaining indices, and makes the returned index available for reuse.

The owner can surrender the private permission immediately or after
private calls via `FreeIndexAccess::share`. This transitions both the bitmap
and roster access permanently into the shared mode, yielding two shared
permissions that can split again. A shared permission and a private permission
for the same stack cannot coexist.

Each physical bitmap word also maintains a per-word
[modification log](../../src/pool/free_index_stack/verus/log.rs) inside its
invariant, tying every physical `AtomicPointsTo<u64>` history step to a
unique modification-order ticket and immutable step prefix:

- Every checkout bit set in `FreeIndexStack::pop` consumes the exact winning
  slot custody from `BankedLifo::pop` (across both the tagged path and the
  cohort rollover/retry fallback) and records a unique `WordOp::Checkout` step
  that transitions the exact bit from clear to set. Two distinct pops on the
  same word carry distinct modification-order timestamps (`distinct_checkouts`).
- Every in-range `FreeIndexStack::push` records a unique `WordOp::Return` step.
  Public projections (`project_pushed`, `project_popped`, `word_step`,
  `word_steps`, `word_history`, prefix agreement lemmas, and happens-before
  timestamp ordering lemmas `push_before_push_timestamp`,
  `push_before_pop_timestamp`, `pop_before_push_timestamp`,
  `pop_before_pop_timestamp`) let external callers derive modification-order
  relationships and `no_checkout_between` directly from observed receipts
  without assuming it. For two distinct successful returns of the same index
  `idx` to one stack, `FreeIndexStack::intervening_checkout` takes
  `&mut FreeIndexPush` and `&FreeIndexPush` (enforcing distinct linear receipts
  without aliasing or a `t1 != t2` premise) and derives an `InterveningCheckout`
  strictly between their modification-order timestamps on that stack's exact
  bitmap word and log identity, witnessing an exact `WordOp::Checkout`
  transition on `idx & 63` in both the modification log and the physical atomic
  history. Neither an adjacent index nor a different stack or generation can
  supply that witness, and callers supply no prebuilt history.
- Without an intervening checkout of `idx`, `FreeIndexStack::no_checkout_refuses_duplicate`
  proves a later in-range return of `idx` must return `false`, observe a clear
  bit, install nothing, and leave the bitmap word unchanged.

The bitmap observation is absent for an invalid index. For an in-range
index the observed checkout bit determines acceptance. Only an accepted
reservation reaches the selector. On rollover, preparation carries that
same reservation and stamped selector observation into the
[cohort retry loop](banked-lifo-storage.md). The successful CAS on either
path identifies the installed index. A concurrent pop can consume the
publication before push returns.

[Checked clients](../../tests/unit/pool/free_index_stack/public_clients.rs)
and [dispatch checks](../../tests/unit/pool/free_index_stack/dispatch.rs)
start strictly from the public constructors with no private internal knowledge
and verify the first pop from empty and full stacks, LIFO order across
bitmap words,
a fresh return followed by immediate duplicate refusal, successful checkout
and reuse of that index, and the private-to-shared transition. The shared
client makes an actual checkout attempt between its two returns and derives
the intervening history witness when both returns succeed. Further checks
cover duplicate refusal without assuming
`no_checkout_between` (for both adjacent timestamps and intervening same-word
operations on another index), and distinct checkout timestamps across shared
pops.

The public push receipt projects its cohort retries, selector edits,
initial occupied records and new claims. Each retry is covered by
a selector edit, a possible return from the starting inventory or one
of the two changes enabled by a new claim. A duplicate refusal has
zero publication retries. The [system bound](banked-lifo-progress.md)
relates cohort retries to returned banked operations given complete
execution prefixes. The proof client checks a successful push and
positive pop together. A clear omission flag implies the two-call
bound. A set flag identifies an unmatched event in the checked retry
prefixes or retained inventory snapshots. Other interference can go
unflagged. Two private empty pops establish the bound with the flag
clear. An individual producer can lose every race.

The [native stack checks](../../tests/free_index_stack.rs) exercise both
zero-capacity constructors, ascending removal across word boundaries and
LIFO reuse. A [reader rollover check](../../tests/unit/pool/banked_lifo.rs)
holds a reader on each bank and checks that the cohort path can still
return all four indices in order.
