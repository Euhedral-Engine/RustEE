# Intrusive lists

The [list head](../../src/collections/intrusive_list.rs) records its endpoints,
length, membership, and order. Given a consistent store, push, pop, unlink,
and moves update the selected slot and exactly the affected neighbors.
Same-end moves validate the current endpoint and its adjacent link before
succeeding. A refusal leaves the head and slot values intact when the
store and link selector meet their contracts.

Clear validates the whole chain before detaching its members. Append
preserves both lists' order and transfers source membership in order.
An empty destination checks both source endpoints and swaps heads in
constant time. A populated destination checks its tail and the full source
chain before rewriting links. The
[chain proofs](../../src/collections/verus/intrusive_list.rs) relate those checks
to the actual visited slots and resulting links.

Verified storage implementations cover `Slab`, slices, and vectors.
A custom `SlotStore` must provide stable, distinct indices and write a
mutable borrow back to its original slot without changing other slots.
A link selector must return normally, select the same field throughout an
operation, and limit writes to the returned borrow. The proof checks the
selector's call preconditions and accounts for its writeback. Each operation
requires a valid store and a selector that picks the specified link field.
A [verified caller](../../tests/unit/collections_client.rs) derives both
conditions for two lists in one slab. The second head refuses to unlink
the first list's middle node, leaving both its own head and all slots
unchanged. The owner then removes that node and pops the two endpoints.

Equality includes the head's identity. Two independently created empty
heads compare unequal. Use `is_empty()` to test for an empty list.
The contracts preserve the head's identity during unary operations and
record the exchange on append into an empty head. A verified caller can
use an unchanged slot's frame or carry another list's consistency through
an update to disjoint slots. Double-ended iteration yields the exact slot
order when the store and selector agree with the list. Its lower size hint is zero and its upper bound is the
remaining recorded length. On a mismatched store, iteration can yield a
recorded slot before stopping in that direction.

The [identity comparison](../../src/collections/intrusive_list/trusted.rs) uses
`Arc::ptr_eq` on two live allocations. Proof-only fractional resources
distinguish identity generations. Each head allocates its identity once,
and each retained link keeps it alive after its head drops. A verified
caller can borrow the link's witness to prove that a newly constructed
head has a distinct identity. The allocation
test covers push, move, unlink, append into empty and populated lists,
clear, and reuse without further allocation. The [iterator check](../../tests/unit/collections/intrusive_list.rs)
uses a different store with detached links. Each direction visits its
starting endpoint once and stops.
