# TakeAllStack

## Publication and close

The [release compare-and-exchange](../../src/sync/take_all/head.rs)
that installs a node determines its place in the list. The first successful
acquire-release close takes the complete published chain and records the
reason. It can win while a pusher still holds its link. A later close returns
an empty list and the same reason. An ordered observation of the closing
write sees that reason. A racing read can still see an open head.

A [registered push](../../src/sync/take_all/operations.rs) succeeds exactly
when its node belongs to the closed list for the same generation. If the
close wins first, the pusher receives the reason and recovers its own node
with the original link value. Each failed exchange retains the reservation.
A pusher that has already written the link restores its previous value on
refusal. The closing thread never waits for a reservation.

The [node lease](../../src/sync/take_all/verus/links.rs) carries ownership of
the allocation. The pointer comes from that allocation. The
[link selector](../../src/sync/take_all/link_access.rs) identifies the
field of its stored value. Binding requires the full permission for that
field and visibility of both initializations. Each transfer preserves
the allocation, field identity, and visibility needed for the next access.

A checked preparation reserves the address and link together. It cannot
reserve an address or link already in the list or in another pending offer.
Exclusive access identifies the available addresses and fields, so the
caller can establish preparation for a fresh pair. With shared access,
the push guarantee begins when preparation returns its reservation.
A caller that has recovered a node and observed the closing write can
present that receipt to prove an immediate refusal
without reserving it again. Preparation and receipts add no runtime checks.

The [winning traversal](../../src/sync/take_all/checked.rs) holds the
acquired permissions for every published link. Each pointer update carries
the preceding publication as well as the new link. Native comparison uses
addresses. The head history associates each address with the submitted
pointer's provenance and the identity of its link field. The first close
freezes these associations. Traversal returns each pointer once, newest
first. The remaining nodes keep their original links. The checked
`next_owned` operation also returns the lease for the removed node's
link. The ordinary iterator returns only the pointer and drops the
proof of ownership.

The traversal borrows the link before changing the cursor, so an unwind in
the caller's link accessor leaves the list valid. The caller must iterate the
list to recover every node. Only an exhausted winning traversal can certify
that it has returned the complete chain.

## Ordered reuse

Construction supplies the owner of the first generation and its publication
view. Default construction retains this permission for one extraction. A
default link likewise retains its exclusive permission. A single owner can
track the exact list. Once the owner lends the generation, concurrent callers
can race to publish or close. Every participating worker holds enough
[permission](../../src/sync/take_all/verus/permission.rs) for one live
operation and an optional pending push. The [epoch accounting](../../src/sync/take_all/verus/epoch_access.rs)
conserves those permissions across admission, refusal, publication and exit.

Checkout for reuse occurs after the earlier users finish. The owner must
collect all loans and observe the last head write. A nonempty closed list
also needs the winning traversal's handoff. An unused, empty stack can
reopen directly. A failed checkout returns the unchanged owner. A successful
checkout transfers the owner into the head invariant until the release store
publishes a fresh empty generation. No operation can start in the interval.
The new owner carries the release view into later accesses. A caller that
abandons a loan or an incomplete traversal cannot use it to justify reuse.

## Evidence and boundaries

The [proof clients](../../tests/unit/sync/take_all/ownership.rs) use the
actual link of an allocated four-byte-aligned node. They cover both
constructors, publication and removal of that exact node, refusal after
handoff, a competing close with an outstanding push, and ordered checkout.
A two-node caller constructs a waiter with each link constructor.
Two full permissions establish that their links name different cells.
When the boxes have distinct addresses outside the sentinel range,
the caller takes both submitted addresses, newest first, and recovers
each box with its original field permission. Taking the newer node
leaves the older field in the list. The general handoff result
connects an accepted push to its exact link in the winning list even
when a different closer took the chain.

The verified construction uses the crate's boxed storage permission.
The [Rust boundary](../../src/sync/take_all/raw.rs) checks alignment at
compile time and borrows the selected field of a live node. The allocation
contract guarantees a nonzero pointer. The storage provider must establish
alignment, distinct live addresses and exclusion of reserved sentinels.
Native callers using other storage must keep the node stationary and
live, use the same private field throughout, and order transfers before
and after reuse. In particular, this proof does not establish the lifetime of a
node in an external graph pool. A weak exchange can retry indefinitely
under interference.
