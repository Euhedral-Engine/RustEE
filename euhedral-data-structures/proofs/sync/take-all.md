# TakeAllStack

An intrusive push owns its node's link until its release compare-and-exchange
publishes that node. Under `not(loom)`, all public [`Link`](../../src/sync/take_all/link_access.rs),
[`TakeAllStack`](../../src/sync/take_all/operations.rs), and [`Taken`](../../src/sync/take_all/checked.rs)
operational methods (`Link::{new, default}`, `TakeAllStack::{new, default, reopen, sealed, push, seal}`,
`Taken::{next_owned, Iterator::next}`) are verified directly in `proven` code. Verified callers of
`unsafe fn push` supply the node's `LinkLease`, `ViewSeen`, and `FreshLink` reservation right via
ghost/tracked arguments, and callers of `unsafe fn reopen` supply the epoch `Reset` and `ViewSeen`
directly rather than conjuring them inside a trusted wrapper. A failed exchange gives the next
observed head and leaves the link with the push. If the push discovers a seal, it restores the
original link before handing back the node. Per-node link ownership excludes aliasing among
in-flight offers and admitted nodes. Each push spends its reservation right on its single offer,
so one lease cannot be offered twice.

The winning acquire-release compare-and-exchange closes the stack and acquires
all the link permissions in the admitted chain. Each intervening pointer
update carries the view it read as well as the newly published link. The
taken list carries a type invariant over its owned chain, borrows the node's link
before mutating its state so unwinding in `Linked::link` leaves the list valid,
reads each link under `no_unwind` permission access before releasing that node,
and yields the nodes newest first via both `Iterator::next` and `next_owned`.
The owner must iterate the list to recover its intrusive nodes.

Every seal attempt holds an exclusive ticket. A successful exchange consumes
that ticket, records its identity in the durable receipt, and hands the chain
to that attempt. The receipt names the seal write, the reason, and the admitted
sequence with pointer provenance. A later seal in the same generation returns
an empty list and the same receipt. An ordered read that has seen the seal
write observes that reason while the generation is current. A racing read
can still see an open head. A refusal returns the
original link permission and pointer value. Each list step returns the
same pointer submitted by the pusher, with the link permission for that node.

Addresses identify the corresponding live pointers within a generation.
The native pointer compare-and-exchange checks addresses, and head history
preserves the provenance of the actual pointer it read.

Reopening needs an empty stack and an ordered handoff. Previous access must
complete before the release store, and later users must acquire the new
generation before using the head. A fresh empty stack can also reopen.
Tracked access and reset permissions ensure that a checked operation cannot
carry a read receipt across reopening. The reopen receipt names the actual
release write, its view, and the successor generation.

The reviewed Rust boundary supplies the live reference's acquired view,
the exclusive link authority from the unsafe push contract, stable link
identity, and cleanup of an access scope during unwind. The checked paths
use the actual pointer operations and link cells. Each link stores a
transparent pointer word. The word can cross threads while access to its cell
and its pointee remains under their separate permissions. The taken list
stays with its sealing thread. The Loom configuration uses modeled atomics
and cell accesses.
