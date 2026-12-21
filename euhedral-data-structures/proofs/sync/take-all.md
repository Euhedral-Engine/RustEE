# TakeAllStack

An intrusive push owns its node's link until its release compare-and-exchange
publishes that node. A failed exchange gives the next observed head and leaves
the link with the push. If the push discovers a seal, it restores the original
link before handing back the node. Per-node link ownership excludes aliasing
among in-flight offers and admitted nodes.

The winning acquire-release compare-and-exchange closes the stack and acquires
all the link permissions in the admitted chain. Each intervening pointer
update carries the view it read as well as the newly published link. The
taken list reads each link before releasing that node and yields the nodes
newest first. The owner must iterate the list to recover its intrusive nodes.

Each generation has a single winning seal receipt, which records the admitted
sequence. The head proof associates actual read and write timestamps with the
generation. Within it, an address match identifies the same pointer because
admitted nodes stay live. The native pointer compare-and-exchange alone
establishes only address equality.

Reopening needs an empty stack and an ordered handoff. Previous access must
complete before the release store, and later users must acquire the new
generation before using the head. A fresh empty stack can also reopen.
Tracked access and reset permissions ensure that a checked operation cannot
carry a read receipt across reopening.

The reviewed Rust boundary supplies the live reference's acquired view,
the exclusive link authority from the unsafe push contract, stable link
identity, and cleanup of an access scope during unwind. The checked paths
use the actual pointer operations and the actual link cells. The Loom
configuration uses modeled atomics and cell accesses.
