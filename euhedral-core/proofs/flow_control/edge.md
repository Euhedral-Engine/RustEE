# Downstream publication

The inline slot starts empty. An acquire compare-and-exchange hands the cell's
uninitialized permission to one installer. A refused installation returns
the original value. The installer initializes the cell and records its
permission and release view with a sequentially consistent ready store.
An acquire observation of ready identifies that store and its initialized
payload.

A narrow trusted borrow uses the acquired publication to return a reference
bounded by the slot's lifetime. The slot stays immutable after publication.
The native destructor has exclusive access and supplies the terminal
invariant state and its publication view. Checked teardown derives the final
tag from that state and consumes the cell permission to take the original
payload only when the tag is ready.

# Closure and notification

Separate one-shot flags admit a closer and a receiver notification. Each
sequentially consistent swap transfers its transition right only on the
change from false to true. The flags retain their acquire, relaxed, and
sequentially consistent read orders.

The winning close fences before reading the ready tag. The successful receiver
installation checks closure after publishing ready. If both reads missed, the
sequentially consistent order would place ready before the closure check, the
closure check before the closing swap, the swap before the fence, and the
fence before ready. This contradicts the strict order. An installer that
observes closure carries its publication view into the payload read so that it
observes its own ready store. Both paths select an eligible receiver from
the acquired target and use the same notification flag. The callback winner
returns the flag's exclusive transition right. The paired proof rules
out two callback winners.

# Frame handoff

A frame can enter the downstream dispatch only after a relaxed closure read
observes the open value and an acquire tag read obtains the installed target.
The handoff moves the original frame into that dispatch. An edge that finds
no target takes the plain drop path.

# Link topology

Parent and downstream links must form acyclic paths within one registry.
Both link operations reject identical endpoint edges before publishing a
link. The downstream operation applies that check at each edge it visits.
Callers must prevent cycles involving distinct edges, including when wiring
links concurrently.

For custom nodes, topology reasoning assumes that repeated calls to `edge`
identify the same edge and that an override of `fast_node_erased` represents
the same node and edge. Built-in nodes supply these associations directly.

The paired notification proof assumes the selector accepts the installed
receiver and that the successful attachment and winning close are the only
callers of its notification flag. Every attempted notification identifies
the first winning transition, including an attempt that lost. Callback
completion assumes that the winning callback returns normally.

The in-view handoff carries an opaque relaxed sample from its closure flag, the acquired
publication stamp, and the original frame into dispatch. The public
`push_downstream` traversal remains native and uses the verified live
lookup at each edge.
