# Vertex routing

Routing reads one immutable table generation from the current registry view. The
slot index and dense dispatch slice travel together. The verified lookup
selects exactly that slice entry when the index is in bounds. Dispatch hands
that entry and the owned frame to the downstream adapter. An absent route
returns the original frame.

The default router maps the header hash with multiply-high. The socket router
prefers an active origin socket for socket-local and cache-local frames. The
core router prefers an active origin core for cache-local frames and rotates
the fallback hash by 31 bits. Both hash operations produce an in-bounds index
for every nonempty table and zero for an empty table.

Frame header access, registry view acquisition, placement, and downstream
callback behavior are native boundaries. The custom routing result is checked
against the selected generation. Dispatch guarantees the arguments at the
adapter boundary. It makes no guarantee about progress or delivery inside a
downstream callback. Multi-hop traversal depends on an acyclic topology.

## Mapping construction

Installation runs only after the native identity preflight accepts every
active edge. Active edges must share the vertex's registry and differ from
its own edge. Custom nodes supply stable edge and dispatch identities at
that boundary.

Materialization takes distinct, in-range downstream IDs and gives each ID
one inverse index. Each dense slot corresponds to the handle pair resolved
for its ID. Inactive IDs have no handle. The mapping preflight and table
contracts end before publication. Registry publication and generation
retirement depend on the lifecycle protocol.

## Placed pulls

A frame handed over by an upstream is forwarded once to the local consumer
or the vertex router according to the native placement and locality
decision. On the router branch, the recorded result is the result returned
by that route. The handoff proof places no bound on what a custom source
may pull or push, and claim ownership and live-handle accounting depend on
the interceptor and registry protocols.
