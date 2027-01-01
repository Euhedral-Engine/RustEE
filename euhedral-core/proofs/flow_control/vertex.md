# Vertex routing

Routing reads one immutable table generation from the current registry view.
The verified dispatcher applies the routing choice to that generation's dense
dispatch slice. It hands the resulting entry and the owned frame to the
downstream adapter. An absent route returns that frame to the caller.

The default router maps the header hash with multiply-high. The socket router
prefers the origin socket for socket-local and cache-local frames. The core
router prefers the origin core for cache-local frames and rotates the fallback
hash by 31 bits. The header policy decoder uses the packed policy bits. Origin
fields are read only when the policy prefers the origin. The verified selector
decodes the packed origin and uses the same inverse index array that mapping
construction fills. If the origin is inactive or absent, the selector uses
the hash; its index is in bounds for every nonempty table.

The direct frame header borrow and its field reads, registry view acquisition,
and placement policy effects remain native. The native code checks the custom
routing result against the selected generation. Dispatch guarantees the
arguments at the adapter boundary. Downstream progress and eventual delivery
depend on the callback and the topology. Multi-hop traversal depends on an
acyclic topology.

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
