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
decodes the packed origin and uses the verified inverse index in that same
immutable generation. An active origin selects the slot of its downstream ID.
An inactive or absent origin falls back to the hash. Each built-in router
selects an in-bounds slot in every nonempty generation.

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
for its ID. Inactive IDs have no handle. Private fields keep the canonical ID
order, inverse indexes, and dense dispatch entries together through delivery.
Dense storage reserves capacity for the active count, including sparse mappings.
The generation retains the vector's capacity word and any allocator rounding.
The mapping preflight and table contracts compose with generation reservation
before publication.

## Placed pulls

A frame handed over by an upstream is forwarded once to the local consumer
or the vertex router according to the native placement and locality
decision. On the router branch, the recorded result is the result returned
by that route. The handoff proof places no bound on what a custom source
may pull or push, and claim ownership depends on the interceptor and upstream queue protocols.

## Routing retirement

A live routing generation holds a parent identity. A downstream edge admits
one such parent at a time. New generations of the same vertex can keep using
it while any of that vertex's generations routes to it. A refused reservation
releases each edge acquired during that attempt. A previously held reservation
survives the refusal.

The last release under a live vertex permanently retires an edge before
starting its downstream close. The close runs outside the lifecycle lock.
While the vertex is live, close retirements wait for all registered generation
references and pending downstream closes, including on reentry. Dropping the
last vertex owner hands off pending callbacks to a thread immediately. Held
generations retain their identities until release and then leave downstreams
alone.

Remapping reserves its generation before setting parent links. Its final
publication checks the close flag under the registry's publication lock.
Closing sends an empty generation through the same lock. Once reservation
succeeds, the call reports acceptance even if close wins publication. The
unpublished generation releases its reservations through ordinary retirement.

## Upstream registration

Registration reserves the right to count an interceptor before offering it to
worker queues. Completion before reservation skips both count updates. If
completion wins during registration, registration balances its increment.
A successful reservation provides the one permit to increment. The increment
returns a distinct linear obligation for the count. A refused reservation
provides neither permit nor count. The first
completion of a settled registration takes the obligation and uses it to
decrement. Publication unwind runs that same completion transition and
schedules source release when it wins. Observers can sample the counter during
settlement. Close ends the attachment drain wait and completes an attachment
that reaches the registration decision after close.
