# Hot endpoints and routing strength

## Routing

`RoutingPolicy::level` maps `Anywhere`, `SocketLocal`, and `CacheLocal` to
0, 1, and 2. The policy type used at runtime is also the type verified by
Verus. Its standard Rust derives have their own reviewed boundary.

## Receiver

Each attempt moves the pending value into the hook. A retry moves exactly the
returned value into the next attempt. The retry trace starts at the input
frame and records each returned retry value through the terminal offer.
Backoff uses the existing spin, yield, and park sequence. The first terminal response ends the retry loop.
`Terminate` gives the returned value to the termination adapter, which converts
it into a frame and kills it. `Cancel` drops the returned value plainly.

The hook, conversion, and frame kill dispatch are native boundaries. The hook
may supply a different value, panic, or keep retrying. Progress depends on the
hook eventually returning a terminal response.

## Source

The downstream word starts empty and accepts at most one successful attachment.
An acquire read of an attached pointer carries the publication view for the
exact allocation. A failed strong comparison keeps custody of the rejected
allocation with the caller. The successful comparison transfers custody to
the source.

The first sequentially consistent completion swap selects the notification path.
It hands an attached link to the retirement adapter, then fires the completion
hook. Further completions observe the completed word and dispatch neither
notification. A competing attachment may have published before completion and
still be registering the upstream. A pusher that acquired the link earlier may
still use it.

The source's native adapter retains the detached link until exclusive teardown.
The slot's teardown receipt identifies the one published allocation and recovers
its custody, whether it is still attached or detached. The receipt binds
that custody to the original publication in the terminal history. Raw link dereferences,
the relaxed retired-pointer store, and selecting that pointer for deallocation
remain native lifetime obligations. The adapter relies on address 8 being
reserved for the completion sentinel. Receiver dispatch, panic containment,
and completion hook execution use their existing native boundaries.
