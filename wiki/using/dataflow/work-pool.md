# Work Pool (`WorkPool`)

[`WorkPool<D, F>`](../../../euhedral-graph/src/work_pool/mod.rs) takes frames from any thread, queues them by partition, holds the ones that must wait, and feeds the rest to a lattice's workers. See its [README](../../../euhedral-graph/src/work_pool/README.md) for the types.

## Use

1. Make a [`WorkPoolSpec`](../../../euhedral-graph/src/work_pool/pool.rs) with the number of partitions, the number of device streams, a `Clock` and a frame factory. Optionally set a frame capacity and a readiness callback.
2. Join the pool to a lattice with `WorkPool::attached(&lattice, spec)`. `WorkPool::unattached(spec)` leaves its `sources()` to be driven by hand.
3. Take a frame with `take_frame(data)`, and `offer(partition, frame)` it. A frame that implements `Deferrable` says what it waits for: a stream marker (`Wait::Stream`) or a time (`Wait::Until`). It runs when the wait is over.
4. `close()` ends the pool. Later offers are refused.

## Contracts

| Topic | Contract |
|---|---|
| Threads | `offer`, `take_frame` and `close` may be called from any thread at once. |
| Refusal | An offer to a closed pool, a partition the pool lacks or a stream it lacks returns the frame, untouched. |
| Waiting | Waiting frames are held until the frame says its wait is over; no order is kept between them. |
| Readiness callback | Called once per visit of a partition, and may hand the pool more frames. |
| Killed frames | A killed frame goes to a worker, which skips `execute` and runs `do_finally`. A killed frame held under a deadline that is not yet due goes out when it reaches the front of that deadline. |
| Close | Every source is completed. Frames the pool still holds are not run. |
