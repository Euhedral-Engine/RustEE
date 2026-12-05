# Work Pool (`WorkPool`)

[`WorkPool<D, F>`](../../../euhedral-graph/src/work_pool/mod.rs) takes frames from any thread, spreads them over N partitions, holds the ones that must wait, and runs the rest on a lattice's workers. It is thread safe. See its [README](../../../euhedral-graph/src/work_pool/README.md) for the types.

## Use

1. Make a [`WorkPoolSpec`](../../../euhedral-graph/src/work_pool/pool.rs) with the number of partitions, the number of timeline lanes, a `Clock` and a frame factory. Optionally set a frame capacity and a readiness callback.
2. Join the pool to a lattice with `WorkPool::attached(&lattice, spec)`. `WorkPool::unattached(spec)` leaves its `sources()` to be driven by hand.
3. Take a frame with `take_frame(data)`, and `offer(partition, frame)` it, or `offer_by_hash(frame)` to let the frame's routing hash pick the partition. Your own frame types implement `Deferrable`. The pool is also a `FrameSink`: a frame of the pool's frame type that is offered to it lands on the partition its routing hash picks. A frame that implements `Deferrable` says what it waits for: a lane marker (`Wait::Timeline`) or a time (`Wait::Until`). It runs when the wait is over.
4. `with_ordered()` on the spec makes each partition hand out its frames in offer order: a front frame that waits holds the frames behind it, in its own partition only, until it is ready. Order is promised only after submission: a frame offered again goes to the back.
5. `complete()` ends the pool. Later offers are refused.

## Contracts

| Topic | Contract |
|---|---|
| Threads | `offer`, `take_frame` and `complete` may be called from any thread at once. |
| Refusal | An offer to a completed pool, a partition the pool lacks or a lane it lacks returns the frame, untouched. |
| Waiting | Waiting frames are held until the frame says its wait is over; no order is kept between them. |
| Readiness callback | Called once per request of a partition, and may hand the pool more frames. |
| Killed frames | A killed frame is sent to a worker, which skips `execute` and runs `do_finally`. One that waits behind an earlier deadline goes out when that deadline is reached. |
| Ordered | A killed front that waits leaves at once, so a frame that holds memory the timeline still reads must carry no kill flag. |
| Complete | All further offers are refused. The frames it still holds are dropped without running, and nothing of them runs. A frame offered while `complete` runs may stay queued. |
