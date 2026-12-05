# Sequencing and Fan-In

[`Sequencer`](../../../euhedral-graph/src/sequencer.rs) restores offer order after parallel execution, and an atomic countdown joins parallel branches.

## Out-of-Order Execution, In-Order Conclusion (`Sequencer`)

Frames that wait for a timeline marker or a deadline are held by a [`WorkPool`](work-pool.md). Order between quanta, or between frames of different routing hashes, is not kept by the pool or the stage graph: put a `Sequencer` after the work when the results must conclude in offer order.

[`Sequencer`](../../../euhedral-graph/src/sequencer.rs) takes items in admission order from any thread and never refuses one. Frames may execute in any order on any worker. The conclusion callback sees them in admission order. It must be non-blocking (typically it offers the next frame).

Two entry styles:
- **Custom [`Entry`](../../../euhedral-graph/src/sequencer.rs):** Embed a [`Progress`](../../../euhedral-graph/src/sequencer.rs) in your own struct, call `sequencer.offer(entry)` on admission, mark it ready or abandoned when the work ends, and call `sequencer.drain()`. If an entry fails or is canceled, you must mark it abandoned and call `drain()`, or the sequencer stalls at that entry.
- **[`Ticket`](../../../euhedral-graph/src/sequencer.rs) / [`Slot`](../../../euhedral-graph/src/sequencer.rs):** Build `Sequencer::ordered(emit)` and call `let slot = sequencer.register()`. Finish with `slot.complete(value)` from any thread. Dropping a `Slot` without completing it abandons the ticket and unblocks later entries.

## Joining Parallel Branches

Joining `N` parallel frames needs no dedicated type:

1. Allocate shared state holding one output slot per branch and `pending: AtomicUsize` set to `N` before offering any branch.
2. Each branch writes only its own slot in `execute`.
3. In `do_finally` and `do_finally_with_error` (so failed or killed branches count too), call `state.pending.fetch_sub(1, Ordering::AcqRel)`.
4. The branch whose `fetch_sub` returns `1` sees all the writes and offers the continuation frame.
