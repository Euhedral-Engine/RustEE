# Completions, Sequencing, and Fan-In

[`Completions`](../../../euhedral-graph/src/completions.rs) turns non-blocking readiness queries into lattice continuation frames, [`Sequencer`](../../../euhedral-graph/src/sequencer.rs) restores offer order after parallel execution, and an atomic countdown joins parallel branches.

## `Completions`

Attach `Arc<Completions>` to a lattice via `ControlPlaneLattice::add_upstream(completions.clone())`. Any thread can register continuations:

| Registration Method | Condition | Behavior |
|---|---|---|
| `after_marker(marker, frame)` | `LanePool::reached(marker)` | Emits `frame` once the device lane passes `marker`. Refused with `CompletionRefused` (reason `NoLanes`; marker and frame returned untouched) if constructed via `Completions::without_lanes()`. |
| `at(deadline, frame) -> TimerHandle` | `Completions::now() >= deadline` | Emits `frame` at or after `deadline`. `TimerHandle::cancel()` removes the timer; dropping `TimerHandle` without `cancel()` leaves the timer armed. |
| `after(ready, frame)` | `Ready::is_ready()` | Waits for a non-blocking [`Ready`](../../../euhedral-graph/src/completions.rs) token. |
| `register(pending)` | `Pending::poll() -> Option<FrameBox>` | Waits for a [`Pending`](../../../euhedral-graph/src/completions.rs) operation to yield its continuation frame. |
| `after_retired(slot, frame)` | `RetireSlot` filled | Emits `frame` once a shared device lane stores its completion status in the [`RetireSlot`](../../../euhedral-graph/src/retire_slot.rs). Used by ordered stages; unordered stages are handed back by the device itself. |

Outside a lattice (for example in unit tests), call `completions.reap()` then `completions.pull(...)`.

### Ordering and Cancellation Rules

- **Per-chain order:** Ordered frames (`header.is_ordered()`) that share a `routing_hash` form a chain. Each entry waits for the one before it to complete, fail or be canceled. If the head never becomes ready and its kill switch is never set, everything behind it waits with no timeout. Give independent operations distinct routing hashes or unordered headers (`randomize_hash`).
- **Timers and `Pending`:** They are not chained. Timers due together emit in registration order, not deadline order. A `Pending` emits as soon as it yields its frame.
- **Cancellation:** Setting a waiting frame's kill switch ends its registration at the next visit, however far off its timer or chain head is. The dead frame is still emitted so the executor runs `do_finally` and releases what it held. For `after(ready, frame)`, the `Ready` token drops before `frame.do_finally()`.

### Required Teardown Order (`Completions` vs. `LanePool`)

`Completions::new(&lanes)` holds its [`LanePool`](../../../euhedral-graph/src/lanes.rs) weakly, so the pool's owner destroys the device lanes. Shut down in this order:

1. Stop submitting registrations and wait until `completions.pending() == 0`.
2. Call `completions.complete()`. After it, `after`, `after_marker`, `after_retired`, `at` and `register` return `Err(CompletionRefused)` with the frame and inputs untouched.
3. Drop the `LanePool`. With a typed `LanePool<L>`, bind `let queues = typed_pool.as_queues();` and keep `queues` alive until `completions.complete()`. Never pass a temporary `&typed_pool.as_queues()` to `Completions::new`.
4. Release the underlying device.

> [!WARNING]
> Declare `completions` before `lanes` in structs or tuples if it must drop first, or drain `pending() == 0` and call `complete()` before `lanes` drops. A marker registration still pending when the `LanePool` drops is leaked on purpose, because the device may still read its memory (see `Completions::leaked_unreached()`).

## Out-of-Order Execution, In-Order Conclusion (`Sequencer`)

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
