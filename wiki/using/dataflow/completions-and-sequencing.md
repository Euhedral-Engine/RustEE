# Completions, Sequencing, and Fan-In

[`Completions`](../../../euhedral-graph/src/completions.rs) turns non-blocking readiness queries into lattice continuation frames, [`Sequencer`](../../../euhedral-graph/src/sequencer.rs) restores offer order after parallel execution, and atomic countdowns join parallel branches without locks.

## `Completions`

Attach `Arc<Completions>` to a lattice via `ControlPlaneLattice::add_upstream(completions.clone())`. Any thread can register continuations:

| Registration Method | Condition | Behavior |
|---|---|---|
| `after_marker(marker, frame)` | `LanePool::reached(marker)` | Emits `frame` once the device lane passes `marker`. Refused with `CompletionRefused` (reason `NoLanes`; marker and frame returned untouched) if constructed via `Completions::without_lanes()`. |
| `at(deadline, frame) -> TimerHandle` | `Completions::now() >= deadline` | Emits `frame` on the first reap at or after `deadline`. Calling `TimerHandle::cancel()` removes the timer on the next poll; dropping `TimerHandle` without `cancel()` leaves the timer armed. |
| `after(ready, frame)` | `Ready::is_ready()` | Queries a non-blocking [`Ready`](../../../euhedral-graph/src/completions.rs) token once per reap until ready. |
| `register(pending)` | `Pending::poll() -> Option<FrameBox>` | Polls a stateful [`Pending`](../../../euhedral-graph/src/completions.rs) operation until it constructs and yields its continuation frame. |
| `after_retired(cell, frame)` | `RetireCell` populated | Emits `frame` once a shared device lane's callback stores its completion status into [`RetireCell`](../../../euhedral-graph/src/lanes.rs). |

When driving `Completions` outside a lattice (for example in unit tests), call `completions.reap()` followed by `completions.pull(...)`.

### Ordering and Cancellation Rules

- **Per-chain registration order:** Ordered frames (`header.is_ordered()`) sharing a `routing_hash` form a **chain**. Each reap queries only the head of a chain, advancing to the next entry only after the head completes, fails, or is canceled. If the head's condition never arrives and its kill switch is never set, every entry behind it waits indefinitely without timeout. Give independent concurrent operations distinct routing hashes or unordered headers (`randomize_hash`).
- **Timers and `Pending` bypass chains:** Timers are evaluated against a single clock read per reap and emitted in registration order among timers due in that reap (not sorted by deadline). `Pending` entries have no `FrameHeader` until yielded, so they emit immediately upon yielding.
- **Frame cancellation (`kill_switch`):** Setting a waiting frame's kill switch ends its registration on the next source visit (even for a timer hours away or an unreached chain head). For `after(ready, frame)`, the `Ready` token drops *before* `frame.do_finally()` runs. The dead frame is still emitted so the executor skips `execute` and runs `do_finally` to release held resources.

### Required Teardown Order (`Completions` vs. `LanePool`)

`Completions::new(&lanes)` holds its [`LanePool`](../../../euhedral-graph/src/lanes.rs) **weakly** so the pool's owner -- not whichever worker drops the source last -- destroys device lanes on its own thread. Follow this exact shutdown sequence:

1. Stop submitting new marker registrations and let existing ones emit until `completions.pending() == 0`.
2. Call `completions.complete()`. This appends a `Closed` marker and stops pushing poll frames: registrations racing behind `Closed` are given up (dead-letter queue or plain drop, no lifecycle method), while any registrations still ahead of `Closed` are no longer polled automatically. Registering *after* `complete()` is refused: `after`, `after_marker`, `after_retired`, `at` and `register` return `Err(CompletionRefused)` with the frame and inputs untouched.
3. Drop the `LanePool` (when using a typed `LanePool<L>`, bind `let queues = typed_pool.as_queues();` and keep `queues` alive alongside `typed_pool` until `completions.complete()` -- never pass a temporary `&typed_pool.as_queues()` to `Completions::new`, as `as_queues()` allocates a fresh `Arc<LanePool>` whose immediate drop expires `Completions`'s `Weak<LanePool>` and leaks every marker registration).
4. Release the underlying device.

> [!WARNING]
> Declare `completions` *before* `lanes` in structs or tuples if `completions` must drop first, or explicitly drain `pending() == 0` and call `complete()` before `lanes` drops. Once `LanePool` drops, any unreached marker registration still inside `Completions` cannot be observed and is intentionally leaked via `mem::forget` (incrementing `Completions::leaked_unreached()`) because the device may still be reading memory owned by that frame.

## Out-of-Order Execution, In-Order Conclusion (`Sequencer`)

[`Sequencer`](../../../euhedral-graph/src/sequencer.rs) accepts items in strict admission order from any thread (over a growing lock-free queue that never refuses), lets frames execute across workers in arbitrary order, and concludes contiguous ready prefixes in admission order on whichever finishing worker wins the drain claim. The conclusion callback passed to `Sequencer` must be non-blocking (typically offering the next frame).

Choose between two entry styles:
- **Zero-allocation custom [`Entry`](../../../euhedral-graph/src/sequencer.rs):** Embed a [`Progress`](../../../euhedral-graph/src/sequencer.rs) word inside a pooled struct, call `sequencer.offer(entry)` on admission, store readiness/abandonment when work finishes, and call `sequencer.drain()`. **Caller contract:** if an entry fails or is canceled, you must mark its `Progress` abandoned and call `drain()`; otherwise the sequencer stalls permanently waiting for that slot.
- **Heap-allocated [`Ticket`](../../../euhedral-graph/src/sequencer.rs) / [`Slot`](../../../euhedral-graph/src/sequencer.rs):** Build `Sequencer::ordered(emit)` and call `let slot = sequencer.register()`. Complete with `slot.complete(value)` from any thread; dropping `Slot` without completing automatically abandons the ticket and unblocks later entries.

## Lock-Free Multi-Branch Fan-In

Joining `N` parallel frames requires no dedicated synchronization type:

1. Allocate a shared state struct containing plain disjoint output slots (for example `UnsafeCell` or `Option` per branch) and `pending: AtomicUsize` initialized to `N` **before** offering any branch frame.
2. Each branch writes only its own slot during `execute`.
3. Inside `do_finally` (and `do_finally_with_error`, so failed or killed branches still decrement the count), execute `state.pending.fetch_sub(1, Ordering::AcqRel)`.
4. The unique branch whose `fetch_sub` returns `1` observes all prior branch writes via the `AcqRel` release sequence and offers the continuation frame.
