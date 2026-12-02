# Cells & Views

Control-plane topology and routing structures -- a `LatticeVertex`'s `RoutingState`, a `LatticeEdge`'s `ParentRef`, a CPU's `CacheRef` in `CacheDirectory`, and a `Lake`'s attached `Generation` -- are read by every worker on every frame and mutated only during cold lifecycle events (startup, topology rebalance, attach/detach, shutdown). In the upstream Java runtime, writers publish replacements with `setRelease` or `volatile` writes while the garbage collector keeps superseded objects alive for in-flight readers.

RustEE replaces GC-backed volatile fields with **cells and views** ([`euhedral-core/src/flow_control/views.rs`](../../../euhedral-core/src/flow_control/views.rs); design rationale in [`docs/superpowers/specs/2026-10-29-cells-and-views.md`](../../../docs/superpowers/specs/2026-10-29-cells-and-views.md)): wherever threads meet to hand off changing state, a lock-free MPSC queue per reader carries the update into a thread-local view.

## Why Epoch Reclamation Was Rejected

An epoch-based `Published<T>` cell with per-thread announcements and process-wide memory barriers was prototyped and benchmarked (`412-414 M ops/s` in `high_contention_throughput`), then discarded: it required ~1,500 lines of subtle `unsafe` platform barrier and retirement-list code. Per-reader MPSC mailboxes with `Arc` reclamation achieve zero read-side locks, zero atomic RMWs, zero fences, and trivial soundness through standard `Arc`/`Weak` ownership.

## Architecture of `Views` and `Cell<T>`

```text
Cold Writer (LifecycleMutex<Store>)                  Worker / Reader Thread (Thread-Local View)
-----------------------------------                  ------------------------------------------
UpstreamRegistry::set_cell(&cell, val)               Start of worker cycle (`ViewHandle::refresh`)
  1.HotScope::leave() -> store.lock()                  or outermost `with_view` call:
  2.store.values[id] = val                             1. Load `state.dirty` (`Acquire`):
  3.For each registered Reader:                           - `false` -> fast return (0 RMWs, 0 locks)
      - Evict if Light/AutoFull &                         - `true`  -> drain single-consumer `MpscQueue`
        mailbox.size_long() > LIGHT_BACKLOG (1024)                     batch into `values: Vec<Entry>`
      - mailbox.offer(Update { cell, epoch, slot })    2. `view.get(&cell)`:
      - reader.state.dirty.store(true, Release)           - Check `entry.epoch == cell.epoch`
  4.Drop replaced Option<Value> OUTSIDE lock              - Return `&*entry.raw_ptr.cast::<T>()` directly
```

### Cell Allocation and Epoch Reuse Protection

- `UpstreamRegistry::cell<T>()` allocates a `Cell<T> { id: usize, epoch: u64, views: Arc<Views> }`.
- `NEXT_CELL_EPOCH: AtomicU64` (starting at `1`; `0` is reserved for `Entry::EMPTY`) assigns a globally unique monotonic epoch across all registries in the process.
- When `Cell<T>` drops, `Views::free(id)` assigns a fresh `NEXT_CELL_EPOCH` to `store.epochs[id]`, broadcasts `None` to all readers, pushes `id` onto `store.free`, and drops the replaced `Arc` **outside** `store.lock()` (because dropping the last `Arc<RoutingState>` can acquire vertex lifecycle locks).
- If a new `Cell<U>` reuses `id` before a reader inside an outer `with_view` has drained its mailbox, the reader's stale `Entry` has `entry.epoch != cell.epoch`, preventing type confusion or stale-cell reads.

### Three Reader Tiers (`Full`, `Light`, `AutoFull`)

| Reader Kind | Who Uses It | What `Slot` Holds | Steady-State Read Cost | Idle Reclamation Behavior |
|---|---|---|---|---|
| `ReaderKind::Full` | Lattice workers (`register_reader` / `ViewHandle`) | `Slot::Full(Arc<dyn Any + Send + Sync>)` + cached `raw_ptr: *const ()` | **Zero** locks, **zero** atomic RMWs, **zero** `Any` downcasts, **zero** TLS lookups via `ViewHandle` (or 1-entry `FastView` TLS cache) | Drains every cycle; worker parks are timed, bounding retirement delay to one park interval. |
| `ReaderKind::Light` | Unregistered external threads (`0..64` reads) | `Slot::Light(Weak<dyn Any + Send + Sync>)` | Drains if `dirty`, then `Weak::upgrade()` (`1` atomic RMW pair for call duration). If dead, re-drains once. | Holds only `Weak`, so an external thread that offers once and sleeps forever **never** pins a retired `RoutingState` or blocks `close()`. |
| `ReaderKind::AutoFull` | Sustained external producer threads (`>= 64` reads) | `Slot::Full(Arc<...>)` + `raw_ptr` | Promoted in place with zero allocations at `PROMOTE_THRESHOLD` (`64` reads); identical zero-RMW read path to `Full`. | Evictable (`is_evictable() == true`): if the thread goes idle and its mailbox exceeds `LIGHT_BACKLOG` (`1024`), `Store::replace` sets `evicted = true` and drops its `Reader` entry; a future read transparently rebuilds from `Store`. |

## Critical Safety and Lifecycle Rules

1. **Nested `with_view` calls must never drain.** Draining replaces entries in `ViewState::values` and drops old `Arc`s. Draining inside a nested `with_view` would invalidate `&T` references borrowed from an outer `with_view` on the same stack. Only `ViewHandle::refresh()` (between worker cycles) and outermost `with_view` scopes drain the mailbox.
2. **Same-thread write visibility.** When a thread calls `set_cell` and then immediately reads via `with_view` on the same thread, `dirty` was set `true` by `Store::replace`, so the outermost `with_view` drains its own mailbox immediately and observes its own write.
3. **Breaking `Arc` reference cycles with `Weak` wrappers.** `CacheDirectory` (`CacheRef(Weak<ControlPlaneCache>)`) and `LatticeEdge` (`ParentRef(Weak<dyn LatticeNode>)`) intentionally store `Weak` inside `Cell` rather than strong `Arc`:
   - `ControlPlaneCache` owns an `Arc<CacheDirectory>`; storing `Arc<ControlPlaneCache>` in the directory's cells would create an immortal cycle.
   - Parent `LatticeVertex` generations hold strong `Arc<dyn LatticeNode>` handles to child nodes; child edges storing strong `Arc`s back to parents would likewise leak both.
   - Climbing an edge or stealing from a peer cache therefore pays one `Weak::upgrade()` per hop, which happens only on cache misses/steals rather than per pushed frame.
4. **Thread-exit destructor safety (`ReaderContext`).** When a thread exits and `ThreadView::drop` runs inside TLS teardown, it removes the reader from `Store::readers` and drops remaining `values` and `mailbox` updates inside `ReaderContext::enter()`. If dropping the last `Arc<RoutingState>` triggers deferred clone retirement (which waits for worker termination), `LatticeVertex` detects `ReaderContext` / frame-path execution and dispatches the blocking retirement onto a dedicated background thread rather than deadlocking TLS destruction or stalling a worker.
