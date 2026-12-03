# Completions, Sequencer & Lakes

## `Completions` (`src/completions.rs`)

[`Completions`](../../../../euhedral-graph/src/completions.rs) is a `LatticeSource` emitting continuation frames once device markers (`after_marker`), deadlines (`at`), retirement cells (`after_retired`), cheap queries (`after(Ready)`), or result-bearing pollables (`register(Pending)`) finish.

### Hand-Out vs. Reap Key-Frame Split

- **`request` and `pull` never scan pending operations.** They enter the source's `SourceCell` (`try_enter`; if held during a `request`, the caller banks demand, sets `request_pending`, and lets the active holder push before releasing) and hand out already-ready continuations up to demand.
- While operations wait and the source's poll key frame ([`KeySlot`](../../concurrency/synchronization-primitives.md), paced by `KeyPacing`) is at home, `request` pushes the unordered key frame (costing `1` frame of demand; `pull` never pushes or hands out the key frame).
- The key frame's `execute` calls `Completions::reap()`, scanning pending registrations once and moving completed continuations into the ready queue, then homes itself in `recycle`. Outside a lattice, callers drive `Completions` manually by calling `reap()` followed by `pull(...)`.

### Per-Hash Ordered Chains vs. Timers and `Pending`

- **Ordered chains:** Registrations whose continuation frames are ordered (`header.is_ordered()`) and share a `routing_hash` link into a per-hash FIFO chain inside a reused slab. `reap()` queries **only the head** of each chain (advancing to the next entry in the same scan if the head completed, stopping at the first incomplete entry) so entries waiting behind a head cost zero polling and a lane advancing mid-scan can never emit a later registration ahead of an earlier one.
- **Cancellation of chain heads & timers:** If any waiting frame's `kill_switch` is set (`!frame.is_alive()`), the next visit drops any `Ready` token and emits the dead continuation immediately (so the executor runs `do_finally` and unblocks the rest of an ordered chain or frees a timer slot hours early). An unkilled chain head whose condition never arrives holds its chain indefinitely -- nothing times it out.
- **Timers (`at` -> `TimerHandle`) and `Pending`:** Timers sit outside chains (a single `now()` reading per `reap` cannot complete earlier/later deadlines out of order; timers due in the same `reap` emit in registration order). `TimerHandle::cancel()` sets an atomic flag that removes the timer on the next poll without waiting for its deadline (dropping `TimerHandle` without `cancel()` leaves the timer armed). `Pending` yields no frame until done, so it has no chain until yielded.

### Weak `LanePool`, `leaked_unreached`, and Mandatory Teardown Order

`Completions::new(&lanes)` stores `Weak<LanePool>` so the application -- not whichever worker drops the source last -- destroys device streams on its own thread. **Violating the teardown order leaks frames and device holders by design:**

1. **Drain pending markers first:** Poll/run until `completions.pending() == 0` (and for `StageGraph`, `graph.live() == 0`).
2. **Complete `Completions` (`completions.complete()`):** Appends a `Closed` sentinel to the incoming MPSC queue, completes `DownstreamSlot`, and stops pushing poll key frames. Registrations landing *behind* `Closed` (racing `complete()`) are given up (dead-letter queue or plain drop, no lifecycle method) on the next `reap`, add-side sweep, or final drop (registering *after* `complete()` returned is refused: the registration method returns `CompletionRefused` with the frame and inputs untouched). Entries *ahead* of `Closed` stop receiving automatic poll frames and remain until manually `reap`ed or dropped.
3. **Drop `Arc<LanePool>`** (mind struct field and `let (a, b)` declaration order: Rust drops variables in reverse declaration order and struct fields in forward declaration order, and keep any `as_queues()` / `SharedLanes::queues` view alive as long as the typed pool it views!).
4. **Release backends and the GPU.**

**Why unreached markers are leaked (`leaked_unreached`):** Whenever a marker registration is swept, or dropped while its marker has not been observed reached -- including **every** pending marker registration once `Weak<LanePool>` can no longer upgrade -- `Completions` intentionally calls `mem::forget(frame)` and increments `leaked_unreached()`. Running `do_finally` or `drop` on that frame could free host/device buffers that an active GPU stream is still reading or writing! The same holds for unarrived `RetireCell` registrations on final source drop.

Three residual subtleties to remember when modifying `completions.rs`:
- `reap()` upgrades `Weak<LanePool>` at the first marker entry of a scan and drops that `Arc` at the end of the scan; if the owner drops its last `Arc<LanePool>` during that microsecond window, the polling worker runs the pool's `Drop`.
- Pending frames inside `Completions` may themselves hold strong `Arc<LanePool>` clones (`StageGraph` frames do).
- `Completions::pending()` decrements as soon as a frame is handed out, *before* the worker finishes running that frame's `execute`/`do_finally`.

---

## `Sequencer` and Fan-In (`src/sequencer.rs`)

[`Sequencer<E: Entry>`](../../../../euhedral-graph/src/sequencer.rs) (Loom-modeled in `sequencer::loom`) executes items in arbitrary parallel order and concludes them in strict `offer` order with zero locks and zero steady-state allocations when entries are pooled:

- **Order queue & readiness word (`Progress`):** `offer(entry)` pushes onto an unbounded `MpscQueue` (never refuses). Each `E` embeds `Progress` (`Pending`, `Ready`, `Abandoned`): finishing writes payload fields and stores `Ready` (`Release`); `drain()` loads `Progress` (`Acquire`). An `Abandoned` entry counts as ready and concludes without invoking the value callback -- callers **must** abandon killed/failed entries, or the sequencer head stalls forever waiting for them (`Sequencer::ordered` returns `Slot` handles over heap-allocated `Ticket`s that auto-abandon on `Drop`).
- **Single-drainer `wip` loop & panic propagation:** `drain()` runs `if wip.fetch_add(1, SeqCst) != 0 { return; }` and drains the contiguous ready prefix at the head of the `UnsafeCell` single-consumer queue, subtracting `missed` via `wip.fetch_sub(missed, SeqCst)` so completions arriving mid-drain force another pass before the winner exits. If a conclusion closure panics, `catch_unwind` records the first panic payload, **continues draining** remaining ready entries so subsequent slots are not stranded, and `resume_unwind`s on the draining thread once the drain finishes (or logs via `log::error!` if already unwinding).
- **Lock-free fan-in (no dedicated `Join` type):** Parallel branches share a struct containing plain `UnsafeCell` / `Owned` output slots and `pending: AtomicUsize` initialized to `branch_count` before publishing the branches. Each branch writes its slot and runs `if pending.fetch_sub(1, Ordering::AcqRel) == 1 { ... }` inside `do_finally` (guaranteed to run once even if killed or failed); the `AcqRel` release-sequence chain makes every branch's writes visible to the final branch.

---

## `Lake` and `IdleWatch` (`src/lake.rs`)

[`Lake`](../../../../euhedral-graph/src/lake.rs) pools ready frames of one class across `N` single-partition `QueueIngestSink`s routed by `routing_hash` (preserving order per hash while spreading distinct hashes across sinks):

- **Unit admission (`admit` / `fork` / `UnitGuard`):** Frames may be offered **only** while at least one unit is active. `admit()` increments `accepted` via CAS (checking the high `CLOSED` sign bit set by `complete_gracefully()`) *before* calling `attach()`, ensuring `IdleWatch` cannot detach the generation concurrently being admitted. `UnitGuard::fork(&self)` increments the active count for child work even after `complete_gracefully()` closed external admission.
- **Hot `offer` via `Cell<Generation>`:** `offer(frame)` reads `generation: Cell<Generation>` from the thread's lock-free `View`. If the sink refuses because an idle generation just detached, `offer` calls `attach()` and retries on the newly attached generation.
- **Busy periods & `IdleWatch` detach:** When `idle_release > Duration::ZERO`, each attached `Generation` includes an `IdleWatch` source owning a single `KeySlot` detach frame. When the last `UnitGuard` drops, `terminated` stores `idle_since_ns` (`SeqCst`) **before** decrementing the active unit count to zero; `IdleWatch::request` reads the active count *before* `idle_since_ns` (preventing stale-timestamp races) and, once `idle_release` elapses, pushes its key frame whose `execute` leaves `HotScope`, acquires `attach_lock: LifecycleMutex<()>` (`LIFECYCLE(G7)`/`G8`), clears `generation` to `None`, moves the set to `retiring`, and calls `complete_gracefully` on the sinks so an idle lake imposes **zero** per-cycle poll overhead on lattice workers. Setting `idle_release = Duration::ZERO` keeps sinks attached for the life of the lake.

### `Lake<S: LakeShard>`: `FrameLake` and `WorkLake`

The lake is a shell over its shards: admission (`Admission`), the `Generation` view, `IdleWatch` and attach/detach live once in `lake.rs`, and a shard implements `LakeShard` (`delegate`, `offer(frame)`, `complete_gracefully`, `abort`, `is_complete`). `FrameLake` (`Lake`'s default parameter, so `Lake::new` is unchanged) shards over `QueueIngestSink`. `Lake::publish` is the one offer loop (read the set, offer to the shard the hash picks, re-attach when the set detached underneath); `offer` and `offer_work` are closures over it.

[`WorkLake<W, F>`](../../../../euhedral-graph/src/work_lake.rs) shards over `WorkShard<W, F>`, a `LatticeSource` built from existing parts:

- **Ready lane:** a `QueueIngestSink` holding frames that already exist. It keeps the banked demand and does the delivery, so ready frames are delivered first. It is attached through a thin receiver (`Through`) that passes the shard, not the inner queue source, to the lattice's receiver.
- **Work lane (`WorkLane`):** an `MpscQueue<W>`; any thread appends. It belongs to the lake, one per shard index, and every generation's shard at that index shares it (`Lake::with_shards` gives `make_shard` the index). Its consumer and a `FrameManager<W, F>` (pooled frames, refilled through the factory) sit in a `SourceCell`, so one shard pops the lane at a time: a second shard's `request` finds it entered and leaves it. A shard retiring on idle detach therefore leaves its queued items, and one pushed in the instant it retired, to the next shard of that index.
- **`request(demand)`** makes frames of queued items for `ready.demand() + demand - ready.size()` (saturating, at most the queued items), offers them behind the ready frames, then asks the ready lane to deliver. **`pull`** is the ready lane's pull and makes no frame.
- **Finishing:** `complete_gracefully` (or the lattice completing the shard) refuses new items; `request` goes on materializing until the work lane is empty, then calls the ready lane's `complete_gracefully`. `ready.complete_gracefully()` only sets the lane's finish flag; the lane closes in its own source's `pull`/`request` drain, which the interceptor's claim runs one worker at a time ("the source sees one worker at a time"). So a frame `request` offered is seen by the drain that follows in the same worker and is never offered to a lane that has already closed. A producer that passed the refusal check just before the shard retired pushes into the shared lane, and the next shard takes the item.
- **Loss:** work is dropped only when the lattice is closed (a completed shard refuses what it still holds) or the lake is dropped (the lake owns the lanes). A caller that wants every item run keeps its unit open until it has sent them, as for frames.
- **Drop:** a shard's undelivered ready frames go through `QueueSource::drop`, which finishes them with `FrameError::Cancelled` in core.
