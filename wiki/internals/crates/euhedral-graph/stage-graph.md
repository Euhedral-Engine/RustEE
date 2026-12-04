# `StageGraph` Internals

[`euhedral-graph::stage_graph`](../../../../euhedral-graph/src/stage_graph.rs) executes a validated static DAG (`StageGraphSpec`) once per **quantum** `Q` with **zero locks** (`lock_scanner.rs` forbids naming `lock` or any lock type anywhere in `stage_graph.rs` or `take_all.rs`) and **zero steady-state heap allocations** after pool warm-up.

## Pooled Lock-Free `Run` State (`Owned<T>` & `TakeAllStack`)

`StageGraph` recycles both its per-quantum `Run` state and its polymorphic graph frames (`Stage`, `Retry`, `Boundary`, `Completions`, `External`, `DeviceWork`, `HostWork`, `Retired`, `Retire`) through bounded `MpmcQueue` pools:
- Pool checkout retries `try_lock_consumers` up to `65,536` polls while `size_long() > 0` before allocating a fresh instance, sizing pools automatically to peak concurrency and no higher.
- Inside a `Run`, mutable fields (`quantum: Owned<Option<Q>>`, per-incoming-edge `Owned<Option<Arrival>>` marker slots, per-stage output markers, fixed `ExternalEdge` `QuantumRef` pin slots, and `used_lanes` `AtomicU64` bitmasks -- using `Box<[AtomicU64]>` if a custom pool exceeds 64 lanes) are plain `Owned<T>` cells synchronized strictly by atomic counters:
  - `start(quantum, externals)` writes `quantum` and external pin slots *before* publishing root stage frames (`Release`).
  - Predecessors write their `Arrival` slot *before* `arrivals.fetch_sub(1, AcqRel)`; the predecessor decrementing remaining arrivals to `0` acquires all predecessor writes and publishes (or gates) the successor stage.
  - First failure or kill claims the quantum's cause via CAS (`Completed`, `Failed`, `DeviceFailed`, or `Killed`).
  - External subscribers from later quanta push waiter nodes onto a stage's [`TakeAllStack`](../../concurrency/synchronization-primitives.md). When the stage submits, it writes its output markers and calls `seal(Sealed::Submitted)` (waking queued waiters and causing later subscribers to see `Err(Sealed::Submitted)` and read the markers immediately); if the quantum quiesces without running that stage, `quiesce` calls `seal(Sealed::Swept)` so subscribers order behind the quantum's joined boundary instead.

## Edge Kinds, Gates, Retries, and Stage Locality

| Mechanism | Behavior & Structural Contract |
|---|---|
| `EdgeKind::Submission` | Satisfied once the predecessor returns `Ok(Submitted)`; the first ready successor runs next on the same frame; successor awaits `cx.waits` on its chosen device lane without host waiting. |
| `EdgeKind::Completion` | The frame parks until the device/host completion, then runs the successor. On controlled shared lanes (`DeviceQueue::control`), arms a `RetireCell` (`RetiredEdge`) via `Completions::after_retired`: a non-zero device status ends the quantum as `QuantumOutcome::DeviceFailed` and releases **no** successor. On query-only `dyn DeviceQueue` lanes, the frame waits in the graph's work pool for the marker. |
| `ExternalEdge` & `QuantumRef` | Returned by `start`, `QuantumRef` pins an upstream quantum's `live` hold count so it cannot retire while downstream quanta may still subscribe. Registered `ExternalEdge`s move into fixed await slots at binding and release their pin once the target stage starts (or at `quiesce`). Failing to drop `QuantumRef`s on stream end or kill leaks the pinned quantum forever. |
| `Stage::pass_gate` & `StageCx::hold` (`StageError::Held`) | **Pre-publish gate:** `pass_gate` takes `GateRef::hold(self) -> Gate` and returns `false` when host state is not ready; `Gate::release()` publishes the stage from any thread (`Gate::fail` or dropping `Gate` unreleased fails the quantum). **Mid-run hold:** if `Stage::run` discovers unreadiness only after starting, it calls `cx.hold()` and returns `Err(StageError::Held)`. Releasing that gate re-runs the stage **once** with zero `Completions` registration and zero allocation (if `Gate::release()` races *before* `run` returns `Err(Held)`, `run`'s return publishes the stage rather than running two copies concurrently!). |
| `StageError::Retry` & `retry_backstop` | Returned when a bounded device resource is momentarily full (e.g., `GpuError::Busy` on a full `MarkerRing`, which `Lane::submit_marked_after` checks *before* enqueuing any waits or work). Re-offers the stage using a pooled wake-up inside `Run` as soon as any lane in `LanePool` advances or `GraphRuntime::retry_backstop` (`DEFAULT_RETRY_BACKSTOP = 20 ms`) elapses, waiting in the graph's work pool. |
| `StageGraphSpec::set_routing_policy` | Unordered stages default to `RoutingPolicy::Anywhere` (`origin = None`, skipping `current_cpu_info()`). Setting `CacheLocal` or `SocketLocal` stamps the publishing thread's `CpuInfo` as `origin` on initial offer, retry re-offer, and gate release so dependent unordered stages stay cache-hot while leaving the SMT buddy free to steal. **Refusal rule:** combining a non-`Anywhere` policy with an ordered stage (`StageSpec::ordered = Some(_)`) is refused with `Err(GraphError::OrderedRoutingPolicy)` without mutating the spec, because distinct publishing threads would stamp different origins and split one ordered stream across cores. Internal graph control frames always stay `Anywhere` with `origin = None`. |

## Kill Hold Rules, `abandoned`, `quiesce`, and Retirement

### 1. Kill Safety Barriers (Why `abandoned` Never Races Live Work)

Setting the graph's kill switch (`kill_all_and_complete`) skips unexecuted stage frames (`!is_alive()` -> `do_finally`), **but `quiesce` and `Stage::abandoned` strictly wait until all three hold classes reach zero:**
1. **Every incoming `ExternalEdge` targeting this quantum has arrived** -- even if the quantum was killed at birth or failed in an earlier stage. `Stage::abandoned` never runs while an upstream quantum's `TakeAllStack` delivery is still in flight.
2. **Every started host completion is ready.** If a kill cancels an ordered stage's `Completions` chain entry early (unblocking later quanta on that ordered chain), the stage's unfinished host completion stays in its pooled frame slot and transfers the quantum's live hold to an unkilled, unchained pooled wait until the host operation actually finishes.
3. **Every device marker submitted on any lane the quantum touched (including killed completion edges) has been reached.**

### 2. Retire-Lane Selection, `abandoned(home)`, and `retired(committed)`

Once no frame or external arrival of the quantum can run again (`quiesce`):
1. **Retire lane choice:** Selects a controlled lane the quantum actually used -- preferring its `home` lane if used (or if any unsubmitted stage names a lane and returns `true` from `Stage::abandoned_may_enqueue`, the default, since its `abandoned` hook may enqueue cleanup work on `home`), else the lowest-numbered controlled lane in `used_lanes`. Every other used lane records a marker that the retire lane awaits on the device (`LaneControl::await_marker`).
2. **`Stage::abandoned(quantum, home: Option<&L>)`:** Called once in stage-ID order for each stage that never submitted, *after* used lanes joined the retire lane and *before* downstream quanta waiting on swept stages are released and *before* retirement is armed. Stages that name a lane and keep `abandoned_may_enqueue() == true` receive `Some(home)` (covered by the home-lane retirement); host-only stages or stages returning `abandoned_may_enqueue() == false` receive `None` (structurally preventing uncovered device enqueues and avoiding an unnecessary home-lane retirement when the quantum touched no device lane).
3. **Arming retirement vs. lane-less conclusion:**
   - **Device-touching quantum:** Arms one `RetireCell` on the retire lane (`Completions::after_retired`) -- or, on query-only pools, one frame per used lane that waits in the work pool for its marker. When settled, the retirement frame calls `Stage::retired(quantum, committed)` on every attempted stage in stage order (`committed == true` iff the entire quantum succeeded and that stage submitted), invokes the graph's `retire(quantum, outcome)` callback, and recycles `Run`.
   - **Lane-less quantum (touched zero device lanes):** Arms no device retirement. `retire` executes directly in the quantum's own final frame, or -- when the last live hold drops externally (a dropped `QuantumRef`, a later quantum releasing its pin, an externally failed `Gate`) -- offers **one pooled `Retire` frame** to the graph's work pool so `retire` **never** runs reentrantly inside a caller's `drop(quantum_ref)`!

### 3. Lost Frames, Closed Graphs, and `Lanes at drop`

- **Lost frames:** A frame dropped without ending normally (a panicking marker query, a frame the lattice abandons or fails) fails the quantum -- the stage it worked for, else the device -- and gives its count up, so `live()` returns to 0.
- **Completed graph:** once the graph is complete or completing, `start` returns the quantum in `StartError` with `GraphError::Closed` and counts nothing.
- **Closed `Completions` safety rule:** If `Completions::complete()` was called before `graph.live() == 0`, retirement and host registrations are refused (`CompletionRefused`) and the graph `mem::forget`s them (`leaked_unreached`) so buffers stay valid under live GPU work, and `live()` remains nonzero. Always drain `graph.live() == 0` before completing `Completions`.
- **`Lanes at drop` declaration-order guarantee:** `StageGraph`'s shared state declares and drops `GraphRuntime` (holding `Arc<LanePool>`) **before** dropping the stages vector, and each `Run` drops its retry wake-ups before dropping its reference to shared state. Once all `StageGraph` handles and active `Run`s are gone, custom `Stage::drop` implementations execute with zero `Arc<LanePool>` holds retained by the graph.
