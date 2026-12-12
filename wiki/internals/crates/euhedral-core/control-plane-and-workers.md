# Control Plane, Workers & Metrics

[`euhedral-core::control_plane`](../../../../euhedral-core/src/control_plane/mod.rs), [`config`](../../../../euhedral-core/src/config/mod.rs), and [`metrics`](../../../../euhedral-core/src/metrics/mod.rs) manage the socket/core/SMT topology hierarchy, NUMA-local frame caches, adaptive worker batching and idling, and lock-free telemetry.

## Socket, Core, and SMT Hierarchy

```text
ControlPlaneLattice (process / allowed_cpus)
  |-- TaskPool (lock-free MpscQueue + ClaimCell off-worker pool for socket ticks & shard drains)
  |-- CacheDirectory (cpu_span cells of Weak<ControlPlaneCache> for work stealing)
  +-- ControlPlaneShard [per active socket]
        +-- CloneableObject (BaseCloneableObject) [per active physical core]
              |-- ControlPlaneFragment (primary worker pinned to core's 1st CPU) -> ControlPlaneCache (even hashes + matching CacheLocal)
              +-- SMT Buddy Fragment (optional 2nd worker on core's 2nd CPU)     -> Sibling ControlPlaneCache (odd hashes + matching CacheLocal)
```

### `ControlPlaneLattice` (`control_plane/lattice.rs`)

- **Lock-free `UpdateGate`:** Packs `GATE_CLOSED_BIT` (`1 << 63`), `GATE_RESETTING_BIT` (`1 << 62`), and a 62-bit in-flight update counter into one `AtomicU64`. Utilization ticks increment the in-flight count via CAS (aborting immediately if closing or resetting) and fan socket updates out across `TaskPool` without taking a close or update mutex.
- **Topology rebalance:** When `TopologyMapper::global_version()` advances, a CAS on `rebalancing` serializes topology transitions: the lattice sets drain mode on its global `LatticeVertex` (pausing ingest), starts/rebalances active sockets' `ControlPlaneShard`s, shuts down inactive sockets' shards via [`Countdown`](../../../../euhedral-core/src/control_plane/countdown.rs), updates the global routing mapping, and clears drain mode.
- **`clear(timeout, f)` and `close()`:**
  - `clear` sets `GATE_RESETTING_BIT`, waits for any in-flight rebalance, drains/resets every active worker's cache (**dropping** cached frames without running finalizers and returning `CacheReset { cleared_frames, active_workers }`), executes `f()`, and reopens ingest.
  - `close()` (also invoked on `Drop`) and `close_gracefully(bound)` are idempotent and return a `CloseHandle` at once: they set `GATE_CLOSED_BIT` and the global drain flag, then a `<lattice>-close` thread waits for in-flight updates, waits up to `bound` for the shards to drain (graceful only; a `close()` ends that wait), closes the `UtilizationSource`, closes the global vertex to routing without waiting for its routes to retire, closes every shard (clones told to stop and their caches dropped, with no wait for their workers), shuts down `TaskPool`, and marks the handle finished, even if a step panics. `shutdown_timeout` is not used by the close. A reset or rebalance that ends after the close does not reopen ingest.

### `ControlPlaneShard` (`control_plane/shard.rs`)

- **Zero-allocation steady-state ticks:** Cold start/rebalance mutations update `State` under `LifecycleMutex` and publish a boxed `[(usize, Arc<dyn CloneableObject>)]` slice into `pending_clones: Mailbox`. Periodic `shard.update(socket_snapshot)` claims `tick_view: ClaimCell` (`try_claim` -- returning immediately on contention), drains `pending_clones` if present, and updates active clones with zero heap allocations (verified by [`tests/shard_tick_alloc.rs`](../../../../euhedral-core/tests/shard_tick_alloc.rs)).
- **Clone drain & timeout replacement:** During rebalance, removed or remapped clones are drained up to `shutdown_timeout`; a clone wedged in a blocking call past `shutdown_timeout` is forcibly closed (dropping remaining cached frames) and replaced so rebalance never hangs indefinitely.

### `ControlPlaneFragment` & SMT Buddy Routing (`control_plane/fragment.rs`, `cache.rs`)

- **Pinning & NUMA first-touch:** Each fragment acquires its CPU's shared `PinnedThreadExecutor` (`submit_interruptible` -> `TaskInterrupt`) and runs `CloneableObject::first_touch` **on that pinned CPU** before accepting work: `ControlPlaneCache::first_touch` fills every partition `FIRST_TOUCH_ROUNDS` (`3`) chunks deep with `DummyFrame`s and drains them so Linux faults the ring-chunk pages onto that CPU's local NUMA node.
- **SMT sibling split:** When SMT is enabled and a physical core has two effective CPUs, `ControlPlaneFragment` spawns an `smt_buddy` on the second CPU and pairs their caches (`ControlPlaneCache::pair_with`). All frames routed to that physical core hit the primary cache first:
  1. `RoutingPolicy::CacheLocal` frames with `Some(origin)` route directly to whichever sibling's `cpu == origin.cpu` (keeping the producer's L1/register-hot thread while leaving the SMT buddy on the same L1/L2 physical core eligible to work-steal unordered `CacheLocal` frames!).
  2. All other frames with an **odd** `routing_hash` (`routing_hash & 1 == 1`) forward to the SMT buddy's cache, while even hashes stay in the primary cache.

---

## `ControlPlaneCache`: Partitions, Greedy vs. Poll Mode, and Work Stealing

Each worker owns a [`ControlPlaneCache`](../../../../euhedral-core/src/control_plane/cache.rs) backed by `CacheConfig::partitions` (`8` by default) `CachePadded<ClaimCell<Partition>>` single-consumer queues (`MIN_CHUNK = 512` frames, sized to `70%` of the core's L1+L2 cache budget by default):

- **Pressure-scaled demand (`cap_factor` & `batch_cap`):**
  - `cap_factor` (`[0.15, 1.0]`, `MIN_CAP_FACTOR = 0.15`) scales how much of the cache's frame quota `request()` asks upstreams for, dropping rapidly and recovering slowly with CPU pressure.
  - `ControlPlaneFragment::batch_cap` starts at `min(max_batch_size, cache_frame_quota).max(2)` at zero pressure and falls linearly toward `2` as `CpuSnapshot::pressure` approaches `1.0`.
- **Greedy mode (`max_batch_size > 2`, default `4,096`):** `ControlPlaneCache::greedy` holds a partition's `ClaimGuard` across the entire `execute` batch of frames drained from that partition. Minimizes atomic CAS overhead for short non-blocking frames, at the cost of head-of-line blocking within that partition if a frame stalls (stealers skip held partitions).
- **Poll mode (`max_batch_size <= POLL_MODE_MAX_BATCH`, i.e., `<= 2`):** `ControlPlaneCache::poll` claims a partition only long enough to pop **one** `FrameBox`, releasing the `ClaimGuard` *before* calling `execute`. Idle workers can immediately steal unordered frames queued behind a slow or blocking frame in the same partition, while ordered frames remain strictly serialized because stealers halt at ordered frames.
- **Work stealing (`work_steal` / `work_steal_polled`):** When a worker finds zero local and upstream work, it advances a round-robin cursor across `CacheDirectory` (`View` read + `Weak::upgrade`), tries `try_claim()` on each partition of the victim cache, and drains unordered frames from the front **stopping before** the first frame where `header.is_ordered()` is true or `locality_allows(header, thief_cpu_info, effective_topology)` is false.

---

## Worker Cycle, `DecisionTree`, and `IdlePolicy`

Each iteration of `ControlPlaneFragment::run_cycle` executes four steps (for caller-side tuning of greedy vs. poll batching and `IdlePolicy` parameters, see [`../../../optimizing/batching-and-hol-blocking.md`](../../../optimizing/batching-and-hol-blocking.md) and [`../../../optimizing/idling-and-power.md`](../../../optimizing/idling-and-power.md)):

1. **Refresh thread view (`ViewHandle::refresh`) & run cached frames** up to the current batch size (`greedy` or `poll`).
2. **Consult [`DecisionTree`](../../../../euhedral-core/src/control_plane/decision_tree.rs) (`Direct`, `Staged`, or `Idle`):**
   - **Body-cost estimator (`BodyCost`):** Periodically samples frame push durations using a plain single-owner `StopWatch` (`BodyCost::timed`, panic-safe). Every window of `32` samples extracts the **second-smallest** sample (filtering single-sample outliers): a *lower* cost updates the estimate immediately, whereas a *higher* cost requires **two consecutive windows** to confirm, publishing a `BodyCostView` snapshot once per window.
   - **Batch sizing:** Computes the power-of-two batch filling the path's target duration (`250 us` for `Direct`, `8 ms` for `Staged`) at the estimated body cost, clamped to `[2, batch_cap]` and stepping by at most `2x` or `0.5x` per cycle.
   - **Path selection:**
     - `Idle` is **never** chosen for the first-ranked or lone worker, before `BodyCost` is calibrated, or when `productive_handles >= active_workers`. For higher-ranked workers when handles are scarce, a fitted participation model ([`control_plane/participation.rs`](../../../../euhedral-core/src/control_plane/participation.rs)) sits surplus workers out -- **except** once every `IdlePolicy::probe_interval` (`1 ms` default), when the worker forces a `Direct` cycle so sources never go unvisited if the first-ranked worker is occupied in a long frame!
     - `Direct` (`upstream_pull` straight to executor, stopping at ordered or foreign-locality frames, plus fallback `request`) is chosen when there are no handles, one worker, uncalibrated body cost, `>= 1` productive handle per worker, or cheap frames under moderate contention (`<= 85%`).
     - `Staged` (`cache.request` batch into cache for next cycle) is chosen under high multi-worker contention on expensive frames.
3. **Work-steal** from peer caches if steps 1-2 ran zero frames.
4. **Park or yield** if still zero frames (`JAVA-BACKOFF`): fixed `EMPTY_PARK` (`15 us`) when no upstreams and cache empty; `idle_park` on the `Idle` path (adaptive fitted `IdleTimingFunction` by default, or deterministic `IdlePolicy::fixed`); `unproductive_park` (`15 us` default) when no upstream handle was productive; else `thread::yield_now()`.

---

## Lock-Free `MetricsRegistry`, Histograms, and `FlowStats`

[`euhedral-core::metrics`](../../../../euhedral-core/src/metrics/mod.rs) attaches zero-allocation per-CPU telemetry when configured (`FragmentConfig::with_metrics` / `LatticeConfig::with_metrics`; an unconfigured worker pays one untaken `Option` branch per cycle):

- **Weak registration:** `MetricsRegistry` stores `Weak<dyn MeterSource>` under a cold `LifecycleMutex` (`LIFECYCLE(C30)`), automatically pruning closed fragments/caches. Every worker and cache registers meters tagged `(core, cpu)` under `<prefix>` (`euhedral` default): `.execution.serviceTime`, `.execution.serviceTime.flow`, `.execution.throughput`, `.execution.throughput.flow`, `.execution.inProgress`, `.execution.frames`, `.cache.backlog`, and `.cache.capFactor`.
- **Log2 quarter-octave `Histogram` (`metrics/histogram.rs`):** Covers `[2^-16, 2^48)` with `4` linear sub-buckets per power-of-two octave using `Relaxed` atomic counters, sum, and CAS max. `HistogramSnapshot::since(&earlier)` computes exact windowed deltas and percentiles without resetting worker state.
- **Seqlock `FlowStats` (`metrics/flow.rs`):** Workers publish smoothed `FlowRecorder` statistics (mean, standard deviation, trend, min, max) at the end of productive cycles by bumping an odd/even sequence counter around plain/relaxed writes; readers (`MetricsRegistry::snapshot`) retry only if they observe an odd sequence or sequence mismatch, so writers never wait.
