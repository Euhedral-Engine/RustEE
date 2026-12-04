# Worker Idling, Wakeup Latency, and Power

Pinned workers face a fundamental trade-off when traffic is bursty or sparse: spinning aggressively catches new frames in nanoseconds at full core power draw, whereas parking yields CPU cores and thermal headroom at the cost of OS scheduler wakeup latency.

## `IdlePolicy` Knobs

Configure [`IdlePolicy`](../../euhedral-core/src/config/idle_policy.rs) on [`FragmentConfig::with_idle_policy`](../../euhedral-core/src/config/fragment_config.rs):

| Knob | Source | Default | Trade-Off & Behavior |
|---|---|---|---|
| Adaptive (`IdlePolicy::default()`) vs. `IdlePolicy::fixed(...)` | [`idle_policy.rs`](../../euhedral-core/src/config/idle_policy.rs), [`idle_timing.rs`](../../euhedral-core/src/config/idle_timing.rs) | Adaptive (`cache_local_bounded`) | Adaptive timing computes park durations dynamically from handle contention, productive handles per worker, and measured frame body cost -- minimizing multi-core lock-free contention under variable load (worker participation and cycle internals in [`../internals/crates/euhedral-core/control-plane-and-workers.md`](../internals/crates/euhedral-core/control-plane-and-workers.md)). **Use `IdlePolicy::fixed` for deterministic/real-time loops**, as the fitted adaptive model optimizes throughput/contention rather than predictable wakeup bounds. |
| `idle_park` | [`idle_policy.rs`](../../euhedral-core/src/config/idle_policy.rs) | `15 us` | Park duration on the **Idle execution path** (when the participation model sits surplus workers out because fewer productive handles exist than active workers; the first-ranked worker never takes the Idle path). |
| `unproductive_park` | [`idle_policy.rs`](../../euhedral-core/src/config/idle_policy.rs) | `15 us` | Park duration when a worker polled its upstreams and caches and found **zero productive sources**. Set `with_unproductive_park(Duration::ZERO)` to disable unproductive parking (workers yield/spin instead of sleeping, trading idle wattage for sub-microsecond burst pickup). Note: a worker with zero attached upstreams and an empty cache always parks for a fixed `15 us`. |
| `contention_half_life` | [`idle_policy.rs`](../../euhedral-core/src/config/idle_policy.rs) | `1 ms` (must be `> 0`) | Exponential decay half-life of upstream handle acquisition contention (`UpstreamQueue`). Shorter half-lives adapt faster to sudden traffic spikes; longer half-lives smooth noisy micro-bursts. |
| `probe_interval` | [`idle_policy.rs`](../../euhedral-core/src/config/idle_policy.rs) | `1 ms` | Maximum time a worker sits out on the Idle path before forcing a single Direct cycle to probe an upstream handle. If the rank-0 worker (which never sits out) is occupied inside a long frame, `probe_interval` bounds how long newly ready upstream sources can wait unserved. Lower toward `50 us` to `200 us` (or `Duration::ZERO` to disable sitting out completely) when frames can run > `200 us` alongside latency-sensitive sources. |

## Eliminating Idle Source Polling Overhead

Every `LatticeSource` attached to a lattice stays in workers' `UpstreamQueue` rings until completed. Keep idle sources free of wasted visits:

1. **Productive-handle visibility on custom sources:** Workers classify an upstream handle as **unproductive** (eligible for `unproductive_park`) when `pull` finds zero frames or `request` routes zero frames ([`upstream_queue.rs`](../../euhedral-core/src/flow_control/upstream_queue.rs)). Never push no-op heartbeat frames from an idle source -- doing so marks the handle productive and prevents workers from entering `unproductive_park`. Reliance on [`KeySlot`](../../euhedral-core/src/generics/key_slot.rs) (`Completions`, `AsyncIo`, `Moves`, `DeferredCalls`) naturally emits zero frames when `pending() == 0`.
2. **Match source concurrency to worker count:** Under heavy saturation, having fewer `QueueIngestSink`s than worker CPUs increases `UpstreamHandle` try-claim contention, causing the participation model to park surplus workers on the Idle path. Size `WorkPool` partition counts (or `ConnectionSharding::PerWorker` shards) proportional to active core counts when all cores must pull concurrently (`high_contention_throughput` scales from 442 M ops/s at 23 sources to 627 M ops/s at 32 sources on a 32-CPU host).

## Resource Monitor Sampling Cadence

[`ResourceMonitor::with_period`](../../euhedral-hardware-utils/src/monitor/mod.rs) defaults to a `200 ms` background polling interval across cgroup/`/proc`/Mach/Win32 pressure signals. Pressure cells combine via fast-attack, slow-release smoothing (`max` across CPU stall, throttling, memory reclaim, I/O, and thermal ratios). Shorten the period (for example `50 ms`) only in tightly shared multi-tenant containers where cgroup CPU quota throttling oscillates on sub-200 ms windows.
