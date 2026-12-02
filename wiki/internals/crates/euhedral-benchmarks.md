# `euhedral-benchmarks` (Layer 7)

[`euhedral-benchmarks`](../../../euhedral-benchmarks/src/lib.rs) sits at Layer 7 (`publish = false`), depending on `euhedral-core`, `euhedral-data-structures`, and `euhedral-hardware-utils`. Nothing in the workspace depends on it. It implements the end-to-end control-plane benchmarks and their smoke tests ([`tests/smoke.rs`](../../../euhedral-benchmarks/tests/smoke.rs)). For build flags, release LTO invariants, target-CPU tuning, and the full PGO + `llvm-bolt` shell recipes, see [Benchmarks & Profiling](../build-and-testing/benchmarks-and-profiling.md); for runtime telemetry and workload profiling, see [`../../optimizing/observability-and-builds.md`](../../optimizing/observability-and-builds.md).

## Module & Binary Layout

| File | Role |
|---|---|
| [`src/high_contention.rs`](../../../euhedral-benchmarks/src/high_contention.rs) | `isolate_harness_core`, repeating `LatticeSource` implementation, striped per-CPU completion tally, fork/iteration driver. |
| [`src/latency.rs`](../../../euhedral-benchmarks/src/latency.rs) | Per-worker lock-free latency histograms (fixed log-linear buckets with `0.8%` relative error, relaxed atomic increments, quantile merging). |
| [`src/no_op.rs`](../../../euhedral-benchmarks/src/no_op.rs) | Circulating no-op benchmark frame that stamps 1-in-64 dispatch timestamps, increments the CPU's tally slot, and recycles back to its source's `MpscQueue`. |
| [`src/report.rs`](../../../euhedral-benchmarks/src/report.rs) | Iteration and multi-fork summary statistics (`ops/s`, `ns/op`, mean/stddev, `P0/P25/P50/P90/P99/P100`). |
| [`src/bin/high_contention_throughput.rs`](../../../euhedral-benchmarks/src/bin/high_contention_throughput.rs) | CLI entry point for the multi-source high-contention lattice throughput benchmark. |
| [`src/bin/push_path.rs`](../../../euhedral-benchmarks/src/bin/push_path.rs) | Single-thread routing microbenchmark measuring per-hop `View` + `Downstream` push latency across global/shard vertices and worker edges. |
| [`src/bin/idle_polls.rs`](../../../euhedral-benchmarks/src/bin/idle_polls.rs) | Linux `/proc/self/task` sampler measuring idle worker CPU share, context-switch rates, and per-source poll rates across empty and push-only sources. |

## `high_contention_throughput` Architecture & Java Deviations

`high_contention_throughput` ports upstream Java's `HighContentionThroughput` benchmark with three deliberate adaptations to Rust's ownership model and hardware cache coherence:

1. **Harness core isolation (`isolate_harness_core`):** Pins the benchmark driver thread to one dedicated physical core -- preferring the highest-numbered efficiency core (`!p_core`), or else the highest physical core -- and removes all logical CPUs of that core from `LatticeConfig::allowed_cpus`. When affinity is unsupported or fewer than two cores are available, it logs a notice and runs unpinned.
2. **Recycled `FrameBox` circulation vs. Java `RepeatingSink`:** Java's `RepeatingSink` re-pushes references from a static `Frame[]` array without taking anything back. Because a Rust `FrameBox` has unique move ownership and cannot be aliased, each source circulates `2,048` frames that return on completion through a per-source `MpscQueue` drained alongside banked demand inside a `SourceCell`. Every throughput number in RustEE therefore includes full round-trip frame recycling.
3. **Lock-free per-CPU load+store completion tally (no `LOCK XADD`):** Java counts completions via `PaddedLongAdder.getAndAdd` (an atomic RMW per frame). In `high_contention.rs`, the tally preallocates one `CachePadded` cell per logical CPU ID: a worker uniquely pinned to its CPU increments its own cell via a plain `Relaxed` load + `Relaxed` store (emitting plain `MOV`/`ADD` with zero locked instructions), falling back to a shared `fetch_add` cell only if a thread is not uniquely bound to a CPU. Claimed CPU cells live for the entire fork.
4. **Polling cadence (`--poll-spins`, default `32`):** An invocation advances `32,000,000` completions (`60 s` timeout); summing the tally reads every worker's cache line, so raising `--poll-spins` (e.g. `1024`) reduces cross-core snoop traffic from the harness thread. Each fork runs `3` warm-up iterations (`3 s`) and `5` measured iterations (`5 s`), across `3` child-process forks by default.
5. **1-in-64 dispatch-to-execute latency sampling:** Every 64th frame handed out by a source stamps `Instant::now()`; the executing worker records the elapsed duration to the start of `execute` (excluding recycle return time) into its own lock-free log-linear histogram (`--no-latency` disables sampling; `--trivial-placement` attaches a no-op placement policy to isolate placement overhead).

## `idle_polls` and Push-Only Source Dynamics

[`src/bin/idle_polls.rs`](../../../euhedral-benchmarks/src/bin/idle_polls.rs) attaches `--lanes` sources whose `pull` returns `0` and `request` pushes nothing, alongside `--push-only` sources (`--push-every N`) whose `pull` returns `0` and `request` pushes only on every `N`-th call. Because `pull` and `request` are serialized per source by `UpstreamInterceptor`, `Counting` updates `pulls` and `requests` with `Relaxed` load+store pairs rather than atomic RMWs. After a `2 s` settle window, it samples `/proc/self/task/<tid>/stat` (`utime + stime` at `100 Hz`) and `/proc/self/task/<tid>/status` (`voluntary_ctxt_switches`, `nonvoluntary_ctxt_switches`) once per second to verify that `DecisionTree` participation, `probe_interval` (`1 ms`), and `IdlePolicy` parks keep idle worker CPU consumption near zero without stranding sources.
