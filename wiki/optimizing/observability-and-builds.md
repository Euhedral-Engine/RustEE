# Observability, Benchmarking, and Compiler/PGO/BOLT Tuning

Measure frame service times, OS preemptions, completion poll lag, and routing throughput with lock-free in-process meters before tuning parameters or applying profile-guided compiler passes.

## Lock-Free Runtime Telemetry (`MetricsRegistry` and Domain Probes)

Attach a [`MetricsRegistry`](../../euhedral-core/src/metrics/registry.rs) via `LatticeConfig::with_metrics("app", registry)` (or `FragmentConfig::with_metrics`). Recording performs relaxed/seqlock atomic updates with **zero locks and zero heap allocations**; leaving `registry` unset (`None`, default) reduces worker instrumentation to a single untaken branch per cycle (quantify exact cycle overhead on your hardware with `mise exec -- cargo test --release -p euhedral-core --lib -- --ignored --nocapture metrics_`).

| Diagnostic Signal | API / Meter | What It Pinpoints |
|---|---|---|
| Per-frame execution percentiles | `.execution.serviceTime` ([`metrics/mod.rs`](../../euhedral-core/src/metrics/mod.rs)) | Cumulative log2-bucket histogram (nanoseconds) of `Frame::execute` alone -- excluding ingest-to-CPU queueing and `do_finally`. Compute windowed p50/p99/max deltas via `HistogramSnapshot::since(&prev)`, and combine SMT siblings via `HistogramSnapshot::merge`. |
| Real-time worker rate & trend | `.execution.serviceTime.flow`, `.execution.throughput.flow` ([`flow.rs`](../../euhedral-core/src/metrics/flow.rs)) | Seqlock-published `FlowStats` (mean, stddev, trend, recent min/max) updated at the end of every productive cycle. |
| Core queue saturation & pressure throttling | `.cache.backlog` (gauge), `.cache.capFactor` (summary) | High `backlog` on one `cpu` tag indicates hot-key skew on an ordered hash or a blocked greedy partition; depressed `capFactor` (`< 1.0`, down to `0.15`) indicates host CPU/memory/thermal pressure reported by `ResourceMonitor`. |
| OS scheduler preemption vs. slow frame code | [`ThreadUsage::now()`](../../euhedral-graph/src/lib.rs) | Reads thread CPU time (`CLOCK_THREAD_CPUTIME_ID`) and involuntary context switches (`getrusage(RUSAGE_THREAD)` `ru_nivcsw`) on Linux/Android. If wall time spiked while `cpu_ns` stayed small and `involuntary_switches` incremented, the OS preempted the worker -- frame code did not regress. |
| Completion polling delay | [`Completions::lateness_us()`](../../euhedral-graph/src/completions.rs) | Microseconds elapsed between a deadline/condition becoming ready and a worker's `Completions::reap` emitting it. High lateness points to oversized `max_batch_size`, long-running frames starving polls, or an excessive `IdlePolicy::probe_interval`. |
| Device kernel duration | [`Stream::span_begin`](../../euhedral-gpu/src/spans.rs) (`StreamOptions::spans`, default `16`) | Hardware-timestamped GPU stream intervals backed by an O(1) `IndexPool` of event pairs (`0` disable overhead when unused). |
| Graph & arena hit hygiene | [`GraphStats`](../../euhedral-gpu/src/graph_cache.rs), [`Planner::calls()`](../../euhedral-memory/src/arena.rs) | Verify `SharedGraphCache` hit vs. unrecordable/eviction counts and confirm `BackendCalls` stays constant after session warm-up. |

Custom `AbstractExecutor` implementations that override `run` opt into `.execution.serviceTime` recording by wrapping `frame.execute(...)` in [`euhedral_core::metrics::time_execute`](../../euhedral-core/src/metrics/mod.rs).

## Control-Plane Benchmarks (`euhedral-benchmarks`)

Run benchmarks on an otherwise idle machine; [`high_contention_throughput`](../../euhedral-benchmarks/src/bin/high_contention_throughput.rs) and [`idle_polls`](../../euhedral-benchmarks/src/bin/idle_polls.rs) pin their harness thread to a dedicated core (preferring an E-core) and exclude that core's CPUs from the lattice (for harness design and profiling internals, see [`../internals/build-and-testing/benchmarks-and-profiling.md`](../internals/build-and-testing/benchmarks-and-profiling.md)):

```sh
# End-to-end multi-source lattice throughput & P0..P100 hand-out-to-execute latency:
mise exec -- cargo run --release -p euhedral-benchmarks --bin high_contention_throughput

# Reduce cross-core cache-line reads from the harness spin loop (~5% higher measured throughput):
mise exec -- cargo run --release -p euhedral-benchmarks --bin high_contention_throughput -- --poll-spins 1024 --no-latency

# Isolate raw vertex -> shard -> edge routing hop cost (subtracting allocation via --calibrate):
mise exec -- cargo run --release -p euhedral-benchmarks --bin push_path -- --calibrate

# Measure idle worker CPU share and source poll rates across empty vs. push-only sources:
mise exec -- cargo run --release -p euhedral-benchmarks --bin idle_polls -- --lanes 8 --push-only 2 --seconds 5
```

## Release Profiles, Target ISA, PGO, and BOLT

For full Cargo/Bazel manifest rules, feature isolation, and CI build invariants, see [`../internals/build-and-testing/cargo-and-bazel.md`](../internals/build-and-testing/cargo-and-bazel.md).

### 1. Workspace Release Profile (`panic = "unwind"` Invariant)

Root [`Cargo.toml`](../../Cargo.toml) configures `[profile.release]` with `lto = "fat"` and `codegen-units = 1`. **Never set `panic = "abort"`**: `euhedral-core` (`AbstractExecutor::run`), `euhedral-graph` (`StageGraph` contained panics), `euhedral-io` (drop finalizers), `euhedral-memory` (`DeferredCalls`), and `euhedral-net` (`ErrorReplyFormatter`) rely on `catch_unwind` to isolate frame panics and translate them into `do_finally_with_error` without tearing down worker threads.

### 2. Target-CPU Instruction Set Selection

Default release builds target baseline portable ISAs. Enable AVX2/BMI2 (`x86-64-v3`) or host-native instructions explicitly when deploying to known hardware:

```sh
# Cargo
RUSTFLAGS="-C target-cpu=x86-64-v3" mise exec -- cargo build --release
RUSTFLAGS="-C target-cpu=native" mise exec -- cargo build --release

# Bazel
bazel build --config=release-x86-64-v3 //...
bazel build --config=release-native //...
```

### 3. LLVM Profile-Guided Optimization (PGO)

Keep PGO artifacts under `./target/pgo` (never `/tmp`) and train against a workload representative of your production frame mix:

```sh
PGO_DIR="${CARGO_TARGET_DIR:-$PWD/target}/pgo"
rm -rf "$PGO_DIR" && mkdir -p "$PGO_DIR/raw"

RUSTFLAGS="-C target-cpu=native -C profile-generate=$PGO_DIR/raw" \
  mise exec -- cargo build --release -p euhedral-benchmarks --bin high_contention_throughput

"${CARGO_TARGET_DIR:-$PWD/target}/release/high_contention_throughput" --forks 1 --iterations 2 --seconds 2

llvm-profdata merge -o "$PGO_DIR/merged.profdata" "$PGO_DIR/raw"

RUSTFLAGS="-C target-cpu=native -C profile-use=$PGO_DIR/merged.profdata" \
  mise exec -- cargo build --release -p euhedral-benchmarks --bin high_contention_throughput
```

### 4. Post-Link Code Layout Optimization with `llvm-bolt` (Linux)

On Linux hosts with Last Branch Record (`perf` LBR) support and `llvm-bolt`, preserve linker relocations (`-Wl,--emit-relocs`) on top of the PGO build to pack hot basic blocks into contiguous L1i cache lines (`ext-tsp` + `hfsort`):

```sh
BOLT_DIR="${CARGO_TARGET_DIR:-$PWD/target}/bolt"
BIN="${CARGO_TARGET_DIR:-$PWD/target}/release/high_contention_throughput"
rm -rf "$BOLT_DIR" && mkdir -p "$BOLT_DIR"

RUSTFLAGS="-C target-cpu=native -C profile-use=$PGO_DIR/merged.profdata -C link-arg=-Wl,--emit-relocs" \
  mise exec -- cargo build --release -p euhedral-benchmarks --bin high_contention_throughput

perf record -e cycles:u -j any,u -o "$BOLT_DIR/perf.data" -- "$BIN" --forks 1 --iterations 2 --seconds 2
perf2bolt -p "$BOLT_DIR/perf.data" -o "$BOLT_DIR/perf.fdata" "$BIN"
llvm-bolt "$BIN" -o "$BOLT_DIR/high_contention_throughput.bolt" \
  -data="$BOLT_DIR/perf.fdata" -reorder-blocks=ext-tsp -reorder-functions=hfsort -split-functions
```
