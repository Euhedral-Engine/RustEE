# Benchmarks & Profiling

Control-plane throughput, routing hop cost, and idle worker/poll overhead are measured by the binaries in [`euhedral-benchmarks`](../crates/euhedral-benchmarks.md) (for production observability probes and workload tuning workflows, see [`../../optimizing/observability-and-builds.md`](../../optimizing/observability-and-builds.md)). Always run benchmarks on an otherwise idle machine (or inside an exclusive whole-machine grant) so OS scheduler preemption does not contaminate service-time adaptation or tail quantiles.

## Control-Plane Benchmark Binaries

| Binary | What It Measures | Typical Invocation |
|---|---|---|
| [`high_contention_throughput`](../../../euhedral-benchmarks/src/bin/high_contention_throughput.rs) | End-to-end throughput (`ops/s`, `ns/op`) and source-to-execute latency quantiles (`P0..P100`) across `N` repeating sources feeding one multi-core lattice. | `cargo run --release -p euhedral-benchmarks --bin high_contention_throughput` |
| [`push_path`](../../../euhedral-benchmarks/src/bin/push_path.rs) | Nanoseconds per frame push down the routing hierarchy (global `LatticeVertex` -> shard `LatticeVertex` -> worker `LatticeEdge` -> terminal `Sink`), with `--calibrate` isolating bare frame allocation cost. | `cargo run --release -p euhedral-benchmarks --bin push_path -- --shards 4 --workers 4` |
| [`idle_polls`](../../../euhedral-benchmarks/src/bin/idle_polls.rs) | Idle worker CPU share (`/proc/self/task/*/stat`), voluntary/involuntary context switches, and per-source poll rates across empty lane sources (`--lanes`) and push-only sources (`--push-only`, `--push-every`). | `cargo run --release -p euhedral-benchmarks --bin idle_polls -- --lanes 16 --seconds 10` |

In addition, `euhedral-core` includes two `#[ignore]`d microbenchmarks measuring `MetricsRegistry` bookkeeping overhead per cycle and per frame in greedy and poll modes:

```sh
mise exec -- cargo test --release -p euhedral-core --lib -- --ignored --nocapture metrics_
```

And `euhedral-memory` includes two hardware CUDA examples (`--features cuda`):
- [`examples/alloc_sweep.rs`](../../../euhedral-memory/examples/alloc_sweep.rs): compares allocation/free latencies across CUDA (`DeviceMemory`, `StreamPool`, `Vmm`, `PinnedHost`) and Vulkan (`ash`).
- [`examples/copy_rate.rs`](../../../euhedral-memory/examples/copy_rate.rs): measures pinned-host <-> device DMA bandwidth.

## Release Profile Invariants (`lto = "fat"`, `panic = "unwind"`)

Root [`Cargo.toml`](../../../Cargo.toml) and [`.bazelrc`](../../../.bazelrc) (`--config=release`) configure release builds with:

- `opt-level = 3`
- `lto = "fat"`
- `codegen-units = 1`
- **`panic = "unwind"` (must never be changed to `"abort"`):** `AbstractExecutor::run`, `UpstreamInterceptor`, `TaskPool`, `DeferredCalls`, `StageGraph` in-place endings, `Sequencer::drain`, and `euhedral-net`'s `ErrorReplyFormatter` all rely on `std::panic::catch_unwind` to isolate panicking user callbacks, run `do_finally_with_error`, release claims, and keep worker threads alive.

## Target-CPU ISA Flags, PGO, and BOLT

Default release builds target the portable baseline ISA. For host-tuned benchmarking or production deployment, layer target-CPU flags, Profile-Guided Optimization (PGO), and post-link `llvm-bolt` basic-block reordering:

### 1. Target-CPU Builds

```sh
# Cargo (portable AVX2/BMI2 x86-64-v3 or host-native ISA)
RUSTFLAGS="-C target-cpu=x86-64-v3" cargo build --release -p euhedral-benchmarks
RUSTFLAGS="-C target-cpu=native" cargo build --release -p euhedral-benchmarks

# Bazel equivalents
bazel build --config=release-x86-64-v3 //euhedral-benchmarks:high_contention_throughput
bazel build --config=release-native //euhedral-benchmarks:high_contention_throughput
```

### 2. Profile-Guided Optimization (PGO)

Keep PGO scratch data under `./target/pgo` (never `/tmp`). `llvm-profdata` comes from the active Rust toolchain (`rustup component add llvm-tools`):

```sh
PGO_DIR="${CARGO_TARGET_DIR:-$PWD/target}/pgo"
rm -rf "$PGO_DIR" && mkdir -p "$PGO_DIR/raw"

# 1. Instrumented build
RUSTFLAGS="-C target-cpu=native -C profile-generate=$PGO_DIR/raw" \
  cargo build --release -p euhedral-benchmarks --bin high_contention_throughput

# 2. Representative training run
"${CARGO_TARGET_DIR:-$PWD/target}/release/high_contention_throughput" \
  --forks 1 --iterations 2 --seconds 2

# 3. Merge profiles and rebuild
llvm-profdata merge -o "$PGO_DIR/merged.profdata" "$PGO_DIR/raw"
RUSTFLAGS="-C target-cpu=native -C profile-use=$PGO_DIR/merged.profdata" \
  cargo build --release -p euhedral-benchmarks --bin high_contention_throughput
```

### 3. Post-Link Layout Optimization (`llvm-bolt`)

On Linux hosts with `perf` LBR support and `llvm-bolt`, preserve linker relocations (`-Wl,--emit-relocs`) on top of the PGO build:

```sh
BOLT_DIR="${CARGO_TARGET_DIR:-$PWD/target}/bolt"
BIN="${CARGO_TARGET_DIR:-$PWD/target}/release/high_contention_throughput"
rm -rf "$BOLT_DIR" && mkdir -p "$BOLT_DIR"

RUSTFLAGS="-C target-cpu=native -C profile-use=$PGO_DIR/merged.profdata -C link-arg=-Wl,--emit-relocs" \
  cargo build --release -p euhedral-benchmarks --bin high_contention_throughput

perf record -e cycles:u -j any,u -o "$BOLT_DIR/perf.data" -- \
  "$BIN" --forks 1 --iterations 2 --seconds 2

perf2bolt -p "$BOLT_DIR/perf.data" -o "$BOLT_DIR/perf.fdata" "$BIN"
llvm-bolt "$BIN" -o "$BOLT_DIR/high_contention_throughput.bolt" \
  -data="$BOLT_DIR/perf.fdata" -reorder-blocks=ext-tsp -reorder-functions=hfsort -split-functions
```
