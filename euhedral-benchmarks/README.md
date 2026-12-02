# euhedral-benchmarks

End-to-end benchmarks of the control plane. Nothing depends on this crate. See [`../wiki/optimizing/observability-and-builds.md`](../wiki/optimizing/observability-and-builds.md) for running and interpreting benchmarks, [`../wiki/internals/crates/euhedral-benchmarks.md`](../wiki/internals/crates/euhedral-benchmarks.md) for harness internals, and [`../wiki/INDEX.md`](../wiki/INDEX.md#workspace-crate-layers) for the layers it measures.

## High-contention throughput

`high_contention_throughput` measures the average time and the throughput of a lattice that many sources feed at once
(the Java `HighContentionThroughput` benchmark, as a plain binary).

- One repeating source per source, each circulating 2048 no-op frames; finishing a frame bumps its CPU's cell of a striped completion
  counter (one writer per cell: a worker is pinned to its CPU) and hands the frame back to its source. The sources are attached to one lattice.
- The harness thread is pinned to a core of its own (the highest efficiency core, else the highest core), and that
  core's CPUs are left out of the lattice's workers. Where the platform will not pin, or has fewer than two cores, it
  says so and runs unpinned.
- An invocation waits for the completion count to advance by 32,000,000 (1 minute timeout), spinning and yielding. An
  iteration repeats invocations for its time. A fork builds its own lattice and runs 3 warm-up iterations of 3 seconds
  and 5 measured ones of 5 seconds; the driver runs 3 forks as separate processes.
- One frame in 64 is stamped when its source hands it out, and the worker that executes it records the time since in
  a histogram of its own (relaxed atomic increments, no lock; fixed log-linear buckets, 0.8% relative error). Each
  iteration reports the latency quantiles P0, P25, P50, P90, P99 and P100 in nanoseconds; the summary reports them over
  every measured iteration of every fork. `--no-latency` turns the sampling off. `--trivial-placement` sets a placement policy that places nothing, to measure what having one costs. `--poll-spins N` sets the spins between two sums of the completion counter (upstream: 32, the default): each sum reads every worker's counter line, and 1024 or more measured 5% higher throughput. Per-iteration P0 and P100 are the
  edges of the lowest and highest occupied buckets.
- The output is one line per iteration, and a `summary` line with the mean and standard deviation of the measured
  iterations' throughput (operations per second) and time per operation (nanoseconds), the sources and the worker CPUs.

```text
cargo run --release -p euhedral-benchmarks --bin high_contention_throughput
cargo run --release -p euhedral-benchmarks --bin high_contention_throughput -- --forks 1 --iterations 2 --seconds 2
EUHEDRAL_HCT_SOURCES=4 cargo run --release -p euhedral-benchmarks --bin high_contention_throughput
```

Run it alone on the machine: it keeps every core busy. The sources default to the logical CPU count (`EUHEDRAL_HCT_SOURCES` or `--sources` overrides it): on a 32-CPU machine 23 sources measured 442 M operations per second and 32 measured 627 M.

## Where it differs from Java

- Java's `RepeatingSink` re-pushes a fixed array and takes nothing back. A Rust `FrameBox` cannot be aliased, so
  each finished frame returns to its source through a queue (`recycle`) and is pushed again: a harness cost with no
  Java counterpart. The queue has many producers (the workers) and one consumer, held with the banked demand in a
  `SourceCell`.
- Java counts completions with `PaddedLongAdder.getAndAdd`. Here the counter has one cell per CPU id, written by the
  one worker pinned to that CPU with a load and a store (a deviation asked for, so that the counting takes no locked
  instruction). A thread that is not alone on its CPU uses a shared cell with the add.
- The latency measured runs from the source handing a frame out to a worker starting it; the way back is not in it.
- A claimed counter cell is never released: a tally lives for one fork.

## Release builds, target CPU, and PGO/BOLT

### Default release profile

Workspace release builds enable fat LTO (`lto = "fat"`) and a single codegen unit (`codegen-units = 1`) while keeping `panic = "unwind"` so `euhedral-core`'s panic-recovery contract and `catch_unwind` tests remain intact:

```text
cargo build --release -p euhedral-benchmarks
bazel build --config=release //euhedral-benchmarks:high_contention_throughput
```

### Target-CPU ISA builds

For portable AVX2/BMI2 x86-64 binaries or host-tuned benchmark runs, add a target-CPU flag (kept opt-in so default release binaries stay portable across baseline CPUs):

```text
# Cargo
RUSTFLAGS="-C target-cpu=x86-64-v3" cargo build --release -p euhedral-benchmarks
RUSTFLAGS="-C target-cpu=native" cargo build --release -p euhedral-benchmarks

# Bazel
bazel build --config=release-x86-64-v3 //euhedral-benchmarks:high_contention_throughput
bazel build --config=release-native //euhedral-benchmarks:high_contention_throughput
```

### Profile-Guided Optimization (PGO)

Use a scratch directory outside `/tmp` (for example under `CARGO_TARGET_DIR` or `./target`) for profile data. Ensure `llvm-profdata` from the active Rust toolchain (`rustup component add llvm-tools`) is on `PATH`, or invoke it from `$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | awk '/host:/ {print $2}')/bin/llvm-profdata`.

```text
PGO_DIR="${CARGO_TARGET_DIR:-$PWD/target}/pgo"
rm -rf "$PGO_DIR" && mkdir -p "$PGO_DIR/raw"

# 1. Build an instrumented release binary.
RUSTFLAGS="-C target-cpu=native -C profile-generate=$PGO_DIR/raw" \
  cargo build --release -p euhedral-benchmarks --bin high_contention_throughput

# 2. Run a representative training workload to emit .profraw files.
"${CARGO_TARGET_DIR:-$PWD/target}/release/high_contention_throughput" \
  --forks 1 --iterations 2 --seconds 2

# 3. Merge raw profiles into a single .profdata file.
llvm-profdata merge -o "$PGO_DIR/merged.profdata" "$PGO_DIR/raw"

# 4. Rebuild with the merged profile.
RUSTFLAGS="-C target-cpu=native -C profile-use=$PGO_DIR/merged.profdata" \
  cargo build --release -p euhedral-benchmarks --bin high_contention_throughput
```

### Optional post-link reordering with BOLT

On Linux hosts with `perf` (LBR support) and `llvm-bolt` installed, an additional post-link layout pass can be layered on top of the PGO binary by emitting relocations (`-C link-arg=-Wl,--emit-relocs`):

```text
BOLT_DIR="${CARGO_TARGET_DIR:-$PWD/target}/bolt"
BIN="${CARGO_TARGET_DIR:-$PWD/target}/release/high_contention_throughput"
rm -rf "$BOLT_DIR" && mkdir -p "$BOLT_DIR"

# 1. Rebuild the PGO binary with linker relocations preserved.
RUSTFLAGS="-C target-cpu=native -C profile-use=$PGO_DIR/merged.profdata -C link-arg=-Wl,--emit-relocs" \
  cargo build --release -p euhedral-benchmarks --bin high_contention_throughput

# 2. Record branch profile with perf LBR.
perf record -e cycles:u -j any,u -o "$BOLT_DIR/perf.data" -- \
  "$BIN" --forks 1 --iterations 2 --seconds 2

# 3. Convert perf data and optimize binary layout with llvm-bolt.
perf2bolt -p "$BOLT_DIR/perf.data" -o "$BOLT_DIR/perf.fdata" "$BIN"
llvm-bolt "$BIN" -o "$BOLT_DIR/high_contention_throughput.bolt" \
  -data="$BOLT_DIR/perf.fdata" -reorder-blocks=ext-tsp -reorder-functions=hfsort -split-functions
```
