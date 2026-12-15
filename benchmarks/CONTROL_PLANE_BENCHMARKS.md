# Control-Plane Benchmarks

End-to-end throughput, dispatch latency, single-thread routing hop cost, and idle worker polling
measurements for `euhedral-core` using the `euhedral-benchmarks` suite on a 24-core / 32-thread
Intel Core i9-14900K desktop workstation under full-machine exclusion.

Highlights on this machine (commit `fd6bcd153bd8`, default portable release profile):

- **Peak high-contention throughput (`--pooled --no-latency`):** **2,041,921,952 +- 42,379,709
  ops/s** (**0.4899 +- 0.0102 ns/op**) across 31 worker CPUs and 32 concurrent sources.
- **Pooled throughput with 1-in-64 latency sampling (`--pooled`):** **1,993,731,301 +- 14,713,975
  ops/s** (**0.5016 +- 0.0037 ns/op**) with **P50 = 20 ns**, **P90 = 28 ns**, and **P99 = 40 ns**
  across 2.34 billion latency samples.
- **Default recycled-frame throughput (with latency sampling):** **1,374,785,436 +- 14,017,358
  ops/s** (**0.7275 +- 0.0074 ns/op**; **1,451,970,632 ops/s** / **0.6888 ns/op** with
  `--no-latency`), including full round-trip `FrameBox` recycling through per-source queues.
- **Single-thread routing path (`push_path`, 4 shards x 4 workers):** **12.156 ns/push** portable
  (**11.791 ns/push** with `target-cpu=native`), of which **3.857 ns** is frame allocation and drop
  calibration (~**8.30 ns** net routing hops; **0.288 ns** `DownstreamSlot` read).
- **Idle worker polling (`idle_polls`, 10 s window, 31 active workers):** **2.61M polls/s** on 1
  empty lane and **3.51M total polls/s** (**109.6k polls/s** per lane, uniform across all 32 lanes)
  at ~**12.0%** average CPU per active worker.

All results apply only to this machine, operating system, toolchain, build flags, and commit.

[Test system](#test-system) | [High-contention throughput](#high-contention-throughput) | [Push path](#push-path) | [Idle worker polling](#idle-worker-polling) | [Reproducing](#reproducing-the-benchmarks)

## Test system

| Config | Value |
|:-------|:------|
| Host | Desktop workstation (single socket, 1 NUMA node) |
| Operating system | Ubuntu 26.04.1 LTS (Linux `7.0.0-44-generic` x86_64) |
| Processor | Intel Core i9-14900K (x86_64) |
| Physical / logical CPUs | 24 physical cores / 32 logical CPUs (8 P-cores / 16 threads: CPUs 0-15; 16 E-cores: CPUs 16-31) |
| Caches | L1d 896 KiB (24x), L1i 1.3 MiB (24x), L2 32 MiB (12x), L3 36 MiB (1x) |
| Memory | 61 GiB RAM |
| Rust toolchain | `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, LLVM 23.1.1 |
| Release profile | `cargo build --release` (`lto = "fat"`, `codegen-units = 1`, `panic = "unwind"`) |
| Optional native build | Same release profile plus `RUSTFLAGS="-C target-cpu=native"` |
| Isolation | Full-machine exclusion via `system-run --system` (`system-arbiter`) |
| Commit | `fd6bcd153bd8c891a063de9d8ea3a77419c634fe` |
| Date | 2026-12-15 |

## High-contention throughput

Source: [`euhedral-benchmarks/src/bin/high_contention_throughput.rs`](../euhedral-benchmarks/src/bin/high_contention_throughput.rs)

### What the benchmark does

Measures sustained peak ingest, routing, and execution throughput of `ControlPlaneLattice` under
heavy multi-source contention using pre-allocated no-op frames:

- **Workload:** 32,000,000 completions (`TASKS`) per invocation executed via `DefaultExecutor`.
- **Contention topology:** 32 concurrent upstream sources (one per logical CPU) feeding one
  lattice. Each source circulates 2,048 frames.
  - Default mode circulates `FrameBox`es round-trip back to each source's `PointerMpscQueue` on
    completion, so every measured operation includes full ownership return and recycling.
  - `--pooled` returns completed frames to per-thread local pools on the finishing worker (avoiding
    cross-core return traffic when that worker pulls next).
- **Harness core isolation:** The driver thread pins itself to efficiency core 23 (CPU 31) and
  excludes it from `LatticeConfig::allowed_cpus`, leaving 31 worker CPUs (`0..=30`) exclusively for
  the lattice.
- **Measurement protocol:** 3 separate child-process forks per run; each fork executes 3 warm-up
  iterations (3 s each) followed by 5 measured iterations (5 s each), yielding 15 measured
  iterations per configuration.
- **Latency sampling:** By default, every 64th frame stamps `Instant::now()` on hand-out and records
  elapsed dispatch-to-execute latency into a per-worker log-linear histogram (`--no-latency` turns
  sampling off; `--trivial-placement` attaches a no-op placement policy to isolate placement hook
  cost).

### Results at a glance

Higher `ops/s` and lower `ns/op` are better. All runs used 3 forks, 15 measured iterations, 32
sources, 31 worker CPUs (`0..=30`), and harness core 23.

| Configuration | Build | Throughput (ops/s) | Std dev (ops/s) | Avg ns/op | Std dev (ns/op) | Latency samples | P0 (ns) | P25 (ns) | P50 (ns) | P90 (ns) | P99 (ns) | P100 (ns) |
|:--------------|:------|-------------------:|----------------:|----------:|----------------:|----------------:|--------:|---------:|---------:|---------:|---------:|----------:|
| Default (recycled, latency on) | Portable | 1,374,785,436 | 14,017,358 | 0.7275 | 0.0074 | 1,615,538,268 | 11 | 20 | 21 | 31 | 58 | 239,075,327 |
| `--no-latency` | Portable | 1,451,970,632 | 14,791,887 | 0.6888 | 0.0070 | off | - | - | - | - | - | - |
| `--trivial-placement` | Portable | 1,263,277,125 | 17,489,966 | 0.7917 | 0.0110 | 1,486,567,703 | 12 | 21 | 22 | 34 | 57 | 180,355,071 |
| `--pooled` | Portable | 1,993,731,301 | 14,713,975 | 0.5016 | 0.0037 | 2,341,315,093 | 11 | 20 | 20 | 28 | 40 | 185,597,951 |
| `--pooled --no-latency` | Portable | 2,041,921,952 | 42,379,709 | 0.4899 | 0.0102 | off | - | - | - | - | - | - |
| Default (recycled, latency on) | `target-cpu=native` | 1,364,356,943 | 15,442,676 | 0.7330 | 0.0083 | 1,605,789,829 | 11 | 20 | 20 | 30 | 56 | 358,612,991 |
| `--pooled --no-latency` | `target-cpu=native` | 1,920,899,025 | 267,827,875 | 0.5318 | 0.0865 | off | - | - | - | - | - | - |

Observations on this host:

- Turning off 1-in-64 latency sampling (`--no-latency`) adds +5.6% throughput on the default path
  (+0.0387 ns/op saved) and +2.4% on `--pooled` (+0.0117 ns/op saved).
- Attaching a no-op placement policy (`--trivial-placement`) costs ~0.064 ns/op (-8.1% throughput)
  at full all-core saturation, with P50 shifting by 1 ns (21 ns -> 22 ns).
- On `--pooled --no-latency` with `target-cpu=native`, individual iterations peaked at 2.113B ops/s
  (fork 3 mean 2.093B ops/s, 0.4777 ns/op), while forks 1 and 2 saw temporary all-core boost dips
  down to 1.42-1.48B ops/s, driving the higher cross-fork standard deviation.

<details>
<summary>Per-fork breakdown (mean, min, max across 5 measured iterations per fork)</summary>

| Configuration | Build | Fork | Mean ops/s | Min ops/s | Max ops/s | Mean ns/op |
|:--------------|:------|-----:|-----------:|----------:|----------:|-----------:|
| Default | Portable | 1 | 1,373,708,772 | 1,361,888,980 | 1,387,923,133 | 0.7280 |
| Default | Portable | 2 | 1,385,862,631 | 1,361,273,068 | 1,400,760,770 | 0.7216 |
| Default | Portable | 3 | 1,364,784,905 | 1,355,541,779 | 1,373,401,512 | 0.7327 |
| `--no-latency` | Portable | 1 | 1,465,249,898 | 1,450,312,986 | 1,482,181,419 | 0.6825 |
| `--no-latency` | Portable | 2 | 1,443,519,005 | 1,428,338,166 | 1,461,115,443 | 0.6928 |
| `--no-latency` | Portable | 3 | 1,447,142,995 | 1,437,176,701 | 1,460,369,796 | 0.6911 |
| `--trivial-placement` | Portable | 1 | 1,280,696,716 | 1,271,939,123 | 1,289,929,825 | 0.7808 |
| `--trivial-placement` | Portable | 2 | 1,263,172,233 | 1,245,392,172 | 1,278,644,271 | 0.7918 |
| `--trivial-placement` | Portable | 3 | 1,245,962,426 | 1,234,724,594 | 1,252,853,199 | 0.8026 |
| `--pooled` | Portable | 1 | 1,995,474,151 | 1,987,715,759 | 2,014,326,046 | 0.5011 |
| `--pooled` | Portable | 2 | 2,004,055,689 | 1,995,981,175 | 2,011,224,498 | 0.4990 |
| `--pooled` | Portable | 3 | 1,981,664,062 | 1,956,783,020 | 2,002,550,289 | 0.5047 |
| `--pooled --no-latency` | Portable | 1 | 2,011,053,571 | 1,980,198,122 | 2,085,466,104 | 0.4974 |
| `--pooled --no-latency` | Portable | 2 | 2,040,061,172 | 2,000,345,821 | 2,101,510,264 | 0.4904 |
| `--pooled --no-latency` | Portable | 3 | 2,074,651,112 | 2,068,856,443 | 2,081,941,684 | 0.4820 |
| Default | `target-cpu=native` | 1 | 1,367,859,982 | 1,354,404,531 | 1,379,060,508 | 0.7311 |
| Default | `target-cpu=native` | 2 | 1,355,986,586 | 1,348,150,148 | 1,366,819,190 | 0.7375 |
| Default | `target-cpu=native` | 3 | 1,369,224,262 | 1,336,017,060 | 1,391,902,326 | 0.7305 |
| `--pooled --no-latency` | `target-cpu=native` | 1 | 1,758,946,979 | 1,482,697,444 | 2,112,822,542 | 0.5830 |
| `--pooled --no-latency` | `target-cpu=native` | 2 | 1,910,273,895 | 1,420,208,007 | 2,084,796,210 | 0.5348 |
| `--pooled --no-latency` | `target-cpu=native` | 3 | 2,093,476,202 | 2,070,197,657 | 2,111,790,225 | 0.4777 |

</details>

## Push path

Source: [`euhedral-benchmarks/src/bin/push_path.rs`](../euhedral-benchmarks/src/bin/push_path.rs)

Single-thread microbenchmark pushing `BenchmarkFrame`s down a two-level routing tree: a global
`LatticeVertex` routing to 4 shard `LatticeVertex` nodes, each routing to 4 worker `LatticeEdge`s
ending in a sink receiver. Each run executes 40 measured samples of 2,000,000 ops (after 3 warm-up
samples). `--calibrate` measures `BenchmarkFrame` allocation and drop alone so the net routing hop
cost can be isolated.

| Mode | Build | Mean (ns/op) | Throughput (ops/s) | P0 (ns) | P25 (ns) | P50 (ns) | P90 (ns) | P99 (ns) | P100 (ns) | `slot_read` (ns) |
|:-----|:------|-------------:|-------------------:|--------:|---------:|---------:|---------:|---------:|----------:|-----------------:|
| Full push path (4x4) | Portable | 12.156 | 82,260,660 | 11.804 | 12.001 | 12.147 | 12.468 | 12.801 | 12.801 | 0.288 |
| Calibration (alloc+drop) | Portable | 3.857 | 259,269,458 | 3.739 | 3.790 | 3.822 | 3.925 | 4.476 | 4.476 | 0.275 |
| Net routing hops (derived) | Portable | ~8.299 | - | - | - | ~8.325 | - | - | - | - |
| Full push path (4x4) | `target-cpu=native` | 11.791 | 84,806,908 | 11.346 | 11.561 | 11.786 | 12.114 | 12.400 | 12.400 | 0.280 |
| Calibration (alloc+drop) | `target-cpu=native` | 3.960 | 252,528,661 | 3.690 | 3.825 | 3.906 | 4.170 | 4.863 | 4.863 | 0.594 |
| Net routing hops (derived) | `target-cpu=native` | ~7.831 | - | - | - | ~7.880 | - | - | - | - |

## Idle worker polling

Source: [`euhedral-benchmarks/src/bin/idle_polls.rs`](../euhedral-benchmarks/src/bin/idle_polls.rs)

Samples `/proc/self/task` over a 10 s window (after a 2 s settle period) while the lattice polls
empty sources (`--lanes`) and push-only sources (`--push-only`, pushing one frame every
`--push-every` requests). All runs used the portable release build on 31 active worker threads (58
total threads started by the lattice including non-active/helper threads).

| Scenario | Active workers | Avg CPU / active worker (10 s) | Total active CPU (s / 10 s) | Voluntary ctx sw/s | Involuntary ctx sw/s | Empty lane polls/s (total) | Per-lane polls/s (avg, P0-P100) | Push-only polls/s (total) |
|:---------|---------------:|-------------------------------:|----------------------------:|-------------------:|---------------------:|---------------------------:|--------------------------------:|--------------------------:|
| `--lanes 1` | 31 | 1.197 s (12.0%) | 37.12 s | 1,757,165 | 58 | 2,610,347 | 2,610,347 (single lane) | - |
| `--lanes 32` | 31 | 1.200 s (12.0%) | 37.19 s | 1,753,485 | 53 | 3,507,439 | 109,607 (109,486 - 109,659) | - |
| `--lanes 16 --push-only 16 --push-every 100` | 31 | 1.322 s (13.2%) | 40.99 s | 1,724,239 | 764 | 2,795,319 | 174,707 (174,583 - 174,824) | 2,792,554 |

In the 32-lane and mixed 16+16 runs, per-lane poll rates across the empty lanes stayed within 0.2%
between P0 and P100 (0.16% and 0.14%), and the 16 push-only sources stayed within 0.44% (173,893 to
174,657 polls/s), reflecting even Fisher-Yates handle shuffling across all workers.

## Known limitations

- Single desktop system with hybrid P-core / E-core architecture and dynamic turbo boost; sustained
  multi-minute all-core runs can experience thermal or power-limit frequency dips (visible in forks
  1 and 2 of `target-cpu=native --pooled --no-latency`).
- `high_contention_throughput` P100 tails reflect rare OS timer/scheduler preemptions across
  billions of sampled frames on a standard `PREEMPT_DYNAMIC` desktop kernel.
- Results apply only to this machine, kernel, toolchain, build profile, and commit.

## Reproducing the benchmarks

Build portable release binaries (and optionally `target-cpu=native` into a separate target
directory):

```bash
mise exec -- cargo build --release -p euhedral-benchmarks --bins
CARGO_TARGET_DIR=target-native RUSTFLAGS="-C target-cpu=native" \
  mise exec -- cargo build --release -p euhedral-benchmarks --bins
```

Run each campaign alone on the machine (on this host, prefixed with
`system-run --system --mem 8G --est 300 --who <name> --`):

```bash
# High-contention throughput
target/release/high_contention_throughput
target/release/high_contention_throughput --no-latency
target/release/high_contention_throughput --trivial-placement
target/release/high_contention_throughput --pooled
target/release/high_contention_throughput --pooled --no-latency
target-native/release/high_contention_throughput
target-native/release/high_contention_throughput --pooled --no-latency

# Push path
target/release/push_path
target/release/push_path --calibrate
target-native/release/push_path
target-native/release/push_path --calibrate

# Idle worker polling
target/release/idle_polls --lanes 1 --seconds 10
target/release/idle_polls --lanes 32 --seconds 10
target/release/idle_polls --lanes 16 --push-only 16 --push-every 100 --seconds 10
```
