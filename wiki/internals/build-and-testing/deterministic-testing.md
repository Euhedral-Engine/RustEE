# Deterministic Testing, Loom & Miri

Tests in RustEE never use `thread::sleep` or wall-clock timing thresholds to decide correctness. Generous timeouts (`10-20 s`) exist solely as hang guards so livelocks fail with a diagnostic rather than stalling CI. Ordering, timeouts, hardware faults, OOM paths, and protocol framing splits are driven deterministically through virtual clocks, stepped fake backends, counting allocators, Loom exhaustively explored schedules, and Miri.

## Deterministic Test Doubles Across the Stack

| Subsystem | Deterministic Harness | Location & Feature Gate | Capabilities |
|---|---|---|---|
| Clocks & Timers | `StepClock`, `Completions::with_step_clock` | [`euhedral-graph/src/testing.rs`](../../../euhedral-graph/src/testing.rs) (`euhedral-graph/testing`) | Advances monotonic `Instant`s manually with zero wall-clock waits; drives `Completions::at`, the `Clock` every `euhedral-net` source reads, `StageGraph` `retry_backstop`, and `euhedral-net` `StopPolicy` / `RetryPolicy` / QUIC `IndexedHeap` timers. |
| Device Timelines & Lanes | `FakeDevice`, `FakeLanes`, `StageHarness` | [`euhedral-graph/src/testing.rs`](../../../euhedral-graph/src/testing.rs), [`testing/lanes.rs`](../../../euhedral-graph/src/testing/lanes.rs), [`testing/stage.rs`](../../../euhedral-graph/src/testing/stage.rs) (`testing`) | Stepped `DeviceQueue` and `LaneSubmit` stand-ins; `StageHarness` invokes a `Stage`'s `run`, `pass_gate`, and `abandoned` hooks directly on the calling thread without a graph or lattice. |
| Windows Async I/O | `SimSys` (`Sys` trait seam) | [`euhedral-io/src/win/sim.rs`](../../../euhedral-io/src/win/sim.rs) (`#[cfg(test)]`, runs on Linux/macOS/Windows) | Simulates IOCP packets, `STATUS_PENDING` vs. NT warning completions, kernel `IoRing`, short vectored `WSASend`, UDP GSO/GRO/`MSG_CTRUNC`, TLS `cmsg` records, `CancelIoEx`, and thread-pool jobs on any host OS. |
| Linux `io_uring` | `Uring::enter` closure seam | [`euhedral-io/src/uring.rs`](../../../euhedral-io/src/uring.rs) (`#[cfg(test)]`) | Injects ring entry refusals, partial submissions, and lowered `max_piece` limits to force multi-piece short reads/sends and backlog cancellation. |
| Pinned Host Memory | `FakePinnedHost` | [`euhedral-memory/src/fake.rs`](../../../euhedral-memory/src/fake.rs) (`euhedral-memory/fake`) | Power-of-two size classes (`>= 64 KiB`), live/held/peak byte counters, capacity limits, OOM failure injection, and exact address/size validation on free. |
| GPU Streams, Modules, Graphs & Residency | `FakeContext`, `FakeContextHold`, `FakeGpu`, `FakeCaller` | [`euhedral-gpu/src/fake/mod.rs`](../../../euhedral-gpu/src/fake/mod.rs) (`euhedral-gpu/fake`) | Host-closure kernels, stepped stream execution (`run_until_idle`), primary-context retain/release counting across re-opens, `set_capacity`, `fail_allocs(skip, count)`, `fail_module_loads(skip, count)`, deterministic occupancy modeling, and nested thread-local `FakeGpu::label_caller` call/memory logs. |

## Free-Variable Invariance and Steady-State Zero-Allocation Proofs

### Sans-IO Split-Invariance Suites

Every wire parser and encoder in `euhedral-net` (`parse`, `proto::h1`, `proto::h2`, `proto::h3`, `dns`) is tested by feeding identical valid and adversarial byte transcripts across:
1. One contiguous buffer,
2. Every 1-byte split boundary, and
3. Prime-sized chunks (`7`, `31`, `127` bytes),

asserting bit-identical emitted protocol events or identical error variants at the exact same byte offset.

### Process-Wide Counting-Allocator Tests

Zero-allocation steady-state claims are verified by dedicated integration binaries (each compiled as its own process so it can install a `#[global_allocator]` wrapper counting `alloc`/`dealloc` calls after warm-up):

- `euhedral-data-structures`: [`tests/u32_slot_map_alloc.rs`](../../../euhedral-data-structures/tests/u32_slot_map_alloc.rs)
- `euhedral-core`: [`tests/placement_alloc.rs`](../../../euhedral-core/tests/placement_alloc.rs), [`tests/shard_tick_alloc.rs`](../../../euhedral-core/tests/shard_tick_alloc.rs), [`tests/pipeline_alloc.rs`](../../../euhedral-core/tests/pipeline_alloc.rs)
- `euhedral-graph`: [`tests/sequencer_alloc.rs`](../../../euhedral-graph/tests/sequencer_alloc.rs), [`tests/lane_intake_alloc.rs`](../../../euhedral-graph/tests/lane_intake_alloc.rs), [`tests/stage_graph_alloc.rs`](../../../euhedral-graph/tests/stage_graph_alloc.rs), [`tests/stage_graph_alloc_threads.rs`](../../../euhedral-graph/tests/stage_graph_alloc_threads.rs), [`tests/stage_graph_hold_alloc.rs`](../../../euhedral-graph/tests/stage_graph_hold_alloc.rs), [`tests/stage_graph_lane_less_alloc.rs`](../../../euhedral-graph/tests/stage_graph_lane_less_alloc.rs), [`tests/stage_graph_retry_alloc.rs`](../../../euhedral-graph/tests/stage_graph_retry_alloc.rs)
- `euhedral-io`: [`tests/uring_poll_alloc.rs`](../../../euhedral-io/tests/uring_poll_alloc.rs), [`tests/frame_io_alloc.rs`](../../../euhedral-io/tests/frame_io_alloc.rs)
- `euhedral-net`: [`tests/steady_state_alloc.rs`](../../../euhedral-net/tests/steady_state_alloc.rs)
- `euhedral-gpu`: [`tests/cuda_alloc.rs`](../../../euhedral-gpu/tests/cuda_alloc.rs), [`tests/cuda_launch_alloc.rs`](../../../euhedral-gpu/tests/cuda_launch_alloc.rs), [`tests/cuda_lane_graph_alloc.rs`](../../../euhedral-gpu/tests/cuda_lane_graph_alloc.rs), [`tests/cuda_stage_alloc.rs`](../../../euhedral-gpu/tests/cuda_stage_alloc.rs)

## Loom Concurrency Models

Lock-free primitives swap `std::sync::atomic` and `std::cell::UnsafeCell` for `loom` equivalents under `--cfg loom` (`euhedral-data-structures/src/sync/loom.rs`, `euhedral-graph/src/sync.rs`, `euhedral-gpu/src/sync.rs`). Run them in `--release` mode so state-space exploration stays fast:

```sh
RUSTFLAGS="--cfg loom" mise exec -- cargo test -p euhedral-data-structures --release --lib -- \
  sync::claim_cell::loom queues::chunk::loom

RUSTFLAGS="--cfg loom" mise exec -- cargo test -p euhedral-graph --release --lib -- \
  sequencer::loom stage_graph::loom take_all::loom lanes::loom

RUSTFLAGS="--cfg loom" mise exec -- cargo test -p euhedral-gpu --release --lib -- \
  ring::loom instances::loom handles::loom
```

**Important Loom limitation on `SeqCst`:** Loom models `Ordering::SeqCst` loads/stores with acquire-release semantics rather than enforcing a global sequential-consistency StoreLoad order. Protocols that rely on a `SeqCst` Dekker handshake (`ClaimGuard::release_seq_cst`, `MarkerRing` `SlotPins`) therefore pair their Loom mutual-exclusion/visibility model with high-iteration native-thread stress tests (`cargo test --release ...`), or insert `#[cfg(loom)] loom::sync::atomic::fence(Ordering::SeqCst)` where documented (`ring.rs`).

## Miri Shards

[`scripts/ci/miri-shards.json`](../../../scripts/ci/miri-shards.json) defines every unit and integration test run under Miri (both single-seed deterministic checks and multi-seed preemptive concurrency checks with `-Zmiri-many-seeds`).

- **Renaming or deleting a Miri-covered test:** [`scripts/ci/miri_build.py`](../../../scripts/ci/miri_build.py) (`--check-names`) lists every test binary and fails CI if any filter or `--skip` in `miri-shards.json` matches zero tests. Update `scripts/ci/miri-shards.json` whenever you rename or move a covered test, and keep loop counts `#[cfg(miri)]`-scaled (`10-50` iterations instead of `10,000+`) so shards finish well inside their lease.
- **Running Miri locally:**
  ```sh
  TOOLCHAIN=$(cat scripts/ci/miri-toolchain)
  RUSTUP_TOOLCHAIN="$TOOLCHAIN" cargo miri test -p euhedral-core --lib -- generics::
  ```

## Hardware-Dependent and GPU Device Test Conventions

1. **CPU topology tests (`euhedral-core`, `euhedral-graph`):** Tests requiring an SMT sibling pair, two distinct physical cores, or `EUHEDRAL_TEST_CPUS` (default `0,1,2,3` in `credit_graph`, `lane_source_lattice`, `lane_source_liveness`) check `affinity::base_mask()` / `Topology` up front and return early cleanly when run in a restricted container. In `credit_graph.rs`, `ThreadUsage` (`clock_gettime(CLOCK_THREAD_CPUTIME_ID)` + `getrusage(RUSAGE_THREAD)` `ru_nivcsw`) distinguishes OS preemption from slow callbacks, failing on >200 us callbacks only when `EUHEDRAL_TEST_TIMING=1` is set.
2. **GPU device skip helpers (`euhedral-memory`, `euhedral-gpu`):**
   - Never write a silent `return;` when `Driver::shared()`, `CudaGpu::open`, `Nvrtc::shared()`, or a driver version/architecture check is unmet.
   - Missing driver, card, or NVRTC must call `skip(...)` ([`euhedral-gpu/tests/common/skip.rs`](../../../euhedral-gpu/tests/common/skip.rs) or `euhedral-memory/tests/cuda.rs`), which prints `DEVICE-TEST-SKIPPED: <reason>`.
   - Hardware capability gaps on an otherwise present GPU (e.g., driver `< 13.1` or compute capability `< 9.0` for TMA `TensorMap` / programmatic launch) must call `skip_hardware(...)`, which prints `DEVICE-TEST-SKIPPED-HARDWARE: <reason>`.
   - Under `bazel test --config=gpu //...` (which sets `EUHEDRAL_DEVICE_REQUIRED=1`) and CI's `device_check.py`, any `DEVICE-TEST-SKIPPED:` panics/fails the run, whereas `DEVICE-TEST-SKIPPED-HARDWARE:` is reported and accepted.
   - Sticky fault tests (`cuda_fault.rs`, `cuda_fault_drop.rs`, `cuda_retire_fault.rs`, `cuda_lanes_fault.rs`) must live in dedicated integration test binaries because poisoning a CUDA primary context is irreversible for the life of the process.
