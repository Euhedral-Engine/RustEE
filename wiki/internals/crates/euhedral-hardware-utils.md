# `euhedral-hardware-utils` (Layer 2)

[`euhedral-hardware-utils`](../../../euhedral-hardware-utils/src/lib.rs) sits at Layer 2, depending on `euhedral-data-structures` (for `ClaimCell`, `HotScope`, and `LifecycleMutex`), `log`, `libc` (Unix), and `windows-sys` (Windows). Unlike the upstream Java module -- which extracts and loads a JNI shared library at run time -- this crate invokes OS system calls directly and compiles its Linux, macOS, and Windows topology/resource parsers on every host platform so cross-platform parsing and pressure math are unit-tested everywhere.

## Module & Platform Architecture

| Module | Path | Key Types & Role |
|---|---|---|
| `util` | [`src/util/`](../../../euhedral-hardware-utils/src/util/mod.rs) | Immutable sparse `CpuSet` (`union`, `intersection`, `difference`, `with`, `without`; structural equality/hashing) and `OsName`. |
| `topology` | [`src/topology/`](../../../euhedral-hardware-utils/src/topology/mod.rs) | Immutable `Topology` (`Topology::system()`), `CpuInfo`, `CoreInfo` (`p_core: bool`), `SocketInfo`, `CpuCacheLayout`, hex mask codecs, `source::{TopologyInput, normalize, fallback}`, and lock-free `TopologyMapper`. |
| `affinity` | [`src/affinity/`](../../../euhedral-hardware-utils/src/affinity/mod.rs) | Little-endian bitmasks (`masks.rs`: word `i`, bit `b` = CPU `64 * i + b`), `AffinityController` thread leases, and refcounted per-CPU `PinnedThreadExecutor` + `TaskInterrupt`. |
| `monitor` | [`src/monitor/`](../../../euhedral-hardware-utils/src/monitor/mod.rs) | `ResourceMonitor`, `SystemClock` / `monotonic_now_ns`, typed `Signal` / `CounterSignal` validity rules (`sampling.rs`), fast-attack/slow-release `PressureState` (`pressure.rs`), `LatestValueDispatcher`, `HardwareUtilization` snapshots, and `ThreadUsage` (the calling thread's CPU time and involuntary switches, `thread_usage.rs`). |
| `platform` | [`src/platform/`](../../../euhedral-hardware-utils/src/platform/mod.rs) | Compile-time OS back ends: `linux` (Linux and Android: sysfs topology, cgroup v1/v2 + `/proc` PSI/stat/meminfo/vmstat, `sched_setaffinity`), `macos` (`sysctl`, Mach host/processor info, thread affinity tags), `windows` (processor groups, job objects, `SetThreadGroupAffinity`), and flat unsupported fallback. |

### Platform Capabilities Matrix

| Platform | Topology Discovery | Resource & Effective-CPU Provider | Affinity (`AffinityCapability`) |
|---|---|---|---|
| **Linux / Android** | `/sys/devices/system/cpu` & node/cache sysfs (`layout.rs`) | cgroup v1/v2 (`cpuset.cpus.effective`, `cpu.max`, `memory.*`, PSI) + `/proc/stat`, `/proc/meminfo`, `/proc/diskstats` | `Exact` (`sched_setaffinity` / `sched_getcpu`) |
| **macOS** | `sysctl` (`hw.*`, perflevels for P/E cores) | Mach host/processor statistics + thermal/power state | `LocalityHint` (Mach `THREAD_AFFINITY_POLICY` tags) |
| **Windows** | `GetLogicalProcessorInformationEx` (processor groups, caches, efficiency classes) | Job Object CPU/memory limits + process/system counters | `Exact` (`SetThreadGroupAffinity` across >64-CPU groups) |
| **Other** | Flat fallback (`source::fallback`) | `MonitorError::Unsupported` unless caller supplies a custom provider | `Unsupported` (no-op returning `false`) |

---

## Core Invariants & Internal Mechanisms

### 1. Sparse CPU IDs (`cpu_span` vs. `cpu_count`)

OS logical CPU IDs can be sparse (for example, offline hyperthreads or partitioned NUMA/cgroup sets).
- `Topology::cpu_count()` is the count of present logical CPUs; **never** size a CPU-indexed array by `cpu_count()`.
- `Topology::cpu_span()` (`CpuSet::span()`) is `max_cpu_id + 1`. Always size CPU-indexed tables (`CacheDirectory::slots`, per-CPU tallies) by `cpu_span()` and iterate `topology.cpu_set().iter()` rather than `0..cpu_span()`.
- `CoreInfo::p_core` defaults to `true` and is `false` only when the OS explicitly classifies the core as an efficiency core (Linux `cpu_capacity` / hybrid PMU, macOS `perflevel1`, Windows `EfficiencyClass == 0` on hybrid parts).

### 2. Lock-Free `TopologyMapper` (`src/topology/mapper.rs`)

`TopologyMapper` computes the **effective topology**: `monitor_effective_cpus & topology.cpu_set() & allowed_cpus`. Any core or socket with zero effective CPUs becomes `None` in `EffectiveSystemTopology::socket_topologies` / `EffectiveSocketTopology::effective_core_to_cpu`.

Because `TopologyMapper::update` runs on the periodic tick path (classified hot), updates are completely lock-free:
1. Each caller stamps a monotonic `seq = next_seq.fetch_add(1)` and CASes a boxed `PendingUpdate { seq, effective_cpus }` into `pending: AtomicPtr<PendingUpdate>` only if its `seq` exceeds any already-installed pending update (dropping superseded updates immediately).
2. The caller attempts `drain.try_claim()` (`ClaimCell<DrainState>`). Contending callers leave their `PendingUpdate` in `pending` and return immediately without waiting.
3. The winning drainer swaps `pending` to null, computes whether CPU membership actually changed (ignoring no-op updates so `global_version` and per-socket `version` bump **only** on real membership changes), swaps any new `Arc<EffectiveSystemTopology>` into the latest-wins `latest_pending: AtomicPtr` mailbox, increments `global_version: AtomicU64`, releases the `ClaimGuard` with `release_seq_cst()`, and re-checks `pending`.
4. Hot paths read `global_version()` wait-free (`Acquire` load). Cold rebalance readers call `effective_topology()`, which drains `latest_pending` into `published: LifecycleMutex<Arc<EffectiveSystemTopology>>` (after `HotScope::leave()` if needed by caller).

### 3. Nested Thread Affinity Leases & `PinnedThreadExecutor` (`src/affinity/`)

- **`AffinityController` leases (`controller.rs`):** Process-wide singleton managing per-thread affinity state. A thread's **first** successful `set_affinity` / `set_affinity_set` captures its original OS affinity mask (`base_mask`) as a lease; nested calls narrow or change the mask, and `release_affinity()` restores the original pre-lease mask in one step regardless of nesting depth.
- **Refcounted per-CPU `PinnedThreadExecutor` (`executor.rs`):** Maintains a process-wide registry with at most **one** live executor per logical CPU ID, shared across lattices or fragments pinned to that CPU:
  - `get_or_create(cpu, name)` returns a handle representing one *use* (`Clone` increments the use count; `release()` or `Drop` decrements it).
  - Each `submit` / `submit_interruptible` spawns a dedicated OS thread that pins itself to `cpu` before running the task.
  - **Cooperative per-task vs. global interruption:** `submit_interruptible` returns a `TaskInterrupt` handle that sets the interrupt flag for **that single task** (`affinity::is_interrupted()` reads the calling task's flag). Calling `release()` (or dropping the handle) ends only this caller's use, closing the executor only when the last handle drops -- allowing two lattices sharing a CPU in tests or multi-tenant processes to shut down independently. By contrast, `close()` / `shutdown_now()` interrupts *every* user on that CPU.

### 4. `ResourceMonitor`, Signal Validity, and `LatestValueDispatcher` (`src/monitor/`)

- **Signal validity and counter TTL (`sampling.rs`, `engine.rs`):** Missing, unsupported, or transiently unreadable OS counters are **never** coerced to `0.0`: each `Signal` / `CounterSignal` carries explicit validity metadata. When a monotonic counter fails momentarily, `SampleStateEngine` holds the previous interval's rate within a bounded TTL rather than falsely dropping CPU pressure to zero; `utilization.rs` constructors clamp valid ratios to `[0.0, 1.0]` and sanitize `NaN` or negative numbers to `0.0`.
- **Asymmetric pressure smoothing (`pressure.rs`):** Per-CPU pressure (`CpuSnapshot::pressure` and `HardwareUtilization::per_quota_cpu_pressure`, in `[0.0, 1.0]`) evaluates scheduler run-queue/wait stall, cgroup quota throttling, hypervisor steal/external contention, memory headroom/reclaim stall, I/O queue/latency, and thermal/low-power signals. Each signal is EWMA-smoothed with a **fast attack** and **slow release** and combined via `max`, causing workers (`ControlPlaneFragment::batch_cap`) and caches (`ControlPlaneCache::cap_factor`) to back off quickly under spikes and recover smoothly without oscillation.
- **Lock-free tick & `LatestValueDispatcher` (`monitor/mod.rs`, `dispatcher.rs`):**
  - `system_snapshot()` caches a `SystemSnapshotProvider` in a `thread_local!` per calling thread so external callers never contend with `ResourceMonitor` instances (each monitor owns its own provider inside `ClaimCell` evaluation state).
  - If an on-demand `utilization()` call contends with the polling thread's `ClaimCell`, it returns the latest published `Arc<HardwareUtilization>` without blocking.
  - `LatestValueDispatcher` accepts new snapshots via a single-slot `AtomicPtr` swap (dropping unconsumed older snapshots so slow listeners skip stale ticks rather than building unbounded queues) and unparks its dispatch thread, iterating a copy-on-write listener slice updated only on cold `add_listener`/`remove_listener` under `LifecycleMutex`.
