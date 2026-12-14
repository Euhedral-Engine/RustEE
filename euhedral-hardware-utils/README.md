# euhedral-hardware-utils

CPU topology, thread affinity, pinned executors and resource-pressure monitoring for RustEE.

**Documentation.** See [`../wiki/using/execution-model.md`](../wiki/using/execution-model.md) and [`../wiki/optimizing/locality-and-sharding.md`](../wiki/optimizing/locality-and-sharding.md) for application usage and tuning, and [`../wiki/internals/crates/euhedral-hardware-utils.md`](../wiki/internals/crates/euhedral-hardware-utils.md) for this crate's implementation internals.

**What it holds.** A `ResourceMonitor` samples the machine's pressure, a `TopologyMapper` places work on cores,
a `PinnedThreadExecutor` runs tasks on a fixed CPU, and a `CpuInfo` describes where a thread runs.

**Platforms.** The back end is chosen at compile time:

| Platform | Topology | Resources | Affinity |
|---|---|---|---|
| Linux, Android | sysfs | cgroups and `/proc` | exact masks (`AffinityCapability::Exact`) |
| macOS | sysctl | Mach and `NSProcessInfo` | affinity tags, a locality hint only (`LocalityHint`) |
| Windows | processor groups | job objects and process counters | group affinity (`Exact`) |
| other | a flat fallback | none: supply a provider | unsupported |

RustEE runs on x86 and arm64. It is untested on mobile.

## Modules

| Module | Main types |
|---|---|
| [`topology`](src/topology/mod.rs) | `Topology` (immutable; `Topology::system()` probes the host), `CpuInfo`, `CoreInfo`, `SocketInfo`, `CpuCacheLayout`; `TopologyMapper` (`topology::mapper`) and its `EffectiveSystemTopology` / `EffectiveSocketTopology` snapshots; `parse_hex_mask`, `to_hex_mask`, `ranges`. |
| [`topology::source`](src/topology/source.rs) | Raw observations (`TopologyInput`, `LogicalCpu`, `CacheDomain`) and `normalize` / `fallback`, to build a fixture topology or describe a machine this crate does not probe. |
| [`affinity`](src/affinity/mod.rs) | Free functions on the calling thread (`set_affinity`, `set_affinity_set`, `release_affinity`, `current_cpu`, `current_cpu_info`, `capability`, `base_mask`); `AffinityController` (`affinity::controller`), `AffinityCapability`, `AffinityProvider`; `PinnedThreadExecutor`, `Registry`, `TaskBinding` (`affinity::executor`, thread safe), and `is_interrupted`. |
| [`affinity::masks`](src/affinity/masks.rs) | Little-endian CPU masks: word `i`, bit `b` is CPU `64 * i + b`. |
| [`monitor`](src/monitor/mod.rs) | `ResourceMonitor` and `MonitorState`; `compat::LegacyAdapter`; `dispatcher::LatestValueDispatcher` (thread safe); `engine::{SampleStateEngine, SlowSampleCache}` and `pressure::{PressureState, evaluate}` (single-owner); the published `HardwareUtilization` with its `SocketSnapshot`, `CoreSnapshot` and `CpuSnapshot`; `system_snapshot`. |
| [`monitor::ThreadUsage`](src/monitor/thread_usage.rs) | `ThreadUsage::now()`: the calling thread's CPU time and involuntary context switches (Linux and Android; the default elsewhere), to tell OS preemption from slow code. A plain value; thread safe. |
| [`monitor::sampling`](src/monitor/sampling.rs) | Typed signals (`Signal`, `Signal::ratio`, `CounterSignal`, gauges), their validity and resolution, and the provider traits a custom back end implements. |
| [`monitor::utilization`](src/monitor/utilization.rs) | The published records, plus `sanitize_ratio` and `sanitize_telemetry`. Ratios are clamped to `[0, 1]`; NaN and negatives become zero. |
| [`util`](src/util/mod.rs) | `CpuSet` (`util::cpu_set`, including `CpuSet::from_owned_words`), the immutable sparse set of logical CPU ids every module shares; `OsName`. |

## Key concepts

### Topology and CPU sets

A `Topology` lists the logical CPUs, cores, sockets and caches. Logical CPU ids are the OS ids and
may be sparse: `cpu_span()` is the highest id plus one (size id-indexed arrays by it), `cpu_count()`
is the number of CPUs, and you iterate `cpu_set()` rather than `0..span`. A lookup for an id that
is not active returns `None`. Cores carry a `p_core` flag, false only for a core the platform
classified as an efficiency core.

A `CpuSet` has no mutators: `union`, `intersection`, `difference`, `with` and `without` return new
sets, and equal sets always compare and hash equal.

```rust
use euhedral_hardware_utils::topology::Topology;
use euhedral_hardware_utils::util::CpuSet;

let topology = Topology::system();
assert!(topology.cpu_count() >= 1);
for cpu in topology.cpu_set().iter() {
    let info = topology.cpu_info(cpu).unwrap();
    assert_eq!(info.cpu, cpu);
    assert!(topology.core_info(info.core).unwrap().cpus.contains(cpu));
}

let set: CpuSet = [0, 2, 5].into_iter().collect();
assert_eq!(set.span(), 6);
assert_eq!(set.without(2), [0, 5].into_iter().collect());
```

### Effective topology

The **effective topology** is the part of the topology usable right now: the CPUs the resource monitor reports as effective (on Linux, the cgroup's `cpuset`), within the CPUs allowed when the `TopologyMapper` was built. `effective_topology()` returns an immutable snapshot, and `TopologyMapper::global_version()` changes whenever membership changes. A socket or core with no effective CPU is inactive. The mapper is safe to read from any thread.

### Affinity and pinning

The free functions in `affinity` act on the calling thread. `release_affinity` restores the thread's original binding, however many requests were nested. What a request
can do depends on `capability()`: `Exact` applies the whole mask, `LocalityHint` only a scheduler
preference, and `Unsupported` changes nothing and returns `false`.

A `PinnedThreadExecutor` runs each command pinned to one CPU. There is at most one live executor per CPU in the process, shared by everyone who asks for that CPU. Cloning a handle adds a use, and `release` (or dropping the handle) ends it. The executor closes when its last use ends. Interruption is cooperative: `shutdown_now` and `close` set a flag on every task, and
`submit_interruptible` returns a `TaskInterrupt` that sets it on one task alone; a task reads it with
`is_interrupted()`. `close` closes the executor for every user; a user that only wants to stop its own
work interrupts its task and releases its handle.

```rust
use euhedral_hardware_utils::affinity::{self, AffinityCapability, PinnedThreadExecutor};

let cpu = affinity::base_mask().first().unwrap();
let executor = PinnedThreadExecutor::get_or_create(cpu, "example").unwrap();
let ran_on = executor.submit(affinity::current_cpu).unwrap().join().unwrap();
if affinity::capability() == AffinityCapability::Exact && ran_on.is_some() {
    assert_eq!(ran_on, Some(cpu));
}
executor.release();
```

### Monitor and pressure

A `ResourceMonitor` samples the machine every 200 ms by default, publishes a smoothed `HardwareUtilization`, keeps its `TopologyMapper` in step with the effective CPUs, and calls its listeners with the latest value. A slow listener skips values. Lifecycle: `New` ->
`start` -> `Running` <-> `Stopped` -> `close` -> `Closed`; dropping the monitor starts the close and returns at once, on any thread (a hot path's included): it takes no lock and does not wait. Call `close` or `close_timeout` first from a cold thread to wait for the monitor's threads.

**Pressure** is a per-CPU value in `[0, 1]` (`HardwareUtilization::per_quota_cpu_pressure`, and
`CpuSnapshot::pressure`). A failed or unsupported read is reported as unavailable, never as zero. A caller can scale its work by this value: lower a batch cap as the CPU's pressure rises.

```rust,no_run
use euhedral_hardware_utils::monitor::{MonitorError, ResourceMonitor};
use euhedral_hardware_utils::topology::TopologyMapper;
use std::sync::Arc;
use std::time::Duration;

let mapper = Arc::new(TopologyMapper::new());
let monitor = match ResourceMonitor::with_period(mapper.clone(), Duration::from_millis(50)) {
    Err(MonitorError::Unsupported) => return, // no provider on this platform
    other => other.unwrap(),
};
monitor.start().unwrap();
std::thread::sleep(Duration::from_millis(200));
if let Some(utilization) = monitor.utilization() {
    println!("pressure per CPU: {:?}", utilization.per_quota_cpu_pressure);
}
println!("effective CPUs: {}", mapper.effective_topology().effective_cpus);
monitor.close();
```

## Build and test

```sh
mise exec -- cargo test -p euhedral-hardware-utils
```

Linux builds need a C linker and libc headers (see `mise.toml`). The first two examples above run as doctests; the monitor example is compiled only (`no_run`).
