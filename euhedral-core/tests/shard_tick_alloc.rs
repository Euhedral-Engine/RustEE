//! Steady-state `ControlPlaneShard::update` ticks take no lifecycle lock and allocate nothing.
//! This binary counts every allocation of the process, so it holds one test and runs alone.
#![cfg(not(loom))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

use euhedral_core::config::CloneConfig;
use euhedral_core::control_plane::{CacheDirectory, ControlPlaneShard};
use euhedral_core::flow_control::{LatticeEdge, UpstreamRegistry};
use euhedral_core::generics::CloneableObject;
use euhedral_data_structures::sync::HotScope;
use euhedral_hardware_utils::monitor::{
    CoreSnapshot, HardwareUtilization, HardwareUtilizationParts, SocketSnapshot,
};
use euhedral_hardware_utils::topology::{EffectiveSocketTopology, Topology};
use euhedral_hardware_utils::util::CpuSet;

static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static COUNT_THIS_THREAD: Cell<bool> = const { Cell::new(false) };
}

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; `COUNT_THIS_THREAD` uses
// `const` static TLS and `try_with` so it never allocates or panics during thread teardown.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNT_THIS_THREAD.try_with(Cell::get).unwrap_or(false) {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        }
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if COUNT_THIS_THREAD.try_with(Cell::get).unwrap_or(false) {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        }
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

struct AtomicClone {
    started: AtomicBool,
    updates: Arc<AtomicUsize>,
}

impl AtomicClone {
    fn template(updates: Arc<AtomicUsize>) -> Arc<Self> {
        Arc::new(Self {
            started: AtomicBool::new(false),
            updates,
        })
    }
}

impl CloneableObject for AtomicClone {
    fn clone_object(&self, _config: &CloneConfig) -> Arc<dyn CloneableObject> {
        Arc::new(Self {
            started: AtomicBool::new(false),
            updates: Arc::clone(&self.updates),
        })
    }

    fn start(&self) {
        self.started.store(true, Ordering::Release);
    }

    fn is_started(&self) -> bool {
        self.started.load(Ordering::Acquire)
    }

    fn update(&self, _snapshot: &CoreSnapshot) {
        self.updates.fetch_add(1, Ordering::Relaxed);
    }

    fn close(&self) {
        self.started.store(false, Ordering::Release);
    }
}

fn cpus_of(core: usize) -> CpuSet {
    CpuSet::range(2 * core, 2 * core + 2)
}

fn socket_topology(span: usize, version: u64, cores: &[usize]) -> EffectiveSocketTopology {
    let mut effective_core_to_cpu = vec![None; span];
    for &core in cores {
        effective_core_to_cpu[core] = Some(cpus_of(core));
    }
    EffectiveSocketTopology {
        version,
        socket_id: 0,
        effective_cores: cores.iter().copied().collect(),
        effective_cpus: cores
            .iter()
            .flat_map(|&core| cpus_of(core).iter().collect::<Vec<_>>())
            .collect(),
        effective_core_to_cpu,
    }
}

fn socket_snapshot(span: usize) -> SocketSnapshot {
    let utilization = HardwareUtilization::new(HardwareUtilizationParts {
        quota_cpus: (2 * span) as f64,
        global_effective_cpus: CpuSet::range(0, 2 * span),
        ..Default::default()
    });
    let all = socket_topology(span, 0, &(0..span).collect::<Vec<_>>());
    utilization
        .socket_snapshot(0, &all.effective_core_to_cpu, (2 * span) as f64)
        .unwrap()
        .unwrap()
}

#[test]
fn shard_ticks_take_no_lock_and_allocate_nothing() {
    COUNT_THIS_THREAD.with(|flag| flag.set(true));
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(std::hint::black_box(Box::new(7u64)));
    COUNT_THIS_THREAD.with(|flag| flag.set(false));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "the counting allocator is live"
    );

    const SPAN: usize = 4;
    const CORES: &[usize] = &[0, 1, 2, 3];
    const TICKS: usize = 1_000;

    let registry = UpstreamRegistry::new();
    let directory = CacheDirectory::new(registry.clone(), Topology::system().clone());
    let upstream = LatticeEdge::new(&registry, Default::default());
    let updates = Arc::new(AtomicUsize::new(0));
    let template = AtomicClone::template(Arc::clone(&updates));
    let shard = ControlPlaneShard::new(
        &directory,
        0,
        "shard-alloc",
        template,
        Duration::from_secs(10),
        SPAN,
    );
    let snap = socket_snapshot(SPAN);
    let topo = socket_topology(SPAN, 1, CORES);

    shard.start(Some(&snap), &topo, upstream);
    // Warm up once so `tick_view` drains `pending_clones`.
    shard.update(Some(&snap), &topo);
    let updates_before = updates.load(Ordering::Relaxed);
    assert_eq!(updates_before, CORES.len() * 2);

    let allocs_before = ALLOCATIONS.load(Ordering::Relaxed);
    COUNT_THIS_THREAD.with(|flag| flag.set(true));
    {
        let _hot = HotScope::enter();
        for _ in 0..TICKS {
            shard.update(Some(&snap), &topo);
        }
    }
    COUNT_THIS_THREAD.with(|flag| flag.set(false));
    let allocs = ALLOCATIONS.load(Ordering::Relaxed) - allocs_before;
    assert_eq!(
        allocs, 0,
        "steady-state ControlPlaneShard::update allocated {allocs} times over {TICKS} ticks"
    );
    assert_eq!(
        updates.load(Ordering::Relaxed) - updates_before,
        TICKS * CORES.len(),
        "every core clone received every tick"
    );

    shard.close();
}
