use std::sync::Arc;

use crate::fake::{FakeGpu, FakeKernel, FakeModule, FakeQueue, FakeStream};
use crate::{
    Args, Dim3, Enqueue, GpuError, GraphBody, GraphCache, GraphHold, LaneEnqueue, Launch, Module,
    Ran, Sequence, SharedGraphCache, SharedLanes, StreamOptions, open_shared_lanes,
};
use euhedral_graph::LaneId;

use super::super::eviction::{EvictionPolicy, LfuEviction, LruEviction};
use super::*;

struct Steps<'a> {
    kernel: &'a FakeKernel,
    launches: u32,
}

impl GraphBody<FakeGpu> for Steps<'_> {
    fn enqueue<E: Enqueue<Kernel = FakeKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
        for i in 0..self.launches {
            let launch = Launch {
                grid: Dim3::x(1),
                block: Dim3::x(32),
                shared_bytes: 0,
                programmatic: false,
            };
            // SAFETY: the fake device reads no addresses.
            unsafe { enq.launch(self.kernel, launch, &Args::new().arg(i))? };
        }
        Ok(())
    }
}

fn owned_rig() -> (Arc<FakeGpu>, FakeStream, FakeKernel) {
    let gpu = FakeGpu::new();
    gpu.define("steps", |_, _, _| Ok(()));
    let (_pool, mut streams) = gpu
        .open_lanes(&["lane"], StreamOptions::default())
        .expect("a lane");
    let module = FakeModule::from_source(&gpu, "steps", &Default::default()).expect("a module");
    let kernel = module.kernel("steps").expect("a kernel");
    (gpu, streams.remove(0), kernel)
}

fn shared_rig() -> (Arc<FakeGpu>, SharedLanes<FakeQueue>, FakeKernel) {
    let gpu = FakeGpu::new();
    gpu.define("steps", |_, _, _| Ok(()));
    let lanes = open_shared_lanes(&gpu, &[("lane", StreamOptions::default())]).expect("a lane");
    let module = FakeModule::from_source(&gpu, "steps", &Default::default()).expect("a module");
    let kernel = module.kernel("steps").expect("a kernel");
    (gpu, lanes, kernel)
}

/// Test policy that evicts the unpinned slot with the largest key.
#[derive(Default, Debug)]
struct MaxKeyPolicy {
    /// `(slot, key, pinned)`
    slots: Vec<(usize, u64, bool)>,
    evictions: usize,
}

impl EvictionPolicy<u64> for MaxKeyPolicy {
    fn on_insert(&mut self, slot: usize, key: &u64) {
        self.slots.push((slot, *key, false));
    }

    fn on_hit(&mut self, _slot: usize, _key: &u64) {}

    fn on_pin(&mut self, slot: usize) {
        if let Some(entry) = self.slots.iter_mut().find(|e| e.0 == slot) {
            entry.2 = true;
        }
    }

    fn on_unpin(&mut self, slot: usize) {
        if let Some(entry) = self.slots.iter_mut().find(|e| e.0 == slot) {
            entry.2 = false;
        }
    }

    fn on_remove(&mut self, slot: usize) {
        let before = self.slots.len();
        self.slots.retain(|e| e.0 != slot);
        assert_eq!(
            self.slots.len() + 1,
            before,
            "on_remove must only be called for tracked non-evicted slots"
        );
    }

    fn evict_victim(&mut self) -> Option<usize> {
        let pos = self
            .slots
            .iter()
            .enumerate()
            .filter(|(_, (_, _, pinned))| !pinned)
            .max_by_key(|(_, (_, key, _))| *key)
            .map(|(i, _)| i)?;
        self.evictions += 1;
        Some(self.slots.swap_remove(pos).0)
    }
}

#[test]
fn lru_eviction_orders_hits_pins_and_removals() {
    let mut lru = LruEviction::<u64>::new();
    assert!(lru.is_empty());
    assert_eq!(lru.len(), 0);
    assert_eq!(lru.evict_victim(), None);

    lru.on_insert(0, &10);
    lru.on_insert(1, &20);
    lru.on_insert(2, &30);
    assert_eq!(lru.len(), 3);
    assert!(!lru.is_empty());

    // Hit moves slot 0 to MRU; slot 1 becomes oldest.
    lru.on_hit(0, &10);
    // Pinning slot 1 excludes it from victim selection.
    lru.on_pin(1);
    assert_eq!(lru.len(), 2);
    assert_eq!(lru.evict_victim(), Some(2));
    assert_eq!(lru.len(), 1);
    // Unpinning slot 1 returns it as MRU; slot 0 is now oldest.
    lru.on_unpin(1);
    assert_eq!(lru.len(), 2);
    assert_eq!(lru.evict_victim(), Some(0));
    lru.on_remove(1);
    assert_eq!(lru.len(), 0);
    assert!(lru.is_empty());
    assert_eq!(lru.evict_victim(), None);
}

#[test]
fn lfu_eviction_keeps_hot_slots_across_cold_scan() {
    let mut lfu = LfuEviction::<u64>::with_capacity(4);
    assert!(lfu.is_empty());
    assert_eq!(lfu.len(), 0);
    assert_eq!(lfu.evict_victim(), None);

    // Insert slots 0 and 1 and warm them with hits.
    lfu.on_insert(0, &100);
    lfu.on_insert(1, &200);
    for _ in 0..5 {
        lfu.on_hit(0, &100);
        lfu.on_hit(1, &200);
    }
    // Insert two cold slots (freq = 1).
    lfu.on_insert(2, &1);
    lfu.on_insert(3, &2);
    assert_eq!(lfu.len(), 4);

    // Repeatedly evict and re-insert cold keys: slots 2 and 3 must absorb every eviction while
    // hot slots 0 and 1 survive.
    for scan_key in 10..30u64 {
        let victim = lfu.evict_victim().expect("cold slot available");
        assert!(
            victim == 2 || victim == 3,
            "hot slot {victim} must not evict during cold scan"
        );
        lfu.on_insert(victim, &scan_key);
    }

    // Draining the remaining slots must evict the two cold slots before the two hot slots.
    let first = lfu.evict_victim().unwrap();
    let second = lfu.evict_victim().unwrap();
    assert!((first == 2 && second == 3) || (first == 3 && second == 2));
    assert_eq!(lfu.evict_victim(), Some(0));
    assert_eq!(lfu.evict_victim(), Some(1));
    assert_eq!(lfu.evict_victim(), None);
    assert!(lfu.is_empty());
}

#[test]
fn lfu_eviction_breaks_equal_frequency_ties_by_lru() {
    let mut lfu = LfuEviction::<u64>::with_capacity(4);
    lfu.on_insert(0, &0);
    lfu.on_insert(1, &1);
    lfu.on_insert(2, &2);

    // All three have freq = 1; hit slot 0 then slot 2 so both reach freq = 2, with slot 0 older.
    lfu.on_hit(0, &0);
    lfu.on_hit(2, &2);
    // Hit slot 1 last so it also reaches freq = 2, newest of all.
    lfu.on_hit(1, &1);

    // Tie-breaking by LRU must evict 0, then 2, then 1.
    assert_eq!(lfu.evict_victim(), Some(0));
    assert_eq!(lfu.evict_victim(), Some(2));
    assert_eq!(lfu.evict_victim(), Some(1));
    assert_eq!(lfu.evict_victim(), None);
}

#[test]
fn lfu_eviction_preserves_frequency_across_pin_unpin_and_hits_while_pinned() {
    let mut lfu = LfuEviction::<u64>::with_capacity(4);
    lfu.on_insert(0, &10);
    lfu.on_insert(1, &20);
    lfu.on_insert(2, &30);

    // Make slot 0 hot (freq = 3), slot 1 medium (freq = 2), slot 2 cold (freq = 1).
    lfu.on_hit(0, &10);
    lfu.on_hit(0, &10);
    lfu.on_hit(1, &20);

    // Pin slot 2 (coldest): must be skipped while pinned; slot 1 becomes victim.
    lfu.on_pin(2);
    assert_eq!(lfu.len(), 2);
    assert_eq!(lfu.evict_victim(), Some(1));

    // Hit slot 2 three times while pinned -> reaches freq = 4, hotter than slot 0 (freq = 3).
    lfu.on_hit(2, &30);
    lfu.on_hit(2, &30);
    lfu.on_hit(2, &30);
    // Pin slot 0 as well -> all tracked slots are pinned, so evict_victim returns None.
    lfu.on_pin(0);
    assert!(lfu.is_empty());
    assert_eq!(lfu.evict_victim(), None);

    // Unpin both: slot 0 (freq = 3) must evict before slot 2 (freq = 4).
    lfu.on_unpin(0);
    lfu.on_unpin(2);
    assert_eq!(lfu.len(), 2);
    assert_eq!(lfu.evict_victim(), Some(0));
    assert_eq!(lfu.evict_victim(), Some(2));
    assert_eq!(lfu.evict_victim(), None);
}

#[test]
fn lfu_eviction_remove_clears_pinned_and_unpinned_slots_and_resets_reused_slot() {
    let mut lfu = LfuEviction::<u64>::new();
    lfu.on_insert(0, &1);
    lfu.on_insert(1, &2);
    for _ in 0..10 {
        lfu.on_hit(0, &1);
    }

    // Remove pinned slot 0: subsequent on_unpin must be a no-op.
    lfu.on_pin(0);
    lfu.on_remove(0);
    lfu.on_unpin(0);
    assert_eq!(lfu.len(), 1);

    // Remove unpinned slot 1.
    lfu.on_remove(1);
    assert!(lfu.is_empty());
    assert_eq!(lfu.evict_victim(), None);

    // Reusing slot 0 must start fresh at freq = 1, not inherit its old freq = 11.
    lfu.on_insert(0, &99);
    lfu.on_insert(1, &100);
    lfu.on_hit(1, &100);
    assert_eq!(lfu.evict_victim(), Some(0));
    assert_eq!(lfu.evict_victim(), Some(1));
}

#[test]
fn custom_eviction_policy_controls_victim_selection_and_respects_pins() {
    let (gpu, mut stream, kernel) = owned_rig();
    let mut record = || {
        gpu.record(&mut [&mut stream], |seq| {
            seq.submit(0, |enq| {
                let launch = Launch {
                    grid: Dim3::x(1),
                    block: Dim3::x(32),
                    shared_bytes: 0,
                    programmatic: false,
                };
                // SAFETY: the fake device reads no addresses.
                unsafe { enq.launch(&kernel, launch, &Args::new().arg(0u32)) }
            })
        })
        .unwrap()
    };

    let mut core = CacheCore::<FakeGpu, u64, MaxKeyPolicy>::with_policy(
        3,
        MaxKeyPolicy::default(),
        KeyStates::empty(),
    );
    assert!(core.insert(10, record()).is_none());
    assert!(core.insert(30, record()).is_none());
    assert!(core.insert(20, record()).is_none());

    // Inserting key 5 evicts key 30 (largest key), not oldest key 10.
    assert!(core.insert(5, record()).is_some());
    assert!(!core.contains(&30));
    assert!(core.contains(&10) && core.contains(&20) && core.contains(&5));

    // Pin key 20 (now largest): reserving a slot must skip pinned key 20 and evict key 10.
    let (pinned_slot, pinned_graph) = core.checkout(&20).unwrap();
    let evicted = core.reserve().expect("unpinned slot available");
    assert!(evicted.is_some());
    assert!(!core.contains(&10));
    assert!(core.contains(&20) && core.contains(&5));
    core.fill_reservation(1, record());
    core.return_instance(pinned_slot, pinned_graph);
    assert!(core.contains(&20) && core.contains(&5) && core.contains(&1));
}

#[test]
fn graph_cache_with_lfu_and_custom_policy_controls_eviction() {
    let (gpu, mut stream, kernel) = owned_rig();
    let mut body = Steps {
        kernel: &kernel,
        launches: 1,
    };

    // LFU keeps hot key 1 alive across a scan of cold keys that would evict it under LRU.
    let mut lfu_cache =
        GraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(3, LfuEviction::with_capacity(3));
    assert_eq!(lfu_cache.capacity(), 3);
    assert_eq!(
        lfu_cache.run(&gpu, &mut stream, 1, &mut body).unwrap(),
        Ran::Recorded
    );
    for _ in 0..4 {
        assert_eq!(
            lfu_cache.run(&gpu, &mut stream, 1, &mut body).unwrap(),
            Ran::Replayed
        );
    }
    assert_eq!(
        lfu_cache.run(&gpu, &mut stream, 2, &mut body).unwrap(),
        Ran::Recorded
    );
    for _ in 0..2 {
        assert_eq!(
            lfu_cache.run(&gpu, &mut stream, 2, &mut body).unwrap(),
            Ran::Replayed
        );
    }
    // Scan 6 one-shot cold keys: hot keys 1 and 2 must remain cached.
    for cold in 10..16u64 {
        assert_eq!(
            lfu_cache.run(&gpu, &mut stream, cold, &mut body).unwrap(),
            Ran::Recorded
        );
    }
    assert!(
        lfu_cache.contains(&1),
        "hot key 1 must survive cold scan under LFU"
    );
    assert!(
        lfu_cache.contains(&2),
        "hot key 2 must survive cold scan under LFU"
    );
    assert_eq!(lfu_cache.len(), 3);
    assert_eq!(lfu_cache.eviction().len(), 3);

    // Custom MaxKeyPolicy plugged directly into GraphCache.
    let mut custom =
        GraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(3, MaxKeyPolicy::default());
    for key in [10, 50, 20] {
        assert_eq!(
            custom.run(&gpu, &mut stream, key, &mut body).unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(
        custom.run(&gpu, &mut stream, 5, &mut body).unwrap(),
        Ran::Recorded
    );
    assert!(
        !custom.contains(&50),
        "MaxKeyPolicy must evict largest key 50"
    );
    assert!(custom.contains(&10) && custom.contains(&20) && custom.contains(&5));
    assert_eq!(custom.eviction().evictions, 1);
}

#[test]
fn shared_graph_cache_with_lfu_and_custom_policy_controls_eviction() {
    let (gpu, lanes, kernel) = shared_rig();
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let mut hold = GraphHold::new();
    let mut body = Steps {
        kernel: &kernel,
        launches: 1,
    };

    // LFU keeps hot key 1 alive across a scan of cold keys in SharedGraphCache.
    let lfu_cache = SharedGraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(
        3,
        LfuEviction::with_capacity(3),
    );
    assert_eq!(lfu_cache.capacity(), 3);
    assert_eq!(
        lfu_cache
            .warm(&gpu, &lane, 1, &mut body, &mut hold)
            .unwrap(),
        Ran::Recorded
    );
    for _ in 0..4 {
        assert_eq!(
            lfu_cache.run(&gpu, &lane, 1, &mut body, &mut hold).unwrap(),
            Ran::Replayed
        );
    }
    assert_eq!(
        lfu_cache
            .warm(&gpu, &lane, 2, &mut body, &mut hold)
            .unwrap(),
        Ran::Recorded
    );
    for _ in 0..2 {
        assert_eq!(
            lfu_cache.run(&gpu, &lane, 2, &mut body, &mut hold).unwrap(),
            Ran::Replayed
        );
    }
    for cold in 10..16u64 {
        assert_eq!(
            lfu_cache
                .warm(&gpu, &lane, cold, &mut body, &mut hold)
                .unwrap(),
            Ran::Recorded
        );
    }
    assert!(
        lfu_cache.contains(&1),
        "hot key 1 must survive cold scan under LFU"
    );
    assert!(
        lfu_cache.contains(&2),
        "hot key 2 must survive cold scan under LFU"
    );
    assert_eq!(lfu_cache.len(), 3);

    // Custom MaxKeyPolicy plugged directly into SharedGraphCache.
    let custom =
        SharedGraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(3, MaxKeyPolicy::default());
    for key in [10, 50, 20] {
        assert_eq!(
            custom.warm(&gpu, &lane, key, &mut body, &mut hold).unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(
        custom.warm(&gpu, &lane, 5, &mut body, &mut hold).unwrap(),
        Ran::Recorded
    );
    assert!(
        !custom.contains(&50),
        "MaxKeyPolicy must evict largest key 50"
    );
    assert!(custom.contains(&10) && custom.contains(&20) && custom.contains(&5));
}
