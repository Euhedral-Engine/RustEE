//! Public-API tests for modular `graph_cache` eviction policies (`LruEviction`, `LfuEviction`, and
//! caller-defined `EvictionPolicy<K>`), `CacheCore`, and `KeyStates` on the fake backend.
#![cfg(feature = "fake")]

use std::collections::VecDeque;
use std::sync::Arc;

use euhedral_gpu::fake::{FakeGpu, FakeKernel, FakeModule, FakeQueue, FakeStream};
use euhedral_gpu::graph_cache::core::CacheCore as ModCacheCore;
use euhedral_gpu::graph_cache::eviction::{
    EvictionPolicy as ModEvictionPolicy, LfuEviction as ModLfuEviction,
    LruEviction as ModLruEviction,
};
use euhedral_gpu::graph_cache::key_state::{
    FailedOutcome as ModFailedOutcome, KeyStates as ModKeyStates, MarkOutcome as ModMarkOutcome,
    SeeOutcome as ModSeeOutcome,
};
use euhedral_gpu::{
    Args, CacheCore, CompileOptions, DEFAULT_GRAPHS, Enqueue, EvictionPolicy, Gpu, GpuError,
    GraphBody, GraphCache, GraphHold, KeyStates, LaneEnqueue, Launch, LfuEviction, LruEviction,
    Module, Ran, Sequence, SharedGraphCache, SharedLanes, StreamOptions, open_shared_lanes,
};
use euhedral_graph::LaneId;

struct AddOne {
    kernel: FakeKernel,
    word: u64,
}

impl GraphBody<FakeGpu> for AddOne {
    fn enqueue<E: Enqueue<Kernel = FakeKernel>>(&mut self, enq: &mut E) -> Result<(), GpuError> {
        // SAFETY: `self.word` is a live 4-byte fake device allocation.
        unsafe {
            enq.launch(
                &self.kernel,
                Launch::linear(1, 1),
                &Args::new().device(self.word),
            )
        }
    }
}

fn owned_rig() -> (Arc<FakeGpu>, FakeStream, FakeKernel, u64) {
    let gpu = FakeGpu::new();
    gpu.define("add1", |mem, _, args| {
        let addr = args.read::<u64>(0).unwrap();
        let bytes = mem.bytes_mut(addr, 4)?;
        let next = u32::from_le_bytes(bytes.try_into().unwrap()) + 1;
        bytes.copy_from_slice(&next.to_le_bytes());
        Ok(())
    });
    let (_pool, mut streams) = gpu
        .open_lanes(&["lane"], StreamOptions::default())
        .expect("a lane");
    let module = FakeModule::from_source(&gpu, "add1", &CompileOptions::default()).unwrap();
    let kernel = module.kernel("add1").unwrap();
    let word = gpu.alloc(4);
    (gpu, streams.remove(0), kernel, word)
}

fn shared_rig() -> (Arc<FakeGpu>, SharedLanes<FakeQueue>, FakeKernel, u64) {
    let gpu = FakeGpu::new();
    gpu.define("add1", |mem, _, args| {
        let addr = args.read::<u64>(0).unwrap();
        let bytes = mem.bytes_mut(addr, 4)?;
        let next = u32::from_le_bytes(bytes.try_into().unwrap()) + 1;
        bytes.copy_from_slice(&next.to_le_bytes());
        Ok(())
    });
    let lanes = open_shared_lanes(&gpu, &[("lane", StreamOptions::default())]).unwrap();
    let module = FakeModule::from_source(&gpu, "add1", &CompileOptions::default()).unwrap();
    let kernel = module.kernel("add1").unwrap();
    let word = gpu.alloc(4);
    (gpu, lanes, kernel, word)
}

/// Caller-defined FIFO eviction policy that ignores hit recency and respects pins.
#[derive(Default, Debug)]
struct FifoEviction {
    order: VecDeque<usize>,
    pinned: Vec<usize>,
    hits: u64,
}

impl EvictionPolicy<u64> for FifoEviction {
    fn reserve_slots(&mut self, capacity: usize) -> Result<(), std::collections::TryReserveError> {
        self.order
            .try_reserve(capacity.saturating_sub(self.order.len()))?;
        self.pinned
            .try_reserve(capacity.saturating_sub(self.pinned.len()))
    }

    fn on_insert(&mut self, slot: usize, _key: &u64) {
        self.order.push_back(slot);
    }

    fn on_hit(&mut self, _slot: usize, _key: &u64) {
        self.hits += 1;
    }

    fn on_pin(&mut self, slot: usize) {
        self.order.retain(|&s| s != slot);
        if !self.pinned.contains(&slot) {
            self.pinned.push(slot);
        }
    }

    fn on_unpin(&mut self, slot: usize) {
        self.pinned.retain(|&s| s != slot);
        self.order.push_back(slot);
    }

    fn on_remove(&mut self, slot: usize) {
        self.order.retain(|&s| s != slot);
        self.pinned.retain(|&s| s != slot);
    }

    fn evict_victim(&mut self) -> Option<usize> {
        self.order.pop_front()
    }
}

fn assert_send_sync<T: Send + Sync>() {}

#[test]
fn lfu_keeps_hot_keys_where_lru_evicts_them_in_graph_cache() {
    let (gpu, mut stream, kernel, word) = owned_rig();
    let mut body = AddOne { kernel, word };

    let mut lru = GraphCache::<FakeGpu, u64>::with_capacity(3);
    let mut lfu =
        GraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(3, LfuEviction::with_capacity(3))
            .unwrap();
    assert_eq!(lru.capacity(), 3);
    assert_eq!(lfu.capacity(), 3);

    // Warm keys 1 and 2 with repeated hits, then run a scan of cold keys 10..15.
    for key in [1u64, 2u64] {
        assert_eq!(
            lru.run(&gpu, &mut stream, key, &mut body).unwrap(),
            Ran::Recorded
        );
        assert_eq!(
            lfu.run(&gpu, &mut stream, key, &mut body).unwrap(),
            Ran::Recorded
        );
        for _ in 0..3 {
            assert_eq!(
                lru.run(&gpu, &mut stream, key, &mut body).unwrap(),
                Ran::Replayed
            );
            assert_eq!(
                lfu.run(&gpu, &mut stream, key, &mut body).unwrap(),
                Ran::Replayed
            );
        }
    }
    for cold in 10..15u64 {
        assert_eq!(
            lru.run(&gpu, &mut stream, cold, &mut body).unwrap(),
            Ran::Recorded
        );
        assert_eq!(
            lfu.run(&gpu, &mut stream, cold, &mut body).unwrap(),
            Ran::Recorded
        );
    }

    // Under LRU the 5-key cold scan evicts both hot keys; under LFU both hot keys stay resident.
    assert!(!lru.contains(&1) && !lru.contains(&2));
    assert!(lfu.contains(&1) && lfu.contains(&2));
    assert_eq!(
        lfu.run(&gpu, &mut stream, 1, &mut body).unwrap(),
        Ran::Replayed
    );
    assert_eq!(
        lfu.run(&gpu, &mut stream, 2, &mut body).unwrap(),
        Ran::Replayed
    );
}

#[test]
fn lfu_keeps_hot_keys_where_lru_evicts_them_in_shared_graph_cache() {
    assert_send_sync::<SharedGraphCache<FakeGpu, u64>>();
    assert_send_sync::<SharedGraphCache<FakeGpu, u64, LfuEviction<u64>>>();
    assert_send_sync::<SharedGraphCache<FakeGpu, u64, FifoEviction>>();

    let (gpu, lanes, kernel, word) = shared_rig();
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let mut hold = GraphHold::new();
    let mut body = AddOne { kernel, word };

    let lru = SharedGraphCache::<FakeGpu, u64>::with_capacity(3);
    let lfu = SharedGraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(
        3,
        LfuEviction::with_capacity(3),
    )
    .unwrap();
    assert_eq!(lru.capacity(), 3);
    assert_eq!(lfu.capacity(), 3);

    for key in [1u64, 2u64] {
        assert_eq!(
            lru.warm(&gpu, &lane, key, &mut body, &mut hold).unwrap(),
            Ran::Recorded
        );
        assert_eq!(
            lfu.warm(&gpu, &lane, key, &mut body, &mut hold).unwrap(),
            Ran::Recorded
        );
        for _ in 0..3 {
            assert_eq!(
                lru.run(&gpu, &lane, key, &mut body, &mut hold).unwrap(),
                Ran::Replayed
            );
            assert_eq!(
                lfu.run(&gpu, &lane, key, &mut body, &mut hold).unwrap(),
                Ran::Replayed
            );
        }
    }
    for cold in 10..15u64 {
        assert_eq!(
            lru.warm(&gpu, &lane, cold, &mut body, &mut hold).unwrap(),
            Ran::Recorded
        );
        assert_eq!(
            lfu.warm(&gpu, &lane, cold, &mut body, &mut hold).unwrap(),
            Ran::Recorded
        );
    }

    assert!(!lru.contains(&1) && !lru.contains(&2));
    assert!(lfu.contains(&1) && lfu.contains(&2));
    assert_eq!(
        lfu.run(&gpu, &lane, 1, &mut body, &mut hold).unwrap(),
        Ran::Replayed
    );
    assert_eq!(
        lfu.run(&gpu, &lane, 2, &mut body, &mut hold).unwrap(),
        Ran::Replayed
    );
}

#[test]
fn bespoke_eviction_policy_works_through_graph_cache_and_shared_graph_cache() {
    let (gpu, mut stream, kernel, word) = owned_rig();
    let mut body = AddOne { kernel, word };

    // Default-capacity constructor with custom policy.
    let default_cap =
        GraphCache::<FakeGpu, u64, _>::with_eviction(FifoEviction::default()).unwrap();
    assert_eq!(default_cap.capacity(), DEFAULT_GRAPHS);

    // FIFO evicts key 1 even after key 1 is replayed repeatedly (unlike LRU/LFU).
    let mut owned =
        GraphCache::<FakeGpu, u64, _>::with_capacity_and_eviction(2, FifoEviction::default())
            .unwrap();
    assert_eq!(
        owned.run(&gpu, &mut stream, 1, &mut body).unwrap(),
        Ran::Recorded
    );
    assert_eq!(
        owned.run(&gpu, &mut stream, 2, &mut body).unwrap(),
        Ran::Recorded
    );
    assert_eq!(
        owned.run(&gpu, &mut stream, 1, &mut body).unwrap(),
        Ran::Replayed
    );
    assert_eq!(
        owned.run(&gpu, &mut stream, 1, &mut body).unwrap(),
        Ran::Replayed
    );
    assert_eq!(owned.eviction().hits, 2);
    owned.eviction_mut().hits = 0;
    assert_eq!(owned.eviction().hits, 0);

    assert_eq!(
        owned.run(&gpu, &mut stream, 3, &mut body).unwrap(),
        Ran::Recorded
    );
    assert!(
        !owned.contains(&1),
        "FIFO evicts first-inserted key 1 despite hits"
    );
    assert!(owned.contains(&2) && owned.contains(&3));

    // SharedGraphCache constructors with custom policy and age-out validation.
    let (sgpu, lanes, skernel, sword) = shared_rig();
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let mut hold = GraphHold::new();
    let mut sbody = AddOne {
        kernel: skernel,
        word: sword,
    };

    let default_shared =
        SharedGraphCache::<FakeGpu, u64, _>::with_eviction(FifoEviction::default()).unwrap();
    assert_eq!(default_shared.capacity(), DEFAULT_GRAPHS);

    let err = SharedGraphCache::<FakeGpu, u64, _>::with_capacity_age_out_and_eviction(
        2,
        0,
        FifoEviction::default(),
    )
    .unwrap_err();
    assert!(matches!(err, GpuError::Invalid(_)), "got {err:?}");

    let shared = SharedGraphCache::<FakeGpu, u64, _>::with_capacity_age_out_and_eviction(
        2,
        8,
        FifoEviction::default(),
    )
    .unwrap();
    assert_eq!(shared.capacity(), 2);
    assert_eq!(shared.failed_age_out_uses(), 8);
    assert_eq!(
        shared.warm(&sgpu, &lane, 1, &mut sbody, &mut hold).unwrap(),
        Ran::Recorded
    );
    assert_eq!(
        shared.warm(&sgpu, &lane, 2, &mut sbody, &mut hold).unwrap(),
        Ran::Recorded
    );
    // Replaying key 1 pins and unpins it (pushing it to the back of FIFO), so key 2 is now front.
    assert_eq!(
        shared.run(&sgpu, &lane, 1, &mut sbody, &mut hold).unwrap(),
        Ran::Replayed
    );
    assert_eq!(
        shared.warm(&sgpu, &lane, 3, &mut sbody, &mut hold).unwrap(),
        Ran::Recorded
    );
    assert!(!shared.contains(&2));
    assert!(shared.contains(&1) && shared.contains(&3));
}

#[test]
fn public_modular_building_blocks_compose_and_format_debug() {
    let (gpu, mut stream, kernel, word) = owned_rig();
    let mut record = || {
        gpu.record(&mut [&mut stream], |seq| {
            seq.submit(0, |enq| {
                // SAFETY: `word` is a live fake allocation.
                unsafe { enq.launch(&kernel, Launch::linear(1, 1), &Args::new().device(word)) }
            })
        })
        .unwrap()
    };

    // Verify both crate-root and submodule paths name the same public types.
    let mut core: CacheCore<FakeGpu, u64, LfuEviction<u64>> =
        ModCacheCore::with_policy(2, ModLfuEviction::with_capacity(2), ModKeyStates::new(2, 4))
            .unwrap();
    let _lru_alias: LruEviction<u64> = ModLruEviction::default();
    fn check_policy_trait<P: ModEvictionPolicy<u64>>() {}
    check_policy_trait::<LruEviction<u64>>();
    check_policy_trait::<LfuEviction<u64>>();

    let see: ModSeeOutcome = core.key_states_mut().see(10, 0);
    assert!(!see.seen && !see.unrecordable);
    let fail: ModFailedOutcome = core.key_states_mut().record_failure(20, 1);
    assert_eq!(fail.count, 1);
    let mark: ModMarkOutcome = core.key_states_mut().mark_unrecordable(30, 2);
    assert!(mark.newly_unrecordable);

    // Insert keys 1 and 2; checkout/return key 1 twice so its frequency reaches 3 across pins.
    assert!(core.insert(1, record()).unwrap().is_none());
    assert!(core.insert(2, record()).unwrap().is_none());
    for _ in 0..2 {
        let (slot, g) = core.checkout(&1).unwrap();
        assert!(core.return_instance(slot, g).is_ok());
    }
    // Checkout key 2 and return once (freq = 2 < 3), then reserve for key 3: key 2 must evict.
    let (slot2, g2) = core.checkout(&2).unwrap();
    assert!(core.return_instance(slot2, g2).is_ok());
    let evicted = core.reserve().expect("evictable slot exists");
    assert!(evicted.is_some());
    assert!(core.contains(&1) && !core.contains(&2));
    assert!(core.fill_reservation(3, record()).is_ok());
    assert!(core.contains(&1) && core.contains(&3));
    assert!(!core.cancel_reservation());
    assert!(core.note_hit(core.peek_free_slot(&1).unwrap()));
    assert!(!core.note_hit(999));

    // Confirm Debug formatting works cleanly on all exposed types.
    let _ = format!(
        "{core:?} {:?} {:?} {see:?} {fail:?} {mark:?}",
        core.policy(),
        core.key_states()
    );
    let _ = format!("{:?}", KeyStates::<u64>::default());
}
