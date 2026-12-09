use crate::fake::{FakeGpu, FakeModule};
use crate::{Args, Dim3, LaneEnqueue, Launch, Module, Sequence, StreamOptions};

use super::*;

#[test]
fn lru_eviction_orders_hits_pins_and_removals() {
    let mut lru = LruEviction::<u64>::with_capacity(4);
    lru.on_insert(0, &10);
    lru.on_insert(1, &20);
    lru.on_insert(2, &30);

    // Hit moves slot 0 to MRU; slot 1 becomes oldest.
    lru.on_hit(0, &10);
    // Pinning slot 1 excludes it from victim selection.
    lru.on_pin(1);
    assert_eq!(lru.evict_victim(), Some(2));
    // Unpinning slot 1 returns it as MRU; slot 0 is now oldest.
    lru.on_unpin(1);
    assert_eq!(lru.evict_victim(), Some(0));
    lru.on_remove(1);
    assert_eq!(lru.evict_victim(), None);
}

#[test]
fn custom_eviction_policy_controls_victim_selection_and_respects_pins() {
    /// Test policy that evicts the unpinned slot with the largest key.
    #[derive(Default)]
    struct MaxKeyPolicy {
        /// `(slot, key, pinned)`
        slots: Vec<(usize, u64, bool)>,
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
            Some(self.slots.swap_remove(pos).0)
        }
    }

    let gpu = FakeGpu::new();
    gpu.define("steps", |_, _, _| Ok(()));
    let (_pool, mut streams) = gpu
        .open_lanes(&["lane"], StreamOptions::default())
        .expect("a lane");
    let mut stream = streams.remove(0);
    let module = FakeModule::from_source(&gpu, "steps", &Default::default()).expect("a module");
    let kernel = module.kernel("steps").expect("a kernel");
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
