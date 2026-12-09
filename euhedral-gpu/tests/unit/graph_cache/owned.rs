use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

use crate::fake::{FakeGpu, FakeKernel, FakeModule, FakeStream};
use crate::{Args, Dim3, Enqueue, Launch, Module, StreamOptions};

use super::*;

/// A sequence of `launches` launches of one kernel, each with its own argument, over the fake device.
struct Steps<'a> {
    kernel: &'a FakeKernel,
    launches: u32,
    value: u32,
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
            unsafe { enq.launch(self.kernel, launch, &Args::new().arg(self.value + i))? };
        }
        Ok(())
    }
}

fn rig() -> (Arc<FakeGpu>, FakeStream, FakeKernel) {
    let gpu = FakeGpu::new();
    gpu.define("steps", |_, _, _| Ok(()));
    let (_pool, mut streams) = gpu
        .open_lanes(&["lane"], StreamOptions::default())
        .expect("a lane");
    let module = FakeModule::from_source(&gpu, "steps", &Default::default()).expect("a module");
    let kernel = module.kernel("steps").expect("a kernel");
    (gpu, streams.remove(0), kernel)
}

const KEY: (u16, u32, u64) = (1, 0, 7);

#[test]
fn a_new_key_records_and_the_next_unit_updates_and_replays() {
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, _>::new();
    let mut body = Steps {
        kernel: &kernel,
        launches: 4,
        value: 10,
    };
    assert_eq!(
        cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Recorded
    );
    body.value = 20;
    assert_eq!(
        cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Replayed
    );
    assert_eq!(
        cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Replayed
    );
    assert_eq!(
        cache.stats(),
        GraphStats {
            replays: 2,
            records: 1,
            rerecords: 0,
            directs: 0,
            ..Default::default()
        }
    );
    assert_eq!(cache.len(), 1);
}

#[test]
fn variants_and_shapes_are_separate_graphs() {
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, _>::new();
    let mut body = Steps {
        kernel: &kernel,
        launches: 3,
        value: 0,
    };
    for key in [KEY, (1, 1, 7), (1, 0, 8)] {
        assert_eq!(
            cache.run(&gpu, &mut stream, key, &mut body).unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(cache.len(), 3);
    assert_eq!(
        cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Replayed
    );
}

#[test]
fn a_body_of_another_shape_under_a_known_key_is_recorded_again() {
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, _>::new();
    let mut body = Steps {
        kernel: &kernel,
        launches: 3,
        value: 0,
    };
    cache.run(&gpu, &mut stream, KEY, &mut body).unwrap();
    body.launches = 5;
    assert_eq!(
        cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Rerecorded
    );
    assert_eq!(
        cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Replayed
    );
    assert_eq!(cache.len(), 1, "one graph per key");
}

#[test]
fn a_warm_up_records_once_and_replays_nothing() {
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, _>::new();
    let mut body = Steps {
        kernel: &kernel,
        launches: 2,
        value: 0,
    };
    assert_eq!(
        cache.warm(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Recorded
    );
    assert_eq!(
        cache.warm(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Present
    );
    assert_eq!(
        cache.stats(),
        GraphStats {
            replays: 0,
            records: 1,
            rerecords: 0,
            directs: 0,
            ..Default::default()
        }
    );
    assert_eq!(
        cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Replayed,
        "the first unit pays no recording"
    );
}

#[test]
fn a_stale_key_is_freed_by_the_retirement_not_at_once() {
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, _>::new();
    let mut body = Steps {
        kernel: &kernel,
        launches: 2,
        value: 0,
    };
    for shape in 0..3u64 {
        cache
            .run(&gpu, &mut stream, (1, 0, shape), &mut body)
            .unwrap();
    }
    cache.retain(|k| k.2 == 2);
    assert_eq!((cache.len(), cache.stale()), (1, 2));
    assert_eq!(cache.free_stale(), 2);
    assert_eq!(cache.stale(), 0);
    assert!(cache.contains(&(1, 0, 2)));
}

#[test]
fn with_caching_off_the_body_runs_as_direct_launches() {
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, _>::new();
    cache.set_enabled(false);
    let mut body = Steps {
        kernel: &kernel,
        launches: 2,
        value: 0,
    };
    assert_eq!(
        cache.run(&gpu, &mut stream, KEY, &mut body).unwrap(),
        Ran::Direct
    );
    assert!(cache.is_empty());
}

#[test]
fn the_cache_is_bounded() {
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, _>::with_capacity(4);
    let mut body = Steps {
        kernel: &kernel,
        launches: 1,
        value: 0,
    };
    for shape in 0..9u64 {
        cache
            .run(&gpu, &mut stream, (1, 0, shape), &mut body)
            .unwrap();
    }
    assert_eq!(cache.len(), 4);
    assert_eq!(cache.stale(), 5);
}

#[test]
fn many_entries_lookup_lru_eviction_and_retain_preserve_order_without_leaks() {
    const CAP: usize = 64;
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, u64>::with_capacity(CAP);
    let initial_slab_cap = cache.core.entries.capacity();
    let mut body = Steps {
        kernel: &kernel,
        launches: 1,
        value: 0,
    };

    // Fill to capacity: LRU order front..back is 0..CAP.
    for k in 0..CAP as u64 {
        assert_eq!(
            cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(cache.len(), CAP);
    assert_eq!(cache.stale(), 0);

    // Replaying keys in reverse order refreshes recency so CAP-1 becomes LRU and 0 becomes MRU.
    for k in (0..CAP as u64).rev() {
        assert!(cache.contains(&k));
        assert_eq!(
            cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
            Ran::Replayed
        );
    }

    // Insert CAP/2 new keys: the least recently used half (CAP/2..CAP) evicts first while 0..CAP/2 stay.
    let half = (CAP / 2) as u64;
    for k in (CAP as u64)..(CAP as u64 + half) {
        assert_eq!(
            cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(cache.len(), CAP);
    assert_eq!(cache.stale(), half as usize);
    for k in half..CAP as u64 {
        assert!(
            !cache.contains(&k),
            "least recently used key {k} should evict"
        );
    }
    for k in 0..half {
        assert!(cache.contains(&k), "recently replayed key {k} should stay");
    }

    // Insert the second half of new keys: keys 0..CAP/2 now evict.
    for k in (CAP as u64 + half)..(2 * CAP as u64) {
        assert_eq!(
            cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(cache.len(), CAP);
    assert_eq!(cache.stale(), CAP);
    assert_eq!(cache.free_stale(), CAP);
    for k in 0..CAP as u64 {
        assert!(!cache.contains(&k), "old key {k} should be evicted");
    }
    for k in (CAP as u64)..(2 * CAP as u64) {
        assert!(cache.contains(&k), "recent key {k} should remain");
    }

    // Retain a sparse subset (removes head, interior, and tail entries in one pass).
    cache.retain(|&k| k % 4 == 1);
    let kept: Vec<u64> = ((CAP as u64)..(2 * CAP as u64))
        .filter(|k| k % 4 == 1)
        .collect();
    assert_eq!(cache.len(), kept.len());
    assert_eq!(cache.stale(), CAP - kept.len());
    assert_eq!(cache.free_stale(), CAP - kept.len());
    for &k in &kept {
        assert!(cache.contains(&k));
        assert_eq!(
            cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
            Ran::Replayed
        );
    }

    // Fill back to CAP and insert 3 more keys: the 3 least recently used surviving `kept` keys evict first.
    let fill_start = 1_000u64;
    let to_fill = CAP - kept.len();
    for offset in 0..(to_fill + 3) as u64 {
        assert_eq!(
            cache
                .run(&gpu, &mut stream, fill_start + offset, &mut body)
                .unwrap(),
            Ran::Recorded
        );
    }
    assert_eq!(cache.len(), CAP);
    assert_eq!(cache.stale(), 3);
    assert_eq!(cache.free_stale(), 3);
    for &k in &kept[..3] {
        assert!(!cache.contains(&k), "oldest retained key {k} should evict");
    }
    for &k in &kept[3..] {
        assert!(cache.contains(&k), "newer retained key {k} should stay");
    }
    assert_eq!(
        cache.core.entries.capacity(),
        initial_slab_cap,
        "slab reuses freed slots without reallocating"
    );
    assert_eq!(cache.core.by_key.len(), cache.len());
    assert_eq!(cache.core.idle.len(), cache.len());
    assert_eq!(cache.core.policy.order.len(), cache.len());
}

#[test]
fn failed_record_on_full_cache_preserves_existing_entries() {
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, u64>::with_capacity(2);
    let mut body = Steps {
        kernel: &kernel,
        launches: 1,
        value: 0,
    };
    cache.run(&gpu, &mut stream, 1, &mut body).unwrap();
    cache.run(&gpu, &mut stream, 2, &mut body).unwrap();
    gpu.fail_next_recording();
    assert!(cache.run(&gpu, &mut stream, 3, &mut body).is_err());
    assert_eq!(cache.len(), 2);
    assert_eq!(cache.stale(), 0);
    assert!(cache.contains(&1) && cache.contains(&2) && !cache.contains(&3));
}

#[test]
fn retain_panic_leaves_cache_consistent() {
    let (gpu, mut stream, kernel) = rig();
    let mut cache = GraphCache::<FakeGpu, u64>::with_capacity(8);
    let mut body = Steps {
        kernel: &kernel,
        launches: 1,
        value: 0,
    };
    for k in 0..6u64 {
        cache.run(&gpu, &mut stream, k, &mut body).unwrap();
    }
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        cache.retain(|&k| {
            assert!(k != 3, "stop mid-pass");
            k % 2 == 0
        });
    }));
    assert!(panicked.is_err());
    assert_eq!(cache.core.by_key.len(), cache.len());
    assert_eq!(cache.core.idle.len(), cache.len());
    assert_eq!(cache.core.policy.order.len(), cache.len());
    // Keys 0, 2 were kept; key 1 was removed to stale; keys 3, 4, 5 were untouched before the panic.
    assert!(!cache.contains(&1));
    for k in [0, 2, 3, 4, 5] {
        assert!(cache.contains(&k));
        assert_eq!(
            cache.run(&gpu, &mut stream, k, &mut body).unwrap(),
            Ran::Replayed
        );
    }
    assert_eq!(cache.free_stale(), 1);
}
