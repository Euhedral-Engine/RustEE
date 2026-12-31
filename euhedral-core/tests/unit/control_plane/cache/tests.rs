use super::*;
use crate::flow_control::route_by_hash;
use crate::flow_control::testing::{LifecycleCounts, LifecycleFrame, frame};
use crate::flow_control::{Claim, UpstreamHandle};
use euhedral_hardware_utils::monitor::{HardwareUtilization, HardwareUtilizationParts};
use euhedral_hardware_utils::topology::CpuInfo;
use euhedral_hardware_utils::topology::source::{
    CacheDomain, CoreKind, LogicalCpu, TopologyInput, normalize,
};
use std::collections::VecDeque;
use std::num::NonZeroUsize;
use std::panic::{self, AssertUnwindSafe};
use std::sync::Mutex;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

const L1: u64 = 32 * 1024;
const L2: u64 = 1024 * 1024;

/// Socket 0 has eight cores, socket 1 two; core `c` has CPUs `2c` and `2c + 1`, which share a
/// 32 KiB L1 and a 1 MiB L2.
fn topology() -> Topology {
    topology_with_cores(10)
}

fn topology_with_cores(cores: usize) -> Topology {
    let socket_of = |core: usize| if core < 8 { 0 } else { 1 };
    let cpus = (0..2 * cores)
        .map(|cpu| LogicalCpu {
            id: cpu,
            socket_key: format!("linux:package:{:010}", socket_of(cpu / 2)),
            die_key: "linux:die:0000000000".to_string(),
            core_key: format!("linux:core:{:010}", cpu / 2),
            kind: CoreKind::Unknown,
        })
        .collect();
    let caches = (0..cores)
        .flat_map(|core| {
            let sharers = CpuSet::range(2 * core, 2 * core + 2);
            [(1, L1), (2, L2)].map(|(level, size_bytes)| CacheDomain {
                level,
                size_bytes,
                line_size_bytes: 64,
                sharers: sharers.clone(),
            })
        })
        .collect();
    normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus,
        caches,
    })
    .unwrap()
}

fn directory() -> Arc<CacheDirectory> {
    CacheDirectory::new(UpstreamRegistry::new(), topology())
}

fn config(partitions: usize) -> CacheConfig {
    CacheConfig::default().with_partitions(NonZeroUsize::new(partitions).unwrap())
}

fn clone_config(core: usize) -> CloneConfig {
    CloneConfig::new("shard", core, CpuSet::range(2 * core, 2 * core + 2))
}

/// A cache on `core`, run from the core's first CPU.
fn cache_on(
    directory: &Arc<CacheDirectory>,
    config: &CacheConfig,
    core: usize,
) -> Arc<ControlPlaneCache> {
    ControlPlaneCache::new(config, &clone_config(core), 2 * core, false, directory)
}

fn cache(partitions: usize) -> Arc<ControlPlaneCache> {
    cache_on(&directory(), &config(partitions), 0)
}

/// An ordered frame: it routes by its id hash.
fn ordered(id: u64) -> FrameBox {
    frame(id)
}

/// An unordered frame with routing hash `hash`.
fn unordered(id: u64, hash: u64) -> FrameBox {
    let mut frame = frame(id);
    frame.header_mut().set_routing_hash(hash);
    assert!(!frame.header().is_ordered());
    frame
}

fn ids(frames: &[FrameBox]) -> Vec<u64> {
    frames
        .iter()
        .map(|frame| frame.header().id_hash())
        .collect()
}

/// Hands out queued frames and records the demand requested of it.
#[derive(Default)]
struct Source {
    frames: Mutex<VecDeque<FrameBox>>,
    requested: AtomicU64,
}

impl UpstreamHandle for Source {
    fn sequence(&self) -> u64 {
        0
    }

    fn pull(
        &self,
        _claim: &mut Claim,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> Option<u64> {
        let mut frames = self.frames.lock().unwrap();
        let mut pulled = 0;
        while pulled < demand {
            match frames.front() {
                Some(frame) if !stop(frame) => {
                    consumer(frames.pop_front().unwrap());
                    pulled += 1;
                }
                _ => break,
            }
        }
        Some(pulled)
    }

    fn request(&self, _claim: &mut Claim, demand: u64) {
        self.requested.fetch_add(demand, Ordering::SeqCst);
    }

    fn is_complete(&self) -> bool {
        false
    }
}

/// Makes the calling thread a worker of `directory`'s registry, fed by a new source.
fn source(directory: &CacheDirectory, frames: Vec<FrameBox>) -> Arc<Source> {
    let source = Arc::new(Source {
        frames: Mutex::new(frames.into()),
        ..Default::default()
    });
    directory.registry().register();
    directory.registry().add_handle(source.clone());
    source
}

#[test]
fn a_cache_is_named_and_placed_by_its_clone() {
    let directory = directory();
    let cache = ControlPlaneCache::new(&config(2), &clone_config(3), 7, false, &directory);
    assert_eq!(cache.name(), "shard-ControlPlaneCache-3");
    assert_eq!(cache.core(), 3);
    assert_eq!(cache.cpu(), 7);
    assert!(Arc::ptr_eq(&directory.cache_at(7).unwrap(), &cache));
    assert!(cache.is_drained());
    assert_eq!(cache.local_cache_count(), 0);
    assert_eq!(cache.cap_factor(), 1.0);
}

#[test]
fn chunks_fill_the_budgeted_share_of_l1_and_l2() {
    let directory = directory();
    // (1 MiB + 32 KiB) / 8 partitions * 0.7 = 94,617 bytes: 64 KiB, 8,192 boxed frames.
    let cache = cache_on(&directory, &config(8), 0);
    assert_eq!(cache.chunk_size(), 8192);
    assert_eq!(cache.frame_quota(), 8 * 8192);
    assert_eq!(cache.max_local_cache_count(), 8 * 8192);

    // SMT siblings split the core's caches: half of each, 32 KiB, 4,096 frames.
    let sibling = ControlPlaneCache::new(&config(8), &clone_config(1), 2, true, &directory);
    assert_eq!(sibling.chunk_size(), 4096);
}

#[test]
fn chunks_never_shrink_below_the_minimum() {
    let tiny = CacheConfig::default()
        .with_memory_budget(0.001)
        .unwrap()
        .with_partitions(NonZeroUsize::new(64).unwrap());
    let layout = topology().cache_layout(0).unwrap().clone();
    assert_eq!(chunk_size(&tiny, Some(&layout), false), MIN_CHUNK);
    assert_eq!(chunk_size(&config(8), None, false), MIN_CHUNK);
    let unshared = CpuCacheLayout {
        mask_l1: CpuSet::range(0, 1),
        mask_l2: CpuSet::range(0, 1),
        ..layout
    };
    assert_eq!(chunk_size(&config(8), Some(&unshared), true), 8192);
}

#[test]
fn caches_on_crowded_l2s_split_them() {
    let layout = topology().cache_layout(0).unwrap().clone();
    let crowded = CpuCacheLayout {
        mask_l2: CpuSet::range(0, 4),
        ..layout
    };
    // (256 KiB + 32 KiB) / 8 * 0.7 = 25,804 bytes: 16 KiB, 2,048 frames.
    assert_eq!(chunk_size(&config(8), Some(&crowded), false), 2048);
}

#[test]
fn pushed_frames_are_counted_and_taken_in_partition_order() {
    let cache = cache(2);
    FlowContext::initialize();
    // Hashes in the lower half go to the first partition, the upper half to the second.
    for (id, hash) in [(1, 0), (2, 1), (3, 1 << 63), (4, u64::MAX)] {
        cache.push(unordered(id, hash));
    }
    let satisfied = FlowContext::with(|context| context.unwrap().satisfied_request());
    FlowContext::clear();
    assert_eq!(satisfied, 4);
    assert_eq!(cache.local_cache_count(), 4);
    assert!(!cache.is_drained());

    let mut taken_frames = Vec::new();
    assert_eq!(cache.greedy(|frame| taken_frames.push(frame), 3), 3);
    assert_eq!(ids(&taken_frames), [1, 2, 3]);
    assert_eq!(cache.local_cache_count(), 1);

    taken_frames.clear();
    assert_eq!(cache.greedy(|frame| taken_frames.push(frame), 3), 1);
    assert_eq!(ids(&taken_frames), [4]);
    assert!(cache.is_drained());
}

#[test]
fn a_zero_limit_takes_nothing() {
    let cache = cache(2);
    cache.push(ordered(1));
    assert_eq!(cache.greedy(|_| panic!("not consumed"), 0), 0);
    assert_eq!(
        cache.greedy_while(|_| panic!("not consumed"), |_| panic!("not asked"), 0),
        0
    );
    assert_eq!(cache.upstream_pull(|_| panic!("not consumed"), 0), 0);
    assert_eq!(cache.local_cache_count(), 1);
}

#[test]
fn a_stopped_partition_keeps_its_head_while_others_progress() {
    let cache = cache(2);
    cache.push(unordered(1, 0));
    cache.push(unordered(2, 1));
    cache.push(unordered(3, u64::MAX));

    let mut taken_frames = Vec::new();
    let taken = cache.greedy_while(
        |frame| taken_frames.push(frame),
        |frame| frame.header().id_hash() == 1,
        3,
    );
    assert_eq!(taken, 1);
    assert_eq!(ids(&taken_frames), [3]);
    assert_eq!(cache.local_cache_count(), 2);

    taken_frames.clear();
    assert_eq!(cache.greedy(|frame| taken_frames.push(frame), 3), 2);
    assert_eq!(ids(&taken_frames), [1, 2]);
}

#[test]
fn the_queue_grows_past_the_frame_quota() {
    let cache = cache(1);
    let frames = cache.frame_quota() + 17;
    for id in 0..frames {
        cache.push(ordered(id));
    }
    assert_eq!(cache.local_cache_count(), frames);
    assert!(cache.local_cache_count() > cache.max_local_cache_count());
    let mut taken_frames = Vec::new();
    assert_eq!(
        cache.greedy(|frame| taken_frames.push(frame), u64::MAX),
        frames
    );
    assert_eq!(ids(&taken_frames), (0..frames).collect::<Vec<_>>());
}

/// Takes greedily from two partitions where taking the second partition's frame queues one in the first,
/// which only another walk over the partitions finds.
fn greedy_with_refill(threshold: u64) -> u64 {
    let directory = directory();
    let config = config(2).with_ring_walk_reset_threshold(threshold);
    let cache = cache_on(&directory, &config, 0);
    cache.push(unordered(1, u64::MAX));
    let refill = cache.clone();
    cache.greedy(
        |frame| {
            if frame.header().id_hash() == 1 {
                refill.push(unordered(2, 1));
            }
        },
        10,
    )
}

#[test]
fn a_productive_walk_walks_the_partitions_again() {
    assert_eq!(greedy_with_refill(0), 2);
}

#[test]
fn a_walk_at_the_threshold_ends_the_greedy_take() {
    assert_eq!(greedy_with_refill(1), 1);
}

#[test]
fn a_consumer_that_panics_leaves_the_count_and_partition_usable() {
    let cache = cache(1);
    for id in 0..3 {
        cache.push(ordered(id));
    }
    let failed = panic::catch_unwind(AssertUnwindSafe(|| {
        cache.greedy(
            |frame| {
                if frame.header().id_hash() == 1 {
                    panic!("consumer failed");
                }
            },
            3,
        )
    }));
    assert!(failed.is_err());
    assert_eq!(cache.local_cache_count(), 1);

    let mut taken_frames = Vec::new();
    assert_eq!(cache.greedy(|frame| taken_frames.push(frame), 3), 1);
    assert_eq!(ids(&taken_frames), [2]);
}

#[test]
fn work_stealing_takes_unordered_frames_and_leaves_ordered_heads() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(1, 5));
    victim.push(ordered(2));
    victim.push(unordered(3, 7));

    let mut stolen = Vec::new();
    assert_eq!(
        thief.work_steal(|frame| stolen.push(frame), 10, victim.cpu()),
        1
    );
    assert_eq!(ids(&stolen), [1]);
    assert_eq!(victim.local_cache_count(), 2);

    // The cursor wraps over the CPUs.
    victim.push(unordered(4, 9));
    let span = directory.topology().cpu_span();
    let mut owner = Vec::new();
    victim.greedy_while(
        |frame| owner.push(frame),
        |frame| frame.header().id_hash() == 3,
        10,
    );
    assert_eq!(ids(&owner), [2]);
    stolen.clear();
    assert_eq!(
        thief.work_steal(|frame| stolen.push(frame), 10, victim.cpu() + span),
        2
    );
    assert_eq!(ids(&stolen), [3, 4]);
    assert!(victim.is_drained());
}

/// The owner runs the front frame of a one-partition victim on another thread and blocks in it;
/// returns how many of the frames behind it a polling thief steals meanwhile.
fn count_stolen_while_the_owner_runs_a_frame(owner_polls: bool) -> u64 {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(0, 5));
    for id in 1..=3 {
        victim.push(unordered(id, 5));
    }
    let (running_tx, running) = mpsc::channel();
    let (release, released) = mpsc::channel::<()>();
    let owner = {
        let victim = victim.clone();
        thread::spawn(move || {
            let blocking = |_frame: FrameBox| {
                running_tx.send(()).unwrap();
                released.recv().unwrap();
            };
            if owner_polls {
                victim.poll(blocking, 1)
            } else {
                victim.greedy(blocking, 1)
            }
        })
    };
    running.recv().unwrap();
    let mut stolen = Vec::new();
    let count = thief.work_steal_polled(|frame| stolen.push(frame), 10, victim.cpu());
    release.send(()).unwrap();
    assert_eq!(owner.join().unwrap(), 1);
    count
}

#[test]
fn a_poll_frees_the_partition_while_its_frame_runs() {
    assert_eq!(count_stolen_while_the_owner_runs_a_frame(true), 3);
}

#[test]
fn a_greedy_take_holds_the_partition_while_its_frames_run() {
    assert_eq!(count_stolen_while_the_owner_runs_a_frame(false), 0);
}

#[test]
fn polls_take_one_frame_at_a_time_in_order_and_leave_ordered_heads_to_the_owner() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(1, 5));
    victim.push(ordered(2));
    victim.push(unordered(3, 7));

    let mut stolen = Vec::new();
    assert_eq!(
        thief.work_steal_polled(|frame| stolen.push(frame), 10, victim.cpu()),
        1
    );
    assert_eq!(ids(&stolen), [1]);

    let mut owner = Vec::new();
    assert_eq!(victim.poll(|frame| owner.push(frame), 1), 1);
    assert_eq!(ids(&owner), [2]);
    assert_eq!(victim.local_cache_count(), 1);
    assert_eq!(victim.poll(|frame| owner.push(frame), 10), 1);
    assert_eq!(ids(&owner), [2, 3]);
    assert!(victim.is_drained());
    assert_eq!(victim.poll(|_| panic!("nothing left"), 10), 0);
}

#[test]
fn polls_walk_every_partition() {
    let cache = cache(4);
    for id in 0..8 {
        cache.push(unordered(id, id + 100));
    }
    let mut taken = Vec::new();
    assert_eq!(cache.poll(|frame| taken.push(frame), 2), 2);
    assert_eq!(cache.poll(|frame| taken.push(frame), 10), 6);
    let mut ids = ids(&taken);
    ids.sort_unstable();
    assert_eq!(ids, (0..8).collect::<Vec<_>>());
    assert!(cache.is_drained());
}

/// An unordered frame that must stay as close to `origin_core` (of `origin_socket`) as `policy` says.
fn local(id: u64, policy: RoutingPolicy, origin_core: usize, origin_socket: usize) -> FrameBox {
    let mut frame = unordered(id, id + 100);
    let header = frame.header_mut();
    header.set_routing_policy(policy);
    header.set_origin(Some(CpuInfo {
        cpu: 2 * origin_core,
        core: origin_core,
        socket: origin_socket,
    }));
    frame
}

/// The cache of core `core`'s second CPU: the SMT buddy of `cache_on(.., core)`.
fn buddy_on(directory: &Arc<CacheDirectory>, core: usize) -> Arc<ControlPlaneCache> {
    ControlPlaneCache::new(
        &config(1),
        &clone_config(core),
        2 * core + 1,
        false,
        directory,
    )
}

#[test]
fn locality_allows_what_each_routing_policy_lets_leave() {
    let at = |policy, core, socket| local(1, policy, core, socket);
    // Core 1 of socket 0; core 2 shares the socket, core 8 is on socket 1.
    let cache_local = at(RoutingPolicy::CacheLocal, 1, 0);
    assert!(locality_allows(&cache_local, (1, 0), Some((1, 0))));
    assert!(!locality_allows(&cache_local, (2, 0), Some((1, 0))));
    assert!(locality_allows(&cache_local, (1, 0), None));
    assert!(!locality_allows(&cache_local, (2, 0), None));
    // Fell back to core 3 (its core inactive): it keeps to its socket.
    assert!(locality_allows(&cache_local, (2, 0), Some((3, 0))));
    assert!(!locality_allows(&cache_local, (8, 1), Some((3, 0))));

    let socket_local = at(RoutingPolicy::SocketLocal, 1, 0);
    assert!(locality_allows(&socket_local, (2, 0), Some((1, 0))));
    assert!(!locality_allows(&socket_local, (8, 1), Some((1, 0))));
    assert!(!locality_allows(&socket_local, (8, 1), None));
    // Fell back to socket 1: anywhere.
    assert!(locality_allows(&socket_local, (2, 0), Some((8, 1))));

    let anywhere = at(RoutingPolicy::Anywhere, 1, 0);
    assert!(locality_allows(&anywhere, (8, 1), Some((1, 0))));
    assert!(locality_allows(&anywhere, (8, 1), None));
    assert!(locality_allows(&unordered(2, 9), (8, 1), Some((1, 0))));
}

#[test]
fn stealing_leaves_cache_local_frames_to_their_core_in_greedy_and_poll_mode() {
    let directory = directory();
    let victim = cache_on(&directory, &config(1), 1);
    let other_core = cache_on(&directory, &config(1), 2);
    let buddy = buddy_on(&directory, 1);
    for id in 1..=3 {
        victim.push(local(id, RoutingPolicy::CacheLocal, 1, 0));
    }

    assert_eq!(
        other_core.work_steal(|_| panic!("not its core"), 10, victim.cpu()),
        0
    );
    assert_eq!(
        other_core.work_steal_polled(|_| panic!("not its core"), 10, victim.cpu()),
        0
    );
    let mut stolen = Vec::new();
    assert_eq!(
        buddy.work_steal_polled(|frame| stolen.push(frame), 2, victim.cpu()),
        2
    );
    assert_eq!(
        buddy.work_steal(|frame| stolen.push(frame), 10, victim.cpu()),
        1
    );
    assert_eq!(ids(&stolen), [1, 2, 3]);
    assert!(victim.is_drained());
}

#[test]
fn a_cache_local_frame_behind_a_blocking_one_waits_for_its_own_core() {
    let directory = directory();
    let victim = cache_on(&directory, &config(1), 1);
    let other_core = cache_on(&directory, &config(1), 2);
    let buddy = buddy_on(&directory, 1);
    victim.push(local(0, RoutingPolicy::CacheLocal, 1, 0));
    for id in 1..=3 {
        victim.push(local(id, RoutingPolicy::CacheLocal, 1, 0));
    }
    let (running_tx, running) = mpsc::channel();
    let (release, released) = mpsc::channel::<()>();
    let owner = {
        let victim = victim.clone();
        thread::spawn(move || {
            victim.poll(
                |_frame| {
                    running_tx.send(()).unwrap();
                    released.recv().unwrap();
                },
                1,
            )
        })
    };
    running.recv().unwrap();
    assert_eq!(
        other_core.work_steal_polled(|_| panic!("not its core"), 10, victim.cpu()),
        0
    );
    let mut stolen = Vec::new();
    assert_eq!(
        buddy.work_steal_polled(|frame| stolen.push(frame), 10, victim.cpu()),
        3
    );
    release.send(()).unwrap();
    assert_eq!(owner.join().unwrap(), 1);
    assert_eq!(ids(&stolen), [1, 2, 3]);
}

#[test]
fn socket_local_frames_are_stolen_only_on_their_socket_and_anywhere_frames_by_all() {
    let directory = directory();
    let victim = cache_on(&directory, &config(1), 1);
    let same_socket = cache_on(&directory, &config(1), 2);
    let other_socket = cache_on(&directory, &config(1), 8);
    victim.push(local(1, RoutingPolicy::SocketLocal, 1, 0));
    assert_eq!(
        other_socket.work_steal(|_| panic!("not its socket"), 10, victim.cpu()),
        0
    );
    assert_eq!(
        other_socket.work_steal_polled(|_| panic!("not its socket"), 10, victim.cpu()),
        0
    );
    let mut stolen = Vec::new();
    assert_eq!(
        same_socket.work_steal(|frame| stolen.push(frame), 10, victim.cpu()),
        1
    );

    victim.push(local(2, RoutingPolicy::Anywhere, 1, 0));
    victim.push(unordered(3, 7));
    assert_eq!(
        other_socket.work_steal_polled(|frame| stolen.push(frame), 10, victim.cpu()),
        2
    );
    assert_eq!(ids(&stolen), [1, 2, 3]);
}

#[test]
fn a_cache_local_frame_that_fell_back_to_another_core_stays_stealable_on_its_socket() {
    let directory = directory();
    // Its core, 5, was inactive: routing put it on core 1.
    let victim = cache_on(&directory, &config(1), 1);
    let same_socket = cache_on(&directory, &config(1), 2);
    let other_socket = cache_on(&directory, &config(1), 8);
    victim.push(local(1, RoutingPolicy::CacheLocal, 5, 0));
    assert_eq!(
        other_socket.work_steal(|_| panic!("not its socket"), 10, victim.cpu()),
        0
    );
    let mut stolen = Vec::new();
    assert_eq!(
        same_socket.work_steal(|frame| stolen.push(frame), 10, victim.cpu()),
        1
    );
    assert_eq!(ids(&stolen), [1]);
}

/// What a worker on `core` pulls straight from an upstream holding an unordered frame, a frame bound
/// to core 3 and another unordered frame.
fn pulled_on(core: usize) -> Vec<u64> {
    let directory = directory();
    let cache = cache_on(&directory, &config(1), core);
    let _source = source(
        &directory,
        vec![
            unordered(1, 5),
            local(2, RoutingPolicy::CacheLocal, 3, 0),
            unordered(3, 6),
        ],
    );
    let mut pulled = Vec::new();
    cache.upstream_pull(|frame| pulled.push(frame), 10);
    directory.registry().remove_thread();
    ids(&pulled)
}

#[test]
fn upstream_pull_leaves_a_frame_bound_to_another_core_to_routing() {
    assert_eq!(pulled_on(0), [1]);
}

#[test]
fn upstream_pull_runs_a_frame_bound_to_its_own_core() {
    assert_eq!(pulled_on(3), [1, 2, 3]);
}

#[test]
fn each_sparse_cursor_reaches_the_only_peer_in_one_steal() {
    for polls in [false, true] {
        let directory = CacheDirectory::new(UpstreamRegistry::new(), topology_with_cores(16));
        let thief = cache_on(&directory, &config(1), 0);
        let victim = buddy_on(&directory, 0);
        for id in 0..32 {
            victim.push(unordered(id, 99));
        }
        let mut stolen = Vec::new();
        for mut cursor in 0..32 {
            let accept = |frame| stolen.push(frame);
            if polls {
                thief.steal_next::<true>(accept, 1, &mut cursor);
            } else {
                thief.steal_next::<false>(accept, 1, &mut cursor);
            }
        }
        assert_eq!(ids(&stolen), (0..32).collect::<Vec<_>>());
    }
}

#[test]
fn the_next_steal_tracks_cache_replacement_and_retirement() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    thief.push(unordered(1, 99));
    let mut cursor = 0;
    assert_eq!(thief.steal_next::<true>(drop, 1, &mut cursor), 0);

    let old = cache_on(&directory, &config(1), 2);
    let second = cache_on(&directory, &config(1), 7);
    let replacement = cache_on(&directory, &config(1), 2);
    replacement.push(unordered(2, 99));
    second.push(unordered(3, 99));
    old.close();
    let mut stolen = Vec::new();
    let mut accept = |frame| stolen.push(frame);
    assert_eq!(thief.steal_next::<false>(&mut accept, 0, &mut cursor), 0);
    assert_eq!(thief.steal_next::<true>(&mut accept, 1, &mut cursor), 1);
    second.close();
    replacement.push(unordered(4, 99));
    assert_eq!(thief.steal_next::<false>(&mut accept, 1, &mut cursor), 1);
    let temporary = cache_on(&directory, &config(1), 3);
    drop(temporary);
    replacement.push(unordered(5, 99));
    assert_eq!(thief.steal_next::<true>(&mut accept, 1, &mut cursor), 1);
    assert_eq!(ids(&stolen), [2, 4, 5]);
    assert_eq!(second.local_cache_count(), 1);
    assert_eq!(thief.local_cache_count(), 1);
}

#[test]
fn a_worker_reaches_the_live_peer_after_a_weak_reference_expires() {
    for polls in [false, true] {
        let directory = directory();
        let thief = cache_on(&directory, &config(1), 0);
        let first = cache_on(&directory, &config(1), 1);
        let second = cache_on(&directory, &config(1), 2);
        second.push(unordered(3, 99));
        let detached = Arc::into_inner(first).unwrap();
        let mut stolen = Vec::new();
        let mut cursor = 1;
        for _ in 0..2 {
            let accept = |frame| stolen.push(frame);
            if polls {
                thief.steal_next::<true>(accept, 1, &mut cursor);
            } else {
                thief.steal_next::<false>(accept, 1, &mut cursor);
            }
        }
        assert_eq!(ids(&stolen), [3]);
        drop(detached);
    }
}

#[test]
fn a_steal_keeps_an_unclosed_cache_alive_until_consumption_ends() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    let weak = Arc::downgrade(&victim);
    victim.push(unordered(1, 99));
    let mut owner = Some(victim);
    let other = cache_on(&directory, &config(1), 2);
    let mut cursor = 1;
    let taken = thief.steal_next::<true>(
        |_| {
            drop(owner.take());
            assert!(weak.upgrade().is_some());
            other.close();
            assert!(directory.cache_at(other.cpu()).is_none());
        },
        1,
        &mut cursor,
    );
    assert_eq!(taken, 1);
    assert!(weak.upgrade().is_none());
}

#[test]
fn a_refused_peer_keeps_its_work_and_yields_the_next_turn() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let local_peer = cache_on(&directory, &config(1), 4);
    let ordered_peer = cache_on(&directory, &config(1), 7);
    let available = cache_on(&directory, &config(1), 8);
    local_peer.push(local(1, RoutingPolicy::CacheLocal, 4, 0));
    ordered_peer.push(ordered(2));
    available.push(unordered(3, 99));

    let mut cursor = directory.topology().cpu_span() + 1;
    assert_eq!(thief.steal_next::<true>(drop, 1, &mut cursor), 0);
    assert_eq!(thief.steal_next::<false>(drop, 1, &mut cursor), 0);
    let mut stolen = Vec::new();
    assert_eq!(
        thief.steal_next::<true>(|frame| stolen.push(frame), 1, &mut cursor),
        1
    );
    assert_eq!(ids(&stolen), [3]);
    assert_eq!(local_peer.local_cache_count(), 1);
    assert_eq!(ordered_peer.local_cache_count(), 1);
}

#[test]
fn work_stealing_finds_nothing_at_an_empty_slot_or_when_off() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(1, 5));
    assert_eq!(thief.work_steal(|_| panic!("nothing to steal"), 10, 5), 0);

    let honest = cache_on(&directory, &config(1).with_work_steal(false), 2);
    let mut cursor = victim.cpu();
    assert_eq!(honest.steal_next::<true>(drop, 1, &mut cursor), 0);
    assert_eq!(honest.steal_next::<false>(drop, 1, &mut cursor), 0);
    assert_eq!(
        honest.work_steal(|_| panic!("stealing is off"), 10, victim.cpu()),
        0
    );
    assert_eq!(victim.local_cache_count(), 1);
}

#[test]
fn a_held_partition_is_passed_over() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(1, 5));

    let held = victim.partitions[0].try_claim().unwrap();
    assert_eq!(
        thief.work_steal(|_| panic!("the partition is held"), 10, victim.cpu()),
        0
    );
    assert_eq!(victim.greedy(|_| panic!("the partition is held"), 10), 0);
    drop(held);

    assert_eq!(thief.work_steal(drop, 10, victim.cpu()), 1);
}

#[test]
fn a_stealer_skips_a_claimed_partition_without_waiting() {
    let directory = directory();
    let thief = cache_on(&directory, &config(2), 0);
    let victim = cache_on(&directory, &config(2), 1);
    // Routing hash 0 lands in partition 0, the top of the range in partition 1.
    victim.push(unordered(1, 0));
    victim.push(unordered(2, u64::MAX));
    victim.push(unordered(3, 0));

    let held = victim.partitions[0].try_claim().unwrap();
    let cpu = victim.cpu();
    let (done, finished) = mpsc::channel();
    let stealing = thread::spawn(move || {
        let mut stolen = Vec::new();
        let count = thief.work_steal(|frame| stolen.push(frame), 10, cpu);
        done.send(()).unwrap();
        (count, ids(&stolen))
    });
    // The steal returns while the claim is still held.
    finished
        .recv_timeout(Duration::from_secs(5))
        .expect("a steal waited for a claimed partition");
    let (count, stolen) = stealing.join().unwrap();
    assert_eq!((count, stolen), (1, vec![2]));
    assert_eq!(victim.local_cache_count(), 2);
    drop(held);
    assert_eq!(victim.greedy(drop, 10), 2);
}

/// The frames the steal race pushes, one tenth of them ordered.
#[cfg(not(miri))]
const STEAL_FRAMES: u64 = 100_000;
#[cfg(miri)]
const STEAL_FRAMES: u64 = 160;

#[test]
fn stealers_racing_a_greedy_owner_never_take_an_ordered_frame() {
    use std::collections::BTreeSet;
    use std::sync::atomic::AtomicUsize;
    let directory = directory();
    let owner = cache_on(&directory, &config(4), 0);
    let thieves: Vec<_> = (1..=7)
        .map(|core| cache_on(&directory, &config(4), core))
        .collect();
    let is_ordered = |id: u64| id.is_multiple_of(10);
    for id in 0..STEAL_FRAMES {
        owner.push(if is_ordered(id) {
            ordered(id)
        } else {
            unordered(id, id.wrapping_mul(0x9E37_79B9_7F4A_7C15))
        });
    }
    let done = Arc::new(AtomicUsize::new(0));
    let total = STEAL_FRAMES as usize;
    let workers: Vec<_> = std::iter::once(None)
        .chain(thieves.into_iter().map(Some))
        .map(|thief| {
            let (owner, done) = (owner.clone(), done.clone());
            thread::spawn(move || {
                let mut ran = Vec::new();
                while done.load(Ordering::SeqCst) < total {
                    let before = ran.len();
                    let mut take = |frame: FrameBox| ran.push(frame.header().id_hash());
                    match &thief {
                        None => {
                            owner.greedy(&mut take, 64);
                        }
                        Some(thief) => {
                            thief.work_steal(&mut take, 64, owner.cpu());
                        }
                    }
                    done.fetch_add(ran.len() - before, Ordering::SeqCst);
                }
                (thief.is_none(), ran)
            })
        })
        .collect();
    let mut seen = BTreeSet::new();
    for worker in workers {
        let (is_owner, ran) = worker.join().unwrap();
        for id in ran {
            assert!(seen.insert(id), "frame {id} ran twice");
            assert!(
                is_owner || !is_ordered(id),
                "a stealer ran the ordered frame {id}"
            );
        }
    }
    assert_eq!(seen.len(), total, "every frame ran");
    assert!(owner.is_drained());
}

#[test]
fn a_closed_cache_queues_new_frames_without_finalizing_and_drops_them_plainly() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(1, 5));

    victim.close();
    victim.close();

    assert!(victim.is_closed());
    assert!(victim.edge().is_edge_closed());
    assert!(directory.cache_at(victim.cpu()).is_none());
    assert_eq!(
        thief.work_steal(|_| panic!("withdrawn"), 10, victim.cpu()),
        0
    );

    let counts = Arc::new(LifecycleCounts::default());
    victim.push(LifecycleFrame::new(2, &counts));
    victim.push(LifecycleFrame::killed(3, &counts));
    assert_eq!(
        counts.snapshot(),
        (0, 0, 0, 0, 0),
        "queued without finalizing"
    );
    assert_eq!(victim.local_cache_count(), 3);
    assert_eq!(victim.drop_queued(), 3);
    counts.assert_plainly_dropped(2);
    assert!(victim.is_drained());
}

/// A cache on core 0's first CPU paired with one on its second.
fn smt_pair(directory: &Arc<CacheDirectory>) -> (Arc<ControlPlaneCache>, Arc<ControlPlaneCache>) {
    let config = config(2);
    let first = ControlPlaneCache::new(&config, &clone_config(0), 0, true, directory);
    let second = ControlPlaneCache::new(&config, &clone_config(0), 1, true, directory);
    first.pair_with(second.clone());
    (first, second)
}

fn taken_ids(cache: &ControlPlaneCache) -> Vec<u64> {
    let mut taken_frames = Vec::new();
    cache.greedy(|frame| taken_frames.push(frame), 100);
    let mut ids = ids(&taken_frames);
    ids.sort_unstable();
    ids
}

#[test]
fn a_paired_cache_sends_its_odd_lane_to_the_sibling() {
    let directory = directory();
    let (first, second) = smt_pair(&directory);
    assert!(Arc::ptr_eq(first.sibling().unwrap(), &second));
    assert!(second.sibling().is_none());
    FlowContext::initialize();

    for (id, hash) in [(1, 4), (2, 7), (3, u64::MAX), (4, 1 << 63)] {
        first.push(unordered(id, hash));
    }

    assert_eq!(first.local_cache_count(), 2);
    assert_eq!(second.local_cache_count(), 2);
    assert_eq!(FlowContext::with(|c| c.unwrap().satisfied_request()), 4);
    assert_eq!(taken_ids(&first), [1, 4]);
    assert_eq!(taken_ids(&second), [2, 3]);
    assert!(first.is_drained() && second.is_drained());
    FlowContext::clear();
}

fn lifecycle_with_hash(id: u64, hash: u64, counts: &Arc<LifecycleCounts>) -> FrameBox {
    let mut frame = LifecycleFrame::new(id, counts);
    frame.header_mut().set_routing_hash(hash);
    frame
}

#[test]
fn a_retired_lane_queues_frames_without_finalizing_and_frees_on_drop() {
    let directory = directory();
    let (first, second) = smt_pair(&directory);
    second.close();
    let counts = Arc::new(LifecycleCounts::default());
    first.push(lifecycle_with_hash(1, 3, &counts));
    first.push(lifecycle_with_hash(2, 2, &counts));
    assert_eq!(first.local_cache_count(), 1);
    assert_eq!(second.local_cache_count(), 1);
    assert_eq!(counts.snapshot(), (0, 0, 0, 0, 0));

    first.close();
    first.push(lifecycle_with_hash(3, 2, &counts));
    first.push(lifecycle_with_hash(4, 3, &counts));
    assert_eq!(first.local_cache_count(), 2);
    assert_eq!(second.local_cache_count(), 2);
    assert_eq!(counts.snapshot(), (0, 0, 0, 0, 0));

    assert_eq!(first.drop_queued(), 2);
    assert_eq!(second.drop_queued(), 2);
    counts.assert_plainly_dropped(4);

    // Remaining frames queued in a closed cache are freed plainly on Drop with zero lifecycle calls.
    first.push(lifecycle_with_hash(5, 2, &counts));
    first.push(lifecycle_with_hash(6, 3, &counts));
    assert_eq!(counts.snapshot(), (0, 0, 0, 0, 4));
    drop(first);
    drop(second);
    drop(directory);
    counts.assert_plainly_dropped(6);
}

#[test]
#[should_panic(expected = "already has a sibling")]
fn a_cache_pairs_once() {
    let directory = directory();
    let (first, second) = smt_pair(&directory);
    first.pair_with(second);
}

#[test]
#[should_panic(expected = "its own sibling")]
fn a_cache_cannot_pair_with_itself() {
    let cache = cache(1);
    cache.pair_with(cache.clone());
}

#[test]
fn closing_an_old_cache_leaves_its_replacement_in_place() {
    let directory = directory();
    let old = cache_on(&directory, &config(1), 1);
    let replacement = cache_on(&directory, &config(1), 1);
    old.close();
    assert!(Arc::ptr_eq(&directory.cache_at(2).unwrap(), &replacement));
}

#[test]
fn closing_does_not_wait_for_a_thief_mid_take() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(1, 5));
    victim.push(unordered(2, 6));
    let (entered, inside) = mpsc::channel();
    let (release, released) = mpsc::channel::<()>();
    let cpu = victim.cpu();
    let stealing = thread::spawn(move || {
        thief.work_steal(
            |_| {
                entered.send(()).unwrap();
                released.recv().unwrap();
            },
            1,
            cpu,
        )
    });
    inside.recv().unwrap();

    let closer = victim.clone();
    let (closed, done) = mpsc::channel();
    thread::spawn(move || {
        closer.close();
        closed.send(()).unwrap();
    });
    done.recv_timeout(Duration::from_secs(5)).unwrap();

    release.send(()).unwrap();
    assert_eq!(stealing.join().unwrap(), 1);
    assert_eq!(victim.local_cache_count(), 1);
}

#[test]
fn a_cache_closed_while_stolen_from_lives_for_the_steal_and_its_slot_reference_is_reclaimed() {
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(1, 5));
    victim.push(unordered(2, 6));
    let cpu = victim.cpu();
    let weak = Arc::downgrade(&victim);
    let (entered, inside) = mpsc::channel();
    let (release, released) = mpsc::channel::<()>();
    let stealing = thread::spawn(move || {
        thief.work_steal(
            |_| {
                entered.send(()).unwrap();
                released.recv().unwrap();
            },
            1,
            cpu,
        )
    });
    inside.recv().unwrap();

    // The owner closes and lets go while the stealer runs a stolen frame.
    victim.close();
    drop(victim);
    assert!(directory.cache_at(cpu).is_none(), "withdrawn at once");
    assert!(weak.upgrade().is_some(), "the steal keeps the cache alive");

    release.send(()).unwrap();
    assert_eq!(stealing.join().unwrap(), 1);
    assert!(weak.upgrade().is_none(), "freed when the steal ended");
}

#[test]
fn a_cache_never_closed_is_freed_with_its_owner() {
    let directory = directory();
    let cache = cache_on(&directory, &config(1), 1);
    let weak = Arc::downgrade(&cache);
    drop(cache);
    assert!(weak.upgrade().is_none());
    assert!(directory.cache_at(2).is_none());
}

#[test]
fn an_attached_cache_takes_the_frames_pushed_into_its_edge() {
    let directory = directory();
    let cache = cache_on(&directory, &config(1), 0);
    let edge = LatticeEdge::new(directory.registry(), Default::default());
    cache.attach(&edge);
    edge.push_downstream(ordered(1));
    assert_eq!(cache.local_cache_count(), 1);
    assert!(cache.edge().parent().is_some());
}

#[test]
fn set_drain_mode_gates_the_edges_drain_flag() {
    let directory = directory();
    let cache = cache_on(&directory, &config(1), 0);
    let edge = LatticeEdge::new(directory.registry(), Default::default());
    cache.attach(&edge);
    let _source = source(&directory, (0..3).map(ordered).collect());

    cache.set_drain_mode(true);
    assert!(cache.edge().drain_flag().load(Ordering::Acquire));
    assert_eq!(cache.edge().pull(&mut |_| {}, &mut |_| false, 3), 0);

    cache.set_drain_mode(false);
    assert!(!cache.edge().drain_flag().load(Ordering::Acquire));
    let mut pulled = Vec::new();
    assert_eq!(
        cache
            .edge()
            .pull(&mut |frame| pulled.push(frame), &mut |_| false, 2),
        2
    );
    assert_eq!(ids(&pulled), [0, 1]);
    directory.registry().remove_thread();
}

#[test]
fn upstream_pull_bypasses_the_cache_and_stops_at_ordered_frames() {
    let directory = directory();
    let cache = cache_on(&directory, &config(1), 0);
    let _source = source(
        &directory,
        vec![unordered(1, 5), unordered(2, 6), ordered(3)],
    );
    let mut pulled = Vec::new();
    assert_eq!(cache.upstream_pull(|frame| pulled.push(frame), 10), 2);
    assert_eq!(ids(&pulled), [1, 2]);
    assert!(cache.is_drained());
    directory.registry().remove_thread();
}

#[test]
fn request_scales_the_batch_by_the_socket_and_fans_it_out() {
    let directory = directory();
    // Core 0 sits on socket 0, with eight cores: the batch scales by 3.
    let cache = cache_on(&directory, &config(1), 0);
    let source = source(&directory, Vec::new());
    FlowContext::initialize();
    FlowContext::with(|context| {
        let context = context.unwrap();
        context.add_satisfied_request(11);
        context.add_satisfied_pull(13);
        context.set_original_pull(14);
    });

    cache.request(4);

    let (satisfied, original, satisfied_pull, original_pull) = FlowContext::with(|context| {
        let context = context.unwrap();
        (
            context.satisfied_request(),
            context.original_request(),
            context.satisfied_pull(),
            context.original_pull(),
        )
    });
    FlowContext::clear();
    assert_eq!((satisfied, original), (0, 12));
    assert_eq!((satisfied_pull, original_pull), (0, 0));
    // Two sockets.
    assert_eq!(source.requested.load(Ordering::SeqCst), 24);
    directory.registry().remove_thread();
}

#[test]
fn request_is_capped_by_the_cache_capacity() {
    let directory = directory();
    let cache = cache_on(&directory, &config(1), 9);
    let source = source(&directory, Vec::new());
    cache.request(u64::MAX);
    assert_eq!(
        source.requested.load(Ordering::SeqCst),
        2 * cache.max_local_cache_count()
    );
    directory.registry().remove_thread();
}

#[test]
fn a_small_socket_still_doubles_the_batch() {
    let directory = directory();
    // Core 9 sits on socket 1, with two cores: 37.5% rounds down to zero, raised to two.
    let cache = cache_on(&directory, &config(1), 9);
    let source = source(&directory, Vec::new());
    cache.request(5);
    assert_eq!(source.requested.load(Ordering::SeqCst), 20);
    directory.registry().remove_thread();
}

/// A snapshot of `core` where each CPU has the pressure given for it.
fn snapshot(core: usize, pressures: &[(usize, f64)]) -> CoreSnapshot {
    let mut per_cpu = vec![0.0; 20];
    for &(cpu, pressure) in pressures {
        per_cpu[cpu] = pressure;
    }
    let utilization = HardwareUtilization::new(HardwareUtilizationParts {
        quota_cpus: 20.0,
        global_effective_cpus: CpuSet::range(0, 20),
        per_quota_cpu_pressure: per_cpu,
        ..Default::default()
    });
    utilization.core_snapshot(core, &CpuSet::range(2 * core, 2 * core + 2), 2.0)
}

#[test]
fn pressure_lowers_the_cap_quickly_and_relief_raises_it_slowly() {
    let cache = cache(1);
    // The core's busiest CPU counts: the target is 1 - 0.85 * 0.8 = 0.32.
    cache.update(&snapshot(0, &[(0, 0.2), (1, 0.8)]));
    let lowered = 1.0 * 0.8 + 0.32 * 0.2;
    assert!((cache.cap_factor() - lowered).abs() < 1e-12);
    assert_eq!(
        cache.max_local_cache_count(),
        (cache.frame_quota() as f64 * lowered) as u64
    );

    cache.update(&snapshot(0, &[]));
    let raised = lowered * 0.98 + 0.02;
    assert!((cache.cap_factor() - raised).abs() < 1e-12);
}

#[test]
fn pressure_on_other_cores_is_ignored() {
    let cache = cache(1);
    cache.update(&snapshot(0, &[(2, 1.0), (3, 1.0)]));
    assert_eq!(cache.cap_factor(), 1.0);
}

#[test]
fn the_cap_never_falls_below_its_floor() {
    let cache = cache(1);
    for _ in 0..200 {
        cache.update(&snapshot(0, &[(0, 1.0)]));
    }
    assert!(cache.cap_factor() >= MIN_CAP_FACTOR);
    assert!(cache.cap_factor() < MIN_CAP_FACTOR + 1e-9);
}

#[test]
fn reset_drops_every_frame_and_restores_capacity() {
    let cache = cache(2);
    cache.update(&snapshot(0, &[(0, 1.0)]));
    for id in 0..5 {
        cache.push(ordered(id));
    }
    assert_eq!(cache.reset_for_next_trial(), 5);
    assert!(cache.is_drained());
    assert_eq!(cache.cap_factor(), 1.0);
    assert_eq!(cache.greedy(|_| panic!("cleared"), 10), 0);
    assert_eq!(cache.reset_for_next_trial(), 0);
}

#[test]
fn errors_from_upstream_stop_at_the_cache() {
    let cache = cache(1);
    LatticeNode::on_error(&*cache, "upstream failed".into());
    LatticeNode::close(&*cache);
    assert!(LatticeNode::is_closed(&*cache));
}

#[test]
fn a_count_that_dips_below_zero_reads_as_empty() {
    let cache = cache(1);
    cache.count.store(-1, Ordering::SeqCst);
    assert_eq!(cache.local_cache_count(), 0);
    assert!(cache.is_drained());
}

#[test]
fn pressure_is_rounded_to_four_places() {
    let cache = cache(1);
    cache.update(&snapshot(0, &[(0, 0.123_449)]));
    let target = 1.0 - 0.85 * 0.1234;
    assert!((cache.cap_factor() - (0.8 + 0.2 * target)).abs() < 1e-12);
}

#[test]
fn frames_queued_after_a_reset_are_the_only_ones_left() {
    let cache = cache(1);
    for id in 0..3 {
        cache.push(ordered(id));
    }
    cache.reset_for_next_trial();
    cache.push(ordered(9));
    let mut taken_frames = Vec::new();
    assert_eq!(cache.greedy(|frame| taken_frames.push(frame), 10), 1);
    assert_eq!(ids(&taken_frames), [9]);
}

#[test]
fn chunks_count_the_l1_with_the_l2() {
    let layout = CpuCacheLayout {
        bytes_l1: 64 * 1024,
        bytes_l2: 64 * 1024,
        mask_l1: CpuSet::range(0, 1),
        mask_l2: CpuSet::range(0, 1),
        ..topology().cache_layout(0).unwrap().clone()
    };
    let whole = config(1).with_memory_budget(1.0).unwrap();
    // 128 KiB in one partition: 16,384 boxed frames.
    assert_eq!(chunk_size(&whole, Some(&layout), false), 16384);
}

#[test]
fn first_touch_writes_the_chunks_then_resets_the_cache() {
    let directory = directory();
    let config = config(2).with_max_pooled_chunks(2);
    let cache = cache_on(&directory, &config, 0);
    cache.update(&snapshot(0, &[(0, 1.0)]));

    cache.first_touch();

    // Three chunks' worth of frames retires at least two chunks per partition; the pool keeps two.
    assert_eq!(cache.pooled_chunks(), 4);
    assert!(cache.is_drained());
    assert_eq!(cache.cap_factor(), 1.0);
    assert_eq!(
        cache.greedy(|_| panic!("the dummies are cleared"), u64::MAX),
        0
    );
    cache.push(ordered(1));
    let mut taken_frames = Vec::new();
    cache.greedy(|frame| taken_frames.push(frame), 10);
    assert_eq!(ids(&taken_frames), [1]);
}

#[test]
fn first_touch_runs_once() {
    let directory = directory();
    let cache = cache_on(&directory, &config(1).with_max_pooled_chunks(4), 0);
    cache.first_touch();
    cache.update(&snapshot(0, &[(0, 1.0)]));
    cache.first_touch();
    // A chunk spends a slot on its link, so three chunks' worth of frames retired three chunks.
    assert_eq!(cache.pooled_chunks(), 3);
    assert!(cache.cap_factor() < 1.0);
}

fn metered(registry: &Arc<crate::metrics::MetricsRegistry>) -> CacheConfig {
    config(2)
        .with_metric_prefix("test")
        .with_registry(registry.clone())
}

#[test]
fn a_cache_without_a_registry_registers_and_records_nothing() {
    let cache = cache(1);
    assert!(cache.metrics.is_none());
    cache.update(&snapshot(0, &[(0, 1.0)]));
    let mut meters = Vec::new();
    MeterSource::collect(&*cache, &mut meters);
    assert!(meters.is_empty());
}

#[test]
fn a_metered_cache_reports_its_backlog_and_cap_factor_tagged_with_its_core() {
    use crate::metrics::{CAP_FACTOR_SUFFIX, MetricsRegistry, metric_name};

    let registry = MetricsRegistry::new();
    let directory = directory();
    let cache = cache_on(&directory, &metered(&registry), 3);
    assert_eq!(registry.len(), 1);

    for id in 0..5 {
        cache.push(unordered(id, id * 2 + 1));
    }
    cache.update(&snapshot(3, &[(6, 1.0)]));
    cache.update(&snapshot(3, &[(6, 0.0)]));

    let snapshot = registry.snapshot();
    let backlog = snapshot.named("test.cache.backlog").collect::<Vec<_>>();
    assert_eq!(backlog.len(), 1);
    assert_eq!((backlog[0].core, backlog[0].cpu), (3, 6));
    assert_eq!(backlog[0].tag(crate::metrics::CORE_TAG), Some(3));
    assert_eq!(backlog[0].gauge(), Some(5.0));
    let cap = snapshot
        .get(&metric_name("test", CAP_FACTOR_SUFFIX), 6)
        .unwrap()
        .summary()
        .unwrap();
    assert_eq!(cap.count, 2);
    // Each update records the cap factor it set.
    let lowered = 0.8 + 0.15 * 0.2;
    let raised = lowered * 0.98 + 0.02;
    assert!((cap.sum - (lowered + raised)).abs() < 1e-12);
    assert_eq!(cap.max, raised);
    assert_eq!(snapshot.cap_factor_summaries().count(), 1);
    assert_eq!(snapshot.cache_backlog_gauges().count(), 1);

    let mut taken = 0;
    cache.greedy(|_| taken += 1, u64::MAX);
    assert_eq!(taken, 5);
    let backlog = registry.snapshot();
    assert_eq!(
        backlog.named("test.cache.backlog").next().unwrap().gauge(),
        Some(0.0)
    );
}

#[test]
fn closing_or_dropping_a_cache_takes_its_meters_out_of_the_registry() {
    let registry = crate::metrics::MetricsRegistry::new();
    let directory = directory();
    let closed = cache_on(&directory, &metered(&registry), 0);
    let dropped = cache_on(&directory, &metered(&registry), 1);
    assert_eq!(registry.len(), 2);
    closed.close();
    assert_eq!(registry.len(), 1);
    assert!(
        registry
            .snapshot()
            .meters()
            .iter()
            .all(|meter| meter.core == 1)
    );
    drop(dropped);
    assert!(registry.is_empty());
    assert!(registry.snapshot().meters().is_empty());
}

thread_local! {
    /// What runs once on this thread between a poll's look at a partition's front and its take (see `take_one`).
    static BETWEEN_LOOK_AND_TAKE: std::cell::RefCell<Option<Box<dyn FnOnce()>>> =
        const { std::cell::RefCell::new(None) };
}

/// Runs, once, what the test installed to happen between a poll's look at a partition and its take.
pub(super) fn between_look_and_take() {
    let installed = BETWEEN_LOOK_AND_TAKE.with(|hook| hook.borrow_mut().take());
    if let Some(run) = installed {
        run();
    }
}

/// A frame like `local`'s, whose routing hash puts it in `partition` of 2: the hash picks the partition by its top bit.
fn local_in(partition: usize, id: u64, policy: RoutingPolicy, origin_core: usize) -> FrameBox {
    let mut frame = local(id, policy, origin_core, 0);
    frame
        .header_mut()
        .set_routing_hash(if partition == 0 { 0 } else { u64::MAX });
    assert_eq!(route_by_hash(&frame, 2), partition);
    frame
}

/// A frame queued at the moment a polling thief looks at an empty partition is one its stop never saw: the thief must
/// leave it. Here a frame the thief may not take (cache-local to the victim's core, or ordered) arrives in the
/// partition the thief has just found empty (the window between the look and the take, forced deterministically), next
/// to a frame the thief may take.
#[test]
fn a_polling_thief_never_takes_a_frame_that_arrived_after_its_look() {
    for kind in ["cache-local", "ordered"] {
        let directory = directory();
        let victim = cache_on(&directory, &config(2), 1);
        let thief = cache_on(&directory, &config(2), 2);
        // The victim's walk starts at partition 0. Partition 1 holds a frame anyone may take, so the victim counts one
        // frame and the walk begins; partition 0 is empty.
        victim.push(local_in(1, 1, RoutingPolicy::Anywhere, 1));
        // A frame the thief may not take, for partition 0.
        let frame = if kind == "ordered" {
            ordered(2)
        } else {
            local_in(0, 2, RoutingPolicy::CacheLocal, 1)
        };
        assert_eq!(route_by_hash(&frame, 2), 0);
        let late = victim.clone();
        BETWEEN_LOOK_AND_TAKE.with(|hook| {
            *hook.borrow_mut() = Some(Box::new(move || late.push(frame)));
        });
        let mut stolen = Vec::new();
        thief.work_steal_polled(|frame| stolen.push(frame), 10, victim.cpu());
        BETWEEN_LOOK_AND_TAKE.with(|hook| hook.borrow_mut().take());
        assert_eq!(
            ids(&stolen),
            [1],
            "the thief took the {kind} frame it never looked at"
        );
        let mut left = Vec::new();
        victim.poll(|frame| left.push(frame), 10);
        assert_eq!(ids(&left), [2], "the {kind} frame waits for the victim");
    }
}

/// An unordered frame with an explicit routing hash, routing policy, and optional origin.
fn routed(id: u64, hash: u64, policy: RoutingPolicy, origin: Option<CpuInfo>) -> FrameBox {
    let mut frame = unordered(id, hash);
    let header = frame.header_mut();
    header.set_routing_policy(policy);
    header.set_origin(origin);
    frame
}

#[test]
fn cache_local_prefers_origin_cpu_on_smt_pair_and_falls_back_by_hash() {
    let directory = directory();
    let (first, second) = smt_pair(&directory);
    let cpu0 = CpuInfo {
        cpu: first.cpu(),
        core: 0,
        socket: 0,
    };
    let cpu1 = CpuInfo {
        cpu: second.cpu(),
        core: 0,
        socket: 0,
    };
    let other_core = CpuInfo {
        cpu: 4,
        core: 2,
        socket: 0,
    };

    // CacheLocal + origin.cpu == first.cpu with odd routing hash still lands on first.
    first.push(routed(1, 7, RoutingPolicy::CacheLocal, Some(cpu0)));
    // CacheLocal + origin.cpu == second.cpu with even routing hash still lands on second.
    first.push(routed(2, 8, RoutingPolicy::CacheLocal, Some(cpu1)));
    assert_eq!(first.local_cache_count(), 1);
    assert_eq!(second.local_cache_count(), 1);
    assert_eq!(taken_ids(&first), [1]);
    assert_eq!(taken_ids(&second), [2]);

    // CacheLocal without an origin still splits by routing_hash & 1.
    first.push(routed(3, 10, RoutingPolicy::CacheLocal, None));
    first.push(routed(4, 11, RoutingPolicy::CacheLocal, None));
    assert_eq!(taken_ids(&first), [3]);
    assert_eq!(taken_ids(&second), [4]);

    // CacheLocal whose origin is on another core (inactive-core fallback) splits by routing_hash & 1.
    first.push(routed(5, 12, RoutingPolicy::CacheLocal, Some(other_core)));
    first.push(routed(6, 13, RoutingPolicy::CacheLocal, Some(other_core)));
    assert_eq!(taken_ids(&first), [5]);
    assert_eq!(taken_ids(&second), [6]);

    // Looser policies (Anywhere, SocketLocal) keep hash & 1 splitting even when origin.cpu matches.
    first.push(routed(7, 15, RoutingPolicy::Anywhere, Some(cpu0)));
    first.push(routed(8, 16, RoutingPolicy::Anywhere, Some(cpu1)));
    first.push(routed(9, 17, RoutingPolicy::SocketLocal, Some(cpu0)));
    first.push(routed(10, 18, RoutingPolicy::SocketLocal, Some(cpu1)));
    assert_eq!(taken_ids(&first), [8, 10]);
    assert_eq!(taken_ids(&second), [7, 9]);
    assert!(first.is_drained() && second.is_drained());
}

#[test]
fn smt_buddy_can_still_steal_cache_local_frame_from_origin_cpu() {
    let directory = directory();
    let (first, second) = smt_pair(&directory);
    let cpu0 = CpuInfo {
        cpu: first.cpu(),
        core: 0,
        socket: 0,
    };

    // Odd hash + CacheLocal + origin.cpu == first.cpu lands on first.
    first.push(routed(1, 9, RoutingPolicy::CacheLocal, Some(cpu0)));
    assert_eq!(first.local_cache_count(), 1);
    assert_eq!(second.local_cache_count(), 0);

    // SMT buddy on the same physical core can still steal it when first is not consuming it.
    let mut stolen = Vec::new();
    second.work_steal(|frame| stolen.push(frame), 10, first.cpu());
    assert_eq!(ids(&stolen), [1]);
    assert!(first.is_drained());
}

#[test]
fn push_direct_count_and_is_drained_stay_consistent_across_smt_routing_and_consumers() {
    let directory = directory();
    let (first, second) = smt_pair(&directory);
    let cpu0 = CpuInfo {
        cpu: first.cpu(),
        core: 0,
        socket: 0,
    };
    let cpu1 = CpuInfo {
        cpu: second.cpu(),
        core: 0,
        socket: 0,
    };

    assert!(first.is_drained());
    assert!(second.is_drained());
    assert_eq!(first.count.load(Ordering::Acquire), 0);
    assert_eq!(second.count.load(Ordering::Acquire), 0);

    // Even hash routes to `first`; odd hash routes to `second`.
    first.push(unordered(1, 2));
    assert_eq!(first.count.load(Ordering::Acquire), 1);
    assert_eq!(first.local_cache_count(), 1);
    assert!(!first.is_drained());
    assert_eq!(second.count.load(Ordering::Acquire), 0);
    assert!(second.is_drained());

    first.push(unordered(2, 3));
    assert_eq!(first.count.load(Ordering::Acquire), 1);
    assert_eq!(second.count.load(Ordering::Acquire), 1);
    assert_eq!(second.local_cache_count(), 1);
    assert!(!second.is_drained());

    // CacheLocal honors origin.cpu even when the hash parity points to the other sibling.
    first.push(routed(3, 5, RoutingPolicy::CacheLocal, Some(cpu0)));
    assert_eq!(first.count.load(Ordering::Acquire), 2);
    assert_eq!(first.local_cache_count(), 2);
    assert_eq!(second.count.load(Ordering::Acquire), 1);

    first.push(routed(4, 6, RoutingPolicy::CacheLocal, Some(cpu1)));
    assert_eq!(first.count.load(Ordering::Acquire), 2);
    assert_eq!(second.count.load(Ordering::Acquire), 2);
    assert_eq!(second.local_cache_count(), 2);

    // Poll holds each frame's count across consume via Taken, decrementing by 1 after each frame
    // returns so is_drained stays false throughout consumption.
    let mut polled = Vec::new();
    let mut observed_poll_counts = Vec::new();
    let taken = first.poll(
        |frame| {
            let remaining = first.count.load(Ordering::Acquire);
            assert!(!first.is_drained());
            observed_poll_counts.push(remaining);
            polled.push(frame.header().id_hash());
        },
        10,
    );
    assert_eq!(taken, 2);
    polled.sort_unstable();
    assert_eq!(polled, [1, 3]);
    assert_eq!(observed_poll_counts, [2, 1]);
    assert_eq!(first.count.load(Ordering::Acquire), 0);
    assert_eq!(first.local_cache_count(), 0);
    assert!(first.is_drained());

    // Greedy holds its count until Taken drops after consume returns, so is_drained stays false
    // throughout consumption.
    let mut greedy_ids = Vec::new();
    let taken = second.greedy(
        |frame| {
            assert_eq!(second.count.load(Ordering::Acquire), 2);
            assert!(!second.is_drained());
            greedy_ids.push(frame.header().id_hash());
        },
        10,
    );
    assert_eq!(taken, 2);
    greedy_ids.sort_unstable();
    assert_eq!(greedy_ids, [2, 4]);
    assert_eq!(second.count.load(Ordering::Acquire), 0);
    assert_eq!(second.local_cache_count(), 0);
    assert!(second.is_drained());
}

#[test]
fn concurrent_push_and_poll_or_greedy_keep_count_non_negative_without_losing_frames() {
    use std::collections::HashSet;
    use std::time::Instant;

    const FRAMES_PER_PHASE: u64 = 10_000;
    const HANG_GUARD: Duration = Duration::from_secs(15);

    let directory = directory();
    let (first, second) = smt_pair(&directory);
    let cpu0 = CpuInfo {
        cpu: first.cpu(),
        core: 0,
        socket: 0,
    };
    let cpu1 = CpuInfo {
        cpu: second.cpu(),
        core: 0,
        socket: 0,
    };

    for first_uses_poll in [true, false] {
        let deadline = Instant::now() + HANG_GUARD;
        let stop = AtomicBool::new(false);
        struct StopOnPanic<'a>(&'a AtomicBool);
        impl Drop for StopOnPanic<'_> {
            fn drop(&mut self) {
                if thread::panicking() {
                    self.0.store(true, Ordering::Release);
                }
            }
        }

        let producer_done = AtomicBool::new(false);
        let (first_ready_tx, first_ready_rx) = mpsc::channel();
        let (second_ready_tx, second_ready_rx) = mpsc::channel();
        let (start_first_tx, start_first_rx) = mpsc::channel();
        let (start_second_tx, start_second_rx) = mpsc::channel();

        let first_ref = &first;
        let second_ref = &second;
        let producer_done_ref = &producer_done;
        let stop_ref = &stop;

        let (first_ids, second_ids) = thread::scope(|scope| {
            let first_consumer = scope.spawn(move || {
                let _stop_guard = StopOnPanic(stop_ref);
                let mut seen = HashSet::new();
                first_ready_tx.send(()).unwrap();
                start_first_rx.recv_timeout(HANG_GUARD).unwrap();
                loop {
                    let count = first_ref.count.load(Ordering::Acquire);
                    assert!(
                        count >= 0,
                        "first cache count dipped below zero: {count} (first_uses_poll={first_uses_poll})"
                    );
                    let mut record = |frame: FrameBox| {
                        let c = first_ref.count.load(Ordering::Acquire);
                        assert!(
                            c >= 0,
                            "first cache count dipped below zero during consume: {c} (first_uses_poll={first_uses_poll})"
                        );
                        assert!(
                            seen.insert(frame.header().id_hash()),
                            "duplicate frame on first cache"
                        );
                    };
                    let taken = if first_uses_poll {
                        first_ref.poll(&mut record, 4)
                    } else {
                        first_ref.greedy(&mut record, 4)
                    };
                    if taken == 0 {
                        if producer_done_ref.load(Ordering::Acquire) && first_ref.is_drained() {
                            break;
                        }
                        if stop_ref.load(Ordering::Acquire) {
                            break;
                        }
                        assert!(
                            Instant::now() < deadline,
                            "timed out draining first cache (seen={})",
                            seen.len()
                        );
                        thread::yield_now();
                    }
                }
                seen
            });

            let second_consumer = scope.spawn(move || {
                let _stop_guard = StopOnPanic(stop_ref);
                let mut seen = HashSet::new();
                second_ready_tx.send(()).unwrap();
                start_second_rx.recv_timeout(HANG_GUARD).unwrap();
                loop {
                    let count = second_ref.count.load(Ordering::Acquire);
                    assert!(
                        count >= 0,
                        "second cache count dipped below zero: {count} (first_uses_poll={first_uses_poll})"
                    );
                    let mut record = |frame: FrameBox| {
                        let c = second_ref.count.load(Ordering::Acquire);
                        assert!(
                            c >= 0,
                            "second cache count dipped below zero during consume: {c} (first_uses_poll={first_uses_poll})"
                        );
                        assert!(
                            seen.insert(frame.header().id_hash()),
                            "duplicate frame on second cache"
                        );
                    };
                    let taken = if first_uses_poll {
                        second_ref.greedy(&mut record, 4)
                    } else {
                        second_ref.poll(&mut record, 4)
                    };
                    if taken == 0 {
                        if producer_done_ref.load(Ordering::Acquire) && second_ref.is_drained() {
                            break;
                        }
                        if stop_ref.load(Ordering::Acquire) {
                            break;
                        }
                        assert!(
                            Instant::now() < deadline,
                            "timed out draining second cache (seen={})",
                            seen.len()
                        );
                        thread::yield_now();
                    }
                }
                seen
            });

            let _stop_guard = StopOnPanic(&stop);
            first_ready_rx.recv_timeout(HANG_GUARD).unwrap();
            second_ready_rx.recv_timeout(HANG_GUARD).unwrap();
            start_first_tx.send(()).unwrap();
            start_second_tx.send(()).unwrap();

            for id in 0..FRAMES_PER_PHASE {
                if stop.load(Ordering::Acquire) {
                    break;
                }
                let even_hash = (id + 1).wrapping_mul(2);
                let odd_hash = even_hash | 1;
                let frame = match id & 3 {
                    0 => unordered(id, even_hash),
                    1 => unordered(id, odd_hash),
                    2 => routed(id, odd_hash, RoutingPolicy::CacheLocal, Some(cpu0)),
                    _ => routed(id, even_hash, RoutingPolicy::CacheLocal, Some(cpu1)),
                };
                first.push(frame);
                assert!(
                    first.count.load(Ordering::Acquire) >= 0,
                    "first cache count negative after push"
                );
                assert!(
                    second.count.load(Ordering::Acquire) >= 0,
                    "second cache count negative after push"
                );
            }
            producer_done.store(true, Ordering::Release);

            (
                first_consumer.join().unwrap(),
                second_consumer.join().unwrap(),
            )
        });

        assert_eq!(
            first_ids.len() + second_ids.len(),
            FRAMES_PER_PHASE as usize
        );
        let mut combined = first_ids;
        for id in second_ids {
            assert!(combined.insert(id), "frame {id} delivered to both siblings");
        }
        let expected: HashSet<u64> = (0..FRAMES_PER_PHASE).collect();
        assert_eq!(combined, expected);
        assert_eq!(first.count.load(Ordering::Acquire), 0);
        assert_eq!(second.count.load(Ordering::Acquire), 0);
        assert_eq!(first.local_cache_count(), 0);
        assert_eq!(second.local_cache_count(), 0);
        assert!(first.is_drained());
        assert!(second.is_drained());
    }
}

#[test]
fn work_steal_polled_keeps_victim_undrained_while_consume_runs() {
    const HANG_GUARD: Duration = Duration::from_secs(15);

    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(1, 5));

    let (entered_tx, entered_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel::<()>();

    struct ReleaseOnDrop(Option<mpsc::Sender<()>>);
    impl Drop for ReleaseOnDrop {
        fn drop(&mut self) {
            if let Some(tx) = self.0.take() {
                let _ = tx.send(());
            }
        }
    }

    let victim_cpu = victim.cpu();
    let taken = thread::scope(|scope| {
        let mut release = ReleaseOnDrop(Some(release_tx));
        let stealer = scope.spawn(move || {
            thief.work_steal_polled(
                |frame| {
                    let _ = entered_tx.send(frame.header().id_hash());
                    release_rx
                        .recv_timeout(HANG_GUARD)
                        .expect("test did not release stolen frame");
                },
                10,
                victim_cpu,
            )
        });

        let stolen_id = entered_rx
            .recv_timeout(HANG_GUARD)
            .expect("polled thief did not steal frame");
        assert_eq!(stolen_id, 1);
        assert_eq!(victim.local_cache_count(), 1);
        assert!(
            !victim.is_drained(),
            "victim must stay undrained while polled thief runs stolen frame"
        );
        // Polled steal still frees the victim's partition while consume runs.
        assert!(victim.partitions[0].try_claim().is_some());

        release.0.take().unwrap().send(()).unwrap();
        stealer.join().unwrap()
    });

    assert_eq!(taken, 1);
    assert_eq!(victim.local_cache_count(), 0);
    assert!(victim.is_drained());
}

#[test]
fn poll_and_work_steal_polled_decrement_count_when_consume_panics() {
    let cache = cache(1);
    for id in 0..3 {
        cache.push(ordered(id));
    }
    let failed = panic::catch_unwind(AssertUnwindSafe(|| {
        cache.poll(
            |frame| {
                if frame.header().id_hash() == 1 {
                    panic!("poll consumer failed");
                }
            },
            3,
        )
    }));
    assert!(failed.is_err());
    assert_eq!(cache.local_cache_count(), 1);
    assert!(!cache.is_drained());

    let mut remaining = Vec::new();
    assert_eq!(cache.poll(|frame| remaining.push(frame), 3), 1);
    assert_eq!(ids(&remaining), [2]);
    assert_eq!(cache.local_cache_count(), 0);
    assert!(cache.is_drained());

    // A panic on the final frame still decrements count to zero.
    cache.push(ordered(10));
    let failed = panic::catch_unwind(AssertUnwindSafe(|| {
        cache.poll(|_| panic!("final poll consumer failed"), 1)
    }));
    assert!(failed.is_err());
    assert_eq!(cache.local_cache_count(), 0);
    assert!(cache.is_drained());

    // A panic inside work_steal_polled still decrements the victim's count to zero.
    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(20, 5));
    let failed = panic::catch_unwind(AssertUnwindSafe(|| {
        thief.work_steal_polled(|_| panic!("polled steal consumer failed"), 10, victim.cpu())
    }));
    assert!(failed.is_err());
    assert_eq!(victim.local_cache_count(), 0);
    assert!(victim.is_drained());

    victim.push(unordered(21, 5));
    let mut stolen = Vec::new();
    assert_eq!(
        thief.work_steal_polled(|frame| stolen.push(frame), 10, victim.cpu()),
        1
    );
    assert_eq!(ids(&stolen), [21]);
    assert!(victim.is_drained());
}

#[test]
fn reset_for_next_trial_while_polled_steal_is_in_flight_preserves_count_for_next_trial() {
    const HANG_GUARD: Duration = Duration::from_secs(15);

    let directory = directory();
    let thief = cache_on(&directory, &config(1), 0);
    let victim = cache_on(&directory, &config(1), 1);
    victim.push(unordered(1, 5));
    victim.push(unordered(2, 5));

    let (entered_tx, entered_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel::<()>();

    struct ReleaseOnDrop(Option<mpsc::Sender<()>>);
    impl Drop for ReleaseOnDrop {
        fn drop(&mut self) {
            if let Some(tx) = self.0.take() {
                let _ = tx.send(());
            }
        }
    }

    let victim_cpu = victim.cpu();
    let taken = thread::scope(|scope| {
        let mut release = ReleaseOnDrop(Some(release_tx));
        let stealer = scope.spawn(move || {
            thief.work_steal_polled(
                |frame| {
                    let _ = entered_tx.send(frame.header().id_hash());
                    release_rx
                        .recv_timeout(HANG_GUARD)
                        .expect("test did not release stolen frame");
                },
                1,
                victim_cpu,
            )
        });

        let stolen_id = entered_rx
            .recv_timeout(HANG_GUARD)
            .expect("polled thief did not steal frame");
        assert_eq!(stolen_id, 1);

        // Reset drops only the single remaining queued frame and preserves the thief's in-flight
        // count.
        assert_eq!(victim.reset_for_next_trial(), 1);
        assert_eq!(victim.count.load(Ordering::Acquire), 1);
        assert_eq!(victim.local_cache_count(), 1);
        assert!(!victim.is_drained());

        release.0.take().unwrap().send(()).unwrap();
        stealer.join().unwrap()
    });

    assert_eq!(taken, 1);
    assert_eq!(victim.count.load(Ordering::Acquire), 0);
    assert_eq!(victim.local_cache_count(), 0);
    assert!(victim.is_drained());

    // Next trial's first pushed frame is counted and polled rather than stranded.
    victim.push(unordered(3, 5));
    assert_eq!(victim.count.load(Ordering::Acquire), 1);
    assert_eq!(victim.local_cache_count(), 1);
    assert!(!victim.is_drained());
    let mut next = Vec::new();
    assert_eq!(victim.poll(|frame| next.push(frame), 10), 1);
    assert_eq!(ids(&next), [3]);
    assert_eq!(victim.count.load(Ordering::Acquire), 0);
    assert!(victim.is_drained());
}
