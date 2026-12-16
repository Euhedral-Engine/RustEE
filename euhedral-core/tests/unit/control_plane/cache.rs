//! What a cache drops when it is cleared after its close.

use super::*;
use crate::flow_control::UpstreamRegistry;
use crate::flow_control::testing::frame;

fn cache() -> Arc<ControlPlaneCache> {
    let directory = CacheDirectory::new(UpstreamRegistry::new(), Topology::system().clone());
    let clone = CloneConfig::new("shard", 0, CpuSet::range(0, 1));
    ControlPlaneCache::new(&CacheConfig::default(), &clone, 0, false, &directory)
}

/// `drop_queued` walks every partition even when `count` reads zero.
#[test]
fn a_drain_of_a_closed_cache_drops_frames_the_count_does_not_show() {
    let cache = cache();
    assert!(cache.producer.offer_to(0, frame(1)).is_ok());
    assert!(cache.producer.offer_to(0, frame(2)).is_ok());
    assert_eq!(cache.local_cache_count(), 0);
    cache.close();
    assert_eq!(cache.drop_queued(), 2);
    assert_eq!(cache.drop_queued(), 0);
}

/// `offer` counts queued frames immediately so `is_drained` reflects them before consumption or
/// close, and `drop_queued` returns the count to zero.
#[test]
fn offer_counts_frames_before_close_and_drop_queued_resets_count() {
    let cache = cache();
    cache.offer(frame(1));
    cache.offer(frame(2));
    assert_eq!(cache.count.load(Ordering::Acquire), 2);
    assert_eq!(cache.local_cache_count(), 2);
    assert!(!cache.is_drained());
    cache.close();
    assert_eq!(cache.drop_queued(), 2);
    assert_eq!(cache.count.load(Ordering::Acquire), 0);
    assert_eq!(cache.local_cache_count(), 0);
    assert!(cache.is_drained());
}
