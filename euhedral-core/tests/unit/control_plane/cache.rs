//! What a cache drops when it is cleared after its close.

use super::*;
use crate::flow_control::UpstreamRegistry;
use crate::flow_control::testing::frame;

fn cache() -> Arc<ControlPlaneCache> {
    let directory = CacheDirectory::new(UpstreamRegistry::new(), Topology::system().clone());
    let clone = CloneConfig::new("shard", 0, CpuSet::range(0, 1));
    ControlPlaneCache::new(&CacheConfig::default(), &clone, 0, false, &directory)
}

/// A frame whose count increment has not landed yet is queued but not counted.
#[test]
fn a_clear_after_the_close_drops_frames_the_count_does_not_show() {
    let cache = cache();
    assert!(cache.offer(frame(1)).is_some());
    assert!(cache.offer(frame(2)).is_some());
    assert_eq!(cache.local_cache_count(), 0);
    cache.close();
    assert_eq!(cache.reset_for_next_trial(), 2);
    assert_eq!(cache.reset_for_next_trial(), 0);
}
