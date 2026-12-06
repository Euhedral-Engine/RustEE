use super::*;
use std::collections::hash_map::DefaultHasher;

fn cpus(ids: &[usize]) -> CpuSet {
    ids.iter().copied().collect()
}

fn hash(config: &CloneConfig) -> u64 {
    let mut hasher = DefaultHasher::new();
    config.hash(&mut hasher);
    hasher.finish()
}

#[test]
fn new_builds_a_registry_for_the_effective_cpus() {
    let config = CloneConfig::new("shard", 3, cpus(&[6, 7]));
    assert_eq!(config.shard_name(), "shard");
    assert_eq!(config.core_id(), 3);
    assert_eq!(config.effective_cpus(), &cpus(&[6, 7]));
    assert_eq!(config.cpus(), [6, 7]);
    assert_eq!(config.liveness_registry().cpus(), &cpus(&[6, 7]));
}

#[test]
fn a_shared_registry_must_match_the_effective_cpus() {
    let registry = Arc::new(CloneLivenessRegistry::new(&cpus(&[0, 1])));
    let config = CloneConfig::with_registry("shard", 0, cpus(&[0, 1]), registry.clone()).unwrap();
    assert!(Arc::ptr_eq(config.liveness_registry(), &registry));

    let mismatch = CloneConfig::with_registry("shard", 0, cpus(&[0]), registry).unwrap_err();
    assert_eq!(mismatch.effective_cpus, cpus(&[0]));
    assert_eq!(mismatch.registry_cpus, cpus(&[0, 1]));
    assert!(mismatch.to_string().contains("liveness registry"));
}

#[test]
fn equality_ignores_the_registry() {
    let first = CloneConfig::new("shard", 1, cpus(&[2, 3]));
    let second = CloneConfig::new("shard", 1, cpus(&[2, 3]));
    assert!(!Arc::ptr_eq(
        first.liveness_registry(),
        second.liveness_registry()
    ));
    assert_eq!(first, second);
    assert_eq!(hash(&first), hash(&second));
}

#[test]
fn equality_covers_shard_core_and_cpus() {
    let base = CloneConfig::new("shard", 1, cpus(&[2, 3]));
    assert_ne!(base, CloneConfig::new("other", 1, cpus(&[2, 3])));
    assert_ne!(base, CloneConfig::new("shard", 2, cpus(&[2, 3])));
    assert_ne!(base, CloneConfig::new("shard", 1, cpus(&[2])));
}

#[test]
fn a_config_can_carry_a_cache_directory_without_changing_identity() {
    use crate::flow_control::UpstreamRegistry;
    use euhedral_hardware_utils::topology::Topology;

    let plain = CloneConfig::new("shard", 1, cpus(&[2, 3]));
    assert!(plain.cache_directory().is_none());
    let directory = CacheDirectory::new(UpstreamRegistry::new(), Topology::system().clone());
    let placed = plain.clone().with_cache_directory(directory.clone());
    assert!(Arc::ptr_eq(placed.cache_directory().unwrap(), &directory));
    assert_eq!(placed, plain);
    assert_eq!(hash(&placed), hash(&plain));
}

#[test]
fn an_empty_cpu_set_is_allowed() {
    let config = CloneConfig::new("", 0, CpuSet::new());
    assert!(config.cpus().is_empty());
    assert!(config.liveness_registry().workers().is_empty());
}
