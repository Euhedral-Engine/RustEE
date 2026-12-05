use super::*;
use crate::config::CloneConfig;

struct Unit;

impl CloneableObject for Unit {
    fn clone_object(&self, _config: &CloneConfig) -> Arc<dyn CloneableObject> {
        Arc::new(Unit)
    }
}

#[test]
fn defaults_name_the_lattice_and_allow_every_host_cpu() {
    let config = LatticeConfig::new(Arc::new(Unit));
    assert_eq!(config.name, "EuhedralLattice");
    assert_eq!(config.shard_name, "EuhedralShard");
    assert_eq!(&config.allowed_cpus, Topology::system().cpu_set());
    assert_eq!(config.shutdown_timeout, Duration::from_secs(60));
    assert_eq!(config.startup_timeout, Duration::from_secs(60));
    assert!(config.cloneable.metrics_registry().is_none());
}

#[test]
fn with_metrics_gives_the_default_object_a_registry() {
    let registry = MetricsRegistry::new();
    let config = LatticeConfig::with_metrics("app", registry.clone());
    assert!(Arc::ptr_eq(
        &config.cloneable.metrics_registry().unwrap(),
        &registry
    ));
    assert!(
        LatticeConfig::default()
            .cloneable
            .metrics_registry()
            .is_none()
    );
}
