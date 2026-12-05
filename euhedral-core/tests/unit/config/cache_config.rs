use super::*;

#[test]
fn defaults() {
    let config = CacheConfig::default();
    assert_eq!(config.memory_budget(), 0.7);
    assert_eq!(config.partitions().get(), 8);
    assert_eq!(config.max_pooled_chunks(), 0);
    assert_eq!(config.ring_walk_reset_threshold(), 4);
    assert!(config.work_steal());
    assert_eq!(config.metric_prefix(), "euhedral");
    assert!(config.registry().is_none());
}

#[test]
fn metrics_take_a_prefix_and_a_registry() {
    let registry = MetricsRegistry::new();
    let config = CacheConfig::default()
        .with_metric_prefix("app")
        .with_registry(registry.clone());
    assert_eq!(config.metric_prefix(), "app");
    assert!(Arc::ptr_eq(config.registry().unwrap(), &registry));
    assert_ne!(config, CacheConfig::default().with_metric_prefix("app"));
    assert_ne!(
        config,
        CacheConfig::default()
            .with_metric_prefix("app")
            .with_registry(MetricsRegistry::new())
    );
    assert_eq!(config.clone(), config);
    assert_eq!(config.with_metric_prefix(" ").metric_prefix(), "euhedral");
    assert!(
        CacheConfig::default()
            .with_registry(None)
            .registry()
            .is_none()
    );
}

#[test]
fn the_memory_budget_must_be_in_the_unit_interval() {
    for budget in [0.0, -0.5, 1.5, f64::NAN, f64::INFINITY] {
        assert!(CacheConfig::default().with_memory_budget(budget).is_err());
    }
    let config = CacheConfig::default().with_memory_budget(1.0).unwrap();
    assert_eq!(config.memory_budget(), 1.0);
    assert_eq!(
        InvalidMemoryBudget(2.0).to_string(),
        "the memory budget must be in (0, 1]; got 2"
    );
}

#[test]
fn builders_set_their_field() {
    let config = CacheConfig::default()
        .with_partitions(NonZeroUsize::new(3).unwrap())
        .with_max_pooled_chunks(5)
        .with_ring_walk_reset_threshold(9)
        .with_work_steal(false);
    assert_eq!(config.partitions().get(), 3);
    assert_eq!(config.max_pooled_chunks(), 5);
    assert_eq!(config.ring_walk_reset_threshold(), 9);
    assert!(!config.work_steal());
}
