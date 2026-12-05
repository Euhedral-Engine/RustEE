use super::*;
use std::time::Duration;

#[test]
fn defaults() {
    let config = FragmentConfig::default();
    assert_eq!(config.cache_config(), &CacheConfig::default());
    assert_eq!(config.max_batch_size().get(), 4096);
    assert!(config.smt_enabled());
    assert_eq!(
        config.idle_policy().idle_park(),
        IdlePolicy::DEFAULT_IDLE_PARK
    );
    assert_eq!(config.metric_prefix(), "euhedral");
    assert!(config.registry().is_none());
}

#[test]
fn with_metrics_sets_the_fragment_and_its_cache() {
    let registry = MetricsRegistry::new();
    let config = FragmentConfig::default().with_metrics("app.", registry.clone());
    assert_eq!(config.metric_prefix(), "app.");
    assert_eq!(config.cache_config().metric_prefix(), "app.");
    assert!(Arc::ptr_eq(config.registry().unwrap(), &registry));
    assert!(Arc::ptr_eq(
        config.cache_config().registry().unwrap(),
        &registry
    ));

    let fragment_only = FragmentConfig::default().with_registry(registry);
    assert!(fragment_only.registry().is_some());
    assert!(fragment_only.cache_config().registry().is_none());
    assert!(fragment_only.with_registry(None).registry().is_none());
}

#[test]
fn workers_poll_at_a_max_batch_of_two_or_less() {
    let with =
        |batch| FragmentConfig::default().with_max_batch_size(NonZeroU64::new(batch).unwrap());
    assert!(!FragmentConfig::default().polls());
    assert!(with(1).polls());
    assert!(with(2).polls());
    assert!(!with(3).polls());
}

#[test]
fn builders_set_their_field() {
    let cache = CacheConfig::default().with_work_steal(false);
    let idle = IdlePolicy::fixed(Duration::from_micros(1), Duration::from_micros(2)).unwrap();
    let config = FragmentConfig::default()
        .with_cache_config(cache.clone())
        .with_max_batch_size(NonZeroU64::new(64).unwrap())
        .with_smt_enabled(false)
        .with_idle_policy(idle);
    assert_eq!(config.cache_config(), &cache);
    assert_eq!(config.max_batch_size().get(), 64);
    assert!(!config.smt_enabled());
    assert_eq!(config.idle_policy().idle_park(), Duration::from_micros(1));
}
