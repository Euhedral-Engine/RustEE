use super::*;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

#[test]
fn a_cold_borrow_survives_an_interrupted_cache_update() {
    let cache = ColdCache::new();
    let prior = cache.keep::<String>(1, Value::erase(Arc::new(String::from("retained"))));
    let unwind = catch_unwind(AssertUnwindSafe(|| {
        let _guard = cache.take();
        panic!("interrupt the cold cache update");
    }));
    assert!(unwind.is_err());
    let restored = cache.get::<String>(1).flatten();
    assert_eq!(restored.map(String::as_str), Some("retained"));
    assert_eq!(prior.map(String::as_str), Some("retained"));
}
