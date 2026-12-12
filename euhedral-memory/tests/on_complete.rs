//! Public-API tests for `LatticeSource::on_complete` on the memory crate's sources.

use euhedral_core::generics::LatticeSource;
use euhedral_memory::{Bounds, DeferredCalls, LocationKind, LocationSpec, Planner};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

fn counting(count: &Arc<AtomicUsize>) -> Box<dyn FnOnce() + Send> {
    let count = count.clone();
    Box::new(move || {
        count.fetch_add(1, Ordering::SeqCst);
    })
}

/// Completes `source` twice and registers late: fires once at the first completion, once more at the late
/// registration, never otherwise.
fn assert_fires_once_per_registration(source: &dyn LatticeSource) {
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 0, "not before the completion");
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1);
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "never twice");
    assert!(source.on_complete(counting(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 2, "registered after: at once");
}

#[test]
fn deferred_calls_fires_on_complete() {
    let calls = DeferredCalls::new(Bounds::default());
    assert_fires_once_per_registration(&*calls);
}

#[test]
fn give_backs_fires_on_complete() {
    let planner = Planner::new([LocationSpec {
        kind: LocationKind::HostPinned,
        capacity: 1 << 30,
        reserve: 0,
    }]);
    assert_fires_once_per_registration(&*planner.give_backs());
}
