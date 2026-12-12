//! Public-API test for `LatticeSource::on_complete` on a stream's source.

use euhedral_core::generics::LatticeSource;
use euhedral_net::{StreamSourceHandle, StreamToken};
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

fn counting(count: &Arc<AtomicUsize>) -> Box<dyn FnOnce() + Send> {
    let count = count.clone();
    Box::new(move || {
        count.fetch_add(1, Ordering::SeqCst);
    })
}

#[test]
fn stream_source_fires_on_complete_once_and_at_once_when_registered_late() {
    let source = StreamSourceHandle::new(
        StreamToken::new(1, 1),
        NonZeroUsize::new(4).unwrap(),
        None,
        None,
    );
    let fired = Arc::new(AtomicUsize::new(0));
    assert!(source.on_complete(counting(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 0, "not before the completion");
    source.complete();
    source.complete();
    assert_eq!(fired.load(Ordering::SeqCst), 1, "once");
    assert!(source.on_complete(counting(&fired)).is_ok());
    assert_eq!(fired.load(Ordering::SeqCst), 2, "registered after: at once");
}
