use super::super::StopBarrier;
use euhedral_core::generics::LatticeSource;
use euhedral_data_structures::queues::MpscQueue;
use euhedral_io::{AsyncIo, AsyncIoOptions};

use crate::station::timeout_tests::Capture;

use super::*;

#[test]
fn an_attached_source_retires_after_ordinary_stop_and_last_handle_drop() {
    let driver = ServerDriver::new(AsyncIo::unattached(AsyncIoOptions::default()).unwrap());
    let barrier = StopBarrier::with_driver(0, true);
    driver.add(barrier.clone());
    let source = Arc::new(AttachedDriver {
        driver: driver.clone(),
        barrier: barrier.clone(),
        downstream: DownstreamSlot::new(),
        state: AtomicU8::new(ATTACHED),
    });
    let (_, producer, _) = MpscQueue::with_pool_and_handles(16, 2);
    source
        .clone()
        .add_downstream(Arc::new(Capture { producer }));
    assert!(barrier.begin_stop());
    barrier.intake_done();
    barrier.component_done();
    source.request(1);
    assert!(!source.is_complete());

    barrier.mark_handle_dropped();
    source.request(1);
    assert!(source.is_complete());
    assert!(driver.io.is_complete());
}
