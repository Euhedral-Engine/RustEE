use super::*;
use crate::frames::testing::{Recording, run};
use crate::impls::{FrameFactory, FrameManager};
use std::collections::{LinkedList, VecDeque};
use std::sync::Mutex;

type Batch = Vec<FrameBox>;

fn log() -> Arc<Mutex<Vec<u64>>> {
    Arc::new(Mutex::new(Vec::new()))
}

#[test]
fn runs_a_vec_deque_and_a_linked_list_in_order() {
    let log = log();
    let deque: VecDeque<FrameBox> = (1..=2)
        .map(|id| Recording::new(id, &log).into_box())
        .collect();
    CollectionFrame::new(9, deque, None).execute().unwrap();
    let list: LinkedList<FrameBox> = (3..=4)
        .map(|id| Recording::new(id, &log).into_box())
        .collect();
    CollectionFrame::new(9, list, None).execute().unwrap();
    assert_eq!(*log.lock().unwrap(), [1, 2, 3, 4]);
}

#[test]
fn skips_dead_members_and_stops_at_the_first_error() {
    let log = log();
    let mut dead = Recording::new(2, &log);
    *dead.header_mut() = FrameHeader::with_kill_switch(2, Some(Arc::new(AtomicBool::new(true))));
    let batch: Batch = vec![
        Recording::new(1, &log).into_box(),
        dead.into_box(),
        Recording::failing(3, &log, || FrameError::failed("member failed")).into_box(),
        Recording::new(4, &log).into_box(),
    ];
    let mut frame = CollectionFrame::new(9, batch, None);
    assert!(!frame.execute().unwrap_err().is_cancelled());
    assert_eq!(*log.lock().unwrap(), [1, 3]);
}

#[test]
fn the_collection_can_be_refilled_in_place_or_replaced() {
    let log = log();
    let mut frame = CollectionFrame::new(9, Batch::new(), None);
    frame.execute().unwrap();
    frame.frames_mut().push(Recording::new(1, &log).into_box());
    frame.execute().unwrap();
    let old = frame.replace(vec![Recording::new(2, &log).into_box()]);
    assert_eq!(old.len(), 1);
    assert_eq!(frame.frames().len(), 1);
    frame.execute().unwrap();
    assert_eq!(*log.lock().unwrap(), [1, 2]);
}

#[test]
fn a_pooled_batch_returns_to_a_pool_of_its_own_type() {
    let log = log();
    let mut manager = FrameManager::<Batch, CollectionFrame<Batch>>::new();
    let recycler = manager.recycler();
    manager
        .set_factory(FrameFactory::new(
            move |id, batch| {
                CollectionFrame::with_recycler(id, batch, Some(recycler.clone()), None)
            },
            |batch, frame: &mut TypedFrame<CollectionFrame<Batch>>| {
                frame.replace(batch);
            },
        ))
        .unwrap();

    let frame = manager.get_or_create(vec![Recording::new(1, &log).into_box()]);
    run(frame.into_box());
    let reused = manager.get_or_create(vec![Recording::new(2, &log).into_box()]);
    assert_eq!(manager.total_recycled(), 1);
    run(reused.into_box());
    assert_eq!(*log.lock().unwrap(), [1, 2]);
    assert_eq!(manager.recycle_queue_size(), 1);
}
