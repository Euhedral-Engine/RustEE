use super::*;
use crate::frames::OnceFrame;
use crate::frames::testing::{InnerCounts, Recording, TrackedInner, run};
use crate::impls::DefaultExecutor;
use crate::impls::{FrameFactory, FrameManager};
use std::collections::{LinkedList, VecDeque};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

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
    DefaultExecutor::execute_typed(&mut CollectionFrame::new(9, deque, None)).unwrap();
    let list: LinkedList<FrameBox> = (3..=4)
        .map(|id| Recording::new(id, &log).into_box())
        .collect();
    DefaultExecutor::execute_typed(&mut CollectionFrame::new(9, list, None)).unwrap();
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
    assert!(
        !DefaultExecutor::execute_typed(&mut frame)
            .unwrap_err()
            .is_cancelled()
    );
    assert_eq!(*log.lock().unwrap(), [1, 3]);
}

#[test]
fn the_collection_can_be_refilled_in_place_or_replaced() {
    let log = log();
    let mut frame = CollectionFrame::new(9, Batch::new(), None);
    DefaultExecutor::execute_typed(&mut frame).unwrap();
    frame.frames_mut().push(Recording::new(1, &log).into_box());
    DefaultExecutor::execute_typed(&mut frame).unwrap();
    let old = frame.replace(vec![Recording::new(2, &log).into_box()]);
    assert_eq!(old.len(), 1);
    assert_eq!(frame.frames().len(), 1);
    DefaultExecutor::execute_typed(&mut frame).unwrap();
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

#[test]
fn recycled_batch_retains_skipped_killed_and_unrun_inner_frames_without_finalizing_until_replace() {
    let counts = Arc::new(InnerCounts::default());
    let once_calls = Arc::new(AtomicUsize::new(0));
    let once_calls_cb = Arc::clone(&once_calls);
    let dead_once_header = FrameHeader::with_kill_switch(2, Some(Arc::new(AtomicBool::new(true))));
    let dead_once = OnceFrame::with_header(dead_once_header, move |_ran| {
        once_calls_cb.fetch_add(1, Ordering::Relaxed);
    });

    let mut manager = FrameManager::<Batch, CollectionFrame<Batch>>::new();
    let batch = CollectionFrame::with_recycler(
        9,
        vec![
            TrackedInner::new(1, &counts).into_box(),
            dead_once.into_box(),
            TrackedInner::failing(3, &counts, || FrameError::failed("boom")).into_box(),
            TrackedInner::new(4, &counts).into_box(),
        ],
        Some(manager.recycler()),
        None,
    );

    run(batch.into_box());
    assert_eq!(manager.recycle_queue_size(), 1);
    assert_eq!(
        counts.snapshot(),
        (2, 0, 0, 0, 0),
        "only live members before and including the error execute; none are finalized or dropped while pooled"
    );
    assert_eq!(
        once_calls.load(Ordering::Relaxed),
        0,
        "killed OnceFrame inside CollectionFrame is never finalized"
    );

    let mut reused = manager.get().expect("batch was recycled");
    assert_eq!(reused.frames().len(), 4);
    let old = reused.replace(Vec::new());
    let ids: Vec<u64> = old.iter().map(|f| f.header().id_hash()).collect();
    assert_eq!(ids, [1, 2, 3, 4]);
    assert_eq!(
        counts.snapshot(),
        (2, 0, 0, 0, 0),
        "replace hands back retained inner frames unfinalized and undropped"
    );

    drop(old);
    assert_eq!(counts.snapshot(), (2, 0, 0, 0, 3));
    assert_eq!(once_calls.load(Ordering::Relaxed), 0);
}

#[test]
fn dropping_recycler_drops_retained_inner_frames_plainly() {
    let counts = Arc::new(InnerCounts::default());
    let once_calls = Arc::new(AtomicUsize::new(0));
    let once_calls_cb = Arc::clone(&once_calls);
    let dead_once_header = FrameHeader::with_kill_switch(2, Some(Arc::new(AtomicBool::new(true))));
    let dead_once = OnceFrame::with_header(dead_once_header, move |_ran| {
        once_calls_cb.fetch_add(1, Ordering::Relaxed);
    });

    let manager = FrameManager::<Batch, CollectionFrame<Batch>>::new();
    let batch = CollectionFrame::with_recycler(
        9,
        vec![
            TrackedInner::new(1, &counts).into_box(),
            dead_once.into_box(),
            TrackedInner::failing(3, &counts, || FrameError::failed("boom")).into_box(),
            TrackedInner::new(4, &counts).into_box(),
        ],
        Some(manager.recycler()),
        None,
    );

    run(batch.into_box());
    assert_eq!(counts.snapshot(), (2, 0, 0, 0, 0));

    drop(manager);
    assert_eq!(
        counts.snapshot(),
        (2, 0, 0, 0, 3),
        "dropping the recycler drops all retained inner frames plainly without finalizers"
    );
    assert_eq!(once_calls.load(Ordering::Relaxed), 0);
}
