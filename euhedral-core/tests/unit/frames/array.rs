use super::*;
use crate::frames::testing::{Recording, run};
use crate::impls::FrameManager;
use std::sync::Mutex;
use std::sync::atomic::Ordering;

fn log() -> Arc<Mutex<Vec<u64>>> {
    Arc::new(Mutex::new(Vec::new()))
}

#[test]
fn executes_every_member_in_order() {
    let log = log();
    let members: Vec<FrameBox> = (1..=3)
        .map(|id| Recording::new(id, &log).into_box())
        .collect();
    let mut batch = ArrayFrame::new(9, members, None);
    assert_eq!(batch.frames().len(), 3);
    batch.execute().unwrap();
    assert_eq!(*log.lock().unwrap(), [1, 2, 3]);
}

#[test]
fn skips_members_that_are_not_alive() {
    let log = log();
    let dead = Arc::new(AtomicBool::new(true));
    let mut skipped = Recording::new(2, &log);
    *skipped.header_mut() = FrameHeader::with_kill_switch(2, Some(dead));
    let mut batch = ArrayFrame::new(
        9,
        vec![
            Recording::new(1, &log).into_box(),
            skipped.into_box(),
            Recording::new(3, &log).into_box(),
        ],
        None,
    );
    batch.execute().unwrap();
    assert_eq!(*log.lock().unwrap(), [1, 3]);
}

#[test]
fn the_first_member_error_ends_the_batch() {
    let log = log();
    let mut batch = ArrayFrame::new(
        9,
        vec![
            Recording::new(1, &log).into_box(),
            Recording::failing(2, &log, || FrameError::failed("member failed")).into_box(),
            Recording::new(3, &log).into_box(),
        ],
        None,
    );
    let error = batch.execute().unwrap_err();
    assert_eq!(error.to_string(), "frame failed: member failed");
    assert_eq!(*log.lock().unwrap(), [1, 2]);
}

#[test]
fn a_member_cancellation_cancels_the_batch() {
    let log = log();
    let mut batch = ArrayFrame::new(
        9,
        vec![
            Recording::failing(1, &log, || FrameError::Cancelled).into_box(),
            Recording::new(2, &log).into_box(),
        ],
        None,
    );
    assert!(batch.execute().unwrap_err().is_cancelled());
    assert_eq!(*log.lock().unwrap(), [1]);
}

#[test]
fn an_empty_batch_succeeds() {
    assert!(ArrayFrame::new(9, Vec::new(), None).execute().is_ok());
}

#[test]
fn replace_swaps_the_batch() {
    let log = log();
    let mut batch = ArrayFrame::new(9, vec![Recording::new(1, &log).into_box()], None);
    let old = batch.replace(vec![
        Recording::new(2, &log).into_box(),
        Recording::new(3, &log).into_box(),
    ]);
    assert_eq!(old.len(), 1);
    assert_eq!(old[0].header().id_hash(), 1);
    batch.execute().unwrap();
    assert_eq!(*log.lock().unwrap(), [2, 3]);
}

#[test]
fn a_pooled_batch_returns_when_finished_or_killed() {
    let log = log();
    let manager = FrameManager::<Vec<FrameBox>, ArrayFrame>::new();
    let kill_switch = Arc::new(AtomicBool::new(false));
    let batch = ArrayFrame::with_recycler(
        9,
        vec![Recording::new(1, &log).into_box()],
        Some(manager.recycler()),
        Some(kill_switch.clone()),
    );
    run(batch.into_box());
    assert_eq!(manager.recycle_queue_size(), 1);

    let mut killed = ArrayFrame::with_recycler(
        9,
        vec![Recording::new(2, &log).into_box()],
        Some(manager.recycler()),
        Some(kill_switch.clone()),
    );
    killed.kill();
    assert!(kill_switch.load(Ordering::Acquire));
    run(killed.into_box());
    assert_eq!(manager.recycle_queue_size(), 2);
    assert_eq!(*log.lock().unwrap(), [1]);
}

#[test]
fn a_failed_batch_is_still_returned() {
    let log = log();
    let manager = FrameManager::<Vec<FrameBox>, ArrayFrame>::new();
    let batch = ArrayFrame::with_recycler(
        9,
        vec![Recording::failing(1, &log, || FrameError::failed("boom")).into_box()],
        Some(manager.recycler()),
        None,
    );
    run(batch.into_box());
    assert_eq!(manager.recycle_queue_size(), 1);
}
