use super::*;
use crate::frames::OnceFrame;
use crate::frames::testing::{InnerCounts, Recording, TrackedInner, run};
use crate::impls::DefaultExecutor;
use crate::impls::FrameManager;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

fn log() -> Arc<Mutex<Vec<u64>>> {
    Arc::new(Mutex::new(Vec::new()))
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
    DefaultExecutor::execute_typed(&mut batch).unwrap();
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

#[test]
fn recycled_batch_retains_skipped_killed_and_unrun_inner_frames_without_finalizing_until_replace() {
    let counts = Arc::new(InnerCounts::default());
    let once_calls = Arc::new(AtomicUsize::new(0));
    let once_calls_cb = Arc::clone(&once_calls);
    let dead_once_header = FrameHeader::with_kill_switch(2, Some(Arc::new(AtomicBool::new(true))));
    let dead_once = OnceFrame::with_header(dead_once_header, move |_ran| {
        once_calls_cb.fetch_add(1, Ordering::Relaxed);
    });

    let mut manager = FrameManager::<Vec<FrameBox>, ArrayFrame>::new();
    let batch = ArrayFrame::with_recycler(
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
        "killed OnceFrame inside ArrayFrame is never finalized"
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

    let manager = FrameManager::<Vec<FrameBox>, ArrayFrame>::new();
    let batch = ArrayFrame::with_recycler(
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
