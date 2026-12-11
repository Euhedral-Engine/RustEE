use super::*;
use crate::frames::FrameBox;
use crate::frames::testing::run;
use crate::generics::FrameSink;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// Counts the continuation's calls by the flag it got.
#[derive(Default)]
struct Calls {
    ran: AtomicUsize,
    not_ran: AtomicUsize,
}

impl Calls {
    fn record(self: &Arc<Self>) -> impl FnOnce(bool) + Send + 'static {
        let calls = Arc::clone(self);
        move |ran| {
            let count = if ran { &calls.ran } else { &calls.not_ran };
            count.fetch_add(1, Ordering::Relaxed);
        }
    }

    fn seen(&self) -> (usize, usize) {
        (
            self.ran.load(Ordering::Relaxed),
            self.not_ran.load(Ordering::Relaxed),
        )
    }
}

struct Refuser;

impl FrameSink for Refuser {
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        Err(frame)
    }
}

#[test]
fn an_executed_frame_calls_the_continuation_once_with_true() {
    let calls = Arc::new(Calls::default());
    run(OnceFrame::new(1, calls.record()).into_box());
    assert_eq!(calls.seen(), (1, 0));
}

#[test]
fn executing_twice_calls_the_continuation_once_and_dropping_after_adds_nothing() {
    let calls = Arc::new(Calls::default());
    let mut frame = OnceFrame::new(1, calls.record());
    frame.execute().unwrap();
    frame.execute().unwrap();
    assert_eq!(calls.seen(), (1, 0));
    drop(frame);
    assert_eq!(calls.seen(), (1, 0));
}

#[test]
fn a_killed_frame_finishes_with_false_once_through_do_finally() {
    let calls = Arc::new(Calls::default());
    let kill_switch = Arc::new(AtomicBool::new(false));
    let header = FrameHeader::with_kill_switch(1, Some(kill_switch));
    let mut frame = OnceFrame::with_header(header, calls.record());
    frame.kill();
    assert!(!frame.is_alive());
    run(frame.into_box());
    assert_eq!(calls.seen(), (0, 1));
}

#[test]
fn a_frame_dropped_unrun_calls_the_continuation_once_with_false() {
    let calls = Arc::new(Calls::default());
    drop(OnceFrame::new(1, calls.record()));
    assert_eq!(calls.seen(), (0, 1));
}

#[test]
fn a_refusing_boundary_calls_nothing_and_the_callers_drop_calls_false_once() {
    let calls = Arc::new(Calls::default());
    let frame = OnceFrame::new(1, calls.record()).into_box();
    let returned = Refuser.offer(frame).expect_err("the boundary refuses");
    assert_eq!(calls.seen(), (0, 0));
    drop(returned);
    assert_eq!(calls.seen(), (0, 1));
}

#[test]
fn the_ordered_form_routes_by_the_callers_hash_and_the_unordered_form_by_a_seeded_one() {
    let ordered = OnceFrame::new(7, |_| {});
    assert!(ordered.header().is_ordered());
    assert_eq!(ordered.header().routing_hash(), 7);

    let first = OnceFrame::unordered(7, 123, |_| {});
    let second = OnceFrame::unordered(7, 124, |_| {});
    let mut expected = FrameHeader::new(7);
    expected.randomize_hash(123);
    assert!(!first.header().is_ordered());
    assert_eq!(first.header().id_hash(), 7);
    assert_eq!(first.header().routing_hash(), expected.routing_hash());
    assert_ne!(
        first.header().routing_hash(),
        second.header().routing_hash()
    );
}
