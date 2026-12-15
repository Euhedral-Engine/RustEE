use super::*;
use crate::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// Counts how it was finished or dropped.
struct Probe {
    recycled: Arc<AtomicUsize>,
    dropped: Arc<AtomicUsize>,
}

impl Probe {
    fn new(
        kill_switch: Option<Arc<AtomicBool>>,
    ) -> (TypedFrame<Self>, Arc<AtomicUsize>, Arc<AtomicUsize>) {
        let recycled = Arc::new(AtomicUsize::new(0));
        let dropped = Arc::new(AtomicUsize::new(0));
        let probe = TypedFrame::new(
            FrameHeader::with_kill_switch(7, kill_switch),
            Self {
                recycled: recycled.clone(),
                dropped: dropped.clone(),
            },
        );
        (probe, recycled, dropped)
    }
}

impl Frame for Probe {
    fn do_finally(_frame: TypedFrame<Self>) {
        panic!("a refused frame is dropped plainly, not finalized");
    }

    fn do_finally_with_error(_frame: TypedFrame<Self>, error: FrameError) {
        panic!("a refused frame is dropped plainly, not failed: {error}");
    }

    fn recycle(frame: TypedFrame<Self>) {
        frame.recycled.fetch_add(1, Ordering::Relaxed);
    }
}

impl Drop for Probe {
    fn drop(&mut self) {
        self.dropped.fetch_add(1, Ordering::Relaxed);
    }
}

/// Replays a script of responses, recording each frame it is offered.
struct Script {
    responses: Mutex<Vec<&'static str>>,
    kept: Mutex<Vec<TypedFrame<Probe>>>,
    offers: AtomicUsize,
}

impl Script {
    fn new(responses: &[&'static str]) -> Self {
        let mut responses = responses.to_vec();
        responses.reverse();
        Self {
            responses: Mutex::new(responses),
            kept: Mutex::new(Vec::new()),
            offers: AtomicUsize::new(0),
        }
    }
}

impl PushHook<TypedFrame<Probe>> for Script {
    fn hook_on_push(&self, frame: TypedFrame<Probe>) -> Response<TypedFrame<Probe>> {
        self.offers.fetch_add(1, Ordering::Relaxed);
        match self.responses.lock().unwrap().pop().unwrap() {
            "ok" => {
                self.kept.lock().unwrap().push(frame);
                Response::Ok
            }
            "retry" => Response::Retry(frame),
            "cancel" => Response::Cancel(frame),
            "terminate" => Response::Terminate(frame),
            other => unreachable!("{other}"),
        }
    }
}

#[test]
fn a_taken_frame_is_offered_once() {
    let receiver = LatticeHotReceiver::new(Script::new(&["ok"]));
    let (frame, recycled, dropped) = Probe::new(None);
    receiver.push(frame);
    assert_eq!(receiver.hook().offers.load(Ordering::Relaxed), 1);
    assert_eq!(receiver.hook().kept.lock().unwrap().len(), 1);
    assert_eq!(recycled.load(Ordering::Relaxed), 0);
    assert_eq!(dropped.load(Ordering::Relaxed), 0);
}

#[test]
fn retries_until_the_hook_takes_the_frame() {
    let mut script = vec!["retry"; 600];
    script.push("ok");
    let receiver = LatticeHotReceiver::new(Script::new(&script));
    let (frame, _, _) = Probe::new(None);
    receiver.push(frame);
    assert_eq!(receiver.hook().offers.load(Ordering::Relaxed), 601);
    assert_eq!(receiver.hook().kept.lock().unwrap().len(), 1);
}

#[test]
fn a_cancelled_frame_is_dropped_plainly_and_left_alive() {
    let receiver = LatticeHotReceiver::new(Script::new(&["retry", "cancel"]));
    let kill_switch = Arc::new(AtomicBool::new(false));
    let (frame, recycled, dropped) = Probe::new(Some(kill_switch.clone()));
    receiver.push(frame);
    assert_eq!(recycled.load(Ordering::Relaxed), 0);
    assert_eq!(dropped.load(Ordering::Relaxed), 1);
    assert!(!kill_switch.load(Ordering::Acquire));
}

#[test]
fn a_terminated_frame_is_killed_and_dropped_plainly() {
    let receiver = LatticeHotReceiver::new(Script::new(&["terminate"]));
    let kill_switch = Arc::new(AtomicBool::new(false));
    let (frame, recycled, dropped) = Probe::new(Some(kill_switch.clone()));
    receiver.push(frame);
    assert_eq!(recycled.load(Ordering::Relaxed), 0);
    assert_eq!(dropped.load(Ordering::Relaxed), 1);
    assert!(kill_switch.load(Ordering::Acquire));
}

#[test]
fn works_with_erased_frames() {
    struct TakeAll(AtomicUsize);
    impl PushHook<FrameBox> for TakeAll {
        fn hook_on_push(&self, _frame: FrameBox) -> Response<FrameBox> {
            self.0.fetch_add(1, Ordering::Relaxed);
            Response::Ok
        }
    }

    let receiver = LatticeHotReceiver::new(TakeAll(AtomicUsize::new(0)));
    let pusher: &dyn FramePusher<FrameBox> = &receiver;
    pusher.push(crate::frames::BenchmarkFrame::new(1, None).into_box());
    assert_eq!(receiver.hook().0.load(Ordering::Relaxed), 1);
}
