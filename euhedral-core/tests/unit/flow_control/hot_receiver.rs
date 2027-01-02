use super::*;
use crate::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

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

struct Refuse {
    terminate: bool,
}

impl PushHook<TypedFrame<Probe>> for Refuse {
    fn hook_on_push(&self, frame: TypedFrame<Probe>) -> Response<TypedFrame<Probe>> {
        if self.terminate {
            Response::Terminate(frame)
        } else {
            Response::Cancel(frame)
        }
    }
}

#[test]
fn a_cancelled_frame_is_dropped_plainly_and_left_alive() {
    let receiver = LatticeHotReceiver::new(Refuse { terminate: false });
    let kill_switch = Arc::new(AtomicBool::new(false));
    let (frame, recycled, dropped) = Probe::new(Some(kill_switch.clone()));
    receiver.push(frame);
    assert_eq!(recycled.load(Ordering::Relaxed), 0);
    assert_eq!(dropped.load(Ordering::Relaxed), 1);
    assert!(!kill_switch.load(Ordering::Acquire));
}

#[test]
fn a_terminated_frame_is_killed_and_dropped_plainly() {
    let receiver = LatticeHotReceiver::new(Refuse { terminate: true });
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
