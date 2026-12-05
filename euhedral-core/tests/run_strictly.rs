//! `run_strictly`: runs a frame as a worker would, and fails the caller where an executor would log the failure.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::impls::run_strictly;

#[derive(Clone, Copy)]
enum Behaviour {
    Succeed,
    Cancel,
    Fail,
    Panic,
}

/// A frame that counts how often it was executed and finished.
struct Counted {
    behaviour: Behaviour,
    executed: Arc<AtomicUsize>,
    finished: Arc<AtomicUsize>,
}

impl Frame for Counted {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.executed.fetch_add(1, Ordering::SeqCst);
        match self.behaviour {
            Behaviour::Succeed => Ok(()),
            Behaviour::Cancel => Err(FrameError::Cancelled),
            Behaviour::Fail => Err(FrameError::failed("scripted failure")),
            Behaviour::Panic => panic!("scripted panic"),
        }
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.finished.fetch_add(1, Ordering::SeqCst);
    }
}

/// A frame of `behaviour`, dead or alive, with its execution and finish counts.
fn counted(behaviour: Behaviour, dead: bool) -> (FrameBox, Arc<AtomicUsize>, Arc<AtomicUsize>) {
    let executed = Arc::new(AtomicUsize::new(0));
    let finished = Arc::new(AtomicUsize::new(0));
    let header = FrameHeader::with_kill_switch(1, Some(Arc::new(AtomicBool::new(dead))));
    let frame = TypedFrame::new(
        header,
        Counted {
            behaviour,
            executed: executed.clone(),
            finished: finished.clone(),
        },
    );
    (frame.into_box(), executed, finished)
}

#[test]
fn a_frame_that_succeeds_or_cancels_is_executed_and_finished_and_a_dead_one_only_finished() {
    for (behaviour, dead, executions) in [
        (Behaviour::Succeed, false, 1),
        (Behaviour::Cancel, false, 1),
        (Behaviour::Succeed, true, 0),
    ] {
        let (frame, executed, finished) = counted(behaviour, dead);
        run_strictly(frame);
        assert_eq!(executed.load(Ordering::SeqCst), executions);
        assert_eq!(finished.load(Ordering::SeqCst), 1);
    }
}

#[test]
fn a_frame_that_fails_or_panics_fails_the_caller_and_is_not_finished() {
    for behaviour in [Behaviour::Fail, Behaviour::Panic] {
        let (frame, executed, finished) = counted(behaviour, false);
        let outcome = catch_unwind(AssertUnwindSafe(|| run_strictly(frame)));
        assert!(outcome.is_err(), "a failing frame must fail the caller");
        assert_eq!(executed.load(Ordering::SeqCst), 1);
        assert_eq!(finished.load(Ordering::SeqCst), 0);
    }
}
