//! Runs a frame by hand as a worker does, with a panic or an execute error failing the test.

#![allow(dead_code, reason = "each test binary uses part of the fixtures")]

use euhedral_core::frames::{FrameBox, FrameError};

/// Executes `frame` if it is alive and finishes it; a panic in the frame, or an error from it other than
/// cancellation, panics here (the default executor would log it and finish the frame with the error).
#[allow(
    clippy::disallowed_methods,
    reason = "test driver: the one place that runs a frame by hand, so that a failing frame fails the test"
)]
pub fn run_strictly(mut frame: FrameBox) {
    if !frame.is_alive() {
        frame.do_finally();
        return;
    }
    match frame.execute() {
        Ok(()) | Err(FrameError::Cancelled) => frame.do_finally(),
        Err(error) => panic!("frame failed while a test ran it: {error}"),
    }
}
