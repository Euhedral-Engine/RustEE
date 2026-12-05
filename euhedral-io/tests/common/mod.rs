//! What the integration tests share: the engines an `AsyncIo` can run on.

pub mod scratch;

use std::sync::{Arc, Mutex};

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::run_strictly;
use euhedral_io::AsyncIo;
#[cfg(any(target_os = "linux", target_os = "android"))]
use euhedral_io::AsyncIoOptions;

/// Opens an `AsyncIo` on the platform's default engine.
pub fn open_default() -> Arc<AsyncIo> {
    AsyncIo::open().unwrap()
}

/// Opens an `AsyncIo` on the positional engine (Linux and Android).
#[cfg(any(target_os = "linux", target_os = "android"))]
pub fn open_positional() -> Arc<AsyncIo> {
    AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        ..AsyncIoOptions::default()
    })
    .unwrap()
}

/// The engines a test runs on: the default one, and where there is one, the positional fallback.
pub fn engines() -> Vec<fn() -> Arc<AsyncIo>> {
    #[cfg(any(target_os = "linux", target_os = "android"))]
    return vec![open_default, open_positional];
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    return vec![open_default];
}

/// A receiver that keeps what the source pushes, to be run by the test as a worker would.
#[derive(Default)]
#[allow(dead_code, reason = "not every test binary keeps frames")]
pub struct Keep {
    frames: Mutex<Vec<FrameBox>>,
}

#[allow(dead_code, reason = "not every test binary keeps frames")]
impl Keep {
    /// The frames kept so far, which are no longer kept.
    pub fn take(&self) -> Vec<FrameBox> {
        std::mem::take(&mut *self.frames.lock().unwrap())
    }

    /// How many frames are kept.
    pub fn kept(&self) -> usize {
        self.frames.lock().unwrap().len()
    }

    /// Runs every frame kept, and returns each one's id hash, routing hash and whether it is ordered, as it was pushed.
    #[allow(
        clippy::disallowed_methods,
        reason = "test driver: runs the frame a worker would, to check its lifecycle"
    )]
    pub fn run_noting(&self) -> Vec<(u64, u64, bool)> {
        let frames = self.take();
        let mut pushed = Vec::with_capacity(frames.len());
        for frame in frames {
            let header = frame.header();
            pushed.push((header.id_hash(), header.routing_hash(), header.is_ordered()));
            run_strictly(frame);
        }
        pushed
    }
}

impl LatticeTerminal for Keep {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Keep {
    fn push(&self, frame: FrameBox) {
        self.frames.lock().unwrap().push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}
