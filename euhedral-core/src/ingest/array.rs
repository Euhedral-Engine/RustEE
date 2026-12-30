mod batch;

use super::IngestSink;
use super::queue::{DEFAULT_CHUNK, Ending, QueueSource};
use crate::frames::FrameBox;
use crate::generics::LatticeSource;
use std::num::NonZeroUsize;
use std::sync::Arc;

/// A fixed batch of frames for the lattice, delivered in order. It completes as soon as its last
/// frame is taken.
pub struct ArrayIngestSink {
    source: Arc<QueueSource>,
}

impl ArrayIngestSink {
    pub fn new(frames: impl IntoIterator<Item = FrameBox>) -> Self {
        let frames: Vec<_> = frames.into_iter().collect();
        let chunk = batch::chunk(frames.len(), DEFAULT_CHUNK);
        let source = QueueSource::new(NonZeroUsize::MIN, chunk, Ending::Exhausted);
        let (result, _) = batch::publish(
            frames,
            |partition, frame| source.offer_to(partition, frame),
            || source.finish(),
        );
        if result.is_err() {
            unreachable!("a new queue takes every frame");
        }
        Self { source }
    }

    /// Frames not yet taken.
    #[inline]
    pub fn remaining(&self) -> u64 {
        self.source.size()
    }
}

impl IngestSink for ArrayIngestSink {
    #[inline]
    fn delegate(&self) -> Arc<dyn LatticeSource> {
        self.source.clone()
    }

    /// Detaches from the lattice at once; frames not taken stay in the sink until it is dropped.
    fn complete(&self) {
        self.source.close();
    }

    #[inline]
    fn is_complete(&self) -> bool {
        self.source.is_complete()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/ingest/array.rs"]
mod tests;
