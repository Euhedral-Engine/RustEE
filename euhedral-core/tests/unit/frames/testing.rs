//! Frames and an executor shared by the frame tests.

use super::{Chain, Frame, FrameBox, FrameError, FrameHeader, PipelineFrame, TypedFrame};
use crate::generics::AbstractExecutor;
use crate::impls::DefaultExecutor;
use crate::ingest::OutcomeSlot;
use crate::ingest::pipeline_runner::reusable_slot;
use euhedral_data_structures::pool::SinglePool;
use std::sync::{Arc, Mutex};

/// A slot `chain` publishes its outcome to.
pub(crate) fn outcome_of<I: Send + 'static, C: Chain<Input = I>>(
    chain: &mut PipelineFrame<I, C>,
) -> Arc<OutcomeSlot> {
    let outcome = reusable_slot(&mut SinglePool::new());
    chain.report_to(Some(Arc::clone(&outcome)), Arc::new(|| {}));
    outcome
}

/// Drives `frame` through its lifecycle on a [`DefaultExecutor`].
pub(crate) fn run(frame: FrameBox) {
    DefaultExecutor::new().run(frame);
}

/// Appends its id hash to a shared log when executed, or fails with `error` if set.
pub(crate) struct Recording {
    log: Arc<Mutex<Vec<u64>>>,
    error: Option<fn() -> FrameError>,
}

impl Recording {
    pub(crate) fn new(id_hash: u64, log: &Arc<Mutex<Vec<u64>>>) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(id_hash),
            Self {
                log: Arc::clone(log),
                error: None,
            },
        )
    }

    pub(crate) fn failing(
        id_hash: u64,
        log: &Arc<Mutex<Vec<u64>>>,
        error: fn() -> FrameError,
    ) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(id_hash),
            Self {
                log: Arc::clone(log),
                error: Some(error),
            },
        )
    }
}

impl Frame for Recording {
    fn execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError> {
        self.log.lock().unwrap().push(header.id_hash());
        match self.error {
            Some(error) => Err(error()),
            None => Ok(()),
        }
    }
}
