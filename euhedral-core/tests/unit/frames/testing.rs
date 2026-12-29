//! Frames and an executor shared by the frame tests.

use super::{Chain, Frame, FrameBox, FrameError, FrameHeader, PipelineFrame, TypedFrame};
use crate::generics::AbstractExecutor;
use crate::impls::DefaultExecutor;
use crate::ingest::OutcomeSlot;
use crate::ingest::pipeline_runner::reusable_slot;
use euhedral_data_structures::pool::SinglePool;
use std::cell::RefCell;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

thread_local! {
    static POINTER_PUBLICATION_HOOK: RefCell<Option<Box<dyn FnOnce()>>> = const { RefCell::new(None) };
}

/// Runs `hook` at the next compact pointer publication on this thread. The hook must return normally.
pub(crate) fn before_pointer_publication(hook: impl FnOnce() + 'static) {
    POINTER_PUBLICATION_HOOK.with(|slot| slot.replace(Some(Box::new(hook))));
}

pub(crate) fn run_pointer_publication_hook() {
    if let Some(hook) = POINTER_PUBLICATION_HOOK.with(|slot| slot.take()) {
        hook();
    }
}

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

/// Lifecycle counters shared across [`TrackedInner`] frames to prove batch containers never
/// finalize inner frames and retain them until `replace` or recycler drop.
#[derive(Default)]
pub(crate) struct InnerCounts {
    pub(crate) executed: AtomicUsize,
    pub(crate) finalized: AtomicUsize,
    pub(crate) finalized_error: AtomicUsize,
    pub(crate) recycled: AtomicUsize,
    pub(crate) dropped: AtomicUsize,
}

impl InnerCounts {
    pub(crate) fn snapshot(&self) -> (usize, usize, usize, usize, usize) {
        (
            self.executed.load(Ordering::Relaxed),
            self.finalized.load(Ordering::Relaxed),
            self.finalized_error.load(Ordering::Relaxed),
            self.recycled.load(Ordering::Relaxed),
            self.dropped.load(Ordering::Relaxed),
        )
    }
}

pub(crate) struct TrackedInner {
    counts: Arc<InnerCounts>,
    error: Option<fn() -> FrameError>,
}

impl TrackedInner {
    pub(crate) fn new(id_hash: u64, counts: &Arc<InnerCounts>) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(id_hash),
            Self {
                counts: Arc::clone(counts),
                error: None,
            },
        )
    }

    pub(crate) fn failing(
        id_hash: u64,
        counts: &Arc<InnerCounts>,
        error: fn() -> FrameError,
    ) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(id_hash),
            Self {
                counts: Arc::clone(counts),
                error: Some(error),
            },
        )
    }
}

impl Frame for TrackedInner {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.counts.executed.fetch_add(1, Ordering::Relaxed);
        match self.error {
            Some(error) => Err(error()),
            None => Ok(()),
        }
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.counts.finalized.fetch_add(1, Ordering::Relaxed);
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
        frame.counts.finalized_error.fetch_add(1, Ordering::Relaxed);
    }

    fn recycle(frame: TypedFrame<Self>) {
        frame.counts.recycled.fetch_add(1, Ordering::Relaxed);
    }
}

impl Drop for TrackedInner {
    fn drop(&mut self) {
        self.counts.dropped.fetch_add(1, Ordering::Relaxed);
    }
}
