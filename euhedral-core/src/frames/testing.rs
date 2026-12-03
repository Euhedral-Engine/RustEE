//! Frames and an executor shared by the frame tests.

use super::{Frame, FrameBox, FrameError, FrameHeader, StepFrame, Stepper, Terminate, TypedFrame};
use crate::generics::AbstractExecutor;
use crate::impls::DefaultExecutor;
use std::sync::{Arc, Mutex, PoisonError};

/// Installs a closure as the observer, through a handle that runs it on the terminal value.
pub(crate) trait ObserveExt<T> {
    fn observe(&mut self, observer: impl FnOnce(T) + Send + 'static);
}

impl<S: Stepper> ObserveExt<S::Terminal> for TypedFrame<StepFrame<S>> {
    fn observe(&mut self, observer: impl FnOnce(S::Terminal) + Send + 'static) {
        self.observe_with(Arc::new(Observe(Mutex::new(Some(Box::new(observer))))));
    }
}

type Once<T> = Box<dyn FnOnce(T) + Send>;

struct Observe<T>(Mutex<Option<Once<T>>>);

impl<T: Send + 'static> Terminate<T> for Observe<T> {
    fn finish(self: Arc<Self>, terminal: T) {
        let observer = self.0.lock().unwrap_or_else(PoisonError::into_inner).take();
        if let Some(observer) = observer {
            observer(terminal);
        }
    }

    fn abandon(self: Arc<Self>) {}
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
