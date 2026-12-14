//! Frames and receivers shared by the flow-control tests.

use crate::flow_control::LatticeHotSource;
use crate::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use crate::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

/// How a [`Tracked`] frame was finished.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Fate {
    Finished,
    Failed(String),
}

/// Where [`Tracked`] frames report how they were finished.
pub(crate) type Fates = Arc<Mutex<Vec<(u64, Fate)>>>;

/// A frame that reports to `fates` how it was finished.
pub(crate) struct Tracked {
    fates: Fates,
}

impl Tracked {
    #[allow(
        clippy::new_ret_no_self,
        reason = "test fixture constructs a type-erased FrameBox directly"
    )]
    pub(crate) fn new(id_hash: u64, fates: &Fates) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(id_hash),
            Self {
                fates: fates.clone(),
            },
        )
    }
}

impl Frame for Tracked {
    fn do_finally(frame: TypedFrame<Self>) {
        let id = frame.header().id_hash();
        frame.fates.lock().unwrap().push((id, Fate::Finished));
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, error: FrameError) {
        let id = frame.header().id_hash();
        let fate = Fate::Failed(error.to_string());
        frame.fates.lock().unwrap().push((id, fate));
    }
}

/// A frame that is only an id.
pub(crate) fn frame(id_hash: u64) -> FrameBox {
    crate::frames::BenchmarkFrame::new(id_hash, None).into_box()
}

/// Records what reaches it.
#[derive(Default)]
pub(crate) struct TestReceiver {
    pub(crate) received: Mutex<Vec<u64>>,
    pub(crate) errors: Mutex<Vec<String>>,
    pub(crate) completed: AtomicBool,
    pub(crate) upstream: Mutex<Option<Arc<dyn LatticeSource>>>,
}

impl TestReceiver {
    pub(crate) fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    pub(crate) fn received(&self) -> Vec<u64> {
        self.received.lock().unwrap().clone()
    }

    pub(crate) fn errors(&self) -> Vec<String> {
        self.errors.lock().unwrap().clone()
    }

    pub(crate) fn is_completed(&self) -> bool {
        self.completed.load(Ordering::Acquire)
    }
}

impl LatticeTerminal for TestReceiver {
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
        *self.upstream.lock().unwrap() = Some(upstream);
    }
}

impl LatticeReceiver for TestReceiver {
    fn push(&self, frame: FrameBox) {
        self.received.lock().unwrap().push(frame.header().id_hash());
    }

    fn on_complete(&self) {
        self.completed.store(true, Ordering::Release);
    }

    fn on_error(&self, error: Failure) {
        self.errors.lock().unwrap().push(error.to_string());
    }
}

/// A wrapper whose `add_downstream` delegates to an inner source that registers itself as the
/// upstream instead of the wrapper.
pub(crate) struct DelegatingWrapper {
    inner: Arc<LatticeHotSource>,
    propagate_complete: bool,
    complete: AtomicBool,
}

impl DelegatingWrapper {
    pub(crate) fn new(inner: Arc<LatticeHotSource>, propagate_complete: bool) -> Arc<Self> {
        Arc::new(Self {
            inner,
            propagate_complete,
            complete: AtomicBool::new(false),
        })
    }
}

impl LatticeSource for DelegatingWrapper {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.inner.clone().add_downstream(downstream);
    }

    fn request(&self, demand: u64) {
        self.inner.request(demand);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.inner.pull(consumer, stop, demand)
    }

    fn is_complete(&self) -> bool {
        self.complete.load(Ordering::Acquire)
    }

    fn complete(&self) {
        self.complete.store(true, Ordering::Release);
        if self.propagate_complete {
            self.inner.complete();
        }
    }
}
