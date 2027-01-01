use super::LatticeReceiver;
use crate::frames::FrameBox;
use crate::generics::generic_defaults as defaults;
use euhedral_data_structures::sync::Callback;
use std::any::Any;
use std::sync::Arc;

/// Supplies frames by request or direct pull.
///
/// One worker at a time drives a source. Calls can reenter on the same thread.
/// Keep each visit short and nonblocking. Put expensive or recurring work in frames.
pub trait LatticeSource: Send + Sync {
    /// Attaches the receiver for pushed frames.
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>);

    /// Hands up to `demand` ready frames directly to `consumer` and returns the number delivered.
    /// Never wait for work, generate frames, push or bank demand during a pull.
    /// Stop before handing over the first frame matching `stop` and leave it in place.
    /// A partitioned source can continue pulling from other partitions.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64;

    /// Signals demand for pushes now or later. Zero requests nothing and
    /// `u64::MAX` requests unbounded delivery. A source may bank, throttle or
    /// discard demand, including on reentry. Each push is a separate admission.
    fn request(&self, demand: u64);

    /// Finishes the source.
    fn complete(&self);

    /// Reports whether the source has finished.
    fn is_complete(&self) -> bool;

    /// Registers a nonblocking completion callback or returns it untouched.
    /// A completed source may run the callback during registration. Concurrent
    /// registration may run an earlier callback even on refusal. The default refuses.
    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        defaults::refuse(callback)
    }

    /// Returns an erased source handle for direct dispatch, if available.
    #[doc(hidden)]
    fn fast_source_erased(&self) -> Option<Box<dyn Any>> {
        defaults::absent()
    }
}
