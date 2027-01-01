use super::LatticeReceiver;
use crate::frames::FrameBox;
use crate::generics::generic_defaults as defaults;
use euhedral_data_structures::sync::Callback;
use std::any::Any;
use std::sync::Arc;

/// Supplies frames by request or direct pull.
///
/// # Recommendations for implementers
///
/// Keep visits short and nonblocking. Allow for reentry on the same thread.
/// Put expensive or recurring work in frames.
pub trait LatticeSource: Send + Sync {
    /// Attaches the receiver for pushed frames.
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>);

    /// Requests frames for immediate delivery.
    ///
    /// # Recommended behavior
    ///
    /// Keep the pull synchronous. Pass up to `demand` ready frames directly to
    /// `consumer` and return the number delivered.
    /// Do not wait for work, generate frames, push or bank demand during a pull.
    /// Check `stop` before each delivery. Leave a matching frame in place and stop.
    /// A partitioned source may continue pulling from other partitions.
    ///
    /// There is no default implementation. The trait cannot enforce the stop check.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64;

    /// Signals demand for pushes now or later. Zero requests nothing and
    /// `u64::MAX` requests unbounded delivery. A source may bank, throttle or
    /// discard demand, including on reentry.
    fn request(&self, demand: u64);

    /// Finishes the source.
    fn complete(&self);

    /// Reports whether the source has finished.
    fn is_complete(&self) -> bool;

    /// The default refuses the nonblocking callback and returns it untouched in `Err`.
    /// An override may run it immediately if complete. On refusal, return it
    /// untouched. Concurrent registration may still run an earlier callback.
    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        defaults::refuse(callback)
    }

    /// Returns an erased source handle for direct dispatch, if available.
    #[doc(hidden)]
    fn fast_source_erased(&self) -> Option<Box<dyn Any>> {
        defaults::absent()
    }
}
