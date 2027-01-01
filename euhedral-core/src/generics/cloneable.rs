use super::{LatticeSource, generic_defaults as defaults};
use crate::config::{CloneConfig, CloneLivenessRegistry};
use crate::flow_control::LatticeEdge;
use crate::metrics::MetricsRegistry;
use euhedral_hardware_utils::affinity::PinnedThreadExecutor;
use euhedral_hardware_utils::monitor::CoreSnapshot;
use std::sync::Arc;
use std::time::Instant;

/// An object that can create a new instance for each placement.
///
/// A clone typically receives its inputs before startup, then utilization updates
/// until it closes. Implementations should make concurrent lifecycle calls safe.
pub trait CloneableObject: Send + Sync + 'static {
    /// Builds an independent instance with the requested placement.
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject>;

    /// Like [`clone_object`](Self::clone_object), for a clone that runs on `executor`. The default
    /// ignores the executor.
    fn clone_object_on(
        &self,
        config: &CloneConfig,
        _executor: &PinnedThreadExecutor,
    ) -> Arc<dyn CloneableObject> {
        defaults::forward(config, |placement| self.clone_object(placement))
    }

    fn start(&self) {
        defaults::ignore(())
    }

    /// For local placement, override this to touch and reset state on the clone's CPU
    /// before startup. The default does nothing.
    fn first_touch(&self) {
        defaults::ignore(())
    }

    fn is_started(&self) -> bool {
        defaults::ready()
    }

    fn ready(&self) -> bool {
        defaults::ready()
    }

    /// The latest utilization of the clone's core.
    fn update(&self, snapshot: &CoreSnapshot) {
        defaults::ignore(snapshot);
    }

    /// Supplies an input stream. The default ignores it.
    fn input(self: Arc<Self>, stream: Arc<dyn LatticeSource>) {
        defaults::ignore(stream);
    }

    /// Connects the clone to its input edge. The default ignores the edge.
    fn input_edge(self: Arc<Self>, edge: Arc<LatticeEdge>) {
        defaults::ignore(edge);
    }

    /// The source this clone emits frames through, if any.
    fn output(&self) -> Option<Arc<dyn LatticeSource>> {
        defaults::absent()
    }

    fn is_drained(&self) -> bool {
        defaults::ready()
    }

    fn set_drain_mode(&self, drain: bool) {
        defaults::ignore(drain);
    }

    /// The default drops no frames and returns zero.
    ///
    /// Overrides must clear trial-specific buffered work and controller state and
    /// return the exact number of buffered frames dropped. Reset single-consumer
    /// state on its owning thread and acknowledge by the deadline. After close,
    /// drop all remaining frames without waiting for that thread.
    fn reset(&self, deadline: Instant) -> u64 {
        defaults::reset(deadline)
    }

    fn dump_locks(&self) {
        defaults::ignore(())
    }

    /// The physical core this clone is bound to.
    fn core(&self) -> Option<usize> {
        defaults::absent()
    }

    /// Where this clone's workers publish their liveness.
    fn liveness_registry(&self) -> Option<Arc<CloneLivenessRegistry>> {
        defaults::absent()
    }

    /// Where clones publish metrics, if enabled.
    fn metrics_registry(&self) -> Option<Arc<MetricsRegistry>> {
        defaults::absent()
    }

    fn close(&self) {
        defaults::ignore(())
    }
}

#[cfg(test)]
#[path = "../../tests/unit/generics/cloneable.rs"]
mod tests;
