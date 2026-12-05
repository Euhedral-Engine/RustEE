use super::LatticeSource;
use crate::config::{CloneConfig, CloneLivenessRegistry};
use crate::flow_control::LatticeEdge;
use crate::metrics::MetricsRegistry;
use euhedral_hardware_utils::affinity::PinnedThreadExecutor;
use euhedral_hardware_utils::monitor::CoreSnapshot;
use std::sync::Arc;
use std::time::Instant;

/// Anything the control plane clones onto each core it places work on.
///
/// A [`ControlPlaneShard`](crate::control_plane::ControlPlaneShard) calls, in order:
/// [`clone_object`](Self::clone_object), [`input_edge`](Self::input_edge) to attach the clone below
/// its core's edge, [`set_drain_mode`](Self::set_drain_mode), [`start`](Self::start), then
/// [`update`](Self::update) with each new utilization of the core. [`input`](Self::input) and
/// [`output`](Self::output) wire clones to other sources. Every other method has a default suited
/// to an object without that concern.
pub trait CloneableObject: Send + Sync + 'static {
    /// A new instance placed by `config`. How the clone is built is up to the implementation; the
    /// shard does not call [`first_touch`](Self::first_touch).
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject>;

    /// Like [`clone_object`](Self::clone_object), for a clone that runs on `executor`. The default
    /// ignores the executor.
    fn clone_object_on(
        &self,
        config: &CloneConfig,
        executor: &PinnedThreadExecutor,
    ) -> Arc<dyn CloneableObject> {
        let _ = executor;
        self.clone_object(config)
    }

    fn start(&self) {}

    /// Called once before [`start`](Self::start), on the clone's own CPU, by whatever builds the
    /// clone. Objects that allocate should fill their queues and touch their state here, then
    /// reset it: on Linux, the first touch of a page places it on the NUMA node of the CPU that
    /// uses it.
    fn first_touch(&self) {}

    fn is_started(&self) -> bool {
        true
    }

    fn ready(&self) -> bool {
        true
    }

    /// The latest utilization of the clone's core.
    fn update(&self, snapshot: &CoreSnapshot) {
        let _ = snapshot;
    }

    /// Attaches `stream` as a source of frames for this clone.
    fn input(self: Arc<Self>, stream: Arc<dyn LatticeSource>) {
        let _ = stream;
    }

    /// Attaches this clone below `edge`, the edge its core's frames arrive through: typically with
    /// [`LatticeEdge::add_downstream`] or [`LatticeEdge::add_downstream_node`]. The default ignores
    /// it.
    fn input_edge(self: Arc<Self>, edge: Arc<LatticeEdge>) {
        let _ = edge;
    }

    /// The source this clone emits frames through, if any.
    fn output(&self) -> Option<Arc<dyn LatticeSource>> {
        None
    }

    fn is_drained(&self) -> bool {
        true
    }

    fn set_drain_mode(&self, drain: bool) {
        let _ = drain;
    }

    /// Clears trial-specific buffered work and controller state before another policy is
    /// activated, and reports how many buffered frames it dropped. An object that owns
    /// single-consumer queues must reset them on their owning thread and acknowledge before
    /// `deadline`.
    ///
    /// The lattice also calls it once on a clone it has closed, to drop the frames the clone still
    /// holds: the call must drop all of them. It may come after the shutdown deadline with a worker
    /// still running, so on a closed clone it must not wait for that worker.
    fn reset(&self, deadline: Instant) -> u64 {
        let _ = deadline;
        0
    }

    fn dump_locks(&self) {}

    /// The physical core this clone is bound to.
    fn core(&self) -> Option<usize> {
        None
    }

    /// Where this clone's workers publish their liveness.
    fn liveness_registry(&self) -> Option<Arc<CloneLivenessRegistry>> {
        None
    }

    /// Where this object's clones register their meters, if anywhere. A lattice snapshots it in
    /// [`ControlPlaneLattice::metrics`](crate::control_plane::ControlPlaneLattice::metrics).
    fn metrics_registry(&self) -> Option<Arc<MetricsRegistry>> {
        None
    }

    fn close(&self) {}
}

#[cfg(test)]
#[path = "../../tests/unit/generics/cloneable/tests.rs"]
mod tests;
