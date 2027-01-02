// verus: proven
//! How frames and demand move through a lattice.
//!
//! - [`RoutingPolicy`]: how far a frame may travel from where it was made.
//! - [`LatticeHotSource`]: a source its owner pushes frames into by hand.
//! - [`LatticeHotReceiver`]: a pusher that retries a frame until its [`PushHook`] takes it.
//! - [`LatticeEdge`]: the link every [`LatticeNode`] is built on: frames flow down through it and
//!   demand flows up.
//! - [`LatticeVertex`]: a node routing each frame to one of its downstreams, fed by sources it
//!   [ingests](LatticeVertex::ingest).
//! - [`UpstreamRegistry`]: the [`UpstreamHandle`]s feeding a lattice and the workers servicing
//!   them, each through its own [`UpstreamQueue`].

#[path = "base/claim.rs"]
mod claim;
#[cfg(not(verus_keep_ghost))]
pub mod edge;
#[path = "edge/flag.rs"]
mod edge_flag;
#[path = "edge/slot.rs"]
mod edge_slot;
#[path = "base/handoff.rs"]
mod handoff;
pub mod hot_receiver;
#[cfg(not(verus_keep_ghost))]
pub mod hot_source;
#[path = "base/identity.rs"]
mod identity;
pub mod placement;
#[cfg(not(verus_keep_ghost))]
pub mod registry;
#[path = "registry/owner.rs"]
mod registry_owner;
#[path = "registry/workers.rs"]
mod registry_workers;
#[cfg(test)]
#[path = "../../tests/unit/flow_control/testing.rs"]
pub(crate) mod testing;
#[path = "upstream_queue/handoff.rs"]
mod upstream_handoff;
#[cfg(not(verus_keep_ghost))]
pub mod upstream_queue;
#[path = "upstream_queue/schedule.rs"]
mod upstream_schedule;
#[cfg(not(verus_keep_ghost))]
pub mod vertex;
#[path = "vertex/operations.rs"]
mod vertex_operations;
#[path = "vertex/registration.rs"]
mod vertex_registration;
#[path = "views/storage.rs"]
mod view_storage;
#[cfg(not(verus_keep_ghost))]
pub mod views;
#[path = "registry/wake.rs"]
mod wake;

#[cfg(not(verus_keep_ghost))]
pub use edge::{LatticeEdge, LatticeNode, Retirement};
#[cfg(not(verus_keep_ghost))]
pub use hot_receiver::{LatticeHotReceiver, PushHook, Response};
#[cfg(not(verus_keep_ghost))]
pub use hot_source::LatticeHotSource;
#[cfg(not(verus_keep_ghost))]
pub use placement::{Placement, PlacementPolicy, PlacementView, SetBeforeStart};
#[cfg(not(verus_keep_ghost))]
pub use registry::{ThreadQueueHandle, UpstreamRegistry};
#[cfg(not(verus_keep_ghost))]
pub use upstream_queue::{
    Claim, ClaimKey, PullBucketDivisionMode, UpstreamHandle, UpstreamQueue, decay_contention,
};
#[cfg(not(verus_keep_ghost))]
pub use vertex::{
    IngestError, LatticeClosed, LatticeVertex, Router, RoutingFunction, RoutingState,
    UpstreamInterceptor, route_by_hash,
};
#[cfg(not(verus_keep_ghost))]
pub use views::{Cell, View, ViewHandle};

#[path = "base/routing_policy.rs"]
mod routing_policy;
pub use routing_policy::RoutingPolicy;

use vstd::prelude::*;

verus! {

impl RoutingPolicy {
    /// The constraint's strength: `0` for [`Anywhere`](Self::Anywhere), rising as it tightens.
    pub const fn level(self) -> (level: u8)
        ensures level == self.spec_level(),
    {
        match self {
            Self::Anywhere => 0,
            Self::SocketLocal => 1,
            Self::CacheLocal => 2,
        }
    }
}

impl RoutingPolicy {
    pub open spec fn spec_level(self) -> nat {
        match self {
            Self::Anywhere => 0,
            Self::SocketLocal => 1,
            Self::CacheLocal => 2,
        }
    }
}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/flow_control.rs"]
mod tests;
