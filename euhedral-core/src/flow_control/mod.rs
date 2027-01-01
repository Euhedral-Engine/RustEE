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

#[cfg(not(verus_keep_ghost))]
pub mod edge;
pub mod hot_receiver;
#[cfg(not(verus_keep_ghost))]
pub mod hot_source;
#[cfg(not(verus_keep_ghost))]
pub mod placement;
#[cfg(not(verus_keep_ghost))]
pub mod registry;
#[cfg(test)]
#[path = "../../tests/unit/flow_control/testing.rs"]
pub(crate) mod testing;
#[cfg(not(verus_keep_ghost))]
pub mod upstream_queue;
#[cfg(not(verus_keep_ghost))]
pub mod vertex;
#[cfg(not(verus_keep_ghost))]
pub mod views;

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

use vstd::prelude::*;

verus! {

/// How close to its [origin](crate::frames::FrameHeader::origin) a frame must stay.
///
/// The policy is binding, like the ordered flag: routing places a frame by it, and work stealing
/// and a worker's direct pull from its upstreams take a frame only where its policy lets it run.
/// A frame without an origin goes anywhere.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RoutingPolicy {
    /// Any CPU.
    #[default]
    Anywhere,
    /// A CPU on the origin's socket; if that socket is inactive, routing falls back to another
    /// socket and the frame goes anywhere.
    SocketLocal,
    /// A CPU of the origin's core (its SMT threads): on SMT cores, routing prefers the sibling
    /// cache whose CPU matches `origin.cpu` while leaving the SMT buddy on the same physical core
    /// free to work-steal it. If that core is inactive, routing falls back to a hashed core and
    /// the frame keeps to the origin's socket.
    CacheLocal,
}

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
