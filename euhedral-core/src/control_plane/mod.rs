//! The control plane: a [`ControlPlaneLattice`] where frames enter, routing them to a
//! [`ControlPlaneShard`] per socket, each keeping a clone of a
//! [`CloneableObject`](crate::generics::CloneableObject) on every effective core of its socket.
//! A clone keeps the frames routed to its core in a [`ControlPlaneCache`], which also asks the
//! worker's upstreams for more.

pub mod cache;
pub mod countdown;
pub mod decision_tree;
pub mod fragment;
pub mod lattice;
pub mod participation;
pub mod placement;
pub mod shard;
#[cfg(test)]
#[path = "../../tests/unit/control_plane/testing.rs"]
pub(crate) mod testing;

pub use cache::{CacheDirectory, ControlPlaneCache, locality_allows};
pub use countdown::{Countdown, Done};
pub use decision_tree::{
    BodyCost, BodyCostView, DIRECT_EXECUTION_BODY_WEIGHT, DecisionTree, EXPENSIVE_BODY_WEIGHT,
    ExecutionPath,
};
pub use fragment::{ControlPlaneFragment, FragmentError};
pub use lattice::{
    CacheReset, CloseHandle, ControlPlaneLattice, LatticeError, UtilizationListener,
    UtilizationSource,
};
pub use placement::PlacementPicker;
pub use shard::{ControlPlaneShard, RebalanceTimedOut};
