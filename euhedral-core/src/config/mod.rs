//! Configuration of a control-plane lattice, its core-local caches, and the objects it clones onto
//! each core.

pub mod cache_config;
pub mod clone_config;
pub mod fragment_config;
pub mod idle_policy;
pub mod idle_timing;
pub mod lattice_config;
pub mod liveness;

pub use cache_config::{CacheConfig, InvalidMemoryBudget};
pub use clone_config::{CloneConfig, RegistryMismatch};
pub use fragment_config::FragmentConfig;
pub use idle_policy::{DeepIdlePolicy, IdlePolicy, ZeroHalfLife};
pub use idle_timing::{
    FixedTiming, IdleTimingFunction, InvalidTimingModel, TimingCoefficients, TimingModel,
    TimingProvider,
};
pub use lattice_config::LatticeConfig;
pub use liveness::{CloneLivenessRegistry, Worker, WorkerSlot};
