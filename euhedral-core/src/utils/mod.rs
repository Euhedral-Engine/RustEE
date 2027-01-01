//! Small helpers shared by the control plane: integer and EWMA math, spin waiting, sampled timing,
//! flow statistics, per-thread flow bookkeeping, and CPU-work calibration.

pub mod average_flow;
mod average_flow_error;
pub mod calibration;
pub mod flow_context;
pub mod flow_recorder;
mod interval;
mod local_cell;
pub mod math;
pub mod random;
pub mod spin_wait;
pub mod stop_watch;
pub mod task_pool;

pub use average_flow::{ACQUIRE_CONTENTION_SCALE, AverageFlow, SampleOutOfRange};
pub use flow_context::FlowContext;
pub use flow_recorder::FlowRecorder;
pub use stop_watch::StopWatch;
pub use task_pool::{Task, TaskPool};
