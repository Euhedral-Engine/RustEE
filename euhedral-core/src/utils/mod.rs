//! Small helpers shared by the control plane: integer and EWMA math, spin waiting, sampled timing,
//! flow statistics, per-thread flow bookkeeping, and CPU-work calibration.

use std::any::Any;
use std::mem::forget;
use std::panic::{AssertUnwindSafe, catch_unwind};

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

/// Runs an action and discards its payload if it unwinds.
#[cold]
pub fn contain_unwind(action: impl FnOnce()) {
    if let Err(payload) = catch_unwind(AssertUnwindSafe(action)) {
        discard_panic_payload(payload);
    }
}

/// Drops a panic payload without propagating an unwinding destructor panic.
#[cold]
pub fn discard_panic_payload(payload: Box<dyn Any + Send>) {
    if let Err(secondary) = catch_unwind(AssertUnwindSafe(|| drop(payload))) {
        // Dropping the secondary payload could panic again.
        forget(secondary);
    }
}
