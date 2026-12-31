// verus: trusted
//! Checks the operation bodies shared by core ingest adapters and frame forms.

// The native runtime uses hardware utilities for placement outside the ingest proofs.
use euhedral_hardware_utils as _;

#[path = "../ingest/access.rs"]
mod access;
#[path = "../ingest/pipeline_runner/admission.rs"]
mod admission;
#[path = "../ingest/array/batch.rs"]
mod batch;
#[path = "../frames/benchmark/routing.rs"]
mod benchmark_routing;
#[path = "../frames/box_owner.rs"]
mod box_owner;
#[path = "../frames/callback/result.rs"]
mod callback_result;
#[path = "../ingest/pipeline_runner/cancellation.rs"]
mod cancellation;
#[path = "../ingest/cell.rs"]
mod cell;
#[path = "../ingest/queue/verus/mod.rs"]
mod contracts;
#[path = "../ingest/queue/demand.rs"]
mod demand;
#[path = "../ingest/dead_letter/dispatch.rs"]
mod dispatch;
#[path = "../frames/batch.rs"]
mod frame_batch;
#[path = "../../tests/unit/frames/defaults_proof.rs"]
mod frame_defaults;
#[path = "../../tests/unit/frames/ordering_proof.rs"]
mod frame_ordering_client;
#[path = "../frames/verus/ordering.rs"]
pub(crate) mod frame_ordering_receipts;
#[path = "../frames/ownership.rs"]
mod frame_ownership;
#[path = "../../tests/unit/frames/ownership_proofs.rs"]
mod frame_ownership_client;
#[path = "../frames/header_flags.rs"]
mod header_flags;
#[path = "../../tests/unit/frames/header_proof.rs"]
mod header_proof;
#[path = "../frames/header_values.rs"]
pub(crate) mod header_values;
#[path = "../frames/once/continuation.rs"]
mod once_continuation;
#[path = "../ingest/pipeline_runner/outcome.rs"]
mod outcome;
#[path = "../frames/pipeline/payload.rs"]
mod pipeline_payload;
#[path = "../frames/pipeline/report.rs"]
mod pipeline_report;
#[path = "../frames/pipeline/routing.rs"]
pub(crate) mod pipeline_routing;
#[path = "../frames/pipeline/transition.rs"]
mod pipeline_transition;
#[path = "../frames/runnable/task.rs"]
mod runnable_task;
#[path = "../ingest/queue/signal.rs"]
mod signal;
#[path = "../ingest/single_use/slot.rs"]
mod slot;
#[path = "../frames/step/terminal.rs"]
mod step_terminal;
#[path = "../frames/step/transfer.rs"]
mod step_transfer;
#[path = "../ingest/pipeline_runner/submission.rs"]
mod submission;
#[path = "../ingest/queue/transfer.rs"]
mod transfer;
