// verus: trusted
//! Checks the operation bodies shared by core adapters.

// The native runtime uses hardware utilities for placement outside the ingest proofs.
use euhedral_hardware_utils as _;
use frame_ownership::{discard, dispatch_owner, on_error};
use runnable_task::run as invoke;

#[path = "../ingest/access.rs"]
mod access;
#[path = "../ingest/pipeline_runner/admission.rs"]
mod admission;
#[path = "../ingest/array/batch.rs"]
mod batch;
#[path = "../frames/benchmark/routing.rs"]
mod benchmark_routing;
#[path = "../frames/base/box_owner.rs"]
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
#[path = "../generics/downstream_slot/publication.rs"]
pub(crate) mod downstream_publication;
#[path = "../generics/drain_count/state.rs"]
pub(crate) mod drain_state;
#[path = "../frames/base/batch.rs"]
mod frame_batch;
#[path = "../frames/verus/defaults.rs"]
mod frame_defaults;
#[path = "../frames/verus/ordering_client.rs"]
mod frame_ordering_client;
#[path = "../frames/verus/ordering.rs"]
pub(crate) mod frame_ordering_receipts;
#[path = "../frames/base/ownership.rs"]
mod frame_ownership;
#[path = "../frames/verus/ownership.rs"]
mod frame_ownership_client;
#[path = "../generics/base/batch.rs"]
mod generic_batch;
#[path = "../generics/base/defaults.rs"]
mod generic_defaults;
#[path = "../generics/base/execution.rs"]
mod generic_execution;
#[path = "../generics/verus/executor.rs"]
mod generic_executor_client;
#[path = "../generics/verus/interfaces.rs"]
mod generic_interfaces_client;
#[path = "../frames/base/header_flags.rs"]
mod header_flags;
#[path = "../frames/verus/header.rs"]
mod header_proof;
#[path = "../frames/base/header_values.rs"]
pub(crate) mod header_values;
#[path = "../ingest/verus/array.rs"]
mod ingest_array;
#[path = "../ingest/verus/dead_letter.rs"]
mod ingest_dead_letter;
#[path = "../ingest/verus/queue.rs"]
mod ingest_queue;
#[path = "../ingest/verus/single_use.rs"]
mod ingest_single_use;
#[path = "../generics/key_slot/home.rs"]
pub(crate) mod key_home;
#[path = "../generics/key_slot/pacing.rs"]
pub(crate) mod key_pacing;
#[path = "../frames/once/continuation.rs"]
mod once_continuation;
#[path = "../ingest/pipeline_runner/outcome.rs"]
mod outcome;
#[path = "../ingest/pipeline_runner/verus/chain.rs"]
mod pipeline_chain;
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
#[path = "../generics/source_cell/claim.rs"]
pub(crate) mod source_claim;
#[path = "../frames/step/terminal.rs"]
mod step_terminal;
#[path = "../frames/step/transfer.rs"]
mod step_transfer;
#[path = "../ingest/pipeline_runner/submission.rs"]
mod submission;
#[path = "../ingest/queue/transfer.rs"]
mod transfer;
