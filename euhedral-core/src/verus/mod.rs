// verus: trusted
//! Checks the same operation bodies used by the core ingest adapters.

// The native runtime uses hardware utilities for placement outside the ingest proofs.
use euhedral_hardware_utils as _;

#[path = "../ingest/access.rs"]
mod access;
#[path = "../ingest/pipeline_runner/admission.rs"]
mod admission;
#[path = "../ingest/array/batch.rs"]
mod batch;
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
#[path = "../ingest/pipeline_runner/outcome.rs"]
mod outcome;
#[path = "../ingest/queue/signal.rs"]
mod signal;
#[path = "../ingest/single_use/slot.rs"]
mod slot;
#[path = "../ingest/pipeline_runner/submission.rs"]
mod submission;
#[path = "../ingest/queue/transfer.rs"]
mod transfer;
