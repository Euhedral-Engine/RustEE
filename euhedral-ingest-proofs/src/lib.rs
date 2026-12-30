// verus: trusted
//! Checks the same operation bodies used by the core ingest adapters.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![allow(
    dead_code,
    reason = "the runtime calls these functions through the core crate"
)]

#[allow(
    unused_imports,
    reason = "cargo verus requires the prelude at the crate root"
)]
use vstd::prelude::*;

#[path = "../../euhedral-core/src/ingest/access.rs"]
mod access;
#[path = "../../euhedral-core/src/ingest/pipeline_runner/admission.rs"]
mod admission;
#[path = "../../euhedral-core/src/ingest/array/batch.rs"]
mod batch;
#[path = "../../euhedral-core/src/ingest/pipeline_runner/cancellation.rs"]
mod cancellation;
#[path = "../../euhedral-core/src/ingest/cell.rs"]
mod cell;
#[cfg(verus_keep_ghost)]
#[path = "../../euhedral-core/src/ingest/queue/verus/mod.rs"]
mod contracts;
#[path = "../../euhedral-core/src/ingest/queue/demand.rs"]
mod demand;
#[path = "../../euhedral-core/src/ingest/dead_letter/dispatch.rs"]
mod dispatch;
#[path = "../../euhedral-core/src/ingest/pipeline_runner/outcome.rs"]
mod outcome;
#[path = "../../euhedral-core/src/ingest/queue/signal.rs"]
mod signal;
#[path = "../../euhedral-core/src/ingest/single_use/slot.rs"]
mod slot;
#[path = "../../euhedral-core/src/ingest/pipeline_runner/submission.rs"]
mod submission;
#[path = "../../euhedral-core/src/ingest/queue/transfer.rs"]
mod transfer;
