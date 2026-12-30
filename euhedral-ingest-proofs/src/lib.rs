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

#[path = "../../euhedral-core/src/ingest/single_use/access.rs"]
mod access;
#[path = "../../euhedral-core/src/ingest/array/batch.rs"]
mod batch;
#[path = "../../euhedral-core/src/ingest/dead_letter/dispatch.rs"]
mod dispatch;
#[path = "../../euhedral-core/src/ingest/single_use/slot.rs"]
mod slot;
