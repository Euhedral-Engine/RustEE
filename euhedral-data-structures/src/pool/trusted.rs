// verus: trusted
//! Build glue for read-modify-write history proofs shared by the pool allocators.

#[cfg(verus_keep_ghost)]
#[path = "verus/history.rs"]
pub(super) mod history;
