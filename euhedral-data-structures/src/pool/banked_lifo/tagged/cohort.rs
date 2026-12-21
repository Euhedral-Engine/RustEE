// verus: proven
//! Cohort activation, observation, root replacement, and cursor handoff.

mod adopt;
mod sample;
mod start;
mod update;
#[cfg(verus_keep_ghost)]
pub(super) mod verus;
