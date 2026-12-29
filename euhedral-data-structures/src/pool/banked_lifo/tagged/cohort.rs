// verus: proven
//! Cohort activation, observation, root replacement, and cursor handoff.

mod adopt;
mod sample;
mod start;
mod update;
#[cfg(verus_keep_ghost)]
pub(super) mod verus;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use verus::departure::EpochDeparture;

#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use sample::census;
