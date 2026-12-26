// verus: proven
//! Cohort drain admission, cursor sealing, and detached suffix checkout.

mod attempt;
#[cfg(verus_keep_ghost)]
mod proof;
mod retry;

#[cfg(verus_keep_ghost)]
pub(super) use proof::CohortDetach;
#[cfg(verus_keep_ghost)]
pub(in crate::pool) use proof::returning_actors;
