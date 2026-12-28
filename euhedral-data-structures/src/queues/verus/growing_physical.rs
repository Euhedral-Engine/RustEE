// verus: proven
//! The slot ledger of a growing queue: one life per chunk allocation.

pub(in crate::queues) mod cleanup;
pub(in crate::queues) mod consumer;
pub(in crate::queues) mod life;
pub(in crate::queues) mod loan;
pub(in crate::queues) mod parts;
pub(in crate::queues) mod producer;
mod ring;
pub(in crate::queues) mod shares;
pub(in crate::queues) mod tickets;
