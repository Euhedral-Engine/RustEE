// verus: proven
pub(super) mod bounded_fifo;
pub(in crate::queues) mod bounded_mp;
pub(super) mod bounded_physical;
pub(super) mod bounded_reuse_view;
pub(super) mod bounded_spsc;
pub(super) mod chunk_access;
pub(super) mod chunk_history;
pub(super) mod chunk_reuse;
pub(super) mod chunk_window;
pub(super) mod cleared;
pub(super) mod entry_markers;
pub(super) mod front_history;
pub(super) mod growing_physical;
pub(super) mod growing_spsc;
pub(crate) mod ownership;
pub(super) mod partitioned;
pub(super) mod publication_registry;
pub(super) mod queue_utils;
pub(super) mod sp_credit;
pub(super) mod ticket_period;

pub(in crate::queues) mod producer_writer;
pub(in crate::queues) mod spsc_front_park;

use vstd::prelude::*;

verus! {

#[verifier::opaque]
pub closed spec fn callback_identity<F>(_look: F) -> int {
    0
}

} // verus!
