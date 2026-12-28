// verus: proven
//! Consumer ownership, progress and stopping evidence across drain batches.

use super::SlotStorage;
use crate::queues::consumer_claim::{FlagReleased, McIdle};
use crate::queues::sp_access::verus::multi_producer::live::HeadRead;
use crate::queues::sp_access::verus::multi_producer::observations::StartBound;
use crate::queues::{MpPublications, MpRead};
use vstd::prelude::*;

verus! {

/// Erased cross-batch proof state threaded across multi-consumer `drain_while` lock acquisitions.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct McBatchState<T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked idle: Option<McIdle>,
    pub(in crate::queues) tracked prefix: Option<MpPublications<T>>,
    pub(in crate::queues) tracked stopped: Option<MpRead<T, S>>,
    pub(in crate::queues) tracked miss: Option<MpRead<T, S>>,
    pub(in crate::queues) tracked last_rel: Option<FlagReleased>,
    pub(in crate::queues) tracked mp_first_bound: Option<StartBound>,
    pub(in crate::queues) tracked mp_last_read: Option<HeadRead>,
}

} // verus!
