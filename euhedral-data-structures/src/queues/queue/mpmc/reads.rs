// verus: proven
//! Observations made at a multi-producer queue's consumer position.

use super::{Consumer, Multi, SlotStorage};
use crate::queues::chunk::mp_consumer_window::MpVacancy;
use crate::queues::consumer_claim::FlagRefused;
use crate::queues::sp_access::verus::multi_producer::observations::{self, PubReceipt};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

/// One front observation. A refused attempt has no position. A successful claim
/// identifies the observed ticket and carries either its publication or its vacant read.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpRead<T, S: SlotStorage<T>> {
    pub(super) tracked refused: Option<FlagRefused>,
    pub(super) tracked vacant: Option<MpVacancy<T, S>>,
    pub(super) tracked published: Option<PubReceipt<T>>,
}

impl<T, S: SlotStorage<T>> MpRead<T, S> {
    pub closed spec fn busy(&self) -> bool { self.refused.is_some() }

    pub closed spec fn unavailable(&self) -> bool { self.vacant.is_some() }

    pub closed spec fn position(&self) -> Option<int> {
        if let Some(read) = self.vacant { Some(read.position()) }
        else if let Some(entry) = self.published { Some(entry.1@.0) }
        else { None }
    }

    pub closed spec fn item(&self) -> Option<T> {
        if let Some(entry) = self.published { Some(entry.1@.3) } else { None }
    }

    /// A failed claim observed a held flag. An empty read is an Acquire of
    /// the vacant word in the active generation at this logical head.
    pub closed spec fn issued_for(
        &self, consumer: &Consumer<T, Multi, S>, before: ThreadView, after: ThreadView,
    ) -> bool {
        self.valid_observation(consumer, before, after)
    }

    pub(super) open spec fn valid_observation(
        &self, consumer: &Consumer<T, Multi, S>, before: ThreadView, after: ThreadView,
    ) -> bool {
        let core = consumer.arc();
        let key = core.mp_live_shared().constant();
        &&& core.mp_attached()
        &&& self.refused.is_some() as int + self.vacant.is_some() as int + self.published.is_some() as int == 1
        &&& (self.refused matches Some(r) ==> r.flag() == core.claim_flag()
            && r.cell() == core.claim_cell() && r.attempted(before, after))
        &&& (self.vacant matches Some(read) ==> read.observed(key)
            && read.observed_from().contains(before) && after.contains(read.observed_at()))
        &&& (self.published matches Some(entry) ==> observations::pub_issued(entry, key.pub_log))
    }

    pub(super) proof fn expose(
        &self, consumer: &Consumer<T, Multi, S>, before: ThreadView, after: ThreadView,
    )
        ensures
            self.valid_observation(consumer, before, after) ==> self.issued_for(consumer, before, after),
            self.unavailable() == self.vacant.is_some(),
            self.busy() == self.refused.is_some(),
            self.item() == if let Some(entry) = self.published { Some(entry.1@.3) } else { None },
            self.position() == if let Some(read) = self.vacant { Some(read.position()) }
                else if let Some(entry) = self.published { Some(entry.1@.0) }
                else { None },
    {}
}

} // verus!
