// verus: proven
//! Exclusive proposal and payment positions within one cohort sample.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::trusted::CohortRoots;
use crate::pool::banked_lifo::trusted::backings::FirstPositionKind;
use crate::pool::banked_lifo::trusted::debt_calls::DebtKey;

use super::census::{CensusSource, CohortCensus};

verus! {

impl CohortCensus {
    pub(in crate::pool::banked_lifo) proof fn payment_position_excludes_proposal(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, root: CohortRoots::messages, debt: DebtKey,
    )
        requires self.at(source, head, capacity, available, root),
            self.predecessors().payment_position(debt).is_some(),
        ensures !self.proposals().dom().contains(self.predecessors().payment_position(debt).unwrap().0),
    {
        let payments = self.predecessors();
        let position = payments.payment_position(debt).unwrap().0;
        payments.project_payment_position(debt, head.0, capacity, self.parked());
        let occupied = payments.first_positions();
        assert(occupied[position.0].kind == FirstPositionKind::Payment(debt));
        if self.proposals().dom().contains(position) {
            self.project_proposals(source.records.proposal_registry().unwrap().2, capacity);
            let proposals = self.proposal_origin();
            assert(proposals.in_first_positions(occupied));
            assert(proposals.positions().dom().contains(position));
            assert(occupied[position.0].kind == FirstPositionKind::Proposal);
            assert(false);
        }
    }
}

} // verus!
