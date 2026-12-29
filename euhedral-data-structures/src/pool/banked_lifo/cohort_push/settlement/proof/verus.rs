// verus: proven
//! Ownership that survives the physical comparison and proposal release.

use crate::pool::banked_lifo::BankedLifo;
use crate::pool::banked_lifo::pin::growth;
use crate::pool::banked_lifo::trusted::active_chain::RootEdit;
use crate::pool::banked_lifo::trusted::debt_calls::DebtCommitted;
use crate::pool::banked_lifo::trusted::id_model::IdRelease;
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::refs_model::{RawRetainer, RecordDecrement, ReferenceUnits};
use crate::pool::banked_lifo::trusted::rejected_records::RejectedHandoff;
use crate::pool::banked_lifo::trusted::root_records::CohortCas;
use crate::pool::banked_lifo::trusted::slot_actors::RosterAccess;
use crate::pool::banked_lifo::trusted::{RawActorRight, SlotActor};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) tracked struct PushSettlement {
    pub ghost published: euhedral_weak_memory::atomic_weak::AtomicPointsTo<u64>,
    pub tracked comparison: CohortCas,
    pub ghost compared: ThreadView,
    pub tracked retry: Option<RootEdit>,
    pub tracked raw: Option<ReferenceUnits>,
    pub tracked idle: Option<RawActorRight>,
    pub tracked actor: Option<SlotActor>,
    pub tracked access: Option<RosterAccess>,
    pub tracked debt: Option<DebtCommitted>,
    pub ghost release: Option<(RecordDecrement, Option<(IdRelease, ThreadView)>)>,
    pub tracked revision: Option<bitmap_inventory::samples>,
    pub ghost retainer: Option<RawRetainer>,
    pub tracked handoff: Option<RejectedHandoff>,
}

impl PushSettlement {
    pub(in crate::pool::banked_lifo) proof fn match_birth(self, stack: &BankedLifo, rows: growth::Trials, i: nat)
        requires self.counted(stack), i < rows.len(), rows[i as int].0 == Some(self.candidate()),
        ensures growth::matched(stack, self.published, rows, i),
    {
        reveal(PushSettlement::counted);
        reveal(growth::issued);
        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
        let (key, source) = self.candidate();
        let id = source.binding.key.index;
        stack.project_record_at(id);
        let count = stack.records@[id as int].ref_count();
        let h = self.published.hist();
        assert(h.contains_timestamp(key.1));
        assert(growth::growth(h, key.1, true).contains(key.1));
        assert(growth::pays(count, h, key.1, true, rows, i));
        assert(!growth::missing(count, h, key.1, true, key.1, rows));
    }

    pub(in crate::pool::banked_lifo) open spec fn candidate(self) -> growth::Publication {
        if self.release.is_some() { self.release.unwrap().0.subject } else {
            let installed = self.comparison.roots.unwrap().1.value();
            (installed.identity.unwrap(), installed.publication.unwrap())
        }
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn counted(self, stack: &BankedLifo) -> bool {
        let ((instance, birth), source) = self.candidate();
        let id = source.binding.key.index;
        let count = stack.records@[id as int].ref_count();
        &&& stack.record_at(id)
        &&& source.binding.key == count.key() && instance == count.id()
        &&& source.initial_references() <= count.slot_catalog().1 + 1
        &&& growth::issued(self.published, source, birth)
    }
}

} // verus!
