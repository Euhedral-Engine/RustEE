// verus: proven
//! Publication rights for records installed as the cohort root.

use super::super::encoding::{Encoding, FIRST_EPOCH};
use super::super::references::ReferenceCount;
use super::super::word::{END, UNINITIALIZED};
use super::active_chain::EpochRegistration;
use super::backings::{BackingPred, BackingState, MemberHandle, MemberMode, RootHold};
use super::debt_calls::{DebtCommitted, DebtOrigin};
use super::epoch_word::EpochAdoption;
use super::metadata::MetadataKey;
use super::refs_model::{
    DebtDraft, EscrowRight, RecordPublication, ReferenceUnits, RootPublication,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

euhedral_weak_memory::objective_tokens!(cohort_roots {
    Instance,
    state,
    messages,
    adopted
});

mod receipts;
mod transactions;

pub(in crate::pool::banked_lifo) use receipts::{
    ClearedRoot, CohortCas, CohortPin, CohortRemoval, CohortSample, RootPinSource,
    RootZeroProgress, debt_on_head, registered_epoch,
};
pub use receipts::{CohortMessage, CohortTip, PublicationKey, RootClosure, exact_debt};
pub(in crate::pool::banked_lifo) use transactions::commit_predecessor;

verus! {

broadcast use group_thread_view_axioms;

pub(in crate::pool::banked_lifo) ghost enum CohortAction {
    Push,
    Remove,
    Admit,
    Drain,
    Clear,
}

impl CohortAction {
    pub(in crate::pool::banked_lifo) open spec fn dependent(self, encoding: Encoding, id: usize) -> bool {
        encoding.record_id(id) && (self == Self::Push || self == Self::Remove || self == Self::Clear)
    }

    pub(in crate::pool::banked_lifo) open spec fn allows(
        self, encoding: Encoding, previous: (u32, usize), next: (u32, usize),
    ) -> bool {
        match self {
            Self::Push => encoding.record_id(next.1) && next.1 != previous.1
                && (previous.0 > 0 || previous.1 == encoding.empty_id()) && next.0 == previous.0 + 1,
            Self::Remove => encoding.record_id(next.1) && next.1 != previous.1
                && previous.0 > 0 && next.0 == previous.0,
            Self::Admit => previous.0 > 0 && next.1 == previous.1 && next.0 + 1 == previous.0,
            Self::Drain => previous.0 > 0 && next.1 == previous.1 && next.0 == 0,
            Self::Clear => previous.0 == 0 && previous.1 != encoding.empty_id()
                && next == (0, encoding.empty_id()),
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn matches_admission(handle: MemberHandle, prior: CohortMessage, view: ThreadView, amount: u64) -> bool {
    if prior.publication.is_some() {
        let published = prior.publication.unwrap();
        let held = handle.value().record().unwrap();
        &&& handle.value().record().is_some()
        &&& held.acquired_for(published.binding.key, view, amount) && held.ordinary()
        &&& held.publication.value() == published
        &&& prior.identity == Some((held.publication.instance_id(), held.birth))
    } else {
        handle.value() == MemberMode::Direct(None)
    }
}

pub(in crate::pool::banked_lifo) tracked struct RootDependency<'a> {
    pub tracked count: &'a ReferenceCount,
    pub tracked raw: Option<&'a ReferenceUnits>,
    pub tracked member: Option<&'a MemberHandle>,
    pub ghost amount: u64,
}

impl<'a> RootDependency<'a> {
    pub(in crate::pool::banked_lifo) closed spec fn snapshot(self) -> Option<ReferenceUnits> {
        if self.raw.is_some() {
            Some(*self.raw.unwrap())
        } else if self.member.is_some() {
            self.member.unwrap().value().record()
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn for_backing(self, id: InstanceId) -> bool {
        &&& !(self.raw.is_some() && self.member.is_some())
        &&& self.member.is_some() ==> self.member.unwrap().instance_id() == id
    }

    pub(in crate::pool::banked_lifo) open spec fn acquired(
        self, registry: InstanceId, id: usize, view: ThreadView,
    ) -> bool {
        &&& self.count.wf()
        &&& self.count.key().registry == registry
        &&& self.count.key().index == id
        &&& self.snapshot().is_some()
        &&& self.snapshot().unwrap().acquired(self.count, view, self.amount)
    }

    pub(in crate::pool::banked_lifo) proof fn raw(
        tracked count: &'a ReferenceCount, tracked units: &'a ReferenceUnits, amount: u64,
    ) -> (tracked dependency: Self)
        ensures dependency.count == count, dependency.snapshot() == Some(*units),
            dependency.raw == Some(units), dependency.member.is_none(),
            dependency.amount == amount, forall|id: InstanceId| #[trigger] dependency.for_backing(id),
    {
        Self { count, raw: Some(units), member: None, amount }
    }

    pub(in crate::pool::banked_lifo) proof fn member(
        tracked count: &'a ReferenceCount, tracked member: &'a MemberHandle, amount: u64,
    ) -> (tracked dependency: Self)
        ensures dependency.count == count, dependency.snapshot() == member.value().record(),
            dependency.raw.is_none(), dependency.member == Some(member),
            dependency.amount == amount, dependency.for_backing(member.instance_id()),
    {
        Self { count, raw: None, member: Some(member), amount }
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_units<'b>(
        tracked &'b self, tracked registered: &'b BackingState, registry: InstanceId,
    ) -> (tracked units: &'b ReferenceUnits)
        requires self.snapshot().is_some(), self.for_backing(registry),
            BackingPred::well_formed(*registered, registry),
        ensures Some(*units) == self.snapshot(),
    {
        if self.raw.is_some() {
            *self.raw.tracked_borrow()
        } else {
            BackingPred::member_record(registered, *self.member.tracked_borrow())
        }
    }
}

pub(in crate::pool::banked_lifo) type RootProposal = (RootPublication, RootBudget, DebtDraft);

/// The structural reference of a counted epoch keeps its backing charge live.
pub tracked struct RootBudget {
    pub ghost published: euhedral_weak_memory::atomic_weak::AtomicPointsTo<u64>,
    pub tracked available: Option<ReferenceUnits>,
    pub tracked hold: Option<RootHold>,
    pub tracked escrow: EscrowRight,
}

impl RootBudget {
    pub(in crate::pool::banked_lifo) open spec fn units(self, available: u32) -> u64 {
        if self.hold.is_some() { available as u64 } else { (available as u64 + 1) as u64 }
    }

    pub(in crate::pool::banked_lifo) open spec fn describes(
        self, publication: RecordPublication, birth: nat, registry: InstanceId, available: u32, view: ThreadView,
    ) -> bool {
        let key = publication.binding.key;
        let count = self.units(available);
        &&& super::super::pin::growth::issued(self.published, publication, birth)
        &&& view.contains(publication.view)
        &&& self.escrow.instance_id() == key.refs.1 && self.escrow.key() == birth
        &&& publication.backed_by(registry)
        &&& self.hold.is_some() == publication.epoch.birth.is_some()
        &&& self.hold.is_some() ==> {
            let hold = self.hold.unwrap();
            let named = hold.element();
            &&& hold.instance_id() == registry
            &&& publication.epoch_backing == Some(registry)
            &&& named.record == key && named.birth == birth && named.origin == publication
            &&& named.charge.epoch == publication.epoch
            &&& Some(named.charge.pending) == publication.epoch_reset.pending
            &&& named.charge.number == key.index as int
        }
        &&& self.available.is_some() == (count > 0)
        &&& self.available.is_some() ==> {
            let units = self.available.unwrap();
            &&& units.acquired_for(key, view, count) && units.ordinary()
            &&& units.birth == birth && units.publication.value() == publication
        }
    }

    pub(in crate::pool::banked_lifo) proof fn forward(
        &self, publication: RecordPublication, birth: nat, registry: InstanceId, available: u32,
        before: ThreadView, after: ThreadView,
    )
        requires self.describes(publication, birth, registry, available, before), after.contains(before),
        ensures self.describes(publication, birth, registry, available, after),
    {
        if self.available.is_some() {
            self.available.unwrap().forward_for(publication.binding.key, before, after, self.units(available));
        }
    }

    pub(in crate::pool::banked_lifo) proof fn withdraw(
        tracked &mut self, publication: RecordPublication, birth: nat, registry: InstanceId,
        available: u32, taken: u32, view: ThreadView,
    ) -> (tracked unit: ReferenceUnits)
        requires
            old(self).describes(publication, birth, registry, available, view),
            0 < taken <= available,
        ensures
            final(self).describes(publication, birth, registry, (available - taken) as u32, view),
            final(self).hold == old(self).hold, final(self).escrow == old(self).escrow,
            unit.acquired_for(publication.binding.key, view, taken as u64), unit.ordinary(),
            unit.birth == birth && unit.publication.value() == publication,
    {
        let tracked mut units = self.available.tracked_take();
        let count = self.units(available);
        let tracked extracted;
        if taken as u64 == count {
            extracted = units;
        } else {
            extracted = units.split_for(publication.binding.key, view, count, taken as u64);
            self.available = Some(units);
        }
        extracted
    }

    pub(in crate::pool::banked_lifo) proof fn live<'a>(
        tracked &'a self, tracked backing: &'a BackingState, publication: RecordPublication, birth: nat,
        registry: InstanceId, available: u32, view: ThreadView,
    ) -> (tracked backed: (&'a ReferenceUnits, Ghost<u64>))
        requires
            self.describes(publication, birth, registry, available, view), BackingPred::moving_well(*backing, registry),
        ensures
            backed.0.acquired_for(publication.binding.key, view, backed.1@),
            backed.0.birth == birth, backed.0.publication.value() == publication,
    {
        if self.available.is_some() {
            (self.available.tracked_borrow(), Ghost(self.units(available)))
        } else {
            let tracked structural = BackingPred::root_unit(backing, self.hold.tracked_borrow());
            structural.forward_for(publication.binding.key, publication.view, view, 1);
            (structural, Ghost(1u64))
        }
    }

    pub(in crate::pool::banked_lifo) proof fn retire(
        tracked self, tracked state: &mut BackingState, publication: RecordPublication, birth: nat,
        registry: InstanceId, available: u32, view: ThreadView,
    ) -> (tracked released: (ReferenceUnits, EscrowRight))
        requires
            self.describes(publication, birth, registry, available, view),
            BackingPred::mid_formed(*old(state), registry),
        ensures
            BackingPred::mid_formed(*final(state), registry), final(state).0 == old(state).0,
            final(state).1.0.value().entering == old(state).1.0.value().entering,
            released.0.acquired_for(publication.binding.key, view, (available as u64 + 1) as u64),
            released.0.birth == birth && released.0.publication.value() == publication,
            released.0.ordinary(), released.1 == self.escrow,
    {
        if self.hold.is_some() {
            let tracked hold = self.hold.tracked_unwrap();
            let tracked mut structural = BackingPred::drop_root(state, hold);
            structural.forward_for(publication.binding.key, publication.view, view, 1);
            if self.available.is_some() {
                let tracked spendable = self.available.tracked_unwrap();
                structural.join_for(spendable, publication.binding.key, view, 1, available as u64);
            }
            (structural, self.escrow)
        } else {
            (self.available.tracked_unwrap(), self.escrow)
        }
    }
}


pub ghost struct CohortRecords {
    pub used: Map<PublicationKey, RootPublication>,
    pub root: Option<PublicationKey>,
    pub budget: Option<RootBudget>,
    pub backing: InstanceId,
    pub inline: bool,
    pub inline_tip: Option<CohortTip>,
    pub tips: Map<PublicationKey, CohortTip>,
    pub adoptions: Map<EpochRegistration, (nat, EpochAdoption)>,
    pub closure: Option<RootClosure>,
    pub messages: Map<nat, CohortMessage>,
    pub debts: Map<PublicationKey, DebtCommitted>,
    pub debt_registry: InstanceId,
    pub cohort_location: vstd::cell::CellId,
}

pub open spec fn has_predecessor(record: RecordPublication) -> bool {
    record.fields.debt.point.hist().get_value(record.fields.debt.last)
        != Some(super::super::record::NO_DEBT as u64)
}

pub open spec fn candidate_key(candidate: RootPublication) -> PublicationKey {
    (candidate.instance_id(), candidate.key())
}

pub(in crate::pool::banked_lifo) open spec fn belongs_to(candidate: RootPublication, registry: InstanceId, id: usize) -> bool {
    let key = candidate.value().binding.key;
    &&& !key.is_epoch
    &&& key.index == id
    &&& key.registry == registry
    &&& key.refs.1 == candidate.instance_id()
}

pub(in crate::pool::banked_lifo) open spec fn registered_publication(
    publication: RecordPublication, keys: Map<nat, MetadataKey>,
) -> bool {
    let key = publication.binding.key;
    let index = key.index as nat;
    keys.dom().contains(index) && keys[index] == key
}

impl CohortRecords {
    pub(in crate::pool::banked_lifo) open spec fn new_record(
        encoding: Encoding, previous: usize, next: (u32, usize), registry: InstanceId,
        proposed: Option<RootPublication>, view: ThreadView,
    ) -> bool {
        &&& proposed.is_some() == (encoding.record_id(next.1) && previous != next.1)
        &&& proposed.is_some() ==> {
            let publication = proposed.unwrap().value();
            &&& belongs_to(proposed.unwrap(), registry, next.1)
            &&& publication.fields.birth.point.hist().value(publication.fields.birth.last) == next.0
            &&& publication.fields.slot.point.hist().contains_timestamp(publication.fields.slot.last)
            &&& view.contains(publication.view)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn registered(self, keys: Map<nat, MetadataKey>) -> bool {
        self.publication().is_some() ==> registered_publication(self.publication().unwrap(), keys)
    }

    pub(in crate::pool::banked_lifo) open spec fn proposed_root(
        encoding: Encoding, previous: (u32, usize), next: (u32, usize), registry: InstanceId,
        action: CohortAction, proposal: Option<RootProposal>, view: ThreadView, backing: InstanceId,
    ) -> bool {
        &&& action.allows(encoding, previous, next)
        &&& Self::new_record(encoding, previous.1, next, registry,
            if proposal.is_some() { Some(proposal.unwrap().0) } else { None }, view)
        &&& proposal.is_some() ==> {
            let (right, budget, draft) = proposal.unwrap();
            &&& budget.describes(right.value(), right.key(), backing, next.0, view)
            &&& draft.instance_id() == right.instance_id() && draft.key() == right.key()
            &&& draft.paired() && draft.value() == right.value()
            &&& right.value().fields.debt.point.hist().get_value(right.value().fields.debt.last) ==
                Some(if action == CohortAction::Push && previous.1 != encoding.empty_id() {
                    previous.1 as u64
                } else { super::super::record::NO_DEBT as u64 })
            &&& right.value().fields.birth.point.hist().contains_timestamp(right.value().fields.birth.last)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn budget_matches_pair(
        self, encoding: Encoding, pair: (u32, usize), view: ThreadView,
    ) -> bool {
        &&& self.budget.is_some() == encoding.record_id(pair.1)
        &&& self.budget.is_some() ==> {
            &&& self.publication().is_some()
            &&& self.budget.unwrap().describes(self.publication().unwrap(), self.root.unwrap().1, self.backing, pair.0, view)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn budget_matches(
        self, encoding: Encoding, word: u64, view: ThreadView,
    ) -> bool {
        if word == UNINITIALIZED {
            self.budget.is_none()
        } else {
            exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                && #[trigger] encoding.word(pair.0, pair.1) == word && self.budget_matches_pair(encoding, pair, view)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn recover_budget(
        &self, encoding: Encoding, word: u64, pair: (u32, usize), view: ThreadView,
    )
        requires
            encoding.wf(), word != UNINITIALIZED, self.budget_matches(encoding, word, view),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word,
        ensures self.budget_matches_pair(encoding, pair, view),
    {
        let prior = choose|prior: (u32, usize)| encoding.valid(prior.0, prior.1)
            && #[trigger] encoding.word(prior.0, prior.1) == word && self.budget_matches_pair(encoding, prior, view);
        encoding.same_word(prior, pair);
    }

    pub(in crate::pool::banked_lifo) proof fn record_budget(
        &self, encoding: Encoding, word: u64, pair: (u32, usize), view: ThreadView,
    )
        requires self.budget_matches_pair(encoding, pair, view),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word, word != UNINITIALIZED,
        ensures self.budget_matches(encoding, word, view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn forward_budget(
        &self, encoding: Encoding, word: u64, before: ThreadView, after: ThreadView,
    )
        requires self.budget_matches(encoding, word, before), after.contains(before),
        ensures self.budget_matches(encoding, word, after),
    {
        if word != UNINITIALIZED {
            let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                && #[trigger] encoding.word(pair.0, pair.1) == word && self.budget_matches_pair(encoding, pair, before);
            if self.budget.is_some() {
                self.budget.unwrap().forward(self.publication().unwrap(), self.root.unwrap().1, self.backing, pair.0, before, after);
            }
            self.record_budget(encoding, word, pair, after);
        }
    }

    pub open spec fn publication(self) -> Option<RecordPublication> {
        if self.root.is_some() { Some(self.used[self.root.unwrap()].value()) } else { None }
    }

    pub open spec fn current_tip(self) -> CohortTip {
        if self.root.is_some() { self.tips[self.root.unwrap()] }
        else if self.inline { self.inline_tip.unwrap() }
        else { (END, None) }
    }

    pub open spec fn binds_tip(self, message: CohortMessage) -> bool {
        if message.identity.is_some() {
            let key = message.identity.unwrap();
            self.tips.dom().contains(key) && self.tips[key] == message.tip
        } else if message.inline {
            self.inline_tip == Some(message.tip)
        } else {
            message.tip == (END, None)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn debts_on_head(
        self, encoding: Encoding, keys: Map<nat, MetadataKey>, backing: InstanceId,
        epochs: Map<nat, MetadataKey>, inline: EpochRegistration,
    ) -> bool {
        forall|stamp: PublicationKey| #[trigger] self.debts.dom().contains(stamp) ==>
            debt_on_head(self.debts[stamp].value(), encoding, keys, backing, epochs, inline)
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_debts_on_head(
        self, previous: Self, receipt: DebtCommitted, encoding: Encoding, keys: Map<nat, MetadataKey>,
        backing: InstanceId, epochs: Map<nat, MetadataKey>, inline: EpochRegistration,
    )
        requires previous.debts_on_head(encoding, keys, backing, epochs, inline),
            self.debts == previous.debts.insert(receipt.key(), receipt),
            debt_on_head(receipt.value(), encoding, keys, backing, epochs, inline),
        ensures self.debts_on_head(encoding, keys, backing, epochs, inline),
    {
        assert forall|stamp: PublicationKey| #[trigger] self.debts.dom().contains(stamp)
            implies debt_on_head(self.debts[stamp].value(), encoding, keys, backing, epochs, inline) by {
            if stamp != receipt.key() {
                assert(previous.debts.dom().contains(stamp));
            }
        }
    }

    pub open spec fn debt_for(self, identity: Option<PublicationKey>) -> Option<DebtOrigin> {
        if identity.is_some() && self.debts.dom().contains(identity.unwrap()) {
            Some(self.debts[identity.unwrap()].value())
        } else { None }
    }

    pub open spec fn snapshot(self, word: u64, view: ThreadView) -> CohortMessage {
        CohortMessage {
            word, view, identity: self.root, publication: self.publication(),
            inline: self.inline, tip: self.current_tip(), closure: self.closure, debt: self.debt_for(self.root),
        }
    }

    pub(in crate::pool::banked_lifo) proof fn describe_word(
        &self, encoding: Encoding, registry: InstanceId, word: u64, view: ThreadView,
    )
        requires self.matches_word(encoding, registry, word), self.seen(view), word != UNINITIALIZED,
        ensures self.snapshot(word, view).decoded(encoding, registry),
    {
        let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
            && #[trigger] encoding.word(pair.0, pair.1) == word && self.matches(encoding, registry, pair.1);
        self.describe_snapshot(encoding, registry, pair, view);
    }

    pub(in crate::pool::banked_lifo) proof fn describe_snapshot(
        &self, encoding: Encoding, registry: InstanceId, pair: (u32, usize), view: ThreadView,
    )
        requires self.matches(encoding, registry, pair.1), self.seen(view),
        ensures self.snapshot(encoding.word(pair.0, pair.1), view).describes(encoding, registry, pair),
    {
    }

    pub(in crate::pool::banked_lifo) open spec fn seen(self, view: ThreadView) -> bool {
        &&& self.root.is_some() ==> view.contains(self.used[self.root.unwrap()].value().view)
        &&& self.closure.is_some() ==> view.contains(self.closure.unwrap().view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(&self, before: ThreadView, after: ThreadView)
        requires self.seen(before), after.contains(before),
        ensures self.seen(after),
    {
    }

    pub(in crate::pool::banked_lifo) open spec fn matches(
        self, encoding: Encoding, registry: InstanceId, id: usize,
    ) -> bool {
        &&& self.root.is_some() == encoding.record_id(id)
        &&& self.inline == (id == super::super::encoding::FIRST_EPOCH)
        &&& self.inline ==> self.inline_tip.is_some()
        &&& self.root.is_some() ==> {
            let key = self.root.unwrap();
            &&& self.used.dom().contains(key)
            &&& candidate_key(self.used[key]) == key
            &&& belongs_to(self.used[key], registry, id)
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn matches_word(
        self, encoding: Encoding, registry: InstanceId, word: u64,
    ) -> bool {
        if word == UNINITIALIZED {
            self.matches(encoding, registry, encoding.empty_id())
        } else {
            exists|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                && #[trigger] encoding.word(pair.0, pair.1) == word
                && self.matches(encoding, registry, pair.1)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_after_adoption(
        &self, prior: Self, encoding: Encoding, registry: InstanceId, word: u64, view: ThreadView,
    )
        requires
            *self == (Self { adoptions: self.adoptions, ..prior }),
            prior.matches_word(encoding, registry, word),
            prior.budget_matches(encoding, word, view),
        ensures self.matches_word(encoding, registry, word), self.budget_matches(encoding, word, view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_after_message(
        &self, prior: Self, encoding: Encoding, registry: InstanceId, word: u64, view: ThreadView,
    )
        requires
            *self == (Self { messages: self.messages, ..prior }),
            prior.matches_word(encoding, registry, word),
            prior.budget_matches(encoding, word, view),
            prior.seen(view),
        ensures
            self.matches_word(encoding, registry, word),
            self.budget_matches(encoding, word, view),
            self.seen(view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn recover_match(
        &self, encoding: Encoding, registry: InstanceId, word: u64, pair: (u32, usize),
    )
        requires
            encoding.wf(), word != UNINITIALIZED, self.matches_word(encoding, registry, word),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word,
        ensures self.matches(encoding, registry, pair.1),
    {
        let prior = choose|prior: (u32, usize)| encoding.valid(prior.0, prior.1)
            && #[trigger] encoding.word(prior.0, prior.1) == word
            && self.matches(encoding, registry, prior.1);
        encoding.same_word(prior, pair);
    }

    pub(in crate::pool::banked_lifo) proof fn record_match(
        &self, encoding: Encoding, registry: InstanceId, word: u64, pair: (u32, usize),
    )
        requires
            word != UNINITIALIZED, self.matches(encoding, registry, pair.1),
            encoding.valid(pair.0, pair.1), encoding.word(pair.0, pair.1) == word,
        ensures self.matches_word(encoding, registry, word),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn before_initialization(self, encoding: Encoding, registry: InstanceId, view: ThreadView)
        requires encoding.wf(), self.matches_word(encoding, registry, UNINITIALIZED), self.budget_matches(encoding, UNINITIALIZED, view),
        ensures self.root.is_none(), self.budget.is_none(), !self.inline,
    {
    }

    pub(in crate::pool::banked_lifo) proof fn begin(
        &self, encoding: Encoding, registry: InstanceId, view: ThreadView,
    )
        requires encoding.wf(), self.used.dom().is_empty(), self.root.is_none(), self.budget.is_none(), !self.inline,
        ensures self.matches_word(encoding, registry, UNINITIALIZED), self.budget_matches(encoding, UNINITIALIZED, view),
    {
    }

}

} // verus!

tokenized_state_machine! {
    cohort_roots {
        fields {
            #[sharding(constant)]
            pub head_tag: (Option<InstanceId>, nat),
            #[sharding(variable)]
            pub state: CohortRecords,
            #[sharding(storage_map)]
            pub consumed: Map<PublicationKey, RootPublication>,
            #[sharding(storage_option)]
            pub budget: Option<RootBudget>,
            #[sharding(persistent_map)]
            pub messages: Map<nat, CohortMessage>,
            #[sharding(persistent_map)]
            pub adopted: Map<EpochRegistration, nat>,
            #[sharding(storage_map)]
            pub bindings: Map<EpochRegistration, EpochAdoption>,
            #[sharding(storage_map)]
            pub debts: Map<PublicationKey, DebtCommitted>,
        }

        #[invariant]
        pub fn exact_rights(&self) -> bool {
            &&& self.consumed == self.state.used
            &&& self.debts == self.state.debts
            &&& forall|key: PublicationKey| #[trigger] self.debts.dom().contains(key) ==> {
                let receipt = self.debts[key];
                &&& receipt.key() == key
                &&& receipt.instance_id() == self.state.debt_registry
                &&& self.consumed.dom().contains(key)
                &&& receipt.value().candidate == self.consumed[key].value()
                &&& receipt.value().install.before.loc() == self.state.cohort_location
                &&& receipt.value().install.after.loc() == self.state.cohort_location
                &&& receipt.value().installed()
            }
            &&& self.budget == self.state.budget
            &&& self.messages == self.state.messages
            &&& self.adopted.dom() == self.state.adoptions.dom()
            &&& self.bindings.dom() == self.state.adoptions.dom()
            &&& forall|epoch: EpochRegistration| #[trigger] self.adopted.dom().contains(epoch) ==>
                self.state.adoptions[epoch] == (self.adopted[epoch], self.bindings[epoch])
                && self.bindings[epoch].binding.instance_id() == epoch.pending
                && self.bindings[epoch].binding.value().attachment == self.head_tag.0
                && self.bindings[epoch].binding.value().ordinal == self.head_tag.1
                && self.bindings[epoch].present.instance_id() == epoch.presence
                && self.bindings[epoch].present.element() == epoch.reset_at
                && self.adopted[epoch] == epoch.reset_at + 1
            &&& self.state.tips.dom() == self.consumed.dom()
            &&& self.state.root.is_some() ==> self.state.tips.dom().contains(self.state.root.unwrap())
            &&& (self.state.inline ==> self.state.inline_tip.is_some() && self.state.root.is_none())
            &&& forall|key: PublicationKey| #[trigger] self.consumed.dom().contains(key) ==>
                candidate_key(self.consumed[key]) == key
        }

        #[invariant]
        pub fn tips_are_immutable(&self) -> bool {
            forall|at: nat| #[trigger] self.messages.dom().contains(at) ==>
                self.state.binds_tip(self.messages[at])
                && (self.messages[at].identity.is_some() ==> self.consumed.dom().contains(self.messages[at].identity.unwrap()))
                && self.messages[at].describes_debt(self.state.cohort_location)
                && self.messages[at].debt == self.state.debt_for(self.messages[at].identity)
        }

        init! {
            start(backing: InstanceId, debt_registry: InstanceId, cohort_location: vstd::cell::CellId, head_tag: (Option<InstanceId>, nat)) {
                let records = CohortRecords {
                    used: Map::empty(), root: None, budget: None, messages: Map::empty(), backing,
                    debts: Map::empty(), debt_registry, cohort_location,
                    inline: false, inline_tip: None, tips: Map::empty(), adoptions: Map::empty(), closure: None,
                };
                init head_tag = head_tag;
                init state = records;
                init consumed = Map::empty();
                init budget = None;
                init messages = Map::empty();
                init adopted = Map::empty();
                init bindings = Map::empty();
                init debts = Map::empty();
            }
        }

        transition! {
            publish(publication: RootPublication, tip: CohortTip) {
                require(pre.state.closure.is_none());
                let key = candidate_key(publication);
                require(!pre.state.used.dom().contains(key));
                deposit consumed += [key => publication];
                update state = CohortRecords {
                    used: pre.state.used.insert(key, publication), root: Some(key),
                    tips: pre.state.tips.insert(key, tip), inline: false, closure: None, ..pre.state
                };
            }
        }

        transition! {
            begin_inline(tip: CohortTip) {
                require(!pre.state.inline && pre.state.inline_tip.is_none());
                require(pre.state.root.is_none());
                update state = CohortRecords { inline: true, inline_tip: Some(tip), ..pre.state };
            }
        }

        transition! {
            clear() {
                require(pre.state.closure.is_none() || pre.state.adoptions.dom().contains(pre.state.closure.unwrap().epoch));
                update state = CohortRecords { root: None, inline: false, closure: None, ..pre.state };
            }
        }

        transition! {
            take_budget(units: RootBudget) {
                require(pre.state.budget == Some(units));
                withdraw budget -= Some(units);
                update state = CohortRecords { budget: None, ..pre.state };
            }
        }

        transition! {
            put_budget(units: RootBudget) {
                require(pre.state.budget.is_none());
                deposit budget += Some(units);
                update state = CohortRecords { budget: Some(units), ..pre.state };
            }
        }

        #[inductive(take_budget)]
        fn take_budget_inductive(pre: Self, post: Self, units: RootBudget) {}

        #[inductive(put_budget)]
        fn put_budget_inductive(pre: Self, post: Self, units: RootBudget) {}

        transition! {
            remember_debt(receipt: DebtCommitted) {
                let key = receipt.key();
                require(pre.state.root == Some(key) && !pre.state.debts.dom().contains(key));
                require(pre.state.used.dom().contains(key));
                require(receipt.instance_id() == pre.state.debt_registry);
                require(receipt.value().candidate == pre.state.used[key].value());
                require(receipt.value().installed());
                require(receipt.value().install.before.loc() == pre.state.cohort_location);
                require(receipt.value().install.after.loc() == pre.state.cohort_location);
                require forall|at: nat| #[trigger] pre.state.messages.dom().contains(at) ==>
                    pre.state.messages[at].identity != Some(key);
                deposit debts += [key => receipt];
                update state = CohortRecords { debts: pre.state.debts.insert(key, receipt), ..pre.state };
            }
        }

        #[inductive(remember_debt)]
        fn remember_debt_inductive(pre: Self, post: Self, receipt: DebtCommitted) {
            assert forall|at: nat| #[trigger] post.messages.dom().contains(at) implies
                post.messages[at].debt == post.state.debt_for(post.messages[at].identity) by {
                assert(pre.state.messages.dom().contains(at));
            }
        }

        property! {
            unused_publication(key: PublicationKey) {
                require(!pre.state.used.dom().contains(key));
                assert(!pre.state.debts.dom().contains(key));
                assert forall|at: nat| #[trigger] pre.state.messages.dom().contains(at) ==>
                    pre.state.messages[at].identity != Some(key);
            }
        }

        property! {
            observed_debt(at: nat, message: CohortMessage) {
                have messages >= [at => message];
                require(message.debt.is_some());
                let key = message.identity.unwrap();
                guard debts >= [key => pre.state.debts[key]];
                assert(message.identity.is_some());
                assert(pre.state.debts.dom().contains(key));
                assert(Some(pre.state.debts[key].value()) == message.debt);
                assert(pre.state.debts[key].key() == key && pre.state.debts[key].instance_id() == pre.state.debt_registry);
            }
        }

        transition! {
            write_message(at: nat, word: u64, view: ThreadView) {
                require(!pre.state.messages.dom().contains(at));
                let message = pre.state.snapshot(word, view);
                require(message.describes_debt(pre.state.cohort_location));
                add messages (union)= [at => message];
                update state = CohortRecords { messages: pre.state.messages.insert(at, message), ..pre.state };
            }
        }

        transition! {
            read_message(at: nat) {
                require(pre.state.messages.dom().contains(at));
                add messages (union)= [at => pre.state.messages[at]];
            }
        }

        #[inductive(write_message)]
        fn write_message_inductive(pre: Self, post: Self, at: nat, word: u64, view: ThreadView) {
            if pre.state.root.is_some() {
                assert(pre.state.tips.dom().contains(pre.state.root.unwrap()));
            }
            assert(pre.state.binds_tip(pre.state.snapshot(word, view)));
            assert(post.messages =~= post.state.messages);
        }

        #[inductive(read_message)]
        fn read_message_inductive(pre: Self, post: Self, at: nat) {
            assert(pre.messages[at] == pre.state.messages[at]);
            assert(post.messages =~= pre.messages);
        }

        property! {
            used_right(key: PublicationKey, publication: RootPublication) {
                require(pre.state.used.dom().contains(key));
                require(pre.state.used[key] == publication);
                guard consumed >= [key => publication];
                assert(candidate_key(publication) == key);
            }
        }

        #[inductive(start)]
        fn start_inductive(post: Self, backing: InstanceId, debt_registry: InstanceId, cohort_location: vstd::cell::CellId, head_tag: (Option<InstanceId>, nat)) {}

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, publication: RootPublication, tip: CohortTip) {
            assert(post.state.tips.dom() =~= post.consumed.dom());
            assert forall|at: nat| #[trigger] post.messages.dom().contains(at) implies
                post.state.binds_tip(post.messages[at]) by {
                assert(pre.state.binds_tip(pre.messages[at]));
                if pre.messages[at].identity.is_some() {
                    assert(pre.state.tips.dom().contains(pre.messages[at].identity.unwrap()));
                }
            }
        }

        #[inductive(begin_inline)]
        fn begin_inline_inductive(pre: Self, post: Self, tip: CohortTip) {}

        transition! {
            adopt(epoch: EpochRegistration, at: nat, binding: EpochAdoption) {
                require(!pre.state.adoptions.dom().contains(epoch));
                require(binding.binding.instance_id() == epoch.pending);
                require(binding.binding.value().attachment == pre.head_tag.0);
                require(binding.binding.value().ordinal == pre.head_tag.1);
                require(binding.present.instance_id() == epoch.presence);
                require(binding.present.element() == epoch.reset_at);
                require(at == epoch.reset_at + 1);
                add adopted (union)= [epoch => at];
                deposit bindings += [epoch => binding];
                update state = CohortRecords { adoptions: pre.state.adoptions.insert(epoch, (at, binding)), ..pre.state };
            }
        }

        #[inductive(adopt)]
        fn adopt_inductive(pre: Self, post: Self, epoch: EpochRegistration, at: nat, binding: EpochAdoption) {
            assert(post.adopted.dom() =~= post.state.adoptions.dom());
            assert(post.bindings.dom() =~= post.state.adoptions.dom());
        }

        property! {
            adopted_binding(epoch: EpochRegistration, binding: EpochAdoption) {
                require(pre.state.adoptions.dom().contains(epoch));
                require(pre.state.adoptions[epoch].1 == binding);
                guard bindings >= [epoch => binding];
                assert(binding.binding.instance_id() == epoch.pending);
                assert(binding.binding.value().attachment == pre.head_tag.0);
                assert(binding.binding.value().ordinal == pre.head_tag.1);
                assert(binding.present.instance_id() == epoch.presence);
                assert(binding.present.element() == epoch.reset_at);
            }
        }

        property! {
            live_budget(units: RootBudget) {
                require(pre.state.budget == Some(units));
                guard budget >= Some(units);
            }
        }

        transition! {
            acknowledge_adoption(epoch: EpochRegistration, at: nat) {
                require(pre.state.adoptions.dom().contains(epoch));
                require(pre.state.adoptions[epoch].0 == at);
                add adopted (union)= [epoch => at];
            }
        }

        #[inductive(acknowledge_adoption)]
        fn acknowledge_adoption_inductive(pre: Self, post: Self, epoch: EpochRegistration, at: nat) {
            assert(pre.adopted.dom().contains(epoch));
            assert(pre.adopted[epoch] == at);
            assert(post.adopted =~= pre.adopted);
        }

        property! {
            observed_adoption(epoch: EpochRegistration, at: nat) {
                have adopted >= [epoch => at];
                assert(pre.state.adoptions.dom().contains(epoch));
                assert(at == epoch.reset_at + 1);
            }
        }

        #[invariant]
        pub fn closed_until_adopted(&self) -> bool {
            forall|at: nat| #[trigger] self.messages.dom().contains(at) && self.messages[at].closure.is_some()
                ==> self.state.closure == self.messages[at].closure
                    || self.state.adoptions.dom().contains(self.messages[at].closure.unwrap().epoch)
        }

        transition! {
            close(closure: RootClosure) {
                require(pre.state.closure.is_none());
                require(!pre.state.adoptions.dom().contains(closure.epoch));
                update state = CohortRecords { closure: Some(closure), ..pre.state };
            }
        }

        #[inductive(close)]
        fn close_inductive(pre: Self, post: Self, closure: RootClosure) {}

        property! {
            observed_closure(at: nat, message: CohortMessage) {
                have messages >= [at => message];
                require(message.closure.is_some());
                assert(pre.state.closure == message.closure ||
                    pre.state.adoptions.dom().contains(message.closure.unwrap().epoch));
            }
        }

        property! {
            agree_message(at: nat, first: CohortMessage, second: CohortMessage) {
                have messages >= [at => first];
                have messages >= [at => second];
                assert(first == second);
            }
        }

        property! {
            recorded_message(at: nat, message: CohortMessage) {
                have messages >= [at => message];
                assert(pre.state.messages.get(at) == Some(message));
            }
        }

        property! {
            observed_tip(at: nat, message: CohortMessage) {
                have messages >= [at => message];
                assert(pre.state.binds_tip(message));
            }
        }

        #[inductive(clear)]
        fn clear_inductive(pre: Self, post: Self) {}
    }
}
