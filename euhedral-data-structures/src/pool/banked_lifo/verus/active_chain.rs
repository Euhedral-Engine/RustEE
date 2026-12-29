// verus: proven
//! Link ownership and pending membership while an epoch is rooted.

use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

euhedral_weak_memory::objective_tokens!(root_chain_storage { Instance, state });
use super::super::word::END;
use vstd::tokens::InstanceId;

use super::super::encoding::Encoding;
use super::backings::{
    BackingPred, BackingState, MemberHandle, MemberId, MemberKey, MemberMode, ReleasedBacking,
    RootHold, positive_units, released_for,
};
use super::chain::{ChainEdit, LinkDirectory, OwnedChain, owns_write, publication_in, top};
use super::epoch_refs::EpochIdentity;
use super::epoch_word::EpochReset;
use super::link_model::{LinkOwner, SeenLink};
use super::pending::{
    BackedDrain, BackedPop, DrainEntitlement, MemberIssue, PendingEpoch, PendingPop,
};
use super::refs_model::RecordPublication;
use super::refs_model::ReferenceUnits;
use super::root_records::{CohortAction, CohortTip, RootProposal, cohort_roots};

verus! {

pub ghost struct EpochRegistration {
    pub presence: InstanceId,
    pub reset_at: nat,
    pub cursor_point: AtomicPointsTo<u64>,
    pub inline_reset: Option<EpochReset>,
    pub identity: EpochIdentity,
    pub pending: InstanceId,
    pub domain: (LinkDirectory, u32),
}

impl EpochRegistration {
    pub(in crate::pool::banked_lifo) open spec fn from_record(record: RecordPublication) -> Self {
        Self {
            identity: record.epoch,
            presence: record.epoch_reset.presence,
            reset_at: record.epoch_reset.cursor.last,
            cursor_point: record.epoch_reset.cursor.point,
            inline_reset: if record.epoch.birth.is_none() { Some(record.epoch_reset) } else { None },
            pending: record.epoch_reset.pending.unwrap(),
            domain: record.epoch_reset.domain.unwrap(),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn described_by(record: RecordPublication) -> bool {
        &&& record.epoch_reset.pending.is_some()
        &&& record.epoch_reset.domain.is_some()
        &&& record.epoch_reset.birth == record.epoch.birth
    }

    pub(in crate::pool::banked_lifo) open spec fn cursor_visible(self, view: ThreadView) -> bool {
        &&& self.cursor_point.get_timestamp(view).is_some()
        &&& self.cursor_point.get_timestamp(view).unwrap() > self.reset_at
    }

    pub(in crate::pool::banked_lifo) proof fn forward_cursor(self, seen: ThreadView, after: ThreadView)
        requires self.cursor_visible(seen), after.contains(seen),
        ensures self.cursor_visible(after),
    {
        self.cursor_point.get_timestamp_monotonic(after, seen);
    }

    pub(in crate::pool::banked_lifo) open spec fn registered(self, pending: PendingEpoch) -> bool {
        &&& pending.wf()
        &&& pending.epoch() == self.identity
        &&& pending.instance() == self.pending
        &&& pending.domain() == self.domain
    }
}

pub(in crate::pool::banked_lifo) tracked struct RootChain {
    pub tracked dormant: Option<PendingEpoch>,
    pub tracked active: Option<ActiveChain>,
    pub ghost detached: Option<(EpochRegistration, CohortTip)>,
}

impl RootChain {
    pub(in crate::pool::banked_lifo) open spec fn vacant(self) -> bool {
        self.dormant.is_none() && self.active.is_none() && self.detached.is_none()
    }

    pub(in crate::pool::banked_lifo) open spec fn order(self) -> Seq<u32> {
        if self.active.is_some() { self.active.unwrap().chain.order } else { Seq::empty() }
    }

    pub(in crate::pool::banked_lifo) open spec fn entries(self) -> Seq<(u32, Option<nat>)> {
        if self.active.is_some() { self.active.unwrap().chain.entries() } else { Seq::empty() }
    }

    /// Admission changes the number of reservations only. The successful removal
    /// observes the chain at its own update, including any intervening push.
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn transferred(
        self, action: CohortAction, updated: Self, incoming: Option<LinkOwner>, taken: Option<LinkOwner>,
    ) -> bool {
        let before = self.entries();
        let after = updated.entries();
        match action {
            CohortAction::Push => {
                &&& incoming.is_some()
                &&& after == seq![(updated.tip().0, incoming.unwrap().stamp())] + before
            },
            CohortAction::Remove => {
                &&& before.len() > 0 && taken.is_some()
                &&& before[0] == (self.tip().0, taken.unwrap().stamp())
                &&& after == before.drop_first()
            },
            CohortAction::Admit | CohortAction::Drain => before == after,
            CohortAction::Clear => before.len() == 0 && after.len() == 0,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn available_order(self) -> Seq<u32> {
        self.order().skip((self.order().len() - self.unreserved()) as int)
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn applied(
        self, action: CohortAction, after: Self,
    ) -> bool {
        let before = self.order();
        let next = after.order();
        let suffix = self.available_order();
        let available = after.available_order();
        &&& before.no_duplicates() && next.no_duplicates()
        &&& matches!(action, CohortAction::Remove | CohortAction::Clear) ==> available == suffix
        &&& match action {
            CohortAction::Push => {
                &&& next == seq![after.tip().0] + before
                &&& !suffix.contains(after.tip().0)
                &&& available.len() == suffix.len() + 1
                &&& available.drop_first() == suffix
                &&& suffix.len() <= before.len()
                &&& (available[0] == after.tip().0) == (suffix.len() == before.len())
                &&& before == suffix ==> available == next
            },
            CohortAction::Admit => {
                &&& next == before && suffix.len() > 0
                &&& available == suffix.drop_first()
            },
            CohortAction::Remove => {
                &&& before.len() > suffix.len()
                &&& before[0] == self.tip().0
                &&& next == before.drop_first()
                &&& available == suffix
            },
            CohortAction::Drain => {
                &&& next == before
                &&& available.len() == 0
                &&& suffix == next.skip(after.active.unwrap().pending.pending() as int)
            },
            CohortAction::Clear => before.len() == 0 && next.len() == 0,
        }
    }

    proof fn project_applied(self, action: CohortAction, after: Self)
        requires
            self.order().no_duplicates(), after.order().no_duplicates(),
            self.unreserved() <= self.order().len(),
            after.unreserved() <= after.order().len(),
            match action {
                CohortAction::Push => after.order() == seq![after.tip().0] + self.order()
                    && after.unreserved() == self.unreserved() + 1,
                CohortAction::Admit => after.order() == self.order()
                    && after.unreserved() + 1 == self.unreserved(),
                CohortAction::Remove => after.order() == self.order().drop_first()
                    && self.order().len() > self.unreserved()
                    && self.order()[0] == self.tip().0 && after.unreserved() == self.unreserved(),
                CohortAction::Drain => after.order() == self.order()
                    && after.unreserved() == 0
                    && self.order().len() == self.unreserved() + after.active.unwrap().pending.pending(),
                CohortAction::Clear => self.order().len() == 0 && after.order().len() == 0,
            },
        ensures self.applied(action, after),
    {
        reveal(RootChain::applied);
        match action {
            CohortAction::Push => {
                assert(after.available_order().drop_first() =~= self.available_order());
                // A push extends the physical chain without changing how many links
                // are promised to earlier pops. Those pops can now take the new tip.
                let skipped = self.order().len() - self.unreserved();
                assert(after.available_order()[0] == after.order()[skipped]);
                if skipped > 0 {
                    assert(after.order()[skipped] != after.order()[0]);
                }
                if self.available_order().contains(after.tip().0) {
                    let i = choose|i: int| 0 <= i < self.available_order().len()
                        && self.available_order()[i] == after.tip().0;
                    let j = self.order().len() - self.unreserved() + i;
                    assert(self.order()[j] == after.tip().0);
                    assert(after.order()[j + 1] != after.order()[0]);
                }
                if self.order() == self.available_order() {
                    assert(after.available_order() =~= after.order());
                }
            },
            CohortAction::Admit => assert(after.available_order() =~= self.available_order().drop_first()),
            CohortAction::Remove | CohortAction::Clear => assert(after.available_order() =~= self.available_order()),
            _ => {},
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn unreserved(self) -> nat {
        if self.active.is_some() && self.active.unwrap().pending.cut().is_none() {
            let active = self.active.unwrap();
            (active.chain.order.len() - active.pending.pending()) as nat
        } else {
            0
        }
    }

    pub(in crate::pool::banked_lifo) proof fn project_unreserved(
        self, registration: EpochRegistration, available: u32, view: ThreadView,
    )
        requires self.ready(registration, available, view),
        ensures self.unreserved() == available,
    {}

    pub(in crate::pool::banked_lifo) open spec fn tip(self) -> CohortTip {
        if self.active.is_some() {
            let active = self.active.unwrap();
            (top(active.chain.order), active.chain.top_publication())
        } else if self.detached.is_some() { self.detached.unwrap().1 }
        else { (END, None) }
    }

    pub(in crate::pool::banked_lifo) open spec fn ready(
        self, registration: EpochRegistration, available: u32, view: ThreadView,
    ) -> bool {
        &&& self.dormant.is_none()
        &&& self.active.is_some() != self.detached.is_some()
        &&& if self.active.is_some() {
            let active = self.active.unwrap();
            &&& registration.registered(active.pending)
            &&& active.observed(registration.identity, registration.domain, available, view)
            &&& active.chain.order.len() > 0
        } else {
            let (detached, (slot, stamp)) = self.detached.unwrap();
            &&& detached == registration
            &&& available == 0
            &&& slot < registration.domain.1
            &&& publication_in(registration.domain.0, slot, stamp)
            &&& stamp.unwrap().seen(view) && stamp.unwrap().witnessed()
        }
    }

    pub(in crate::pool::banked_lifo) proof fn forward(
        &self, registration: EpochRegistration, available: u32, before: ThreadView, after: ThreadView,
    )
        requires self.ready(registration, available, before), after.contains(before),
        ensures self.ready(registration, available, after),
    {
        if self.active.is_some() {
            self.active.unwrap().chain.preserve_view(registration.domain.0, before, after);
        } else {
            self.detached.unwrap().1.1.unwrap().preserve(before, after);
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn dormant(self, registration: EpochRegistration) -> bool {
        &&& self.dormant.is_some() && self.active.is_none() && self.detached.is_none()
        &&& registration.registered(self.dormant.unwrap()) && pristine(self.dormant.unwrap())
    }

    pub(in crate::pool::banked_lifo) proof fn initialize(
        tracked self, tracked chain: OwnedChain, registration: EpochRegistration, available: u32, view: ThreadView,
    ) -> (tracked root: RootChain)
        requires self.dormant(registration), chain.valid(registration.domain.0, view),
            chain.order.len() == available <= registration.domain.1,
            forall|i: nat| #[trigger] registration.domain.0.dom().contains(i) ==> i < registration.domain.1,
        ensures
            root.available_order() == chain.order,
            if available == 0 { root.vacant() }
            else {
                root.active.is_some() && root.active.unwrap().chain == chain
                && root.active.unwrap().pending == self.dormant.unwrap()
                && root.ready(registration, available, view)
            },
    {
        if available == 0 {
            assert(chain.order =~= Seq::<u32>::empty());
            assert(chain.owners.dom().is_empty());
            RootChain { dormant: None, active: None, detached: None }
        } else {
            assert(chain.order.skip(0) =~= chain.order);
            let tracked pending = self.dormant.tracked_unwrap();
            RootChain { dormant: None, active: Some(ActiveChain { chain, pending }), detached: None }
        }
    }
}

pub(in crate::pool::banked_lifo) open spec fn root_epoch(
    inline: EpochRegistration, publication: Option<RecordPublication>,
) -> EpochRegistration {
    if publication.is_some() { EpochRegistration::from_record(publication.unwrap()) }
    else { inline }
}

pub(in crate::pool::banked_lifo) open spec fn member_support(
    identity: EpochIdentity, instance: InstanceId, registry: InstanceId,
    unit: Option<ReferenceUnits>, root: Option<&RootHold>,
) -> bool {
    &&& root.is_some() == identity.birth.is_some()
    &&& root.is_some() ==> unit.is_some()
    &&& unit.is_some() ==> {
        let held = unit.unwrap();
        let published = held.publication.value();
        &&& positive_units(held, published.binding.key, held.birth) && held.ordinary()
        &&& published.epoch == identity
        &&& published.epoch_reset.pending == Some(instance)
        &&& root.is_some() ==> {
            let named = root.unwrap().element();
            &&& root.unwrap().instance_id() == registry
            &&& named.charge.epoch == published.epoch
            &&& Some(named.charge.pending) == published.epoch_reset.pending
            &&& named.charge.number == named.record.index as int
            &&& named.record == published.binding.key && named.birth == held.birth && named.origin == published
        }
    }
}

pub(in crate::pool::banked_lifo) tracked struct RootEdit {
    pub tracked owner: Option<LinkOwner>,
    pub tracked fresh: Option<PendingEpoch>,
    pub tracked ticket: Option<BackedPop>,
    pub tracked observed: Option<cohort_roots::messages>,
    pub tracked link: Option<SeenLink>,
    pub tracked adopted: Option<cohort_roots::adopted>,
    pub ghost read_view: ThreadView,
}

pub(in crate::pool::banked_lifo) tracked struct RootEffect {
    pub tracked pop: Option<BackedPop>,
    pub tracked drain: Option<BackedDrain>,
    pub tracked released: Option<ReleasedBacking>,
    pub tracked owner: Option<LinkOwner>,
}

impl RootEdit {
    pub(in crate::pool::banked_lifo) open spec fn offered(
        self, action: CohortAction, inline: EpochRegistration, expected: (u32, usize),
        encoding: Encoding, log: InstanceId, registry: InstanceId, proposal: Option<RootProposal>, view: ThreadView,
    ) -> bool {
        let empty = expected.1 == encoding.empty_id();
        let guarded = !empty && (action == CohortAction::Push || action == CohortAction::Remove || action == CohortAction::Clear);
        let prior = self.observed.unwrap().value();
        let old_epoch = root_epoch(inline, prior.publication);
        let new_record = proposal.unwrap().0.value();
        let new_epoch = EpochRegistration::from_record(new_record);
        let slot = new_record.fields.slot.point.hist().value(new_record.fields.slot.last);
        &&& self.observed.is_some() == guarded
        &&& guarded ==> {
            &&& self.observed.unwrap().instance_id() == log
            &&& prior.describes(encoding, registry, expected)
            &&& view.contains(prior.view)
            &&& prior.publication.is_some() ==> EpochRegistration::described_by(prior.publication.unwrap())
        }
        &&& self.owner.is_some() == (action == CohortAction::Push)
        &&& self.fresh.is_some() == (action == CohortAction::Push && empty)
        &&& self.ticket.is_some() == (action == CohortAction::Remove)
        &&& self.link.is_some() == (action == CohortAction::Remove)
        &&& self.adopted.is_some() == (action == CohortAction::Clear)
        &&& proposal.is_some() ==> {
            &&& EpochRegistration::described_by(new_record)
            &&& new_epoch.domain == inline.domain
            &&& guarded ==> new_epoch == old_epoch
        }
        &&& action == CohortAction::Push ==> {
            let owner = self.owner.unwrap();
            &&& proposal.is_some()
            &&& owns_write(inline.domain.0, slot as nat, owner, view)
            &&& owner.write.value().successor == if empty { END } else { prior.tip.0 }
            &&& self.fresh.is_some() ==> {
                &&& new_epoch.identity.birth.is_some()
                &&& new_epoch.registered(self.fresh.unwrap())
                &&& pristine(self.fresh.unwrap())
            }
        }
        &&& action == CohortAction::Remove ==> {
            let ticket = self.ticket.unwrap();
            let link = self.link.unwrap();
            &&& proposal.is_some() && guarded
            &&& !ticket.1.value().departing()
            &&& ticket.0.epoch() == old_epoch.identity
            &&& ticket.0.domain() == old_epoch.domain
            &&& ticket.0.instance() == old_epoch.pending
            &&& view.contains(self.read_view)
            &&& ChainEdit::Pop(link, self.read_view).valid(
                inline.domain.0, view, prior.tip.0, slot, prior.tip.1)
        }
        &&& action == CohortAction::Clear ==> {
            &&& self.adopted.unwrap().instance_id() == log
            &&& self.adopted.unwrap().key() == old_epoch
            &&& old_epoch.cursor_visible(view)
        }
    }
}

impl RootChain {
    pub(in crate::pool::banked_lifo) proof fn edit(
        tracked self, tracked edit: RootEdit, action: CohortAction, prior_epoch: EpochRegistration,
        new_epoch: EpochRegistration, next_slot: u32, available: u32, empty: bool,
        before: ThreadView, caller: ThreadView, after: ThreadView,
        tracked backing: &mut BackingState, registry: InstanceId,
        tracked member_unit: Option<ReferenceUnits>, tracked root_hold: Option<&RootHold>,
        attachment: Option<InstanceId>, ordinal: nat,
    ) -> (tracked result: (RootChain, RootEffect))
        requires
            if empty { self.vacant() && available == 0 } else { self.ready(prior_epoch, available, before) },
            self.active.is_some() ==> self.active.unwrap().chain.attached(attachment, ordinal, before),
            after.contains(before), after.contains(caller),
            BackingPred::well_formed(*old(backing), registry),
            self.active.is_some() ==> self.active.unwrap().pending.covered(registry),
            edit.fresh.is_some() ==> edit.fresh.unwrap().covered(registry),
            action == CohortAction::Admit || action == CohortAction::Drain ==>
                member_support(prior_epoch.identity, prior_epoch.pending, registry, member_unit, root_hold),
            prior_epoch.domain == new_epoch.domain,
            forall|index: nat| #[trigger] prior_epoch.domain.0.dom().contains(index) ==> index < prior_epoch.domain.1,
            if action == CohortAction::Push {
                let owner = edit.owner.unwrap();
                &&& edit.owner.is_some()
                &&& owner.attached_to(attachment, next_slot as nat, ordinal, caller)
                &&& if empty {
                    edit.fresh.is_some() && new_epoch.registered(edit.fresh.unwrap()) && pristine(edit.fresh.unwrap())
                } else { available > 0 && new_epoch == prior_epoch }
                &&& ChainEdit::Push(owner).valid(prior_epoch.domain.0, caller, self.tip().0, next_slot, self.tip().1)
            } else if action == CohortAction::Remove {
                &&& !empty && available > 0 && prior_epoch == new_epoch
                &&& edit.ticket.is_some() && edit.link.is_some()
                &&& edit.ticket.unwrap().0.epoch() == prior_epoch.identity
                &&& edit.ticket.unwrap().0.instance() == prior_epoch.pending
                &&& edit.ticket.unwrap().0.domain() == prior_epoch.domain
                &&& edit.ticket.unwrap().1.instance_id() == registry
                &&& !edit.ticket.unwrap().1.value().departing()
                &&& edit.ticket.unwrap().1.key() == self.active.unwrap().pending.support_key(MemberId::Pop(edit.ticket.unwrap().0.id()))
                &&& ChainEdit::Pop(edit.link.unwrap(), edit.read_view).valid(
                    prior_epoch.domain.0, caller, self.tip().0, next_slot, self.tip().1)
            } else if action == CohortAction::Clear {
                &&& !empty && available == 0 && self.detached.is_some()
            } else {
                &&& !empty && available > 0 && prior_epoch == new_epoch
            },
        ensures
            self.applied(action, result.0),
            self.transferred(action, result.0, edit.owner, result.1.owner),
            result.1.pop.is_some() == (action == CohortAction::Admit),
            result.1.drain.is_some() == (action == CohortAction::Drain),
            result.1.owner.is_some() == (action == CohortAction::Remove),
            result.1.released.is_some() == (action == CohortAction::Remove),
            result.1.released.is_some() ==> released_for(result.1.released.unwrap(), edit.ticket.unwrap().1),
            BackingPred::mid_formed(*final(backing), registry), final(backing).0 == old(backing).0,
        action == CohortAction::Admit ==> final(backing).1.0.value().entering == Some(result.1.pop.unwrap().1.key()),
        action == CohortAction::Drain ==> final(backing).1.0.value().entering == Some(result.1.drain.unwrap().1.key()),
        action != CohortAction::Admit && action != CohortAction::Drain ==> final(backing).1.0.value().entering.is_none(),
            result.0.active.is_some() ==> result.0.active.unwrap().pending.covered(registry),
            result.0.active.is_some() ==> result.0.active.unwrap().chain.attached(attachment, ordinal, after),
            result.0.active.is_some() == (action != CohortAction::Clear),
            match action {
                CohortAction::Push => {
                    &&& result.0.ready(new_epoch, (available + 1) as u32, after)
                    &&& result.0.tip() == (next_slot, Some(edit.owner.unwrap().publication()))
                },
                CohortAction::Remove => {
                    let owner = result.1.owner.unwrap();
                    &&& result.0.ready(prior_epoch, available, after)
                    &&& result.0.tip().0 == next_slot
                    &&& owns_write(prior_epoch.domain.0, self.tip().0 as nat, owner, after)
                    &&& owner.attached_to(attachment, self.tip().0 as nat, ordinal, after)
                    &&& self.tip().1 == Some(owner.publication())
                    &&& owner.write.value().at == edit.link.unwrap().load.timestamp
                    &&& owner.write.value().successor == next_slot
                },
                CohortAction::Admit => {
                    let (pop, handle) = result.1.pop.unwrap();
                    &&& result.0.ready(prior_epoch, (available - 1) as u32, after)
                    &&& result.0.tip() == self.tip()
                    &&& result.0.active.unwrap().pending.owns_pop(pop)
                    &&& handle.instance_id() == registry
                    &&& handle.key() == (MemberKey { epoch: pop.epoch(), pending: pop.instance(), member: MemberId::Pop(pop.id()) })
                    &&& handle.value() == if member_unit.is_some() { MemberMode::Record(member_unit.unwrap()) } else { MemberMode::Direct(None) }
                    &&& result.0.active.unwrap().pending.cut() == if available == 1 { Some(0u32) } else { None }
                },
                CohortAction::Drain => {
                    let (drain, handle) = result.1.drain.unwrap();
                    &&& result.0.ready(prior_epoch, 0, after)
                    &&& result.0.tip() == self.tip()
                    &&& result.0.active.unwrap().pending.owns_drain(drain)
                    &&& handle.instance_id() == registry
                    &&& handle.key() == (MemberKey { epoch: drain.epoch(), pending: drain.instance(), member: MemberId::Drain })
                    &&& handle.value() == if member_unit.is_some() { MemberMode::Record(member_unit.unwrap()) } else { MemberMode::Direct(None) }
                    &&& result.1.drain.unwrap().0.cut() == available
                    &&& result.1.drain.unwrap().0.order() == self.available_order()
                    &&& result.0.active.unwrap().pending.cut() == Some(available)
                },
                CohortAction::Clear => result.0.vacant(),
            },
    {
        ThreadView::contains_refl(after);
        let tracked active;
        let tracked owner;
        let tracked pop;
        let tracked drain;
        let tracked released;
        match action {
            CohortAction::Push => {
                let tracked base = if empty {
                    let tracked ledger = edit.fresh.tracked_unwrap();
                    let tracked chain = OwnedChain::empty(new_epoch.domain.0, after);
                    ActiveChain { chain, pending: ledger }
                } else {
                    self.forward(prior_epoch, available, before, after);
                    let tracked prior = self.active.tracked_unwrap();
                    prior.chain.preserve_attached(attachment, ordinal, before, after);
                    prior
                };
                let ghost prior_chain = base.chain;
                assert(prior_chain.entries() =~= self.entries());
                let tracked incoming = edit.owner.tracked_unwrap();
                incoming.point.get_timestamp_monotonic(after, caller);
                incoming.preserve_attachment(attachment, next_slot as nat, ordinal, caller, after);
                let tracked inserted = base.push(new_epoch.identity, new_epoch.domain, incoming, next_slot, available, after, after);
                OwnedChain::attached_after_push(prior_chain, inserted.chain, incoming, next_slot, attachment, ordinal, after, after);
                assert(inserted.chain.order[0] == next_slot);
                assert(inserted.chain.order.len() > 0);
                assert(new_epoch.registered(inserted.pending));
                active = Some(inserted);
                owner = None;
                released = None;
                pop = None;
                drain = None;
            },
            CohortAction::Remove => {
                self.forward(prior_epoch, available, before, after);
                let tracked base = self.active.tracked_unwrap();
                base.chain.preserve_attached(attachment, ordinal, before, after);
                let ghost prior_chain = base.chain;
                let tracked ticket = edit.ticket.tracked_unwrap();
                let tracked link = edit.link.tracked_unwrap();
                let tracked (updated, removed, payment) = base.remove(prior_epoch.identity, prior_epoch.domain, ticket, link,
                    available, next_slot, backing, registry, edit.read_view, after, after);
                OwnedChain::attached_after_pop(prior_chain, updated.chain, removed, attachment, ordinal, after);
                released = Some(payment);
                assert(updated.chain.order.len() > 0);
                assert(prior_epoch.registered(updated.pending));
                active = Some(updated);
                owner = Some(removed);
                pop = None;
                drain = None;
            },
            CohortAction::Admit => {
                let tracked mut base = self.active.tracked_unwrap();
                base.chain.preserve_attached(attachment, ordinal, before, after);
                let tracked (ticket, issue) = base.issue_pop(prior_epoch.identity, prior_epoch.domain, available, before, after);
                let tracked handle = base.install_backing(backing, registry, MemberId::Pop(ticket.id()), issue, member_unit, root_hold);
                assert(base.observed(prior_epoch.identity, prior_epoch.domain, (available - 1) as u32, after));
                assert(base.pending.owns_pop(ticket));
                assert(base.pending.cut() == if available == 1 { Some(0u32) } else { None });
                assert(handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Pop(ticket.id()) }));
                assert(base.chain.order.len() > 0);
                active = Some(base);
                owner = None;
                released = None;
                pop = Some((ticket, handle));
                drain = None;
            },
            CohortAction::Drain => {
                let tracked mut base = self.active.tracked_unwrap();
                base.chain.preserve_attached(attachment, ordinal, before, after);
                let tracked (right, issue) = base.drain(prior_epoch.identity, prior_epoch.domain, available, before, after);
                let tracked handle = base.install_backing(backing, registry, MemberId::Drain, issue, member_unit, root_hold);
                assert(base.observed(prior_epoch.identity, prior_epoch.domain, 0, after));
                assert(base.pending.owns_drain(right));
                assert(base.pending.cut() == Some(available));
                assert(handle.key() == (MemberKey { epoch: right.epoch(), pending: right.instance(), member: MemberId::Drain }));
                assert(base.chain.order.len() > 0);
                active = Some(base);
                owner = None;
                released = None;
                pop = None;
                drain = Some((right, handle));
            },
            CohortAction::Clear => {
                active = None;
                owner = None;
                released = None;
                pop = None;
                drain = None;
            },
        }
        let tracked updated = RootChain { dormant: None, active, detached: None };
        self.project_applied(action, updated);
        reveal(RootChain::transferred);
        (updated, RootEffect { pop, drain, owner, released })
    }
}

pub(in crate::pool::banked_lifo) open spec fn pristine(ledger: PendingEpoch) -> bool {
    &&& ledger.pending() == 0
    &&& ledger.cut().is_none()
    &&& ledger.suffix().is_none()
    &&& ledger.binding().is_none()
    &&& ledger.sealed().is_none()
    &&& ledger.installed().is_none()
}

pub(in crate::pool::banked_lifo) tracked struct ActiveChain {
    pub tracked chain: OwnedChain,
    pub tracked pending: PendingEpoch,
}

impl ActiveChain {
    pub(in crate::pool::banked_lifo) open spec fn observed(
        self, identity: EpochIdentity, domain: (LinkDirectory, u32), available: u32, view: ThreadView,
    ) -> bool {
        &&& self.pending.wf()
        &&& self.pending.epoch() == identity
        &&& self.pending.domain() == domain
        &&& self.pending.binding().is_none()
        &&& self.pending.sealed().is_none()
        &&& self.pending.installed().is_none()
        &&& forall|slot: nat| #[trigger] domain.0.dom().contains(slot) ==> slot < domain.1
        &&& self.chain.valid(domain.0, view)
        &&& self.chain.order.len() <= domain.1
        &&& if self.pending.cut().is_some() {
            let cut = self.pending.cut().unwrap();
            &&& available == 0
            &&& self.pending.suffix() == if cut == 0 { None } else { Some(cut) }
            &&& self.chain.order.len() == self.pending.pending() + cut
            &&& cut > 0 ==> self.pending.suffix_order() == self.chain.order.skip(self.pending.pending() as int)
        } else {
            &&& self.pending.suffix().is_none()
            &&& self.chain.order.len() == self.pending.pending() + available
            &&& (available != 0 || self.chain.order.len() == 0)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn install_backing(
        tracked &mut self, tracked backing: &mut BackingState, registry: InstanceId, member: MemberId,
        tracked issue: MemberIssue, tracked unit: Option<ReferenceUnits>, tracked root: Option<&RootHold>,
    ) -> (tracked handle: MemberHandle)
        requires
            BackingPred::well_formed(*old(backing), registry),
            old(self).pending.wf(), old(self).pending.registered_supports(registry),
            old(self).pending.supports().dom().insert(member) == old(self).pending.support_ids(),
            !old(self).pending.supports().dom().contains(member),
            issue.instance_id() == old(self).pending.instance(), issue.element() == member,
            member_support(old(self).pending.epoch(), old(self).pending.instance(), registry, unit, root),
        ensures
            BackingPred::mid_formed(*final(backing), registry), final(backing).0 == old(backing).0,
            final(backing).1.0.value().entering == Some(old(self).pending.support_key(member)),
            final(self).chain == old(self).chain, final(self).pending.covered(registry),
            final(self).pending.same_membership_ids(old(self).pending),
            final(self).pending.binding() == old(self).pending.binding(),
            final(self).pending.sealed() == old(self).pending.sealed(),
            final(self).pending.installed() == old(self).pending.installed(),
            handle.key() == old(self).pending.support_key(member), handle.instance_id() == registry,
            handle.value() == if unit.is_some() { MemberMode::Record(unit.unwrap()) } else { MemberMode::Direct(None) },
    {
        let key = self.pending.support_key(member);
        let tracked (ticket, handle) = if unit.is_some() {
            BackingPred::add_record_member(backing, key, unit.tracked_unwrap(), root, issue)
        } else {
            BackingPred::add_inline_member(backing, key, issue)
        };
        self.pending.install_support(registry, member, ticket);
        handle
    }

    pub(in crate::pool::banked_lifo) proof fn issue_pop(
        tracked &mut self, identity: EpochIdentity, domain: (LinkDirectory, u32),
        available: u32, before: ThreadView, after: ThreadView,
    ) -> (tracked pair: (PendingPop, MemberIssue))
        requires old(self).observed(identity, domain, available, before),
            old(self).pending.cut().is_none(), available > 0, after.contains(before),
        ensures
            final(self).observed(identity, domain, (available - 1) as u32, after),
            final(self).pending.owns_pop(pair.0),
            pair.1.instance_id() == final(self).pending.instance(), pair.1.element() == MemberId::Pop(pair.0.id()),
            final(self).pending.support_ids() == old(self).pending.support_ids().insert(pair.1.element()),
            !old(self).pending.support_ids().contains(pair.1.element()),
            final(self).pending.supports() == old(self).pending.supports(),
            final(self).pending.cut() == if available == 1 { Some(0u32) } else { None },
            final(self).pending.instance() == old(self).pending.instance(),
            final(self).chain == old(self).chain,
    {
        self.chain.preserve_view(domain.0, before, after);
        self.pending.issue_pop(available == 1)
    }

    pub(in crate::pool::banked_lifo) proof fn drain(
        tracked &mut self, identity: EpochIdentity, domain: (LinkDirectory, u32),
        available: u32, before: ThreadView, after: ThreadView,
    ) -> (tracked pair: (DrainEntitlement, MemberIssue))
        requires old(self).observed(identity, domain, available, before),
            old(self).pending.cut().is_none(), available > 0, after.contains(before),
        ensures
            final(self).observed(identity, domain, 0, after),
            pair.0.order() == old(self).chain.order.skip(old(self).chain.order.len() - available),
            final(self).pending.owns_drain(pair.0), pair.0.cut() == available,
            pair.1.instance_id() == final(self).pending.instance(), pair.1.element() == MemberId::Drain,
            final(self).pending.support_ids() == old(self).pending.support_ids().insert(MemberId::Drain),
            !old(self).pending.support_ids().contains(MemberId::Drain),
            final(self).pending.supports() == old(self).pending.supports(),
            final(self).pending.cut() == Some(available),
            final(self).pending.instance() == old(self).pending.instance(),
            final(self).chain == old(self).chain,
    {
        self.chain.preserve_view(domain.0, before, after);
        self.pending.close_for_drain(available, self.chain.order.skip(self.chain.order.len() - available))
    }

    pub(in crate::pool::banked_lifo) proof fn push(
        tracked self, identity: EpochIdentity, domain: (LinkDirectory, u32),
        tracked link: LinkOwner, slot: u32, available: u32, before: ThreadView, after: ThreadView,
    ) -> (tracked updated: Self)
        requires self.observed(identity, domain, available, before), self.pending.cut().is_none(),
            after.contains(before),
            ChainEdit::Push(link).valid(domain.0, before, top(self.chain.order), slot, self.chain.top_publication()),
        ensures
            updated.observed(identity, domain, (available + 1) as u32, after),
            updated.pending == self.pending, updated.chain.order == seq![slot] + self.chain.order,
            updated.chain.entries() == seq![(slot, link.stamp())] + self.chain.entries(),
            updated.chain.owners == self.chain.owners.insert(slot as nat, link),
            updated.chain.top_publication() == Some(link.publication()),
    {
        self.chain.preserve_view(domain.0, before, after);
        let tracked edit = ChainEdit::Push(link);
        let tracked (chain, _) = self.chain.apply(edit, domain.0, before, after, slot);
        chain.bound_to_directory(domain.0, after, domain.1);
        Self { chain, pending: self.pending }
    }

    pub(in crate::pool::banked_lifo) proof fn remove(
        tracked self, identity: EpochIdentity, domain: (LinkDirectory, u32),
        tracked pop: BackedPop, tracked seen: SeenLink, available: u32, next: u32,
        tracked backing: &mut BackingState, registry: InstanceId,
        observed: ThreadView, before: ThreadView, after: ThreadView,
    ) -> (tracked updated: (Self, LinkOwner, ReleasedBacking))
        requires self.observed(identity, domain, available, before), self.pending.cut().is_none(),
            self.pending.owns_pop(pop.0), available > 0, after.contains(before),
            self.pending.covered(registry), BackingPred::well_formed(*old(backing), registry),
            !pop.1.value().departing(),
            pop.1.instance_id() == registry, pop.1.key() == self.pending.support_key(MemberId::Pop(pop.0.id())),
            ChainEdit::Pop(seen, observed).valid(domain.0, before, top(self.chain.order), next, self.chain.top_publication()),
        ensures
            updated.0.observed(identity, domain, available, after),
            updated.0.pending.instance() == self.pending.instance(), updated.0.pending.covered(registry),
            BackingPred::well_formed(*final(backing), registry), old(backing).0 == final(backing).0,
            released_for(updated.2, pop.1),
            updated.0.chain.entries() == self.chain.entries().drop_first(),
            self.chain.entries()[0] == (self.chain.order[0], updated.1.stamp()),
            updated.0.chain.order == self.chain.order.drop_first(), top(updated.0.chain.order) == next,
            updated.0.chain.owners == self.chain.owners.remove(self.chain.order[0] as nat),
            updated.1 == self.chain.owners[self.chain.order[0] as nat],
            owns_write(domain.0, top(self.chain.order) as nat, updated.1, after),
            self.chain.top_publication() == Some(updated.1.publication()),
            updated.1.write.value().at == seen.load.timestamp, updated.1.write.value().successor == next,
    {
        self.chain.preserve_view(domain.0, before, after);
        let tracked mut pending = self.pending;
        let tracked (ticket, handle) = pop;
        pending.observe_pop(&ticket);
        let tracked registered = pending.withdraw_support(registry, MemberId::Pop(ticket.id()));
        let tracked (issue, completed) = BackingPred::complete(backing, registered, handle);
        let tracked spent = pending.remove_pop(ticket, issue);
        let tracked released = BackingPred::join_spent(backing, completed, spent, pending.share_model());
        assert(pending.support_ids() == pending.supports().dom());
        let tracked edit = ChainEdit::Pop(seen, observed);
        let tracked (chain, outcome) = self.chain.apply(edit, domain.0, before, after, next);
        let tracked owner = outcome.owner.tracked_unwrap();
        (Self { chain, pending }, owner, released)
    }
}

} // verus!

tokenized_state_machine! {
    root_chain_storage {
        fields {
            #[sharding(variable)]
            pub state: Option<RootChain>,
            #[sharding(storage_option)]
            pub chain: Option<RootChain>,
        }

        #[invariant]
        pub fn exact_chain(&self) -> bool {
            self.chain == self.state
        }

        init! {
            initialize(chain: RootChain) {
                init state = Some(chain);
                init chain = Some(chain);
            }
        }

        transition! {
            take(chain: RootChain) {
                require(pre.state == Some(chain));
                withdraw chain -= Some(chain);
                update state = None;
            }
        }

        transition! {
            put(chain: RootChain) {
                require(pre.state.is_none());
                deposit chain += Some(chain);
                update state = Some(chain);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, chain: RootChain) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, chain: RootChain) {}

        #[inductive(put)]
        fn put_inductive(pre: Self, post: Self, chain: RootChain) {}
    }
}
