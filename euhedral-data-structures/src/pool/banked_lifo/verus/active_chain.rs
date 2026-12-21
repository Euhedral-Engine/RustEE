// verus: proven
//! Link ownership and pending membership while an epoch is rooted.

use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

euhedral_weak_memory::objective_tokens!(root_chain_storage { Instance, state });
use super::super::word::END;
use vstd::tokens::InstanceId;

use super::super::encoding::Encoding;
use super::chain::{ChainEdit, LinkDirectory, OwnedChain, owns_write, publication_in, top};
use super::epoch_refs::EpochIdentity;
use super::link_model::{LinkOwner, SeenLink};
use super::pending::{DrainEntitlement, PendingEpoch, PendingPop};
use super::refs_model::RecordPublication;
use super::root_records::{CohortAction, CohortTip, RootProposal, cohort_roots};

verus! {

pub ghost struct EpochRegistration {
    pub presence: InstanceId,
    pub reset_at: nat,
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
            pending: record.epoch_reset.pending.unwrap(),
            domain: record.epoch_reset.domain.unwrap(),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn described_by(record: RecordPublication) -> bool {
        &&& record.epoch_reset.pending.is_some()
        &&& record.epoch_reset.domain.is_some()
        &&& record.epoch_reset.birth == record.epoch.birth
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
            if available == 0 { root.vacant() }
            else {
                root.active.is_some() && root.active.unwrap().chain == chain
                && root.ready(registration, available, view)
            },
    {
        if available == 0 {
            assert(chain.owners.dom().is_empty());
            RootChain { dormant: None, active: None, detached: None }
        } else {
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

pub(in crate::pool::banked_lifo) tracked struct RootEdit {
    pub tracked owner: Option<LinkOwner>,
    pub tracked fresh: Option<PendingEpoch>,
    pub tracked ticket: Option<PendingPop>,
    pub tracked observed: Option<cohort_roots::messages>,
    pub tracked link: Option<SeenLink>,
    pub tracked adopted: Option<cohort_roots::adopted>,
    pub ghost read_view: ThreadView,
}

pub(in crate::pool::banked_lifo) tracked struct RootEffect {
    pub tracked pop: Option<PendingPop>,
    pub tracked drain: Option<DrainEntitlement>,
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
            &&& ticket.epoch() == old_epoch.identity
            &&& ticket.domain() == old_epoch.domain
            &&& ticket.instance() == old_epoch.pending
            &&& view.contains(self.read_view)
            &&& ChainEdit::Pop(link, self.read_view).valid(
                inline.domain.0, view, prior.tip.0, slot, prior.tip.1)
        }
        &&& action == CohortAction::Clear ==> {
            &&& self.adopted.unwrap().instance_id() == log
            &&& self.adopted.unwrap().key() == old_epoch
        }
    }
}

impl RootChain {
    pub(in crate::pool::banked_lifo) proof fn edit(
        tracked self, tracked edit: RootEdit, action: CohortAction, prior_epoch: EpochRegistration,
        new_epoch: EpochRegistration, next_slot: u32, available: u32, empty: bool,
        before: ThreadView, caller: ThreadView, after: ThreadView,
    ) -> (tracked result: (RootChain, RootEffect))
        requires
            if empty { self.vacant() && available == 0 } else { self.ready(prior_epoch, available, before) },
            after.contains(before), after.contains(caller),
            prior_epoch.domain == new_epoch.domain,
            forall|index: nat| #[trigger] prior_epoch.domain.0.dom().contains(index) ==> index < prior_epoch.domain.1,
            if action == CohortAction::Push {
                let owner = edit.owner.unwrap();
                &&& edit.owner.is_some()
                &&& if empty {
                    edit.fresh.is_some() && new_epoch.registered(edit.fresh.unwrap()) && pristine(edit.fresh.unwrap())
                } else { available > 0 && new_epoch == prior_epoch }
                &&& ChainEdit::Push(owner).valid(prior_epoch.domain.0, caller, self.tip().0, next_slot, self.tip().1)
            } else if action == CohortAction::Remove {
                &&& !empty && available > 0 && prior_epoch == new_epoch
                &&& edit.ticket.is_some() && edit.link.is_some()
                &&& edit.ticket.unwrap().epoch() == prior_epoch.identity
                &&& edit.ticket.unwrap().instance() == prior_epoch.pending
                &&& edit.ticket.unwrap().domain() == prior_epoch.domain
                &&& ChainEdit::Pop(edit.link.unwrap(), edit.read_view).valid(
                    prior_epoch.domain.0, caller, self.tip().0, next_slot, self.tip().1)
            } else if action == CohortAction::Clear {
                &&& !empty && available == 0 && self.detached.is_some()
            } else {
                &&& !empty && available > 0 && prior_epoch == new_epoch
            },
        ensures
            result.1.pop.is_some() == (action == CohortAction::Admit),
            result.1.drain.is_some() == (action == CohortAction::Drain),
            result.1.owner.is_some() == (action == CohortAction::Remove),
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
                    &&& self.tip().1 == Some(owner.publication())
                    &&& owner.write.value().at == edit.link.unwrap().load.timestamp
                    &&& owner.write.value().successor == next_slot
                },
                CohortAction::Admit => {
                    &&& result.0.ready(prior_epoch, (available - 1) as u32, after)
                    &&& result.0.tip() == self.tip()
                    &&& result.0.active.unwrap().pending.owns_pop(result.1.pop.unwrap())
                    &&& result.0.active.unwrap().pending.cut() == if available == 1 { Some(0u32) } else { None }
                },
                CohortAction::Drain => {
                    &&& result.0.ready(prior_epoch, 0, after)
                    &&& result.0.tip() == self.tip()
                    &&& result.0.active.unwrap().pending.owns_drain(result.1.drain.unwrap())
                    &&& result.1.drain.unwrap().cut() == available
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
        match action {
            CohortAction::Push => {
                let tracked base = if empty {
                    let tracked ledger = edit.fresh.tracked_unwrap();
                    let tracked chain = OwnedChain::empty(new_epoch.domain.0, after);
                    ActiveChain { chain, pending: ledger }
                } else {
                    self.forward(prior_epoch, available, before, after);
                    self.active.tracked_unwrap()
                };
                let tracked incoming = edit.owner.tracked_unwrap();
                incoming.point.get_timestamp_monotonic(after, caller);
                let tracked inserted = base.push(new_epoch.identity, new_epoch.domain, incoming, next_slot, available, after, after);
                assert(inserted.chain.order[0] == next_slot);
                assert(inserted.chain.order.len() > 0);
                assert(new_epoch.registered(inserted.pending));
                active = Some(inserted);
                owner = None;
                pop = None;
                drain = None;
            },
            CohortAction::Remove => {
                self.forward(prior_epoch, available, before, after);
                let tracked base = self.active.tracked_unwrap();
                let tracked ticket = edit.ticket.tracked_unwrap();
                let tracked link = edit.link.tracked_unwrap();
                let tracked (updated, removed) = base.remove(prior_epoch.identity, prior_epoch.domain, ticket, link,
                    available, next_slot, edit.read_view, after, after);
                assert(updated.chain.order.len() > 0);
                assert(prior_epoch.registered(updated.pending));
                active = Some(updated);
                owner = Some(removed);
                pop = None;
                drain = None;
            },
            CohortAction::Admit => {
                let tracked mut base = self.active.tracked_unwrap();
                let tracked admission = base.issue_pop(prior_epoch.identity, prior_epoch.domain, available, before, after);
                active = Some(base);
                owner = None;
                pop = Some(admission);
                drain = None;
            },
            CohortAction::Drain => {
                let tracked mut base = self.active.tracked_unwrap();
                let tracked right = base.drain(prior_epoch.identity, prior_epoch.domain, available, before, after);
                active = Some(base);
                owner = None;
                pop = None;
                drain = Some(right);
            },
            CohortAction::Clear => {
                active = None;
                owner = None;
                pop = None;
                drain = None;
            },
        }
        (RootChain { dormant: None, active, detached: None }, RootEffect { pop, drain, owner })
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
        } else {
            &&& self.pending.suffix().is_none()
            &&& self.chain.order.len() == self.pending.pending() + available
            &&& (available != 0 || self.chain.order.len() == 0)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn issue_pop(
        tracked &mut self, identity: EpochIdentity, domain: (LinkDirectory, u32),
        available: u32, before: ThreadView, after: ThreadView,
    ) -> (tracked pop: PendingPop)
        requires old(self).observed(identity, domain, available, before),
            old(self).pending.cut().is_none(), available > 0, after.contains(before),
        ensures
            final(self).observed(identity, domain, (available - 1) as u32, after),
            final(self).pending.owns_pop(pop),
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
    ) -> (tracked drain: DrainEntitlement)
        requires old(self).observed(identity, domain, available, before),
            old(self).pending.cut().is_none(), available > 0, after.contains(before),
        ensures
            final(self).observed(identity, domain, 0, after),
            final(self).pending.owns_drain(drain), drain.cut() == available,
            final(self).pending.cut() == Some(available),
            final(self).pending.instance() == old(self).pending.instance(),
            final(self).chain == old(self).chain,
    {
        self.chain.preserve_view(domain.0, before, after);
        self.pending.close_for_drain(available)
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
        tracked pop: PendingPop, tracked seen: SeenLink, available: u32, next: u32,
        observed: ThreadView, before: ThreadView, after: ThreadView,
    ) -> (tracked updated: (Self, LinkOwner))
        requires self.observed(identity, domain, available, before), self.pending.cut().is_none(),
            self.pending.owns_pop(pop), available > 0, after.contains(before),
            ChainEdit::Pop(seen, observed).valid(domain.0, before, top(self.chain.order), next, self.chain.top_publication()),
        ensures
            updated.0.observed(identity, domain, available, after),
            updated.0.pending.instance() == self.pending.instance(),
            updated.0.chain.order == self.chain.order.drop_first(), top(updated.0.chain.order) == next,
            owns_write(domain.0, top(self.chain.order) as nat, updated.1, after),
            self.chain.top_publication() == Some(updated.1.publication()),
            updated.1.write.value().at == seen.load.timestamp, updated.1.write.value().successor == next,
    {
        self.chain.preserve_view(domain.0, before, after);
        let tracked mut pending = self.pending;
        pending.remove_pop(pop);
        let tracked edit = ChainEdit::Pop(seen, observed);
        let tracked (chain, outcome) = self.chain.apply(edit, domain.0, before, after, next);
        let tracked owner = outcome.owner.tracked_unwrap();
        (Self { chain, pending }, owner)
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
