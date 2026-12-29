// verus: proven
//! Admission and drain tickets for one epoch.

use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::LinkDirectory;
use super::backings::{MemberHandle, MemberId, MemberKey, MemberTicket};
use super::epoch_refs::EpochIdentity;

euhedral_weak_memory::objective_tokens!(epoch_pending {
    Instance,
    state,
    pops,
    drain,
    support_rights,
    spent,
    binding,
    seal,
    suffix_notice
});

verus! {

pub ghost struct PendingState {
    pub next: nat,
    pub pops: Set<nat>,
    pub cut: Option<u32>,
    pub suffix: Option<u32>,
    pub suffix_order: Seq<u32>,
    pub binding: Option<PendingBindingData>,
    pub seal: Option<(nat, u32)>,
    pub suffix_notice: Option<(nat, u32)>,
}

impl PendingState {
    pub open spec fn support_ids(self) -> Set<MemberId> {
        let pops = self.pops.map(|id: nat| MemberId::Pop(id));
        if self.suffix.is_some() { pops.insert(MemberId::Drain) } else { pops }
    }

    pub proof fn support_contains(self, member: MemberId)
        ensures self.support_ids().contains(member) <==> match member {
            MemberId::Pop(id) => self.pops.contains(id),
            MemberId::Drain => self.suffix.is_some(),
        },
    {
        let tag = |id: nat| MemberId::Pop(id);
        self.pops.lemma_map_contains(tag, member);
    }

    pub proof fn support_after_insert(before: Self, after: Self, id: nat)
        requires after.pops == before.pops.insert(id), after.suffix == before.suffix,
        ensures after.support_ids() == before.support_ids().insert(MemberId::Pop(id)),
    {
        assert forall|member: MemberId|
            #[trigger] after.support_ids().contains(member)
                <==> before.support_ids().insert(MemberId::Pop(id)).contains(member) by {
            before.support_contains(member);
            after.support_contains(member);
        }
        assert(after.support_ids() =~= before.support_ids().insert(MemberId::Pop(id)));
    }

    pub proof fn support_empty(self)
        requires self.pops.is_empty(), self.suffix.is_none(),
        ensures self.support_ids().is_empty(),
    {
        assert forall|member: MemberId| !#[trigger] self.support_ids().contains(member) by {
            self.support_contains(member);
        }
    }
}

pub ghost struct PendingBindingData {
    pub identity: EpochIdentity,
    pub directory: LinkDirectory,
    pub origin: ThreadView,
    pub cut: u32,
    pub limit: u32,
    pub attachment: Option<InstanceId>,
    pub ordinal: nat,
}

} // verus!

tokenized_state_machine! {
    epoch_pending {
        fields {
            #[sharding(constant)]
            pub identity: EpochIdentity,
            #[sharding(constant)]
            pub domain: (LinkDirectory, u32),
            #[sharding(variable)]
            pub state: PendingState,
            #[sharding(set)]
            pub pops: Set<nat>,
            #[sharding(option)]
            pub drain: Option<(u32, Seq<u32>)>,
            #[sharding(set)]
            pub support_rights: Set<MemberId>,
            #[sharding(persistent_set)]
            pub spent: Set<MemberId>,
            #[sharding(persistent_option)]
            pub binding: Option<PendingBindingData>,
            #[sharding(persistent_option)]
            pub seal: Option<(nat, u32)>,
            #[sharding(persistent_option)]
            pub suffix_notice: Option<(nat, u32)>,
        }

        #[invariant]
        pub fn membership(&self) -> bool {
            &&& self.state.pops == self.pops
            &&& self.drain == if self.state.suffix.is_some() {
                Some((self.state.suffix.unwrap(), self.state.suffix_order))
            } else { None }
            &&& self.support_rights == self.state.support_ids()
            &&& self.state.binding == self.binding
            &&& self.state.seal == self.seal
            &&& self.state.suffix_notice == self.suffix_notice
            &&& self.binding.is_some() ==> {
                let binding = self.binding.unwrap();
                &&& binding.identity == self.identity
                &&& (binding.directory, binding.limit) == self.domain
                &&& self.state.cut == Some(binding.cut)
            }
            &&& forall|id: nat| #[trigger] self.pops.contains(id) ==> id < self.state.next
            &&& self.state.suffix.is_some() ==> self.state.cut == self.state.suffix && self.state.suffix.unwrap() > 0
        }

        #[invariant]
        pub fn spent_is_retired(&self) -> bool {
            &&& self.spent.disjoint(self.support_rights)
            &&& forall|id: nat| #[trigger] self.spent.contains(MemberId::Pop(id)) ==> id < self.state.next
            &&& self.spent.contains(MemberId::Drain) ==> self.state.cut.is_some() && self.state.suffix.is_none()
        }

        init! {
            start(identity: EpochIdentity, domain: (LinkDirectory, u32)) {
                init identity = identity;
                init domain = domain;
                init state = PendingState {
                    next: 0, pops: Set::empty(), cut: None, suffix: None, suffix_order: Seq::empty(),
                    binding: None, seal: None, suffix_notice: None,
                };
                init pops = Set::empty();
                init drain = None;
                init support_rights = Set::empty();
                init spent = Set::empty();
                init binding = None;
                init seal = None;
                init suffix_notice = None;
            }
        }

        transition! {
            issue_pop(last: bool) {
                require(pre.state.cut.is_none());
                let id = pre.state.next;
                assert(!pre.state.pops.contains(id));
                add pops += set { id };
                assert(!pre.state.support_ids().contains(MemberId::Pop(id)));
                add support_rights += set { MemberId::Pop(id) };
                update state = PendingState {
                    next: id + 1,
                    pops: pre.state.pops.insert(id),
                    cut: if last { Some(0u32) } else { None },
                    ..pre.state
                };
            }
        }

        transition! {
            close_for_drain(cut: u32, order: Seq<u32>) {
                require(pre.state.cut.is_none() && cut > 0);
                add drain += Some((cut, order));
                assert(pre.state.suffix.is_none());
                assert(!pre.state.support_ids().contains(MemberId::Drain));
                add support_rights += set { MemberId::Drain };
                update state = PendingState { cut: Some(cut), suffix: Some(cut), suffix_order: order, ..pre.state };
            }
        }

        transition! {
            remove_pop(id: nat) {
                remove pops -= set { id };
                remove support_rights -= set { MemberId::Pop(id) };
                add spent (union)= set { MemberId::Pop(id) };
                update state = PendingState { pops: pre.state.pops.remove(id), ..pre.state };
            }
        }

        transition! {
            take_suffix(cut: u32, order: Seq<u32>) {
                remove drain -= Some((cut, order));
                remove support_rights -= set { MemberId::Drain };
                add spent (union)= set { MemberId::Drain };
                update state = PendingState { suffix: None, ..pre.state };
            }
        }

        property! {
            spent_is_not_live(member: MemberId) {
                have spent >= set { member };
                have support_rights >= set { member };
                assert(false);
            }
        }

        property! {
            observe_pop(id: nat) {
                have pops >= set { id };
                assert(pre.state.pops.contains(id));
                assert(pre.state.pops.len() > 0);
            }
        }

        property! {
            observe_drain(cut: u32, order: Seq<u32>) {
                have drain >= Some((cut, order));
                assert(pre.state.suffix == Some(cut) && pre.state.suffix_order == order);
            }
        }

        property! {
            observe_open() {
                require(pre.state.cut.is_none());
                assert(pre.state.suffix.is_none());
            }
        }

        transition! {
            bind(data: PendingBindingData) {
                require(pre.state.binding.is_none() && data.identity == pre.identity && pre.state.cut == Some(data.cut));
                require((data.directory, data.limit) == pre.domain);
                add binding (union)= Some(data);
                update state = PendingState { binding: Some(data), ..pre.state };
            }
        }

        transition! {
            seal(at: nat, slot: u32) {
                require(pre.state.binding.is_some() && pre.state.seal.is_none());
                require(pre.state.cut.is_some() && pre.state.cut.unwrap() > 0 && slot < pre.state.binding.unwrap().limit);
                add seal (union)= Some((at, slot));
                update state = PendingState { seal: Some((at, slot)), ..pre.state };
            }
        }

        transition! {
            publish_suffix(at: nat, slot: u32) {
                require(pre.state.seal.is_some() && pre.state.suffix_notice.is_none());
                require(pre.state.binding.is_some() && slot < pre.state.binding.unwrap().limit);
                add suffix_notice (union)= Some((at, slot));
                update state = PendingState { suffix_notice: Some((at, slot)), ..pre.state };
            }
        }

        property! {
            agree_binding(data: PendingBindingData) {
                have binding >= Some(data);
                assert(pre.state.binding == Some(data));
            }
        }

        property! {
            agree_seal(notice: (nat, u32)) {
                have seal >= Some(notice);
                assert(pre.state.seal == Some(notice));
            }
        }

        property! {
            agree_suffix(notice: (nat, u32)) {
                have suffix_notice >= Some(notice);
                assert(pre.state.suffix_notice == Some(notice));
            }
        }

        #[inductive(bind)]
        fn bind_inductive(pre: Self, post: Self, data: PendingBindingData) {}

        #[inductive(seal)]
        fn seal_inductive(pre: Self, post: Self, at: nat, slot: u32) {}

        #[inductive(publish_suffix)]
        fn publish_suffix_inductive(pre: Self, post: Self, at: nat, slot: u32) {}

        #[inductive(start)]
        fn start_inductive(post: Self, identity: EpochIdentity, domain: (LinkDirectory, u32)) {
            post.state.support_empty();
            assert(post.support_rights =~= post.state.support_ids());
        }

        #[inductive(issue_pop)]
        fn issue_pop_inductive(pre: Self, post: Self, last: bool) {
            PendingState::support_after_insert(pre.state, post.state, pre.state.next);
            assert(post.support_rights =~= post.state.support_ids());
        }

        #[inductive(close_for_drain)]
        fn close_for_drain_inductive(pre: Self, post: Self, cut: u32, order: Seq<u32>) {
            assert(post.support_rights =~= post.state.support_ids());
        }

        #[inductive(remove_pop)]
        fn remove_pop_inductive(pre: Self, post: Self, id: nat) {
            assert(post.support_rights =~= post.state.support_ids());
            assert(post.spent =~= pre.spent.insert(MemberId::Pop(id)));
        }

        #[inductive(take_suffix)]
        fn take_suffix_inductive(pre: Self, post: Self, cut: u32, order: Seq<u32>) {
            assert(post.support_rights =~= post.state.support_ids());
            assert(post.spent =~= pre.spent.insert(MemberId::Drain));
        }
    }
}

verus! {

pub(in crate::pool::banked_lifo) type MemberIssue = epoch_pending::support_rights;
/// A persistent proof that the member's issue went back and will never be issued again.
pub(in crate::pool::banked_lifo) type MemberSpent = epoch_pending::spent;
pub(in crate::pool::banked_lifo) type PendingModel = epoch_pending::Instance;
pub(in crate::pool::banked_lifo) type BackedPop = (PendingPop, MemberHandle);
pub(in crate::pool::banked_lifo) type BackedDrain = (DrainEntitlement, MemberHandle);

pub(in crate::pool::banked_lifo) type PendingBinding = epoch_pending::binding;
pub(in crate::pool::banked_lifo) type PendingSeal = epoch_pending::seal;
pub(in crate::pool::banked_lifo) type PendingSuffix = epoch_pending::suffix_notice;

pub(in crate::pool::banked_lifo) tracked struct PendingPop {
    tracked ticket: epoch_pending::pops,
    ghost epoch: EpochIdentity,
    ghost domain: (LinkDirectory, u32),
}

pub(in crate::pool::banked_lifo) tracked struct DrainEntitlement {
    tracked ticket: epoch_pending::drain,
    ghost epoch: EpochIdentity,
    ghost domain: (LinkDirectory, u32),
}

pub(in crate::pool::banked_lifo) tracked struct PendingEpoch {
    tracked model: epoch_pending::Instance,
    tracked state: epoch_pending::state,
    tracked supports: Map<MemberId, MemberTicket>,
}

impl PendingPop {
    pub(in crate::pool::banked_lifo) closed spec fn id(self) -> nat { self.ticket.element() }
    pub(in crate::pool::banked_lifo) closed spec fn epoch(self) -> EpochIdentity { self.epoch }

    pub(in crate::pool::banked_lifo) closed spec fn domain(self) -> (LinkDirectory, u32) { self.domain }

    pub(in crate::pool::banked_lifo) closed spec fn instance(self) -> InstanceId { self.ticket.instance_id() }
}

impl DrainEntitlement {
    pub(in crate::pool::banked_lifo) closed spec fn epoch(self) -> EpochIdentity { self.epoch }

    pub(in crate::pool::banked_lifo) closed spec fn domain(self) -> (LinkDirectory, u32) { self.domain }

    pub(in crate::pool::banked_lifo) closed spec fn instance(self) -> InstanceId { self.ticket.instance_id() }

    pub(in crate::pool::banked_lifo) closed spec fn cut(self) -> u32 { self.ticket.value().0 }

    pub(in crate::pool::banked_lifo) closed spec fn order(self) -> Seq<u32> { self.ticket.value().1 }
}

impl PendingEpoch {
    pub(in crate::pool::banked_lifo) closed spec fn epoch(self) -> EpochIdentity { self.model.identity() }

    pub(in crate::pool::banked_lifo) closed spec fn domain(self) -> (LinkDirectory, u32) { self.model.domain() }

    pub(in crate::pool::banked_lifo) closed spec fn instance(self) -> InstanceId { self.model.id() }

    pub(in crate::pool::banked_lifo) closed spec fn pending(self) -> nat { self.state.value().pops.len() }

    pub(in crate::pool::banked_lifo) closed spec fn cut(self) -> Option<u32> { self.state.value().cut }

    pub(in crate::pool::banked_lifo) closed spec fn suffix_order(self) -> Seq<u32> { self.state.value().suffix_order }

    pub(in crate::pool::banked_lifo) closed spec fn suffix(self) -> Option<u32> { self.state.value().suffix }

    pub(in crate::pool::banked_lifo) closed spec fn binding(self) -> Option<PendingBindingData> { self.state.value().binding }

    pub(in crate::pool::banked_lifo) closed spec fn sealed(self) -> Option<(nat, u32)> { self.state.value().seal }

    pub(in crate::pool::banked_lifo) closed spec fn installed(self) -> Option<(nat, u32)> { self.state.value().suffix_notice }

    pub(in crate::pool::banked_lifo) closed spec fn wf(self) -> bool {
        self.state.instance_id() == self.model.id()
    }

    pub(in crate::pool::banked_lifo) closed spec fn support_ids(self) -> Set<MemberId> {
        self.state.value().support_ids()
    }

    pub(in crate::pool::banked_lifo) closed spec fn supports(self) -> Map<MemberId, MemberTicket> {
        self.supports
    }

    pub(in crate::pool::banked_lifo) open spec fn support_key(self, id: MemberId) -> MemberKey {
        MemberKey { epoch: self.epoch(), pending: self.instance(), member: id }
    }

    pub(in crate::pool::banked_lifo) open spec fn registered_supports(self, registry: InstanceId) -> bool {
        forall|id: MemberId| #[trigger] self.supports().dom().contains(id) ==> {
            let ticket = self.supports()[id];
            ticket.instance_id() == registry && ticket.element() == self.support_key(id)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn covered(self, registry: InstanceId) -> bool {
        &&& self.wf()
        &&& self.supports().dom() == self.support_ids()
        &&& self.registered_supports(registry)
    }

    pub(in crate::pool::banked_lifo) proof fn support(tracked &self, registry: InstanceId, id: MemberId)
        -> (tracked ticket: &MemberTicket)
        requires self.covered(registry), self.support_ids().contains(id),
        ensures ticket.instance_id() == registry, ticket.element() == self.support_key(id),
    {
        self.supports.tracked_borrow(id)
    }

    pub(in crate::pool::banked_lifo) proof fn require_support(
        &self,
    )
        requires self.pending() != 0 || self.suffix().is_some(),
        ensures !self.support_ids().is_empty(),
    {
        let state = self.state.value();
        let id = if state.suffix.is_some() { MemberId::Drain } else { MemberId::Pop(state.pops.choose()) };
        state.support_contains(id);
        assert(self.support_ids().contains(id));
    }

    pub(in crate::pool::banked_lifo) proof fn install_support(
        tracked &mut self, registry: InstanceId, id: MemberId, tracked ticket: MemberTicket,
    )
        requires
            old(self).wf(), old(self).registered_supports(registry),
            !old(self).supports().dom().contains(id),
            old(self).supports().dom().insert(id) == old(self).support_ids(),
            ticket.instance_id() == registry, ticket.element() == old(self).support_key(id),
        ensures
            final(self).covered(registry), final(self).same_membership_ids(*old(self)),
            final(self).support_ids() == old(self).support_ids(),
            final(self).supports() == old(self).supports().insert(id, ticket),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
    {
        self.supports.tracked_insert(id, ticket);
    }

    pub(in crate::pool::banked_lifo) proof fn withdraw_support(
        tracked &mut self, registry: InstanceId, id: MemberId,
    ) -> (tracked ticket: MemberTicket)
        requires old(self).covered(registry), old(self).support_ids().contains(id),
        ensures
            final(self).same_membership_ids(*old(self)), final(self).support_ids() == old(self).support_ids(),
            ticket == old(self).supports()[id], ticket.instance_id() == registry,
            ticket.element() == old(self).support_key(id),
            final(self).supports() == old(self).supports().remove(id),
            final(self).registered_supports(registry),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
    {
        self.supports.tracked_remove(id)
    }

    pub(in crate::pool::banked_lifo) open spec fn owns_pop(self, pop: PendingPop) -> bool {
        &&& self.wf()
        &&& pop.epoch() == self.epoch()
        &&& pop.instance() == self.instance()
        &&& pop.domain() == self.domain()
    }

    pub(in crate::pool::banked_lifo) open spec fn owns_drain(self, drain: DrainEntitlement) -> bool {
        &&& self.wf()
        &&& drain.epoch() == self.epoch()
        &&& drain.instance() == self.instance()
        &&& drain.domain() == self.domain()
    }

    pub(in crate::pool::banked_lifo) proof fn start(epoch: EpochIdentity, domain: (LinkDirectory, u32)) -> (tracked state: Self)
        ensures
            state.wf(), state.epoch() == epoch, state.domain() == domain, state.pending() == 0, state.cut().is_none(), state.suffix().is_none(),
            state.binding().is_none(), state.sealed().is_none(), state.installed().is_none(),
            forall|registry: InstanceId| #[trigger] state.covered(registry),
    {
        let tracked (Tracked(model), Tracked(state), _, _, _, _, _, _, _) = epoch_pending::Instance::start(epoch, domain);
        state.value().support_empty();
        let tracked initialized = Self { model, state, supports: Map::tracked_empty() };
        assert(initialized.supports().dom() =~= initialized.support_ids());
        initialized
    }

    pub(in crate::pool::banked_lifo) proof fn issue_pop(tracked &mut self, last: bool) -> (tracked issued: (PendingPop, MemberIssue))
        requires old(self).wf(), old(self).cut().is_none(),
        ensures
            final(self).wf(), final(self).epoch() == old(self).epoch(), final(self).owns_pop(issued.0),
            issued.1.instance_id() == final(self).instance(),
            issued.1.element() == MemberId::Pop(issued.0.id()),
            !old(self).support_ids().contains(issued.1.element()),
            final(self).support_ids() == old(self).support_ids().insert(issued.1.element()),
            final(self).supports() == old(self).supports(),
            final(self).pending() == old(self).pending() + 1,
            final(self).instance() == old(self).instance(), final(self).domain() == old(self).domain(),
            final(self).cut() == if last { Some(0u32) } else { None },
            final(self).suffix() == old(self).suffix(),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
    {
        let ghost before = self.state.value();
        let tracked (Tracked(ticket), Tracked(issue)) = self.model.issue_pop(last, &mut self.state);
        let ghost after = self.state.value();
        assert(after.pops == before.pops.insert(before.next));
        PendingState::support_after_insert(before, after, before.next);
        (PendingPop { ticket, epoch: self.epoch(), domain: self.domain() }, issue)
    }

    pub(in crate::pool::banked_lifo) proof fn close_for_drain(tracked &mut self, cut: u32, order: Seq<u32>) -> (tracked issued: (DrainEntitlement, MemberIssue))
        requires old(self).wf(), old(self).cut().is_none(), cut > 0,
        ensures
            final(self).suffix_order() == order, issued.0.order() == order,
            final(self).owns_drain(issued.0), final(self).epoch() == old(self).epoch(), issued.0.cut() == cut,
            issued.1.instance_id() == final(self).instance(), issued.1.element() == MemberId::Drain,
            !old(self).support_ids().contains(MemberId::Drain),
            final(self).support_ids() == old(self).support_ids().insert(MemberId::Drain),
            final(self).supports() == old(self).supports(),
            final(self).instance() == old(self).instance(), final(self).domain() == old(self).domain(),
            final(self).pending() == old(self).pending(), final(self).cut() == Some(cut), final(self).suffix() == Some(cut),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
    {
        self.model.observe_open(&self.state);
        let ghost before = self.support_ids();
        let tracked (Tracked(ticket), Tracked(issue)) = self.model.close_for_drain(cut, order, &mut self.state);
        assert(self.support_ids() =~= before.insert(MemberId::Drain));
        (DrainEntitlement { ticket, epoch: self.epoch(), domain: self.domain() }, issue)
    }

    /// A copy of the persistent instance, so a ledger can refute a reissue of a spent member.
    pub(in crate::pool::banked_lifo) proof fn share_model(tracked &self) -> (tracked model: PendingModel)
        ensures model.id() == self.instance(),
    {
        self.model.clone()
    }

    pub(in crate::pool::banked_lifo) proof fn observe_pop(tracked &self, tracked pop: &PendingPop)
        requires self.owns_pop(*pop),
        ensures self.pending() > 0, self.support_ids().contains(MemberId::Pop(pop.id())),
    {
        self.model.observe_pop(pop.ticket.element(), &self.state, &pop.ticket);
        self.state.value().support_contains(MemberId::Pop(pop.id()));
    }

    pub(in crate::pool::banked_lifo) proof fn observe_drain(tracked &self, tracked drain: &DrainEntitlement)
        requires self.owns_drain(*drain),
        ensures self.suffix() == Some(drain.cut()), self.suffix_order() == drain.order(), self.support_ids().contains(MemberId::Drain),
    {
        self.model.observe_drain(drain.cut(), drain.order(), &self.state, &drain.ticket);
        self.state.value().support_contains(MemberId::Drain);
    }

    pub(in crate::pool::banked_lifo) proof fn remove_pop(tracked &mut self, tracked pop: PendingPop, tracked issue: MemberIssue)
        -> (tracked spent: MemberSpent)
        requires old(self).owns_pop(pop), issue.instance_id() == old(self).instance(),
            issue.element() == MemberId::Pop(pop.id()),
        ensures
            final(self).wf(), final(self).epoch() == old(self).epoch(),
            final(self).pending() + 1 == old(self).pending(),
            final(self).instance() == old(self).instance(), final(self).domain() == old(self).domain(),
            final(self).cut() == old(self).cut(), final(self).suffix() == old(self).suffix(),
            final(self).suffix_order() == old(self).suffix_order(),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
            final(self).supports() == old(self).supports(),
            final(self).support_ids() == old(self).support_ids().remove(MemberId::Pop(pop.id())),
            spent.instance_id() == old(self).instance(), spent.element() == MemberId::Pop(pop.id()),
    {
        let ghost before = self.support_ids();
        let id = pop.ticket.element();
        self.model.observe_pop(id, &self.state, &pop.ticket);
        let tracked spent = self.model.remove_pop(id, &mut self.state, pop.ticket, issue);
        assert(self.support_ids() =~= before.remove(MemberId::Pop(id)));
        spent
    }

    pub(in crate::pool::banked_lifo) proof fn take_suffix(tracked &mut self, tracked drain: DrainEntitlement, tracked issue: MemberIssue)
        -> (tracked spent: MemberSpent)
        requires old(self).owns_drain(drain), old(self).installed().is_some(),
            issue.instance_id() == old(self).instance(), issue.element() == MemberId::Drain,
        ensures
            old(self).suffix() == Some(drain.cut()),
            final(self).wf(), final(self).epoch() == old(self).epoch(),
            final(self).instance() == old(self).instance(), final(self).domain() == old(self).domain(),
            final(self).pending() == old(self).pending(),
            final(self).cut() == old(self).cut(), final(self).suffix().is_none(),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
            final(self).supports() == old(self).supports(),
            final(self).support_ids() == old(self).support_ids().remove(MemberId::Drain),
            spent.instance_id() == old(self).instance(), spent.element() == MemberId::Drain,
    {
        let ghost before = self.support_ids();
        self.observe_drain(&drain);
        let tracked spent = self.model.take_suffix(drain.cut(), drain.order(), &mut self.state, drain.ticket, issue);
        assert(self.support_ids() =~= before.remove(MemberId::Drain));
        spent
    }
    pub(in crate::pool::banked_lifo) open spec fn same_membership_ids(self, before: Self) -> bool {
        &&& self.wf()
        &&& self.epoch() == before.epoch()
        &&& self.instance() == before.instance()
        &&& self.domain() == before.domain()
        &&& self.pending() == before.pending()
        &&& self.cut() == before.cut()
        &&& self.suffix() == before.suffix()
        &&& self.suffix_order() == before.suffix_order()
        &&& self.support_ids() == before.support_ids()
    }

    pub(in crate::pool::banked_lifo) open spec fn same_membership(self, before: Self) -> bool {
        self.same_membership_ids(before) && self.supports() == before.supports()
    }

    pub(in crate::pool::banked_lifo) proof fn bind(
        tracked &mut self, data: PendingBindingData,
    ) -> (tracked binding: PendingBinding)
        requires
            old(self).wf(), old(self).epoch() == data.identity,
            old(self).domain() == (data.directory, data.limit),
            old(self).cut() == Some(data.cut), old(self).binding().is_none(),
        ensures
            final(self).same_membership(*old(self)), final(self).binding() == Some(data),
            final(self).sealed() == old(self).sealed(), final(self).installed() == old(self).installed(),
            binding.value() == data, binding.instance_id() == final(self).instance(),
    {
        self.model.bind(data, &mut self.state)
    }

    pub(in crate::pool::banked_lifo) proof fn seal(
        tracked &mut self, at: nat, slot: u32,
    ) -> (tracked seal: PendingSeal)
        requires
            old(self).wf(), old(self).binding().is_some(), old(self).sealed().is_none(),
            old(self).cut().is_some(), old(self).cut().unwrap() > 0,
            slot < old(self).binding().unwrap().limit,
        ensures
            final(self).same_membership(*old(self)), final(self).binding() == old(self).binding(),
            final(self).sealed() == Some((at, slot)), final(self).installed() == old(self).installed(),
            seal.value() == (at, slot), seal.instance_id() == final(self).instance(),
    {
        self.model.seal(at, slot, &mut self.state)
    }

    pub(in crate::pool::banked_lifo) proof fn publish_suffix(
        tracked &mut self, at: nat, slot: u32,
    ) -> (tracked suffix: PendingSuffix)
        requires
            old(self).wf(), old(self).sealed().is_some(), old(self).installed().is_none(),
            old(self).binding().is_some(), slot < old(self).binding().unwrap().limit,
        ensures
            final(self).same_membership(*old(self)), final(self).binding() == old(self).binding(),
            final(self).sealed() == old(self).sealed(), final(self).installed() == Some((at, slot)),
            suffix.value() == (at, slot), suffix.instance_id() == final(self).instance(),
    {
        self.model.publish_suffix(at, slot, &mut self.state)
    }

    pub(in crate::pool::banked_lifo) proof fn agree_binding(tracked &self, tracked known: &PendingBinding)
        requires self.wf(), known.instance_id() == self.instance(),
        ensures self.binding() == Some(known.value()),
    {
        self.model.agree_binding(known.value(), &self.state, known);
    }

    pub(in crate::pool::banked_lifo) proof fn agree_seal(tracked &self, tracked known: &PendingSeal)
        requires self.wf(), known.instance_id() == self.instance(),
        ensures self.sealed() == Some(known.value()),
    {
        self.model.agree_seal(known.value(), &self.state, known);
    }

    pub(in crate::pool::banked_lifo) proof fn agree_suffix(tracked &self, tracked known: &PendingSuffix)
        requires self.wf(), known.instance_id() == self.instance(),
        ensures self.installed() == Some(known.value()),
    {
        self.model.agree_suffix(known.value(), &self.state, known);
    }

}

} // verus!
