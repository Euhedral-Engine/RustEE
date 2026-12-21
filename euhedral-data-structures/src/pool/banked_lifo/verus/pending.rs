// verus: proven
//! Admission and drain tickets for one epoch.

use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::LinkDirectory;
use super::epoch_refs::EpochIdentity;

euhedral_weak_memory::objective_tokens!(epoch_pending {
    Instance,
    state,
    pops,
    drain,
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
    pub binding: Option<PendingBindingData>,
    pub seal: Option<(nat, u32)>,
    pub suffix_notice: Option<(nat, u32)>,
}

pub ghost struct PendingBindingData {
    pub identity: EpochIdentity,
    pub directory: LinkDirectory,
    pub origin: ThreadView,
    pub cut: u32,
    pub limit: u32,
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
            pub drain: Option<u32>,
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
            &&& self.state.suffix == self.drain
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

        init! {
            start(identity: EpochIdentity, domain: (LinkDirectory, u32)) {
                init identity = identity;
                init domain = domain;
                init state = PendingState {
                    next: 0, pops: Set::empty(), cut: None, suffix: None,
                    binding: None, seal: None, suffix_notice: None,
                };
                init pops = Set::empty();
                init drain = None;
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
                update state = PendingState {
                    next: id + 1,
                    pops: pre.state.pops.insert(id),
                    cut: if last { Some(0u32) } else { None },
                    ..pre.state
                };
            }
        }

        transition! {
            close_for_drain(cut: u32) {
                require(pre.state.cut.is_none() && cut > 0);
                add drain += Some(cut);
                update state = PendingState { cut: Some(cut), suffix: Some(cut), ..pre.state };
            }
        }

        transition! {
            remove_pop(id: nat) {
                remove pops -= set { id };
                update state = PendingState { pops: pre.state.pops.remove(id), ..pre.state };
            }
        }

        transition! {
            take_suffix(cut: u32) {
                remove drain -= Some(cut);
                update state = PendingState { suffix: None, ..pre.state };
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
            observe_drain(cut: u32) {
                have drain >= Some(cut);
                assert(pre.state.suffix == Some(cut));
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
        fn start_inductive(post: Self, identity: EpochIdentity, domain: (LinkDirectory, u32)) {}

        #[inductive(issue_pop)]
        fn issue_pop_inductive(pre: Self, post: Self, last: bool) {}

        #[inductive(close_for_drain)]
        fn close_for_drain_inductive(pre: Self, post: Self, cut: u32) {}

        #[inductive(remove_pop)]
        fn remove_pop_inductive(pre: Self, post: Self, id: nat) {}

        #[inductive(take_suffix)]
        fn take_suffix_inductive(pre: Self, post: Self, cut: u32) {}
    }
}

verus! {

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
}

impl PendingPop {
    pub(in crate::pool::banked_lifo) closed spec fn epoch(self) -> EpochIdentity { self.epoch }

    pub(in crate::pool::banked_lifo) closed spec fn domain(self) -> (LinkDirectory, u32) { self.domain }

    pub(in crate::pool::banked_lifo) closed spec fn instance(self) -> InstanceId { self.ticket.instance_id() }
}

impl DrainEntitlement {
    pub(in crate::pool::banked_lifo) closed spec fn epoch(self) -> EpochIdentity { self.epoch }

    pub(in crate::pool::banked_lifo) closed spec fn domain(self) -> (LinkDirectory, u32) { self.domain }

    pub(in crate::pool::banked_lifo) closed spec fn instance(self) -> InstanceId { self.ticket.instance_id() }

    pub(in crate::pool::banked_lifo) closed spec fn cut(self) -> u32 { self.ticket.value() }
}

impl PendingEpoch {
    pub(in crate::pool::banked_lifo) closed spec fn epoch(self) -> EpochIdentity { self.model.identity() }

    pub(in crate::pool::banked_lifo) closed spec fn domain(self) -> (LinkDirectory, u32) { self.model.domain() }

    pub(in crate::pool::banked_lifo) closed spec fn instance(self) -> InstanceId { self.model.id() }

    pub(in crate::pool::banked_lifo) closed spec fn pending(self) -> nat { self.state.value().pops.len() }

    pub(in crate::pool::banked_lifo) closed spec fn cut(self) -> Option<u32> { self.state.value().cut }

    pub(in crate::pool::banked_lifo) closed spec fn suffix(self) -> Option<u32> { self.state.value().suffix }

    pub(in crate::pool::banked_lifo) closed spec fn binding(self) -> Option<PendingBindingData> { self.state.value().binding }

    pub(in crate::pool::banked_lifo) closed spec fn sealed(self) -> Option<(nat, u32)> { self.state.value().seal }

    pub(in crate::pool::banked_lifo) closed spec fn installed(self) -> Option<(nat, u32)> { self.state.value().suffix_notice }

    pub(in crate::pool::banked_lifo) closed spec fn wf(self) -> bool {
        self.state.instance_id() == self.model.id()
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
    {
        let tracked (Tracked(model), Tracked(state), _, _, _, _, _) = epoch_pending::Instance::start(epoch, domain);
        Self { model, state }
    }

    pub(in crate::pool::banked_lifo) proof fn issue_pop(tracked &mut self, last: bool) -> (tracked pop: PendingPop)
        requires old(self).wf(), old(self).cut().is_none(),
        ensures
            final(self).wf(), final(self).epoch() == old(self).epoch(), final(self).owns_pop(pop),
            final(self).pending() == old(self).pending() + 1,
            final(self).instance() == old(self).instance(), final(self).domain() == old(self).domain(),
            final(self).cut() == if last { Some(0u32) } else { None },
            final(self).suffix() == old(self).suffix(),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
    {
        let tracked ticket = self.model.issue_pop(last, &mut self.state);
        PendingPop { ticket, epoch: self.epoch(), domain: self.domain() }
    }

    pub(in crate::pool::banked_lifo) proof fn close_for_drain(tracked &mut self, cut: u32) -> (tracked drain: DrainEntitlement)
        requires old(self).wf(), old(self).cut().is_none(), cut > 0,
        ensures
            final(self).owns_drain(drain), final(self).epoch() == old(self).epoch(), drain.cut() == cut,
            final(self).instance() == old(self).instance(), final(self).domain() == old(self).domain(),
            final(self).pending() == old(self).pending(), final(self).cut() == Some(cut), final(self).suffix() == Some(cut),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
    {
        self.model.observe_open(&self.state);
        let tracked ticket = self.model.close_for_drain(cut, &mut self.state);
        DrainEntitlement { ticket, epoch: self.epoch(), domain: self.domain() }
    }

    pub(in crate::pool::banked_lifo) proof fn observe_pop(tracked &self, tracked pop: &PendingPop)
        requires self.owns_pop(*pop),
        ensures self.pending() > 0,
    {
        self.model.observe_pop(pop.ticket.element(), &self.state, &pop.ticket);
    }

    pub(in crate::pool::banked_lifo) proof fn observe_drain(tracked &self, tracked drain: &DrainEntitlement)
        requires self.owns_drain(*drain),
        ensures self.suffix() == Some(drain.cut()),
    {
        self.model.observe_drain(drain.cut(), &self.state, &drain.ticket);
    }

    pub(in crate::pool::banked_lifo) proof fn remove_pop(tracked &mut self, tracked pop: PendingPop)
        requires old(self).owns_pop(pop),
        ensures
            final(self).wf(), final(self).epoch() == old(self).epoch(),
            final(self).pending() + 1 == old(self).pending(),
            final(self).instance() == old(self).instance(), final(self).domain() == old(self).domain(),
            final(self).cut() == old(self).cut(), final(self).suffix() == old(self).suffix(),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
    {
        let id = pop.ticket.element();
        self.model.observe_pop(id, &self.state, &pop.ticket);
        self.model.remove_pop(id, &mut self.state, pop.ticket);
    }

    pub(in crate::pool::banked_lifo) proof fn take_suffix(tracked &mut self, tracked drain: DrainEntitlement)
        requires old(self).owns_drain(drain), old(self).installed().is_some(),
        ensures
            old(self).suffix() == Some(drain.cut()),
            final(self).wf(), final(self).epoch() == old(self).epoch(),
            final(self).instance() == old(self).instance(), final(self).domain() == old(self).domain(),
            final(self).pending() == old(self).pending(),
            final(self).cut() == old(self).cut(), final(self).suffix().is_none(),
            final(self).binding() == old(self).binding(), final(self).sealed() == old(self).sealed(),
            final(self).installed() == old(self).installed(),
    {
        self.observe_drain(&drain);
        self.model.take_suffix(drain.cut(), &mut self.state, drain.ticket);
    }
    pub(in crate::pool::banked_lifo) open spec fn same_membership(self, before: Self) -> bool {
        &&& self.wf()
        &&& self.epoch() == before.epoch()
        &&& self.instance() == before.instance()
        &&& self.domain() == before.domain()
        &&& self.pending() == before.pending()
        &&& self.cut() == before.cut()
        &&& self.suffix() == before.suffix()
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
