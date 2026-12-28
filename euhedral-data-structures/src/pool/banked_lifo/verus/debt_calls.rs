// verus: proven
//! Single-use exchange rights issued by the physical debt precheck.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, UpdateData, group_view_history, update_success,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::custody::{DebtPaymentDone, DebtReleaseSeal};
use super::super::encoding::{Encoding, FIRST_EPOCH};
use super::backings::{
    BackingPred, BackingState, DebtLink, DebtStart, FirstPosition, FirstPositionKind,
    FirstPositionTicket,
};

use super::super::record::NO_DEBT;
use super::UniqueKeyValueToken;
use super::epoch_charges::epoch_charges;
use super::epoch_refs::{EpochIdentity, EpochLifetime};
use super::id_model::IdRelease;
use super::inventory::bitmap_inventory;
use super::metadata::{MetadataBinding, MetadataKey};
use super::record_fields::FieldState;
use super::refs_model::{
    DebtAcknowledgment, DebtDraft, RecordDecrement, RecordPublication, ReferenceUnits, ref_model,
};
use super::slot_actors::SlotActor;

mod debt_payers;

euhedral_weak_memory::objective_tokens!(debt_calls {
    Instance,
    next,
    issued
});

verus! {

pub ghost struct DebtCheck {
    pub record: MetadataKey,
    pub birth: nat,
    pub value: u64,
    pub event: LoadData,
}

pub ghost struct DebtResult {
    pub record: MetadataKey,
    pub birth: nat,
    pub value: u64,
    pub event: UpdateData,
}

pub ghost struct DebtSettlement {
    pub subject: Option<(DebtKey, RecordPublication)>,
    pub checked: Option<(AtomicPointsTo<u64>, LoadData, u64, ThreadView)>,
    pub exchanged: Option<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, DebtResult, ThreadView)>,
    pub birth_read: Option<(AtomicPointsTo<u32>, LoadData, u32, ThreadView)>,
    pub predecessor: Option<(DebtKey, RecordPublication)>,
    pub decremented: Option<(ThreadView, RecordDecrement)>,
    pub returned: Option<(IdRelease, ThreadView)>,
    pub discharged: Option<DebtDischarged>,
}

pub ghost struct DebtCheckout {
    pub binding: MetadataBinding,
    pub fields: FieldState,
    pub epoch: Option<EpochLifetime>,
    pub epoch_identity: EpochIdentity,
    pub inline_charge: Option<epoch_charges::slots>,
    pub call: nat,
}

} // verus!

tokenized_state_machine! {
    debt_calls {
        fields {
            #[sharding(variable)]
            pub next: nat,
            #[sharding(map)]
            pub issued: Map<nat, DebtCheck>,
        }

        #[invariant]
        pub fn assigned(&self) -> bool {
            forall|id: nat| #[trigger] self.issued.dom().contains(id) ==> id < self.next
        }

        init! {
            new() {
                init next = 0;
                init issued = Map::empty();
            }
        }

        transition! {
            issue(checked: DebtCheck) {
                require(checked.value != NO_DEBT as u64 && checked.event.order == Ordering::Relaxed);
                add issued += [pre.next => checked];
                update next = pre.next + 1;
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self) {}

        #[inductive(issue)]
        fn issue_inductive(pre: Self, post: Self, checked: DebtCheck) {}
    }
}

mod debt_storage_tokens {
    use super::debt_storage;

    euhedral_weak_memory::objective_tokens!(debt_storage {
        Instance,
        state,
        committed,
        paying,
        discharged
    });
}

verus! {

broadcast use group_view_history;

pub type DebtKey = (InstanceId, nat);
pub type DebtCommitted = debt_storage::committed;
pub(in crate::pool::banked_lifo) type DebtPayment = debt_storage::paying;
pub(in crate::pool::banked_lifo) type DebtDischarged = debt_storage::discharged;
pub type DebtState = (debt_storage::Instance, (debt_storage::state, DebtLink));
pub type DebtInvariant = ObjectiveInvariant<(InstanceId, InstanceId, InstanceId), DebtState, DebtCustody>;

pub ghost struct DebtInstall {
    pub encoding: Encoding,
    pub available: u32,
    pub previous: usize,
    pub previous_origin: Option<(DebtKey, RecordPublication)>,
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
    pub entered: ThreadView,
    pub finished: ThreadView,
}

impl DebtInstall {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(self, candidate: RecordPublication) -> bool {
        let next = (self.available + 1) as u32;
        let previous = self.encoding.word(self.available, self.previous);
        let following = self.encoding.word(next, candidate.binding.key.index);
        &&& self.encoding.wf() && 0 < self.available < u32::MAX
        &&& self.encoding.valid(self.available, self.previous) && self.previous != self.encoding.empty_id()
        &&& self.previous_origin.is_some() == (self.previous != FIRST_EPOCH)
        &&& self.previous_origin.is_some() ==> {
            let (key, record) = self.previous_origin.unwrap();
            &&& key.0 == record.binding.key.refs.1 && record.binding.key.index == self.previous
            &&& self.event.load_message_view.contains(record.view)
        }
        &&& self.encoding.valid(next, candidate.binding.key.index)
        &&& self.encoding.record_id(candidate.binding.key.index)
        &&& self.event.success_order == Ordering::AcqRel && self.event.failure_order == Some(Ordering::Acquire)
        &&& self.event.weak == Some(false)
        &&& self.before.loc() == self.after.loc()
        &&& self.before.hist().is_max_timestamp(self.event.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.event.load_timestamp + 1)
        &&& update_success(self.before, self.after, self.entered, self.finished, previous, following,
            Ordering::AcqRel, self.event)
        &&& self.finished.contains(candidate.view)
        &&& candidate.fields.debt.point.hist().get_value(candidate.fields.debt.last) == Some(self.previous as u64)
        &&& candidate.fields.birth.point.hist().get_value(candidate.fields.birth.last) == Some(next)
    }
}

pub ghost struct DebtOrigin {
    pub candidate: RecordPublication,
    pub install: DebtInstall,
    pub previous: usize,
    pub amount: u64,
    pub view: ThreadView,
    pub units: Option<ReferenceUnits>,
}

impl DebtOrigin {
    pub closed spec fn installed(self) -> bool {
        &&& self.install.witnessed(self.candidate)
        &&& self.units.is_some() ==> self.units.unwrap().ordinary()
        &&& self.previous == self.install.previous
        &&& self.view == self.install.finished
        &&& self.amount == self.install.available + 2
        &&& 3 <= self.amount <= self.install.encoding.capacity() + 1
        &&& self.install.previous_origin == if self.units.is_some() {
            let units = self.units.unwrap();
            Some(((units.publication.instance_id(), units.birth), units.publication.value()))
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) proof fn project_install(self)
        requires self.installed(),
        ensures
            self.units.is_some() ==> self.units.unwrap().ordinary(),
            self.install.witnessed(self.candidate),
            self.previous == self.install.previous && self.view == self.install.finished,
            self.amount == self.install.available + 2,
            3 <= self.amount <= self.install.encoding.capacity() + 1,
            self.previous != NO_DEBT,
            self.units.is_some() == (self.previous != FIRST_EPOCH),
            self.install.previous_origin == if self.units.is_some() {
                let units = self.units.unwrap();
                Some(((units.publication.instance_id(), units.birth), units.publication.value()))
            } else { None },
    {}

    pub closed spec fn valid(self, key: DebtKey, registry: InstanceId) -> bool {
        let candidate = self.candidate;
        &&& self.installed()
        &&& candidate.binding.key.refs.1 == key.0 && candidate.binding.key.registry == registry
        &&& self.view.contains(candidate.view)
        &&& candidate.fields.debt.point.hist().get_value(candidate.fields.debt.last) == Some(self.previous as u64)
        &&& candidate.fields.birth.point.hist().contains_timestamp(candidate.fields.birth.last)
        &&& self.amount == candidate.fields.birth.point.hist().value(candidate.fields.birth.last) + 1
        &&& self.units.is_some() == (self.previous != FIRST_EPOCH)
        &&& self.previous != NO_DEBT
        &&& self.units.is_some() ==> {
            let units = self.units.unwrap();
            let key = units.publication.value().binding.key;
            &&& key.registry == registry && key.index == self.previous
            &&& units.acquired_for(key, self.view, self.amount) && units.ordinary()
        }
    }

    pub(in crate::pool::banked_lifo) proof fn facts(self, key: DebtKey, registry: InstanceId)
        requires self.valid(key, registry),
        ensures
            self.installed(), self.install.witnessed(self.candidate),
            self.install.previous_origin == if self.units.is_some() {
                let units = self.units.unwrap();
                Some(((units.publication.instance_id(), units.birth), units.publication.value()))
            } else { None },
            self.candidate.binding.key.refs.1 == key.0 && self.candidate.binding.key.registry == registry,
            self.view.contains(self.candidate.view),
            self.candidate.fields.debt.point.hist().get_value(self.candidate.fields.debt.last) == Some(self.previous as u64),
            self.candidate.fields.birth.point.hist().contains_timestamp(self.candidate.fields.birth.last),
            self.amount == self.candidate.fields.birth.point.hist().value(self.candidate.fields.birth.last) + 1,
            self.units.is_some() == (self.previous != FIRST_EPOCH), self.previous != NO_DEBT,
            self.units.is_some() ==> {
                let units = self.units.unwrap();
                let key = units.publication.value().binding.key;
                key.registry == registry && key.index == self.previous && units.acquired_for(key, self.view, self.amount) && units.ordinary()
            },
    {}
}

pub ghost struct PayingDebt {
    pub units: ReferenceUnits,
    pub actor: Option<SlotActor>,
}

pub open spec fn position_for_payment(
    ticket: FirstPositionTicket, backing: InstanceId, key: DebtKey, payment: PayingDebt,
) -> bool {
    &&& ticket.instance_id() == backing
    &&& payment.actor.is_some() && ticket.key() == payment.actor.unwrap().key()
    &&& payment.actor.unwrap().value().can_pay_debt()
    &&& ticket.value() == (FirstPosition {
        occupation: payment.units.occupation(),
        kind: FirstPositionKind::Payment(key),
        actor: payment.actor.unwrap(),
    })
}

pub ghost struct DebtLedger {
    pub origins: Map<DebtKey, DebtOrigin>,
    pub paid: Map<DebtKey, ref_model::exchanges>,
    pub paying: Map<DebtKey, PayingDebt>,
    pub positions: Map<DebtKey, FirstPositionTicket>,
    pub discharged: Map<DebtKey, DebtPaymentDone>,
    pub seals: Map<DebtKey, DebtReleaseSeal>,
    pub drafts: Map<DebtKey, DebtDraft>,
}

impl DebtLedger {
    pub open spec fn registered(self, registry: InstanceId) -> bool {
        &&& self.paid.dom().subset_of(self.origins.dom())
        &&& self.paying.dom().subset_of(self.paid.dom())
        &&& self.discharged.dom().subset_of(self.paid.dom())
        &&& forall|key: DebtKey| #[trigger] self.discharged.dom().contains(key) ==> {
            &&& self.origins.get(key).is_some()
            &&& self.origins[key].units == Some(self.discharged[key].units())
            &&& self.discharged[key].key() == key
        }
        &&& self.paying.dom().disjoint(self.discharged.dom())
        &&& forall|first: DebtKey, second: DebtKey| first != second
            && #[trigger] self.paying.dom().contains(first) && #[trigger] self.paying.dom().contains(second)
            && self.paying[first].actor.is_some() && self.paying[second].actor.is_some() ==> {
                let left = self.paying[first].actor.unwrap();
                let right = self.paying[second].actor.unwrap();
                (left.instance_id(), left.key()) != (right.instance_id(), right.key())
            }
        &&& forall|key: DebtKey| #[trigger] self.origins.dom().contains(key)
            ==> self.origins[key].valid(key, registry)
        &&& forall|key: DebtKey| #[trigger] self.paying.dom().contains(key)
            ==> self.paying[key].actor.is_some() && self.origins.get(key).is_some() && self.origins[key].units == Some(self.paying[key].units)
        &&& forall|key: DebtKey| #[trigger] self.paid.dom().contains(key)
            ==> (self.origins[key].units.is_some() == (self.paying.dom().contains(key) || self.discharged.dom().contains(key)))
    }
}

pub struct DebtCustody;

impl InvariantPredicate<(InstanceId, InstanceId, InstanceId), DebtState> for DebtCustody {
    open spec fn inv(key: (InstanceId, InstanceId, InstanceId), state: DebtState) -> bool {
        state.0.id() == key.1 && state.1.0.instance_id() == key.1 && state.0.registry() == key.0
            && state.0.backing() == key.2 && state.1.1.instance_id() == key.2 && state.1.1.value() == key.1
    }
}

} // verus!

tokenized_state_machine! {
    debt_storage {
        fields {
            #[sharding(constant)]
            pub registry: InstanceId,
            #[sharding(constant)]
            pub backing: InstanceId,
            #[sharding(variable)]
            pub state: DebtLedger,
            #[sharding(persistent_map)]
            pub committed: Map<DebtKey, DebtOrigin>,
            #[sharding(map)]
            pub paying: Map<DebtKey, PayingDebt>,
            #[sharding(persistent_map)]
            pub discharged: Map<DebtKey, DebtPaymentDone>,
            #[sharding(storage_map)]
            pub seals: Map<DebtKey, DebtReleaseSeal>,
            #[sharding(storage_map)]
            pub outstanding: Map<DebtKey, (Option<ReferenceUnits>, ref_model::unpaid)>,
            #[sharding(storage_map)]
            pub exchanges: Map<DebtKey, ref_model::exchanges>,
            #[sharding(storage_map)]
            pub drafts: Map<DebtKey, ref_model::debt_drafts>,
            #[sharding(storage_map)]
            pub actors: Map<DebtKey, FirstPositionTicket>,
        }

        #[invariant]
        pub fn payment_actors(&self) -> bool {
            &&& self.actors == self.state.positions
            &&& self.actors.dom().subset_of(self.paying.dom())
            &&& forall|key: DebtKey| #[trigger] self.paying.dom().contains(key) ==> {
                let payment = self.paying[key];
                &&& payment.actor.is_some() && self.actors.dom().contains(key)
                &&& payment.actor.is_some() ==> position_for_payment(self.actors[key], self.backing, key, payment)
            }
            &&& forall|a: DebtKey, b: DebtKey| a != b && #[trigger] self.actors.dom().contains(a)
                && #[trigger] self.actors.dom().contains(b) ==>
                    self.actors[a].key() != self.actors[b].key()
        }

        #[invariant]
        pub fn ownership(&self) -> bool {
            &&& self.committed == self.state.origins
            &&& self.exchanges == self.state.paid
            &&& self.paying == self.state.paying
            &&& self.discharged == self.state.discharged
            &&& self.seals == self.state.seals && self.seals.dom() == self.discharged.dom()
            &&& forall|key: DebtKey| #[trigger] self.state.seals.dom().contains(key)
                ==> self.state.seals[key].charged(self.backing)
                && self.state.seals[key].done() == self.state.discharged[key]
                && self.state.seals[key].bitmap_sample() == self.state.discharged[key].bitmap_receipt()
            &&& self.paying.dom().disjoint(self.discharged.dom())
            &&& self.discharged.dom().subset_of(self.state.paid.dom())
            &&& forall|key: DebtKey| #[trigger] self.state.discharged.dom().contains(key) ==>
                self.committed.get(key).is_some()
                && self.committed[key].units == Some(self.state.discharged[key].units())
                && self.state.discharged[key].key() == key
            &&& self.paying.dom().subset_of(self.state.paid.dom())
            &&& forall|key: DebtKey| #[trigger] self.state.paid.dom().contains(key) ==>
                (self.committed[key].units.is_some() ==
                    (self.state.paying.dom().contains(key) || self.state.discharged.dom().contains(key)))
            &&& forall|key: DebtKey| #[trigger] self.state.paying.dom().contains(key) ==>
                self.committed.get(key).is_some() && self.committed[key].units == Some(self.state.paying[key].units)
            &&& self.drafts.dom() == self.state.drafts.dom() && self.drafts.dom() == self.committed.dom()
            &&& forall|key: DebtKey| #[trigger] self.state.drafts.dom().contains(key) ==> {
                let draft = self.state.drafts[key];
                &&& draft.paired() && draft.original == self.drafts[key]
                &&& (draft.instance_id(), draft.key()) == key && draft.value() == self.committed[key].candidate
            }
            &&& self.exchanges.dom().subset_of(self.committed.dom())
            &&& self.outstanding.dom() == self.committed.dom().difference(self.exchanges.dom())
            &&& forall|key: DebtKey| #[trigger] self.committed.dom().contains(key)
                ==> self.committed[key].valid(key, self.registry)
            &&& forall|key: DebtKey| #[trigger] self.outstanding.dom().contains(key)
                ==> self.outstanding[key] == (self.committed[key].units, self.state.drafts[key].ticket)
            &&& forall|key: DebtKey| #[trigger] self.exchanges.dom().contains(key)
                ==> paid_matches(key, self.committed[key], self.exchanges[key])
        }

        init! {
            start(registry: InstanceId, backing: InstanceId) {
                init registry = registry;
                init backing = backing;
                init state = DebtLedger { origins: Map::empty(), paid: Map::empty(), paying: Map::empty(), positions: Map::empty(), discharged: Map::empty(), seals: Map::empty(), drafts: Map::empty() };
                init committed = Map::empty();
                init paying = Map::empty();
                init discharged = Map::empty();
                init seals = Map::empty();
                init outstanding = Map::empty();
                init exchanges = Map::empty();
                init drafts = Map::empty();
                init actors = Map::empty();
            }
        }

        transition! {
            deposit(key: DebtKey, origin: DebtOrigin, units: Option<ReferenceUnits>, draft: DebtDraft) {
                require(!pre.state.origins.dom().contains(key));
                require(origin.valid(key, pre.registry) && origin.units == units);
                require(draft.paired() && (draft.instance_id(), draft.key()) == key && draft.value() == origin.candidate);
                add committed (union)= [key => origin];
                deposit outstanding += [key => (units, draft.ticket)];
                deposit drafts += [key => draft.original];
                update state = DebtLedger { origins: pre.state.origins.insert(key, origin),
                    drafts: pre.state.drafts.insert(key, draft), ..pre.state };
            }
        }

        transition! {
            withdraw(key: DebtKey, origin: DebtOrigin, exchange: ref_model::exchanges, ticket: Option<FirstPositionTicket>) {
                let actor = if ticket.is_some() { Some(ticket.unwrap().value().actor) } else { None };
                have committed >= [key => origin];
                require(!pre.state.paid.dom().contains(key));
                require(paid_matches(key, origin, exchange));
                require(origin.units.is_some() ==> ticket.is_some());
                require(ticket.is_some() ==> origin.units.is_some() && position_for_payment(ticket.unwrap(),
                    pre.backing, key, PayingDebt { units: origin.units.unwrap(), actor }));
                require(ticket.is_some() ==> forall|prior: DebtKey| #[trigger] pre.state.paying.dom().contains(prior)
                    && pre.state.paying[prior].actor.is_some() ==> pre.state.paying[prior].actor.unwrap().key() != ticket.unwrap().key());
                withdraw outstanding -= [key => (origin.units, pre.state.drafts[key].ticket)];
                assert(pre.state.drafts[key].ticket.instance_id() == key.0);
                assert(pre.state.drafts[key].ticket.element() == key.1);
                deposit exchanges += [key => exchange];
                let added = if origin.units.is_some() {
                    Map::empty().insert(key, PayingDebt { units: origin.units.unwrap(), actor })
                } else { Map::empty() };
                add paying += (added);
                let rights = if ticket.is_some() { Map::empty().insert(key, ticket.unwrap()) } else { Map::empty() };
                deposit actors += (rights);
                let paying = if origin.units.is_some() {
                    pre.state.paying.insert(key, PayingDebt { units: origin.units.unwrap(), actor })
                } else { pre.state.paying };
                let positions = if ticket.is_some() { pre.state.positions.insert(key, ticket.unwrap()) } else { pre.state.positions };
                update state = DebtLedger { paid: pre.state.paid.insert(key, exchange), paying, positions, ..pre.state };
            }
        }

        transition! {
            discharge(key: DebtKey, seal: DebtReleaseSeal, actor: Option<SlotActor>) {
                let done = seal.done();
                require(done.key() == key && seal.bitmap_sample() == done.bitmap_receipt());
                require(seal.charged(pre.backing));
                remove paying -= [key => PayingDebt { units: done.units(), actor }];
                assert(actor.is_some() ==> position_for_payment(pre.state.positions[key], pre.backing, key,
                    PayingDebt { units: done.units(), actor }));
                let rights = if actor.is_some() { Map::empty().insert(key, pre.state.positions[key]) } else { Map::empty() };
                withdraw actors -= (rights);
                deposit seals += [key => seal];
                add discharged (union)= [key => done];
                update state = DebtLedger { paying: pre.state.paying.remove(key), positions: pre.state.positions.remove(key),
                    discharged: pre.state.discharged.insert(key, done), seals: pre.state.seals.insert(key, seal), ..pre.state };
            }
        }

        #[inductive(discharge)]
        fn discharge_inductive(pre: Self, post: Self, key: DebtKey, seal: DebtReleaseSeal, actor: Option<SlotActor>) {
            assert(post.paying =~= pre.paying.remove(key));
            assert(post.discharged =~= pre.discharged.insert(key, seal.done()));
            assert(post.seals.dom() =~= post.discharged.dom());
            assert(pre.actors.dom().contains(key) == actor.is_some());
            assert(post.actors =~= pre.actors.remove(key));
            assert(post.actors =~= post.state.positions);
            assert(post.actors.dom().subset_of(post.paying.dom()));
            assert(post.payment_actors());
        }

        property! {
            recorded_seal(key: DebtKey) {
                require(pre.state.discharged.dom().contains(key));
                let seal = pre.state.seals[key];
                guard seals >= [key => seal];
                assert(seal.done() == pre.state.discharged[key]);
                assert(seal.bitmap_sample() == pre.state.discharged[key].bitmap_receipt());
                assert(seal.charged(pre.backing));
            }
        }

        property! {
            settled_seal(key: DebtKey, done: DebtPaymentDone) {
                have discharged >= [key => done];
                assert(pre.state.discharged.get(key) == Some(done));
                guard seals >= [key => pre.state.seals[key]];
                assert(pre.state.seals[key].done() == done);
                assert(pre.state.seals[key].bitmap_sample() == done.bitmap_receipt());
            }
        }

        property! {
            registered_ledger() {
                assert(pre.state.registered(pre.registry));
            }
        }

        property! {
            checkout(key: DebtKey, payment: PayingDebt) {
                have paying >= [key => payment];
                assert(pre.state.paying.get(key) == Some(payment));
                assert(pre.state.paid.dom().contains(key));
                assert(pre.state.origins.get(key).is_some() && pre.state.origins[key].units == Some(payment.units));
            }
        }

        property! {
            payment_ticket(key: DebtKey) {
                require(pre.state.paying.dom().contains(key) && pre.state.paying[key].actor.is_some());
                let ticket = pre.state.positions[key];
                assert(position_for_payment(ticket, pre.backing, key, pre.state.paying[key]));
                guard actors >= [key => ticket];
            }
        }

        transition! {
            observe(key: DebtKey, origin: DebtOrigin) {
                require(pre.state.origins.get(key) == Some(origin));
                add committed (union)= [key => origin];
            }
        }

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self, key: DebtKey, origin: DebtOrigin) {
            assert(post.committed =~= pre.committed);
        }

        property! {
            draft_for(key: DebtKey, draft: DebtDraft) {
                require(pre.state.origins.dom().contains(key));
                require(draft == pre.state.drafts[key]);
                guard drafts >= [key => draft.original];
                assert((draft.instance_id(), draft.key()) == key);
            }
        }

        property! {
            unpaid_at(key: DebtKey) {
                require(pre.state.origins.dom().contains(key));
                require(!pre.state.paid.dom().contains(key));
                let draft = pre.state.drafts[key];
                guard outstanding >= [key => (pre.state.origins[key].units, draft.ticket)];
                assert(draft.ticket.instance_id() == key.0 && draft.ticket.element() == key.1);
            }
        }

        property! {
            confirmation(key: DebtKey, origin: DebtOrigin) {
                have committed >= [key => origin];
                assert(pre.state.origins.get(key) == Some(origin));
                assert(origin.valid(key, pre.registry));
            }
        }

        property! {
            payment(key: DebtKey, origin: DebtOrigin, exchange: ref_model::exchanges) {
                have committed >= [key => origin];
                require(pre.state.paid.get(key) == Some(exchange));
                guard exchanges >= [key => exchange];
                assert(paid_matches(key, origin, exchange));
            }
        }

        #[inductive(start)]
        fn start_inductive(post: Self, registry: InstanceId, backing: InstanceId) {
            assert(post.outstanding.dom() =~= post.committed.dom().difference(post.exchanges.dom()));
        }

        #[inductive(deposit)]
        fn deposit_inductive(pre: Self, post: Self, key: DebtKey, origin: DebtOrigin, units: Option<ReferenceUnits>, draft: DebtDraft) {
            assert(post.committed =~= post.state.origins);
            assert(post.drafts.dom() =~= post.committed.dom());
            assert(post.outstanding.dom() =~= post.committed.dom().difference(post.exchanges.dom()));
        }

        #[inductive(withdraw)]
        fn withdraw_inductive(pre: Self, post: Self, key: DebtKey, origin: DebtOrigin, exchange: ref_model::exchanges, ticket: Option<FirstPositionTicket>) {
            assert(post.outstanding.dom() =~= post.committed.dom().difference(post.exchanges.dom()));
            assert(post.paying =~= post.state.paying);
            assert(!pre.paying.dom().contains(key));
            assert(!pre.actors.dom().contains(key));
            assert(post.actors =~= post.state.positions);
            assert(post.actors.dom().subset_of(post.paying.dom()));
            assert forall|active: DebtKey| #[trigger] post.paying.dom().contains(active) implies {
                let payment = post.paying[active];
                &&& payment.actor.is_some() && post.actors.dom().contains(active)
                &&& payment.actor.is_some() ==> position_for_payment(post.actors[active], post.backing, active, payment)
            } by {
                if active == key {
                    assert(origin.units.is_some());
                } else {
                    assert(pre.paying.dom().contains(active));
                    assert(post.paying[active] == pre.paying[active]);
                }
            }
            assert(post.payment_actors());
        }
    }
}

verus! {

pub open spec fn paid_matches(key: DebtKey, origin: DebtOrigin, exchange: ref_model::exchanges) -> bool {
    &&& exchange.instance_id() == key.0
    &&& exchange.value().record == origin.candidate.binding.key
    &&& exchange.value().birth == key.1
    &&& exchange.value().value == origin.previous as u64
    &&& exchange.value().value != NO_DEBT as u64
    &&& exchange.value().event.load_timestamp == origin.candidate.fields.debt.last
    &&& exchange.value().event.success_order == Ordering::AcqRel
    &&& exchange.value().event.failure_order.is_none() && exchange.value().event.weak.is_none()
}

impl DebtCustody {
    pub(in crate::pool::banked_lifo) proof fn project_ledger(tracked state: &DebtState)
        requires state.0.id() == state.1.0.instance_id(),
        ensures state.1.0.value().registered(state.0.registry()),
    {
        state.0.registered_ledger(&state.1.0);
    }

    pub(in crate::pool::banked_lifo) proof fn initialize(registry: InstanceId, backing: InstanceId, namespace: int, tracked startup: DebtStart)
        -> (tracked custody: DebtInvariant)
        requires startup.0.id() == backing, startup.1.instance_id() == backing,
        ensures custody.constant().0 == registry, custody.constant().2 == backing, custody.namespace() == namespace,
    {
        let tracked (Tracked(instance), Tracked(state), _, _, _) =
            debt_storage::Instance::start(registry, backing, Map::tracked_empty(), Map::tracked_empty(),
                Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty());
        let ghost key = (registry, instance.id(), backing);
        let tracked link = startup.0.register_debt(instance.id(), startup.1);
        ObjectiveInvariant::new(key, (instance, (state, link)), namespace)
    }

    pub(in crate::pool::banked_lifo) proof fn deposit(
        tracked state: &mut DebtState, tracked mut candidate: DebtDraft,
        tracked predecessor: Option<ReferenceUnits>, commit: DebtInstall,
    ) -> (tracked receipt: DebtCommitted)
        requires
            Self::inv((candidate.value().binding.key.registry, old(state).0.id(), old(state).0.backing()), *old(state)),
            candidate.paired(), candidate.value().binding.key.refs.1 == candidate.instance_id(),
            commit.witnessed(candidate.value()),
            predecessor.is_some() == (commit.previous != FIRST_EPOCH),
            predecessor.is_some() ==> {
                let units = predecessor.unwrap();
                let key = units.publication.value().binding.key;
                &&& key.registry == candidate.value().binding.key.registry
                &&& key.index == commit.previous
                &&& commit.previous_origin == Some(((units.publication.instance_id(), units.birth), units.publication.value()))
                &&& units.acquired_for(key, commit.finished, (commit.available + 2) as u64) && units.ordinary()
            },
        ensures
            Self::inv((candidate.value().binding.key.registry, old(state).0.id(), old(state).0.backing()), *final(state)), final(state).0 == old(state).0,
            receipt.instance_id() == final(state).0.id(), receipt.key() == (candidate.instance_id(), candidate.key()),
            receipt.value().candidate == candidate.value(), receipt.value().units == predecessor,
            receipt.value().install == commit, receipt.value().installed(),
            receipt.value().previous == commit.previous, receipt.value().amount == commit.available + 2,
            receipt.value().view == commit.finished,
    {
        let key = (candidate.instance_id(), candidate.key());
        let origin = DebtOrigin {
            candidate: candidate.value(), install: commit, previous: commit.previous,
            amount: (commit.available + 2) as u64, view: commit.finished, units: predecessor,
        };
        if state.1.0.value().origins.dom().contains(key) {
            let tracked original = state.0.draft_for(key, state.1.0.value().drafts[key], &state.1.0);
            candidate.original.unique(original);
            assert(false);
        }
        state.0.deposit(key, origin, predecessor, candidate, &mut state.1.0, (predecessor, candidate.ticket), candidate.original)
    }

    pub(in crate::pool::banked_lifo) proof fn observe(
        tracked state: &DebtState, key: DebtKey,
    ) -> (tracked commit: DebtCommitted)
        requires state.0.id() == state.1.0.instance_id(), state.1.0.value().origins.dom().contains(key),
        ensures
            commit.instance_id() == state.0.id(), commit.key() == key,
            commit.value() == state.1.0.value().origins[key], commit.value().installed(),
    {
        let tracked commit = state.0.observe(key, state.1.0.value().origins[key], &state.1.0);
        Self::confirm(state, &commit);
        commit
    }

    pub(in crate::pool::banked_lifo) proof fn confirm(tracked state: &DebtState, tracked commit: &DebtCommitted)
        requires state.0.id() == state.1.0.instance_id() && state.0.id() == commit.instance_id(),
        ensures
            state.1.0.value().origins.get(commit.key()) == Some(commit.value()),
            commit.value().valid(commit.key(), state.0.registry()),
    {
        state.0.confirmation(commit.key(), commit.value(), &state.1.0, commit);
    }

    pub(in crate::pool::banked_lifo) proof fn payment<'a>(
        tracked state: &'a DebtState, tracked commit: &'a DebtCommitted,
    ) -> (tracked paid: &'a ref_model::exchanges)
        requires
            state.0.id() == state.1.0.instance_id() && state.0.id() == commit.instance_id(),
            state.1.0.value().paid.dom().contains(commit.key()),
        ensures paid_matches(commit.key(), commit.value(), *paid),
    {
        state.0.payment(commit.key(), commit.value(), state.1.0.value().paid[commit.key()], &state.1.0, commit)
    }

    /// Every observer of the completed exchange can recover the winning
    /// entry, even while its payer still holds the predecessor.
    pub(in crate::pool::banked_lifo) proof fn acknowledged(
        tracked state: &DebtState, key: DebtKey, tracked receipt: &DebtAcknowledgment,
    )
        requires
            state.0.id() == state.1.0.instance_id(),
            state.1.0.value().origins.dom().contains(key), receipt.matches(key),
        ensures state.1.0.value().paid.dom().contains(key),
    {
        if !state.1.0.value().paid.dom().contains(key) {
            let tracked pending = state.0.unpaid_at(key, &state.1.0);
            receipt.model.excludes_unpaid(key.1, &pending.1, &receipt.paid);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn confirm_payment(tracked state: &DebtState, tracked payment: &DebtPayment)
        requires state.0.id() == state.1.0.instance_id() && state.0.id() == payment.instance_id(),
        ensures
            state.1.0.value().paying.get(payment.key()) == Some(payment.value()),
            state.1.0.value().paid.dom().contains(payment.key()),
    {
        state.0.checkout(payment.key(), payment.value(), &state.1.0, payment);
    }

    pub(in crate::pool::banked_lifo) proof fn confirm_discharge(
        tracked state: &DebtState, tracked receipt: &DebtDischarged,
    )
        requires state.0.id() == state.1.0.instance_id(), receipt.instance_id() == state.0.id(),
        ensures state.1.0.value().discharged.get(receipt.key()) == Some(receipt.value()),
    {
        let tracked _ = state.0.settled_seal(receipt.key(), receipt.value(), &state.1.0, receipt);
    }

    pub(in crate::pool::banked_lifo) proof fn settled_bitmap(
        tracked state: &DebtState, tracked receipt: &DebtDischarged,
    ) -> (tracked sample: Option<bitmap_inventory::samples>)
        requires state.0.id() == state.1.0.instance_id(), receipt.instance_id() == state.0.id(),
        ensures sample == receipt.value().bitmap_receipt(),
    {
        let tracked seal = state.0.settled_seal(receipt.key(), receipt.value(), &state.1.0, receipt);
        seal.clone_bitmap_sample()
    }

    pub(in crate::pool::banked_lifo) proof fn discharge(
        tracked state: &mut DebtState, tracked backing: &mut BackingState,
        tracked payment: DebtPayment, tracked seal: DebtReleaseSeal,
    ) -> (tracked completed: (DebtDischarged, Option<SlotActor>))
        requires
            old(state).0.id() == old(state).1.0.instance_id(),
            payment.instance_id() == old(state).0.id(),
            BackingPred::well_formed(*old(backing), old(state).0.backing()),
            seal.instance_id() == payment.instance_id(),
            payment.key() == seal.done().key(), payment.value().units == seal.done().units(),
            payment.value().actor == seal.done().actor(),
            seal.bitmap_sample() == seal.done().bitmap_receipt(), seal.charged(old(state).0.backing()),
        ensures
            final(state).0 == old(state).0, final(state).1.1 == old(state).1.1, final(state).1.0.instance_id() == old(state).1.0.instance_id(),
            final(state).1.0.value().paying == old(state).1.0.value().paying.remove(payment.key()),
            completed.0.instance_id() == payment.instance_id(),
            completed.0.key() == payment.key(), completed.0.value() == seal.done(),
            completed.1 == payment.value().actor,
            BackingPred::well_formed(*final(backing), old(state).0.backing()),
            final(backing).0 == old(backing).0,
    {
        let key = payment.key();
        let actor = payment.value().actor;
        BackingPred::project_rejected_census(*backing);
        state.0.checkout(key, payment.value(), &state.1.0, &payment);
        let tracked (Tracked(receipt), Tracked(mut returned)) =
            state.0.discharge(key, seal, actor, &mut state.1.0, payment, seal);
        let tracked actor = if actor.is_some() {
            let tracked ticket = returned.tracked_remove(key);
            Some(backing.0.return_first_position(&mut backing.1.0, ticket))
        } else { None };
        BackingPred::seal_rejected_census(*backing);
        (receipt, actor)
    }
}

} // verus!
