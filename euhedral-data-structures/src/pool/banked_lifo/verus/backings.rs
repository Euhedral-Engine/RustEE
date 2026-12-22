// verus: proven
//! Counted epoch charges and reference units backing pending work.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::UniqueElementToken;

use super::epoch_refs::{EpochIdentity, epoch_refs};
use super::id_model::OccupationId;
use super::inventory::bitmap_inventory;
use super::metadata::MetadataKey;
use super::pending::MemberIssue;
use super::refs_model::{
    CoverageUpdate, RecordPublication, ReferenceUnits, RejectedBirth, RejectedCoverage, ref_model,
};
use super::rejected_records::{RejectedKey, RejectedRecord, rejected_lanes_match};
use super::slot_actors::{RawActorRight, RawLaneCensus, SlotActorCatalog};

euhedral_weak_memory::objective_tokens!(backings {
    Instance,
    state,
    charges,
    members,
    handles,
    roots,
    rejected_rows,
    rejected_retirements,
    rejected_handoffs
});

verus! {

pub ghost struct ChargeKey {
    pub epoch: EpochIdentity,
    pub pending: InstanceId,
    pub number: int,
}

impl ChargeKey {
    pub open spec fn matches(self, right: epoch_refs::release_rights) -> bool {
        &&& self.epoch.birth.is_some()
        &&& self.epoch.key.refs.1 == right.instance_id()
        &&& (self.number, self.epoch.birth.unwrap()) == right.element()
    }
}

pub ghost enum MemberId {
    Pop(nat),
    Drain,
}

pub ghost struct MemberKey {
    pub epoch: EpochIdentity,
    pub pending: InstanceId,
    pub member: MemberId,
}

pub ghost struct RootKey {
    pub charge: ChargeKey,
    pub record: MetadataKey,
    pub birth: nat,
    pub origin: RecordPublication,
}

pub(in crate::pool::banked_lifo) open spec fn positive_units(record: ReferenceUnits, key: MetadataKey, birth: nat) -> bool {
    &&& record.birth == birth && record.publication.key() == birth
    &&& record.publication.value().binding.key == key
    &&& record.publication.instance_id() == key.refs.1
    &&& record.token.instance_id() == key.refs.1
    &&& record.token.multiset().len() > 0
    &&& record.token.multiset().choose().birth == birth
}

impl RootKey {
    pub closed spec fn matches(self, record: ReferenceUnits) -> bool {
        let origin = record.publication.value();
        &&& positive_units(record, self.record, self.birth)
        &&& record.ordinary()
        &&& record.acquired_for(self.record, self.origin.view, 1)
        &&& origin == self.origin
        &&& origin.epoch == self.charge.epoch
        &&& origin.epoch_reset.pending == Some(self.charge.pending)
        &&& self.charge.number == self.record.index as int
    }

    pub(in crate::pool::banked_lifo) proof fn check_unit(self, tracked record: &ReferenceUnits)
        requires
            record.acquired_for(self.record, self.origin.view, 1), record.ordinary(),
            record.birth == self.birth, record.publication.value() == self.origin,
            self.origin.epoch == self.charge.epoch,
            self.origin.epoch_reset.pending == Some(self.charge.pending),
            self.charge.number == self.record.index as int,
        ensures self.matches(*record),
    {
        assert(record.token.multiset().count(record.token.multiset().choose()) > 0);
    }

}

pub ghost enum MemberMode {
    Record(ReferenceUnits),
    Direct(Option<ChargeKey>),
}

impl MemberMode {
    pub open spec fn record(self) -> Option<ReferenceUnits> {
        match self {
            Self::Record(unit) => Some(unit),
            Self::Direct(_) => None,
        }
    }
}

pub ghost enum ChargeRole {
    Idle,
    Record(MetadataKey, nat),
    Direct(MemberKey),
}

pub closed spec fn record_role(record: ReferenceUnits) -> ChargeRole {
    ChargeRole::Record(record.publication.value().binding.key, record.birth)
}

pub closed spec fn same_member_units(before: ReferenceUnits, after: ReferenceUnits) -> bool {
    &&& before.publication == after.publication && before.birth == after.birth
    &&& before.token.multiset().len() == after.token.multiset().len()
}

pub tracked struct MemberSupport {
    pub ghost charge: Option<ChargeKey>,
    pub tracked record: Option<ReferenceUnits>,
    pub tracked direct: Option<ChargeTicket>,
}

impl MemberSupport {
    pub closed spec fn matches(self, member: MemberKey) -> bool {
        &&& self.charge.is_some() == member.epoch.birth.is_some()
        &&& self.direct.is_some() == (self.charge.is_some() && self.record.is_none())
        &&& self.direct.is_some() ==> {
            let permit = self.direct.unwrap();
            &&& permit.key() == self.charge.unwrap()
            &&& permit.value() == ChargeRole::Direct(member)
        }
        &&& self.charge.is_some() ==> {
            let charge = self.charge.unwrap();
            charge.epoch == member.epoch && charge.pending == member.pending
        }
        &&& self.record.is_some() ==> {
            let record = self.record.unwrap();
            let origin = record.publication.value();
            &&& origin.epoch == member.epoch && origin.epoch_reset.pending == Some(member.pending)
            &&& positive_units(record, origin.binding.key, record.birth)
            &&& self.charge.is_some() ==> self.charge.unwrap().number == origin.binding.key.index as int
        }
    }

    pub open spec fn mode(self) -> MemberMode {
        if self.record.is_some() {
            MemberMode::Record(self.record.unwrap())
        } else {
            MemberMode::Direct(self.charge)
        }
    }

    pub closed spec fn supports_record(self, key: MetadataKey, birth: nat) -> bool {
        self.record.is_some() && positive_units(self.record.unwrap(), key, birth)
    }
}

pub ghost struct BackingLedger {
    pub rights: Map<ChargeKey, epoch_refs::release_rights>,
    pub roles: Map<ChargeKey, ChargeRole>,
    pub members: Map<MemberKey, MemberSupport>,
    pub issues: Map<MemberKey, MemberIssue>,
    pub roots: Map<RootKey, ReferenceUnits>,
    pub editing: Option<MemberKey>,
    pub rejected: Map<RejectedKey, RejectedRecord>,
    pub rejected_origins: Map<RejectedKey, RejectedBirth>,
    pub rejected_edits: Map<(RejectedKey, nat), CoverageUpdate>,
    pub retiring_raw: Map<RejectedKey, RawActorRight>,
    pub retired_rejections: Map<RejectedKey, (bitmap_inventory::samples, nat)>,
}

impl BackingLedger {
    pub open spec fn has_no_counted_members(self, key: MetadataKey) -> bool {
        forall|member: MemberKey| #[trigger] self.members.dom().contains(member) ==>
            member.epoch.key != key || member.epoch.birth.is_none()
    }

    pub open spec fn unencumbered(self, charge: ChargeKey) -> bool {
        &&& forall|member: MemberKey| #[trigger] self.members.dom().contains(member)
            ==> self.members[member].charge != Some(charge)
        &&& forall|root: RootKey| #[trigger] self.roots.dom().contains(root) ==> root.charge != charge
    }
}

pub type MemberTicket = backings::members;
pub type MemberHandle = backings::handles;
pub type ChargeTicket = backings::charges;
pub type RootHold = backings::roots;
pub type ReleasedBacking = (Option<ReferenceUnits>, Option<ChargeTicket>);

pub tracked struct RecordSupport {
    pub tracked raw: Option<ReferenceUnits>,
    pub tracked member: Option<MemberHandle>,
}

impl RecordSupport {
    pub open spec fn snapshot(self) -> Option<ReferenceUnits> {
        if self.raw.is_some() {
            self.raw
        } else if self.member.is_some() {
            self.member.unwrap().value().record()
        } else {
            None
        }
    }

    pub open spec fn for_registry(self, registry: InstanceId) -> bool {
        &&& !(self.raw.is_some() && self.member.is_some())
        &&& self.member.is_some() ==> self.member.unwrap().instance_id() == registry
    }

    pub(in crate::pool::banked_lifo) proof fn borrow_record<'a>(
        tracked &'a self, tracked state: &'a BackingState,
    ) -> (tracked units: &'a ReferenceUnits)
        requires
            BackingPred::well_formed(*state, state.0.id()),
            self.for_registry(state.0.id()), self.snapshot().is_some(),
        ensures Some(*units) == self.snapshot(),
    {
        if self.raw.is_some() {
            self.raw.tracked_borrow()
        } else {
            BackingPred::member_record(state, self.member.tracked_borrow())
        }
    }
}

pub open spec fn released_for(released: ReleasedBacking, handle: MemberHandle) -> bool {
    &&& released.0 == handle.value().record()
    &&& match handle.value() {
        MemberMode::Record(_) => released.1.is_none(),
        MemberMode::Direct(charge) => {
            &&& released.1.is_some() == charge.is_some()
            &&& released.1.is_some() ==> {
                let permit = released.1.unwrap();
                permit.key() == charge.unwrap() && permit.instance_id() == handle.instance_id()
                    && permit.value() == ChargeRole::Idle
            }
        }
    }
}

pub type BackingState = (backings::Instance, (backings::state, (SlotActorCatalog, RawLaneCensus)));
pub type BackingKey = (InstanceId, InstanceId, InstanceId);

pub struct BackingPred;

pub type BackingInvariant = ObjectiveInvariant<BackingKey, BackingState, BackingPred>;

impl InvariantPredicate<BackingKey, BackingState> for BackingPred {
    open spec fn inv(key: BackingKey, state: BackingState) -> bool {
        &&& Self::well_formed(state, key.1)
        &&& state.0.budget() == key.0
        &&& state.0.catalog() == key.2
    }
}

impl BackingPred {
    pub(in crate::pool::banked_lifo) proof fn initialize(
        budget: InstanceId, namespace: int, tracked catalog: SlotActorCatalog, tracked raw: RawLaneCensus,
    ) -> (tracked registry: BackingInvariant)
        requires raw.instance_id() == catalog.id(), raw.value().is_empty(),
        ensures registry.constant().0 == budget, registry.constant().2 == catalog.id(), registry.namespace() == namespace,
    {
        let tracked (Tracked(instance), Tracked(ledger), _, _, _, _, _, _, _) =
            backings::Instance::new(budget, catalog.id(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(),
                Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(),
                Map::tracked_empty());
        let ghost id = instance.id();
        ObjectiveInvariant::new((budget, id, catalog.id()), (instance, (ledger, (catalog, raw))), namespace)
    }
}

} // verus!

tokenized_state_machine! {
    backings {
        fields {
            #[sharding(constant)]
            pub budget: InstanceId,
            #[sharding(constant)]
            pub catalog: InstanceId,
            #[sharding(variable)]
            pub state: BackingLedger,
            #[sharding(map)]
            pub charges: Map<ChargeKey, ChargeRole>,
            #[sharding(set)]
            pub members: Set<MemberKey>,
            #[sharding(map)]
            pub handles: Map<MemberKey, MemberMode>,
            #[sharding(set)]
            pub roots: Set<RootKey>,
            #[sharding(storage_map)]
            pub stored_charges: Map<ChargeKey, epoch_refs::release_rights>,
            #[sharding(storage_map)]
            pub stored_members: Map<MemberKey, MemberSupport>,
            #[sharding(storage_map)]
            pub stored_issues: Map<MemberKey, MemberIssue>,
            #[sharding(storage_map)]
            pub stored_roots: Map<RootKey, ReferenceUnits>,
            #[sharding(map)]
            pub rejected_rows: Map<RejectedKey, RejectedRecord>,
            #[sharding(persistent_map)]
            pub rejected_handoffs: Map<RejectedKey, RejectedCoverage>,
            #[sharding(storage_map)]
            pub rejected_births: Map<RejectedKey, RejectedBirth>,
            #[sharding(storage_map)]
            pub rejected_updates: Map<(RejectedKey, nat), CoverageUpdate>,
            #[sharding(storage_map)]
            pub rejected_returns: Map<RejectedKey, bitmap_inventory::samples>,
            #[sharding(storage_map)]
            pub rejected_raw_rights: Map<RejectedKey, RawActorRight>,
            #[sharding(persistent_map)]
            pub rejected_retirements: Map<RejectedKey, (OccupationId, nat)>,
        }

        #[invariant]
        pub fn stored(&self) -> bool {
            &&& self.stored_charges == self.state.rights
            &&& self.stored_members == if self.state.editing.is_some() {
                self.state.members.remove(self.state.editing.unwrap())
            } else { self.state.members }
            &&& self.stored_issues == self.state.issues
            &&& self.state.issues.dom() == self.state.members.dom()
            &&& self.stored_roots == self.state.roots
            &&& self.charges == self.state.roles
            &&& self.state.roles.dom() == self.state.rights.dom()
            &&& self.members == self.state.members.dom()
            &&& self.state.editing.is_some() ==> self.members.contains(self.state.editing.unwrap())
            &&& self.handles.dom() == self.stored_members.dom()
            &&& self.roots == self.state.roots.dom()
        }

        #[invariant]
        pub fn supplies(&self) -> bool {
            &&& forall|key: ChargeKey| #[trigger] self.state.rights.dom().contains(key) ==> {
                &&& key.epoch.key.budget.0 == self.budget
                &&& key.matches(self.state.rights[key])
            }
            &&& forall|key: MemberKey| #[trigger] self.state.members.dom().contains(key) ==> {
                let support = self.state.members[key];
                &&& support.matches(key)
                &&& self.state.editing != Some(key) ==> self.handles[key] == support.mode()
                &&& self.state.issues[key].instance_id() == key.pending
                &&& self.state.issues[key].element() == key.member
                &&& support.charge.is_some() ==> {
                    let charge = support.charge.unwrap();
                    &&& self.state.roles.dom().contains(charge)
                    &&& if support.record.is_some() {
                        let record = support.record.unwrap();
                        self.state.roles[charge] == record_role(record)
                    } else {
                        self.state.roles[charge] == ChargeRole::Direct(key)
                    }
                }
            }
            &&& forall|key: RootKey| #[trigger] self.state.roots.dom().contains(key) ==> {
                &&& key.matches(self.state.roots[key])
                &&& self.state.roles.get(key.charge) == Some(ChargeRole::Record(key.record, key.birth))
            }
        }

        init! {
            new(budget: InstanceId, catalog: InstanceId) {
                init budget = budget;
                init catalog = catalog;
                init state = BackingLedger { rights: Map::empty(), roles: Map::empty(), members: Map::empty(), issues: Map::empty(), roots: Map::empty(), editing: None, rejected: Map::empty(),
                    rejected_origins: Map::empty(), rejected_edits: Map::empty(), retiring_raw: Map::empty(),
                    retired_rejections: Map::empty() };
                init charges = Map::empty();
                init members = Set::empty();
                init handles = Map::empty();
                init roots = Set::empty();
                init stored_charges = Map::empty();
                init stored_members = Map::empty();
                init stored_issues = Map::empty();
                init stored_roots = Map::empty();
                init rejected_rows = Map::empty();
                init rejected_handoffs = Map::empty();
                init rejected_births = Map::empty();
                init rejected_updates = Map::empty();
                init rejected_returns = Map::empty();
                init rejected_raw_rights = Map::empty();
                init rejected_retirements = Map::empty();
            }
        }

        #[invariant]
        pub fn rejected_records_match(&self) -> bool {
            &&& self.state.rejected == self.rejected_rows
            &&& self.state.rejected_origins == self.rejected_births
            &&& self.rejected_handoffs.dom() == self.state.rejected_origins.dom()
            &&& forall|key: RejectedKey| #[trigger] self.rejected_handoffs.dom().contains(key) ==>
                self.rejected_handoffs[key] == self.state.rejected_origins[key].value()
            &&& self.state.rejected_edits == self.rejected_updates
            &&& self.state.retired_rejections.dom() == self.rejected_returns.dom()
            &&& self.rejected_retirements.dom() == self.state.retired_rejections.dom()
            &&& forall|key: RejectedKey| #[trigger] self.state.rejected.dom().contains(key) ==> {
                let row = self.state.rejected[key];
                &&& !self.state.retired_rejections.dom().contains(key)
                &&& self.state.rejected_origins.dom().contains(key)
                &&& self.state.rejected_origins[key].value().binding == row.binding
                &&& self.state.rejected_origins[key].value().catalog == row.catalog
                &&& self.state.rejected_origins[key].value().at <= row.at
                &&& row.valid(key) && row.binding.key.budget.0 == self.budget && row.catalog == self.catalog
            }
            &&& forall|key: RejectedKey| #[trigger] self.state.rejected_origins.dom().contains(key) ==> {
                let birth = self.state.rejected_origins[key];
                birth.instance_id() == key.0 && birth.key() == key.1
            }
            &&& forall|edit: (RejectedKey, nat)| #[trigger] self.state.rejected_edits.dom().contains(edit) ==> {
                &&& self.state.rejected_origins.dom().contains(edit.0)
                &&& self.state.rejected.dom().contains(edit.0) ==> edit.1 <= self.state.rejected[edit.0].at
            }
            &&& forall|key: RejectedKey| #[trigger] self.state.retired_rejections.dom().contains(key) ==> {
                &&& self.state.rejected_origins.dom().contains(key)
                &&& self.state.retired_rejections[key].0 == self.rejected_returns[key]
                &&& self.rejected_retirements[key] == (self.state.rejected_origins[key].value().binding.occupation,
                    self.state.retired_rejections[key].1)
            }
        }

        #[invariant]
        pub fn retiring_rights_match(&self) -> bool {
            &&& self.state.retiring_raw == self.rejected_raw_rights
            &&& self.state.retiring_raw.dom().subset_of(self.state.rejected.dom())
            &&& forall|key: RejectedKey| #[trigger] self.state.rejected.dom().contains(key) ==> {
                let row = self.state.rejected[key];
                &&& self.state.retiring_raw.dom().contains(key) == row.retiring_actor.is_some()
                &&& self.state.retiring_raw.dom().contains(key) ==> row.holds_final_right(self.state.retiring_raw[key])
            }
        }

        transition! {
            transfer_rejected(key: RejectedKey, row: RejectedRecord, birth: RejectedBirth) {
                require(row.valid(key) && row.raw.is_some() && row.binding.key.budget.0 == pre.budget && row.catalog == pre.catalog);
                require(birth.instance_id() == key.0 && birth.key() == key.1 && row.describes(birth.value()));
                require(!pre.state.rejected_origins.dom().contains(key));
                update state = BackingLedger {
                    rejected: pre.state.rejected.insert(key, row),
                    rejected_origins: pre.state.rejected_origins.insert(key, birth),
                    ..pre.state
                };
                add rejected_rows += [key => row];
                deposit rejected_births += [key => birth];
                add rejected_handoffs (union)= [key => birth.value()];
            }
        }

        transition! {
            update_rejected_raw(key: RejectedKey, before: RejectedRecord, after: RejectedRecord, update: CoverageUpdate,
                rights: Map<RejectedKey, RawActorRight>) {
                require(before.raw.is_some() && before.binding == after.binding && before.catalog == after.catalog && after.valid(key));
                require(rights.dom() == if after.retiring_actor.is_some() { Set::empty().insert(key) } else { Set::empty() });
                require(rights.dom().contains(key) ==> after.holds_final_right(rights[key]));
                require(update.instance_id() == key.0 && update.key() == after.at && after.describes(update.value()));
                require(before.at < after.at);
                remove rejected_rows -= [key => before];
                assert(pre.state.rejected.get(key) == Some(before));
                assert(!pre.state.retiring_raw.dom().contains(key));
                add rejected_rows += [key => after];
                deposit rejected_updates += [(key, after.at) => update];
                deposit rejected_raw_rights += (rights);
                update state = BackingLedger {
                    rejected: pre.state.rejected.insert(key, after),
                    rejected_edits: pre.state.rejected_edits.insert((key, after.at), update),
                    retiring_raw: pre.state.retiring_raw.union_prefer_right(rights),
                    ..pre.state
                };
            }
        }

        transition! {
            release_rejected(key: RejectedKey, row: RejectedRecord, returned: bitmap_inventory::samples) {
                require(row.raw.is_none() && row.retiring_actor.is_some() && row.returned_by(returned));
                remove rejected_rows -= [key => row];
                deposit rejected_returns += [key => returned];
                withdraw rejected_raw_rights -= [key => pre.state.retiring_raw[key]];
                let actor = row.retiring_actor.unwrap();
                add rejected_retirements (union)= [key => (row.binding.occupation, actor)];
                update state = BackingLedger {
                    rejected: pre.state.rejected.remove(key),
                    retiring_raw: pre.state.retiring_raw.remove(key),
                    retired_rejections: pre.state.retired_rejections.insert(key, (returned, actor)),
                    ..pre.state
                };
            }
        }

        property! {
            live_rejection_rows() {
                assert(forall|key: RejectedKey| #[trigger] pre.state.rejected.dom().contains(key)
                    ==> pre.state.rejected[key].valid(key)
                        && pre.state.rejected[key].binding.key.budget.0 == pre.budget
                        && pre.state.rejected[key].catalog == pre.catalog);
            }
        }

        property! {
            live_rejection_has_origin(key: RejectedKey) {
                require(pre.state.rejected.dom().contains(key));
                assert(pre.state.rejected_origins.dom().contains(key));
            }
        }

        property! {
            borrow_rejection(key: RejectedKey) {
                require(pre.state.rejected_origins.dom().contains(key));
                let birth = pre.state.rejected_origins[key];
                assert(birth.instance_id() == key.0 && birth.key() == key.1);
                guard rejected_births >= [key => birth];
            }
        }

        property! {
            current_rejected(key: RejectedKey, row: RejectedRecord) {
                have rejected_rows >= [key => row];
                assert(pre.state.rejected.get(key) == Some(row) && row.catalog == pre.catalog && row.valid(key));
            }
        }

        property! {
            borrow_retiring_raw(key: RejectedKey) {
                require(pre.state.rejected.dom().contains(key));
                let row = pre.state.rejected[key];
                require(row.retiring_actor.is_some());
                assert(pre.state.retiring_raw.dom().contains(key));
                let right = pre.state.retiring_raw[key];
                assert(row.holds_final_right(right));
                guard rejected_raw_rights >= [key => right];
            }
        }

        #[inductive(transfer_rejected)]
        fn transfer_rejected_inductive(pre: Self, post: Self, key: RejectedKey, row: RejectedRecord, birth: RejectedBirth) {}

        #[inductive(update_rejected_raw)]
        fn update_rejected_raw_inductive(pre: Self, post: Self, key: RejectedKey, before: RejectedRecord, after: RejectedRecord,
            update: CoverageUpdate, rights: Map<RejectedKey, RawActorRight>) {
            assert(pre.state.rejected.get(key) == Some(before));
            assert(post.state.rejected =~= post.rejected_rows);
            assert(post.state.rejected_edits =~= post.rejected_updates);
            assert forall|edit: (RejectedKey, nat)| #[trigger] post.state.rejected_edits.dom().contains(edit) implies {
                &&& post.state.rejected_origins.dom().contains(edit.0)
                &&& post.state.rejected.dom().contains(edit.0) ==> edit.1 <= post.state.rejected[edit.0].at
            } by {
                if edit == (key, after.at) {
                    assert(pre.state.rejected_origins.dom().contains(key));
                } else {
                    assert(pre.state.rejected_edits.dom().contains(edit));
                    if edit.0 == key {
                        assert(edit.1 <= before.at);
                    }
                }
            }
        }

        #[inductive(release_rejected)]
        fn release_rejected_inductive(pre: Self, post: Self, key: RejectedKey, row: RejectedRecord, returned: bitmap_inventory::samples) {}

        transition! {
            register(key: ChargeKey, right: epoch_refs::release_rights) {
                require !pre.state.rights.dom().contains(key);
                require key.epoch.key.budget.0 == pre.budget && key.matches(right);
                add charges += [key => ChargeRole::Idle];
                deposit stored_charges += [key => right];
                update state = BackingLedger {
                    rights: pre.state.rights.insert(key, right),
                    roles: pre.state.roles.insert(key, ChargeRole::Idle), ..pre.state
                };
            }
        }

        transition! {
            release(key: ChargeKey) {
                remove charges -= [key => ChargeRole::Idle];
                withdraw stored_charges -= [key => pre.state.rights[key]];
                update state = BackingLedger {
                    rights: pre.state.rights.remove(key), roles: pre.state.roles.remove(key), ..pre.state
                };
            }
        }

        transition! {
            hold_root(key: RootKey, record: ReferenceUnits) {
                require !pre.state.roots.dom().contains(key) && key.matches(record);
                require pre.state.roles.get(key.charge) == Some(ChargeRole::Record(key.record, key.birth));
                add roots += set { key };
                deposit stored_roots += [key => record];
                update state = BackingLedger { roots: pre.state.roots.insert(key, record), ..pre.state };
            }
        }

        transition! {
            remove_root(key: RootKey) {
                remove roots -= set { key };
                withdraw stored_roots -= [key => pre.state.roots[key]];
                update state = BackingLedger { roots: pre.state.roots.remove(key), ..pre.state };
            }
        }

        transition! {
            issue(key: MemberKey, support: MemberSupport, issue: MemberIssue) {
                require(pre.state.editing.is_none());
                require !pre.state.members.dom().contains(key) && support.matches(key) && support.direct.is_none();
                require support.record.is_some() || key.epoch.birth.is_none();
                require issue.instance_id() == key.pending && issue.element() == key.member;
                require support.charge.is_some() ==> {
                    let record = support.record.unwrap();
                    &&& support.record.is_some()
                    &&& pre.state.roles.get(support.charge.unwrap())
                        == Some(record_role(record))
                };
                add members += set { key };
                add handles += [key => support.mode()];
                deposit stored_members += [key => support];
                deposit stored_issues += [key => issue];
                update state = BackingLedger { members: pre.state.members.insert(key, support),
                    issues: pre.state.issues.insert(key, issue), ..pre.state };
            }
        }

        transition! {
            remove_member(key: MemberKey, mode: MemberMode) {
                require(pre.state.editing.is_none());
                remove members -= set { key };
                remove handles -= [key => mode];
                withdraw stored_members -= [key => pre.state.members[key]];
                withdraw stored_issues -= [key => pre.state.issues[key]];
                update state = BackingLedger { members: pre.state.members.remove(key),
                    issues: pre.state.issues.remove(key), ..pre.state };
            }
        }

        transition! {
            transfer(key: MemberKey, record: ReferenceUnits, next: MemberSupport) {
                require(pre.state.editing.is_none());
                remove handles -= [key => MemberMode::Record(record)];
                add handles += [key => next.mode()];
                require next.matches(key) && next.record.is_none();
                require next.charge.is_some() ==> pre.state.roles.get(next.charge.unwrap()) == Some(ChargeRole::Direct(key));
                withdraw stored_members -= [key => pre.state.members[key]];
                deposit stored_members += [key => next];
                update state = BackingLedger { members: pre.state.members.insert(key, next), ..pre.state };
            }
        }

        transition! {
            take_member_record(key: MemberKey, units: ReferenceUnits) {
                require(pre.state.editing.is_none());
                remove handles -= [key => MemberMode::Record(units)];
                withdraw stored_members -= [key => pre.state.members[key]];
                update state = BackingLedger { editing: Some(key), ..pre.state };
            }
        }

        transition! {
            put_member_record(key: MemberKey, support: MemberSupport) {
                require(pre.state.editing == Some(key));
                require(support.matches(key) && support.record.is_some());
                let previous = pre.state.members[key];
                let before = previous.record.unwrap();
                let after = support.record.unwrap();
                require(previous.record.is_some() && support.charge == previous.charge);
                require(same_member_units(before, after));
                add handles += [key => support.mode()];
                deposit stored_members += [key => support];
                update state = BackingLedger { members: pre.state.members.insert(key, support), editing: None, ..pre.state };
            }
        }

        property! {
            current_handle(key: MemberKey, mode: MemberMode) {
                have handles >= [key => mode];
                assert(pre.state.members.dom().contains(key));
                assert(pre.state.members[key].mode() == mode);
                assert(pre.state.members[key].matches(key));
                assert(pre.state.members[key].record == mode.record());
            }
        }

        property! {
            current_member(key: MemberKey) {
                have members >= set { key };
                assert(pre.state.members.dom().contains(key));
                assert(pre.state.members[key].matches(key));
                assert(pre.state.issues.dom().contains(key));
                assert(pre.state.issues[key].instance_id() == key.pending && pre.state.issues[key].element() == key.member);
                assert(pre.state.members[key].charge.is_some() ==>
                    pre.state.rights.dom().contains(pre.state.members[key].charge.unwrap()));
            }
        }

        transition! {
            bind_charge(key: ChargeKey, role: ChargeRole) {
                remove charges -= [key => ChargeRole::Idle];
                require role != ChargeRole::Idle;
                add charges += [key => role];
                update state = BackingLedger { roles: pre.state.roles.insert(key, role), ..pre.state };
            }
        }

        transition! {
            free_charge(key: ChargeKey, role: ChargeRole) {
                remove charges -= [key => role];
                require pre.state.unencumbered(key);
                add charges += [key => ChargeRole::Idle];
                update state = BackingLedger { roles: pre.state.roles.insert(key, ChargeRole::Idle), ..pre.state };
            }
        }

        property! {
            current_charge(key: ChargeKey, role: ChargeRole) {
                have charges >= [key => role];
                assert(pre.state.roles.get(key) == Some(role));
                assert(pre.state.rights.dom().contains(key));
                assert(key.epoch.birth.is_some());
            }
        }

        property! {
            direct_has_no_users(key: ChargeKey, member: MemberKey) {
                have charges >= [key => ChargeRole::Direct(member)];
                require !pre.state.members.dom().contains(member);
                assert(pre.state.unencumbered(key));
            }
        }

        property! {
            idle_charge(key: ChargeKey) {
                have charges >= [key => ChargeRole::Idle];
                assert(pre.state.unencumbered(key));
            }
        }

        property! {
            current_root(key: RootKey) {
                have roots >= set { key };
                assert(pre.state.roots.dom().contains(key));
                assert(pre.state.roles.get(key.charge) == Some(ChargeRole::Record(key.record, key.birth)));
            }
        }

        property! {
            record_has_no_users(key: ChargeKey, record: MetadataKey, birth: nat) {
                have charges >= [key => ChargeRole::Record(record, birth)];
                require forall|member: MemberKey| #[trigger] pre.state.members.dom().contains(member)
                    ==> !pre.state.members[member].supports_record(record, birth);
                require forall|root: RootKey| #[trigger] pre.state.roots.dom().contains(root)
                    ==> root.record != record || root.birth != birth;
                assert(pre.state.unencumbered(key));
            }
        }

        property! {
            guard_charge(key: ChargeKey, right: epoch_refs::release_rights) {
                require pre.state.rights.get(key) == Some(right);
                guard stored_charges >= [key => right];
                assert(key.matches(right));
            }
        }

        property! {
            guard_member(key: MemberKey, support: MemberSupport) {
                require pre.state.members.get(key) == Some(support) && pre.state.editing != Some(key);
                guard stored_members >= [key => support];
                assert(support.matches(key));
                assert(support.charge.is_some() ==> pre.state.rights.dom().contains(support.charge.unwrap()));
            }
        }

        property! {
            guard_issue(key: MemberKey, issue: MemberIssue) {
                require pre.state.members.dom().contains(key) && issue == pre.state.issues[key];
                guard stored_issues >= [key => issue];
                assert(issue.instance_id() == key.pending && issue.element() == key.member);
            }
        }

        property! {
            guard_root(key: RootKey, record: ReferenceUnits) {
                require pre.state.roots.get(key) == Some(record);
                guard stored_roots >= [key => record];
                assert(key.matches(record));
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self, budget: InstanceId, catalog: InstanceId) {}

        #[inductive(take_member_record)]
        fn take_member_record_inductive(pre: Self, post: Self, key: MemberKey, units: ReferenceUnits) {
            assert(post.handles.dom() =~= post.stored_members.dom());
        }

        #[inductive(put_member_record)]
        fn put_member_record_inductive(pre: Self, post: Self, key: MemberKey, support: MemberSupport) {
            assert(pre.state.editing == Some(key));
            assert(pre.stored_members == pre.state.members.remove(key));
            assert forall|other: MemberKey| #[trigger] post.state.members.dom().contains(other) <==>
                post.stored_members.dom().contains(other) by {
                if other != key {
                    assert(post.stored_members.dom().contains(other) == pre.stored_members.dom().contains(other));
                }
            }
            assert forall|other: MemberKey| #[trigger] post.stored_members.dom().contains(other) implies
                post.stored_members[other] == post.state.members[other] by {}
            assert(post.stored_members =~= post.state.members);
            assert(post.handles.dom() =~= post.stored_members.dom());
        }

        #[inductive(register)]
        fn register_inductive(pre: Self, post: Self, key: ChargeKey, right: epoch_refs::release_rights) {}

        #[inductive(release)]
        fn release_inductive(pre: Self, post: Self, key: ChargeKey) {}

        #[inductive(bind_charge)]
        fn bind_charge_inductive(pre: Self, post: Self, key: ChargeKey, role: ChargeRole) {
            assert(post.charges =~= post.state.roles);
            assert(post.state.roles.dom() =~= pre.state.roles.dom());
        }

        #[inductive(free_charge)]
        fn free_charge_inductive(pre: Self, post: Self, key: ChargeKey, role: ChargeRole) {
            assert(post.charges =~= post.state.roles);
            assert(post.state.roles.dom() =~= pre.state.roles.dom());
        }

        #[inductive(hold_root)]
        fn hold_root_inductive(pre: Self, post: Self, key: RootKey, record: ReferenceUnits) {}

        #[inductive(remove_root)]
        fn remove_root_inductive(pre: Self, post: Self, key: RootKey) {}

        #[inductive(issue)]
        fn issue_inductive(pre: Self, post: Self, key: MemberKey, support: MemberSupport, issue: MemberIssue) {}

        #[inductive(remove_member)]
        fn remove_member_inductive(pre: Self, post: Self, key: MemberKey, mode: MemberMode) {}

        #[inductive(transfer)]
        fn transfer_inductive(pre: Self, post: Self, key: MemberKey, record: ReferenceUnits, next: MemberSupport) {
            assert(post.stored_members =~= post.state.members);
            assert(post.state.members.dom() =~= pre.state.members.dom());
            assert(post.handles.dom() =~= pre.handles.dom());
        }
    }
}

verus! {

impl BackingPred {
    pub open spec fn catalog_matches(state: BackingState) -> bool {
        state.1.1.0.id() == state.0.catalog() && state.1.1.1.instance_id() == state.0.catalog()
    }

    pub open spec fn rejected_census(state: BackingState) ->
        (Map<RejectedKey, RejectedRecord>, Map<nat, RejectedKey>)
    {
        (state.1.0.value().rejected, state.1.1.1.value())
    }

    pub closed spec fn accounts_rejected(state: BackingState) -> bool {
        let census = Self::rejected_census(state);
        rejected_lanes_match(census.0, census.1)
    }

    pub(in crate::pool::banked_lifo) proof fn project_rejected_census(state: BackingState)
        requires Self::accounts_rejected(state),
        ensures rejected_lanes_match(Self::rejected_census(state).0, Self::rejected_census(state).1),
    {}

    pub(in crate::pool::banked_lifo) proof fn seal_rejected_census(state: BackingState)
        requires rejected_lanes_match(Self::rejected_census(state).0, Self::rejected_census(state).1),
        ensures Self::accounts_rejected(state),
    {}

    pub open spec fn well_formed(state: BackingState, registry: InstanceId) -> bool {
        &&& state.0.id() == registry && state.1.0.instance_id() == registry
        &&& Self::catalog_matches(state) && Self::accounts_rejected(state)
        &&& state.1.0.value().editing.is_none()
        &&& forall|member: MemberKey| #[trigger] state.1.0.value().members.dom().contains(member) ==> {
            let support = state.1.0.value().members[member];
            support.direct.is_some() ==> support.direct.unwrap().instance_id() == registry
        }
    }

    pub(in crate::pool::banked_lifo) proof fn opened(key: BackingKey, tracked state: &BackingState)
        requires Self::inv(key, *state),
        ensures Self::well_formed(*state, key.1), state.0.budget() == key.0, state.0.catalog() == key.2,
    {}

    pub(in crate::pool::banked_lifo) proof fn register(
        tracked state: &mut BackingState, key: ChargeKey, tracked mut right: epoch_refs::release_rights,
    ) -> (tracked permit: ChargeTicket)
        requires
            Self::well_formed(*old(state), old(state).0.id()),
            key.epoch.key.budget.0 == old(state).0.budget(),
            key.matches(right),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            permit.instance_id() == final(state).0.id(), permit.key() == key, permit.value() == ChargeRole::Idle,
    {
        let tracked (instance, (ledger, _)) = state;
        if ledger.value().rights.dom().contains(key) {
            let ghost existing = ledger.value().rights[key];
            let tracked stored = instance.guard_charge(key, existing, ledger);
            right.unique(stored);
            assert(false);
        }
        instance.register(key, right, ledger, right)
    }

    pub(in crate::pool::banked_lifo) proof fn release(
        tracked state: &mut BackingState, tracked permit: ChargeTicket,
    ) -> (tracked right: epoch_refs::release_rights)
        requires Self::well_formed(*old(state), permit.instance_id()), permit.value() == ChargeRole::Idle,
        ensures
            Self::well_formed(*final(state), permit.instance_id()), final(state).0 == old(state).0,
            permit.key().matches(right),
    {
        let key = permit.key();
        state.0.current_charge(key, permit.value(), &state.1.0, &permit);
        let tracked stored = state.0.guard_charge(key, state.1.0.value().rights[key], &state.1.0);
        assert(key.matches(*stored));
        state.0.release(key, &mut state.1.0, permit)
    }

    pub(in crate::pool::banked_lifo) proof fn bind_record(
        tracked state: &mut BackingState, tracked permit: ChargeTicket, key: MetadataKey, birth: nat,
    ) -> (tracked bound: ChargeTicket)
        requires
            Self::well_formed(*old(state), permit.instance_id()), permit.value() == ChargeRole::Idle,
            permit.key().number == key.index as int,
        ensures
            Self::well_formed(*final(state), permit.instance_id()), final(state).0 == old(state).0,
            bound.instance_id() == permit.instance_id(), bound.key() == permit.key(),
            bound.value() == ChargeRole::Record(key, birth),
    {
        state.0.bind_charge(permit.key(), ChargeRole::Record(key, birth), &mut state.1.0, permit)
    }

    pub(in crate::pool::banked_lifo) proof fn hold_root(
        tracked state: &mut BackingState, tracked permit: &ChargeTicket,
        key: RootKey, tracked record: ReferenceUnits,
    ) -> (tracked hold: RootHold)
        requires
            Self::well_formed(*old(state), permit.instance_id()),
            key.charge == permit.key(), permit.value() == ChargeRole::Record(key.record, key.birth),
            key.matches(record), !old(state).1.0.value().roots.dom().contains(key),
        ensures
            Self::well_formed(*final(state), permit.instance_id()), final(state).0 == old(state).0,
            hold.instance_id() == permit.instance_id(), hold.element() == key,
    {
        state.0.current_charge(permit.key(), permit.value(), &state.1.0, permit);
        state.0.hold_root(key, record, &mut state.1.0, record)
    }

    pub(in crate::pool::banked_lifo) proof fn root_unit<'a>(tracked state: &'a BackingState, tracked hold: &RootHold)
        -> (tracked record: &'a ReferenceUnits)
        requires Self::well_formed(*state, hold.instance_id()),
        ensures
            hold.element().matches(*record), record.ordinary(),
            record.acquired_for(hold.element().record, hold.element().origin.view, 1),
            record.birth == hold.element().birth, record.publication.value() == hold.element().origin,
    {
        let key = hold.element();
        state.0.current_root(key, &state.1.0, hold);
        state.0.guard_root(key, state.1.0.value().roots[key], &state.1.0)
    }

    pub(in crate::pool::banked_lifo) proof fn drop_root(tracked state: &mut BackingState, tracked hold: RootHold)
        -> (tracked unit: ReferenceUnits)
        requires Self::well_formed(*old(state), hold.instance_id()),
        ensures
            Self::well_formed(*final(state), hold.instance_id()), final(state).0 == old(state).0,
            hold.element().matches(unit), unit.ordinary(), unit.acquired_for(hold.element().record, hold.element().origin.view, 1),
            unit.birth == hold.element().birth, unit.publication.value() == hold.element().origin,
    {
        let key = hold.element();
        state.0.current_root(key, &state.1.0, &hold);
        let tracked existing = state.0.guard_root(key, state.1.0.value().roots[key], &state.1.0);
        assert(key.matches(*existing));
        state.0.remove_root(key, &mut state.1.0, hold)
    }
    pub(in crate::pool::banked_lifo) proof fn add_inline_member(
        tracked state: &mut BackingState, key: MemberKey, tracked mut issue: MemberIssue,
    ) -> (tracked member: (MemberTicket, MemberHandle))
        requires
            Self::well_formed(*old(state), old(state).0.id()),
            issue.instance_id() == key.pending && issue.element() == key.member,
            key.epoch.birth.is_none(),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            member.0.instance_id() == final(state).0.id(), member.0.element() == key,
            member.1.instance_id() == final(state).0.id(), member.1.key() == key,
            member.1.value() == MemberMode::Direct(None),
    {
        if state.1.0.value().members.dom().contains(key) {
            let tracked duplicate = state.0.guard_issue(key, state.1.0.value().issues[key], &state.1.0);
            issue.unique(duplicate);
            assert(false);
        }
        let tracked support = MemberSupport { record: None, charge: None, direct: None };
        assert(support.matches(key));
        let tracked (Tracked(ticket), Tracked(handle)) = state.0.issue(
            key, support, issue, &mut state.1.0, support, issue,
        );
        (ticket, handle)
    }

    pub(in crate::pool::banked_lifo) proof fn add_record_member(
        tracked state: &mut BackingState, key: MemberKey, tracked record: ReferenceUnits,
        tracked root: Option<&RootHold>, tracked mut issue: MemberIssue,
    ) -> (tracked member: (MemberTicket, MemberHandle))
        requires
            Self::well_formed(*old(state), old(state).0.id()),
            issue.instance_id() == key.pending && issue.element() == key.member,
            positive_units(record, record.publication.value().binding.key, record.birth),
            record.publication.value().epoch == key.epoch,
            record.publication.value().epoch_reset.pending == Some(key.pending),
            root.is_some() == key.epoch.birth.is_some(),
            root.is_some() ==> {
                let hold = root.unwrap();
                let root_key = hold.element();
                &&& hold.instance_id() == old(state).0.id()
                &&& root_key.charge.epoch == key.epoch && root_key.charge.pending == key.pending
                &&& root_key.charge.number == root_key.record.index as int
                &&& root_key.record == record.publication.value().binding.key && root_key.birth == record.birth
                &&& root_key.origin == record.publication.value()
            },
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            member.0.instance_id() == final(state).0.id(), member.0.element() == key,
            member.1.instance_id() == final(state).0.id(), member.1.key() == key, member.1.value() == MemberMode::Record(record),
    {
        let ghost charge = if root.is_some() { Some(root.unwrap().element().charge) } else { None };
        if root.is_some() {
            let tracked held = root.tracked_unwrap();
            state.0.current_root(held.element(), &state.1.0, held);
        }
        if state.1.0.value().members.dom().contains(key) {
            let tracked duplicate = state.0.guard_issue(key, state.1.0.value().issues[key], &state.1.0);
            issue.unique(duplicate);
            assert(false);
        }
        let tracked support = MemberSupport { record: Some(record), charge, direct: None };
        assert(support.matches(key));
        let tracked (Tracked(ticket), Tracked(handle)) = state.0.issue(key, support, issue, &mut state.1.0, support, issue);
        (ticket, handle)
    }

    pub(in crate::pool::banked_lifo) proof fn member_record<'a>(
        tracked state: &'a BackingState, tracked member: &MemberHandle,
    ) -> (tracked record: &'a ReferenceUnits)
        requires Self::well_formed(*state, member.instance_id()), member.value().record().is_some(),
        ensures
            state.1.0.value().members.dom().contains(member.key()),
            state.1.0.value().members[member.key()].record == Some(*record),
            member.value().record() == Some(*record),
            positive_units(*record, record.publication.value().binding.key, record.birth),
            record.publication.value().epoch == member.key().epoch,
            record.publication.value().epoch_reset.pending == Some(member.key().pending),
    {
        let key = member.key();
        state.0.current_handle(key, member.value(), &state.1.0, member);
        let tracked support = state.0.guard_member(key, state.1.0.value().members[key], &state.1.0);
        support.record.tracked_borrow()
    }

    pub(in crate::pool::banked_lifo) proof fn same_record_membership(
        earlier: ReferenceUnits, later: ReferenceUnits, key: MetadataKey,
        before: ThreadView, after: ThreadView, amount: u64,
    )
        requires earlier.acquired_for(key, before, amount), later.acquired_for(key, after, amount),
            earlier.publication == later.publication, earlier.birth == later.birth,
        ensures same_member_units(earlier, later),
    {}

    pub(in crate::pool::banked_lifo) proof fn preserve_member(
        key: MemberKey, prior: MemberSupport, updated: MemberSupport, record: MetadataKey,
        view: ThreadView, amount: u64,
    )
        requires prior.matches(key), prior.record.is_some(), updated.record.is_some(),
            updated.charge == prior.charge, updated.direct == prior.direct,
            same_member_units(prior.record.unwrap(), updated.record.unwrap()),
            updated.record.unwrap().acquired_for(record, view, amount),
        ensures updated.matches(key),
    {
        let units = updated.record.unwrap();
        assert(units.token.multiset().count(units.token.multiset().choose()) > 0);
        assert(positive_units(units, record, units.birth));
    }

    pub(in crate::pool::banked_lifo) proof fn checkout_record(
        tracked state: &mut BackingState, tracked member: MemberHandle,
    ) -> (tracked support: MemberSupport)
        requires Self::well_formed(*old(state), member.instance_id()), member.value().record().is_some(),
        ensures
            final(state).0 == old(state).0,
            final(state).1.0.instance_id() == member.instance_id(),
            final(state).1.1 == old(state).1.1,
            Self::catalog_matches(*final(state)), Self::accounts_rejected(*final(state)),
            final(state).1.0.value() == (BackingLedger { editing: Some(member.key()), ..old(state).1.0.value() }),
            final(state).1.0.value().members.dom().contains(member.key()),
            support == old(state).1.0.value().members[member.key()], support.matches(member.key()),
            support.record == member.value().record(), support.charge.is_some() == member.key().epoch.birth.is_some(),
            support.direct.is_none(),
    {
        let key = member.key();
        let mode = member.value();
        state.0.current_handle(key, mode, &state.1.0, &member);
        state.0.take_member_record(key, mode.record().unwrap(), &mut state.1.0, member)
    }

    pub(in crate::pool::banked_lifo) proof fn checkin_record(
        tracked state: &mut BackingState, key: MemberKey, tracked support: MemberSupport,
    ) -> (tracked member: MemberHandle)
        requires
            old(state).1.0.instance_id() == old(state).0.id(),
            Self::catalog_matches(*old(state)), Self::accounts_rejected(*old(state)),
            old(state).1.0.value().editing == Some(key),
            old(state).1.0.value().members.dom().contains(key),
            support.matches(key), support.record.is_some(),
            {
                let previous = old(state).1.0.value().members[key];
                &&& previous.record.is_some() && support.charge == previous.charge
                &&& same_member_units(previous.record.unwrap(), support.record.unwrap())
            },
            forall|other: MemberKey| #[trigger] old(state).1.0.value().members.dom().contains(other) ==>
                old(state).1.0.value().members[other].direct.is_some() ==>
                    old(state).1.0.value().members[other].direct.unwrap().instance_id() == old(state).0.id(),
        ensures
            final(state).0 == old(state).0,
            Self::well_formed(*final(state), old(state).0.id()),
            member.key() == key && member.instance_id() == old(state).0.id(),
            member.value().record() == support.record,
    {
        state.0.put_member_record(key, support, &mut state.1.0, support)
    }

    pub(in crate::pool::banked_lifo) proof fn move_to_direct(
        tracked state: &mut BackingState, tracked member: MemberHandle, tracked permit: Option<ChargeTicket>,
    ) -> (tracked result: (ReferenceUnits, MemberHandle))
        requires
            Self::well_formed(*old(state), member.instance_id()), member.value().record().is_some(),
            permit.is_some() == member.key().epoch.birth.is_some(),
            permit.is_some() ==> {
                &&& permit.unwrap().instance_id() == member.instance_id()
                &&& permit.unwrap().value() == ChargeRole::Idle
                &&& permit.unwrap().key().epoch == member.key().epoch
                &&& permit.unwrap().key().pending == member.key().pending
            },
        ensures
            Self::well_formed(*final(state), member.instance_id()), final(state).0 == old(state).0,
            Some(result.0) == member.value().record(),
            result.1.instance_id() == member.instance_id(), result.1.key() == member.key(),
            result.1.value() == MemberMode::Direct(if permit.is_some() { Some(permit.unwrap().key()) } else { None }),
    {
        let key = member.key();
        state.0.current_handle(key, member.value(), &state.1.0, &member);
        let ghost charge = if permit.is_some() { Some(permit.unwrap().key()) } else { None };
        let tracked direct;
        if permit.is_some() {
            let tracked permit = permit.tracked_unwrap();
            direct = Some(state.0.bind_charge(permit.key(), ChargeRole::Direct(key), &mut state.1.0, permit));
        } else {
            direct = None;
        }
        let tracked support = MemberSupport { record: None, charge, direct };
        assert(support.matches(key));
        let tracked (Tracked(handle), Tracked(old)) = state.0.transfer(key, member.value().record().unwrap(), support, &mut state.1.0, member, support);
        (old.record.tracked_unwrap(), handle)
    }

    pub(in crate::pool::banked_lifo) proof fn complete(
        tracked state: &mut BackingState, tracked member: MemberTicket, tracked handle: MemberHandle,
    ) -> (tracked discharged: (MemberIssue, ReleasedBacking))
        requires
            Self::well_formed(*old(state), member.instance_id()),
            handle.instance_id() == member.instance_id() && handle.key() == member.element(),
        ensures
            Self::well_formed(*final(state), member.instance_id()), final(state).0 == old(state).0,
            discharged.0.instance_id() == member.element().pending, discharged.0.element() == member.element().member,
            released_for(discharged.1, handle),
            discharged.1.0 == handle.value().record(),
            discharged.1.1.is_some() == old(state).1.0.value().members[member.element()].direct.is_some(),
            discharged.1.1.is_some() ==> {
                let permit = discharged.1.1.unwrap();
                &&& permit.instance_id() == member.instance_id() && permit.value() == ChargeRole::Idle
                &&& Some(permit.key()) == old(state).1.0.value().members[member.element()].charge
            },
    {
        let key = member.element();
        state.0.current_member(key, &state.1.0, &member);
        state.0.current_handle(key, handle.value(), &state.1.0, &handle);
        let tracked (Tracked(removed), Tracked(issue)) = state.0.remove_member(key, handle.value(), &mut state.1.0, member, handle);
        let tracked idle;
        if removed.direct.is_some() {
            let tracked direct = removed.direct.tracked_unwrap();
            state.0.current_charge(direct.key(), direct.value(), &state.1.0, &direct);
            state.0.direct_has_no_users(direct.key(), key, &state.1.0, &direct);
            idle = Some(state.0.free_charge(direct.key(), direct.value(), &mut state.1.0, direct));
        } else {
            idle = None;
        }
        (issue, (removed.record, idle))
    }
    pub(in crate::pool::banked_lifo) proof fn vacant_epoch(
        tracked state: &BackingState, tracked model: &epoch_refs::Instance,
        tracked count: &epoch_refs::state, key: MetadataKey,
    )
        requires
            Self::well_formed(*state, state.0.id()),
            model.id() == key.refs.1, count.instance_id() == key.refs.1,
            count.value().charges.is_empty(),
        ensures state.1.0.value().has_no_counted_members(key),
    {
        let ghost stored = state.1.0.value();
        if exists|member: MemberKey| #[trigger] stored.members.dom().contains(member)
            && member.epoch.key == key && member.epoch.birth.is_some() {
            let member = choose|member: MemberKey| #[trigger] stored.members.dom().contains(member)
                && member.epoch.key == key && member.epoch.birth.is_some();
            let tracked support = state.0.guard_member(member, stored.members[member], &state.1.0);
            let charge = support.charge.unwrap();
            let tracked right = state.0.guard_charge(charge, stored.rights[charge], &state.1.0);
            model.right_is_live(right.element(), count, right);
            assert(false);
        }
    }

    proof fn ref_live(
        tracked model: &ref_model::Instance, tracked refs: &ref_model::state,
        tracked unit: &ReferenceUnits, key: MetadataKey, birth: nat,
    )
        requires
            model.id() == key.refs.1 && refs.instance_id() == key.refs.1,
            positive_units(*unit, key, birth),
        ensures refs.value().count > 0,
    {
        model.live_refs(unit.token.multiset(), birth, refs, &unit.token);
    }

    pub(in crate::pool::banked_lifo) proof fn fresh_root(
        tracked state: &BackingState, tracked model: &ref_model::Instance,
        tracked refs: &ref_model::state, key: RootKey,
    )
        requires
            Self::well_formed(*state, state.0.id()),
            model.id() == key.record.refs.1, refs.instance_id() == key.record.refs.1, refs.value().count == 0,
        ensures !state.1.0.value().roots.dom().contains(key),
    {
        if state.1.0.value().roots.dom().contains(key) {
            let tracked record = state.0.guard_root(key, state.1.0.value().roots[key], &state.1.0);
            Self::ref_live(model, refs, record, key.record, key.birth);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn free_record(
        tracked state: &mut BackingState, tracked permit: ChargeTicket,
        tracked model: &ref_model::Instance, tracked refs: &ref_model::state,
        key: MetadataKey, birth: nat,
    ) -> (tracked idle: ChargeTicket)
        requires
            Self::well_formed(*old(state), permit.instance_id()),
            permit.value() == ChargeRole::Record(key, birth),
            model.id() == key.refs.1 && refs.instance_id() == key.refs.1 && refs.value().count == 0,
        ensures
            Self::well_formed(*final(state), permit.instance_id()), final(state).0 == old(state).0,
            Self::rejected_census(*final(state)) == Self::rejected_census(*old(state)),
            idle.instance_id() == permit.instance_id(), idle.key() == permit.key(),
            idle.value() == ChargeRole::Idle,
    {
        let ledger = state.1.0.value();
        if exists|member: MemberKey| #[trigger] ledger.members.dom().contains(member)
            && ledger.members[member].supports_record(key, birth) {
            let member = choose|member: MemberKey| #[trigger] ledger.members.dom().contains(member)
                && ledger.members[member].supports_record(key, birth);
            let tracked support = state.0.guard_member(member, ledger.members[member], &state.1.0);
            let tracked record = support.record.tracked_borrow();
            Self::ref_live(model, refs, record, key, birth);
            assert(false);
        }
        if exists|root: RootKey| #[trigger] ledger.roots.dom().contains(root)
            && root.record == key && root.birth == birth {
            let root = choose|root: RootKey| #[trigger] ledger.roots.dom().contains(root)
                && root.record == key && root.birth == birth;
            let tracked record = state.0.guard_root(root, ledger.roots[root], &state.1.0);
            Self::ref_live(model, refs, record, key, birth);
            assert(false);
        }
        state.0.record_has_no_users(permit.key(), key, birth, &state.1.0, &permit);
        state.0.free_charge(permit.key(), permit.value(), &mut state.1.0, permit)
    }
}

} // verus!
