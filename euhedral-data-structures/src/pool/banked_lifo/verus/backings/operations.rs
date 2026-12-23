// verus: proven
//! Checked charge and member custody operations.

use super::super::UniqueElementToken;
use super::super::epoch_refs::epoch_refs;
use super::super::inventory::bitmap_inventory;
use super::super::metadata::MetadataKey;
use super::super::pending::{MemberIssue, MemberSpent, PendingModel};
use super::super::refs_model::{CleanBirth, ReferenceUnits, ref_model};
use super::super::rejected_records::{
    RejectedKey, RejectedRecord, rejected_lanes_match, update_rejected_lanes,
};
use super::super::slot_actors::{ActorPhase, RawActorRight, RawLane, SlotActor, SlotActorCatalog};
use super::{
    BackingKey, BackingLedger, BackingPred, BackingState, ChargeKey, ChargeRole, ChargeTicket,
    CompletedBacking, MemberHandle, MemberKey, MemberMode, MemberSupport, MemberTicket,
    ReleaseRight, ReleasedBacking, RootHold, RootKey, SettledBacking, SettledRow, UnitRow,
    positive_units, released_for, same_member_units, same_record_units,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

impl BackingPred {
    pub open spec fn catalog_matches(state: BackingState) -> bool {
        state.1.1.0.0.id() == state.0.catalog() && state.1.1.1.instance_id() == state.0.catalog()
            && state.1.1.0.1.instance_id() == state.0.catalog()
    }

    pub open spec fn rejected_census(state: BackingState) ->
        (Map<RejectedKey, RejectedRecord>, Map<nat, RawLane>)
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

    /// Every completed row has its spent proof joined.
    pub open spec fn well_formed(state: BackingState, registry: InstanceId) -> bool {
        &&& Self::base_formed(state, registry)
        &&& state.1.0.value().released.dom().subset_of(state.1.0.value().spent.dom())
    }

    /// `well_formed` while one completed row still waits for its spent proof.
    pub open spec fn awaiting_spent(state: BackingState, registry: InstanceId, key: MemberKey) -> bool {
        &&& Self::base_formed(state, registry)
        &&& state.1.0.value().released.dom().contains(key) && !state.1.0.value().spent.dom().contains(key)
        &&& state.1.0.value().released.dom().remove(key).subset_of(state.1.0.value().spent.dom())
    }

    /// Some actor is enrolled under the key.
    pub open spec fn enrolled_under(enrolled: Map<nat, MemberKey>, key: MemberKey) -> bool {
        exists|actor: nat| #[trigger] enrolled.dom().contains(actor) && enrolled[actor] == key
    }

    /// Every row that counts a unit has an enrolled actor under its key,
    /// except the key installed by the comparison in flight.
    pub open spec fn covered(state: BackingState) -> bool {
        let ledger = state.1.0.value();
        let enrolled = state.1.1.0.1.value();
        &&& forall|key: MemberKey| #[trigger] ledger.members.dom().contains(key)
            && ledger.unit_of(key).is_some() && ledger.entering != Some(key)
            ==> Self::enrolled_under(enrolled, key)
        &&& forall|key: MemberKey| #[trigger] ledger.released.dom().contains(key)
            && ledger.released[key].record.is_some() && ledger.entering != Some(key)
            ==> Self::enrolled_under(enrolled, key)
    }

    /// `base_formed` while the comparison in flight may have installed a member whose actors are not granted yet.
    pub open spec fn mid_base(state: BackingState, registry: InstanceId) -> bool {
        &&& state.0.id() == registry && state.1.0.instance_id() == registry
        &&& Self::catalog_matches(state) && Self::accounts_rejected(state)
        &&& state.1.0.value().editing.is_none()
        &&& forall|member: MemberKey| #[trigger] state.1.0.value().members.dom().contains(member) ==> {
            let support = state.1.0.value().members[member];
            support.direct.is_some() ==> support.direct.unwrap().instance_id() == registry
        }
        &&& Self::covered(state)
    }

    pub open spec fn base_formed(state: BackingState, registry: InstanceId) -> bool {
        &&& Self::mid_base(state, registry)
        &&& state.1.0.value().entering.is_none()
    }

    /// `well_formed` between the install of a member and the grant of its actors.
    pub open spec fn mid_formed(state: BackingState, registry: InstanceId) -> bool {
        &&& Self::mid_base(state, registry)
        &&& state.1.0.value().released.dom().subset_of(state.1.0.value().spent.dom())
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
        requires Self::mid_formed(*old(state), hold.instance_id()),
        ensures
            Self::mid_formed(*final(state), hold.instance_id()), final(state).0 == old(state).0,
            final(state).1.0.value().entering == old(state).1.0.value().entering,
            hold.element().matches(unit), unit.ordinary(), unit.acquired_for(hold.element().record, hold.element().origin.view, 1),
            unit.birth == hold.element().birth, unit.publication.value() == hold.element().origin,
    {
        let key = hold.element();
        state.0.current_root(key, &state.1.0, &hold);
        let tracked existing = state.0.guard_root(key, state.1.0.value().roots[key], &state.1.0);
        assert(key.matches(*existing));
        state.0.remove_root(key, &mut state.1.0, hold)
    }
    /// A key whose issue was spent is never issued again: pending refutes the second right.
    proof fn spent_key_is_not_reissued(tracked state: &BackingState, key: MemberKey, tracked issue: &MemberIssue)
        requires Self::well_formed(*state, state.0.id()),
            issue.instance_id() == key.pending && issue.element() == key.member,
        ensures !state.1.0.value().spent.dom().contains(key),
    {
        if state.1.0.value().spent.dom().contains(key) {
            let ghost joined = state.1.0.value().spent[key];
            assert(state.1.0.value().spent.get(key) == Some(joined));
            let tracked stored = state.0.guard_spent(key, joined, &state.1.0);
            stored.1.spent_is_not_live(key.member, issue, &stored.0);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn add_inline_member(
        tracked state: &mut BackingState, key: MemberKey, tracked mut issue: MemberIssue,
    ) -> (tracked member: (MemberTicket, MemberHandle))
        requires
            Self::well_formed(*old(state), old(state).0.id()),
            issue.instance_id() == key.pending && issue.element() == key.member,
            key.epoch.birth.is_none(),
        ensures
            Self::mid_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            final(state).1.0.value().entering == Some(key),
            member.0.instance_id() == final(state).0.id(), member.0.element() == key,
            member.1.instance_id() == final(state).0.id(), member.1.key() == key,
            member.1.value() == MemberMode::Direct(None),
    {
        if state.1.0.value().members.dom().contains(key) {
            let tracked duplicate = state.0.guard_issue(key, state.1.0.value().issues[key], &state.1.0);
            issue.unique(duplicate);
            assert(false);
        }
        Self::spent_key_is_not_reissued(state, key, &issue);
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
            Self::mid_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            final(state).1.0.value().entering == Some(key),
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
        Self::spent_key_is_not_reissued(state, key, &issue);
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

    /// The ledger counts exactly the unit the handle names.
    pub(in crate::pool::banked_lifo) proof fn counts_unit(tracked state: &BackingState, tracked member: &MemberHandle)
        requires Self::well_formed(*state, member.instance_id()),
        ensures state.1.0.value().unit_of(member.key()) == member.value().unit(),
    {
        state.0.current_handle(member.key(), member.value(), &state.1.0, member);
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
            old(state).1.0.value().entering.is_none(), Self::covered(*old(state)),
            old(state).1.0.value().members.dom().contains(key),
            old(state).1.0.value().released.dom().subset_of(old(state).1.0.value().spent.dom()),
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

    /// Takes the record's unit out of the row, which counts it until its release is accounted for.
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
            result.1.value() == MemberMode::Departing(result.0, if permit.is_some() { Some(permit.unwrap().key()) } else { None }),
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

    /// Ends the raw lane of a released birth that was never rejected, once its slot is returned.
    pub(in crate::pool::banked_lifo) proof fn finish_clean_lane(
        tracked state: &mut BackingState, tracked right: RawActorRight, tracked clean: &CleanBirth,
    ) -> (tracked idle: RawActorRight)
        requires
            Self::well_formed(*old(state), old(state).0.id()), clean.well_formed(),
            right.instance_id() == old(state).0.catalog(), right.value().is_some(),
            right.value().unwrap().origin == (clean.model.id(), clean.birth()),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            idle.instance_id() == right.instance_id() && idle.key() == right.key() && idle.value().is_none(),
            final(state).1.1.0.1.value() == old(state).1.1.0.1.value(),
            !Self::rejected_census(*final(state)).1.dom().contains(right.key()),
    {
        Self::project_rejected_census(*state);
        let ghost before = Self::rejected_census(*state);
        let ghost key = (clean.model.id(), clean.birth());
        let ghost lane = right.value().unwrap();
        state.1.1.0.0.observed_raw_lane(right.key(), Some(lane), &right, &state.1.1.1);
        if state.1.0.value().rejected.dom().contains(key) {
            state.0.live_rejection_has_origin(key, &state.1.0);
            let tracked rejected = state.0.borrow_rejection(key, &state.1.0);
            assert(rejected.instance_id() == clean.model.id() && rejected.key() == clean.birth());
            clean.excludes_rejection(rejected);
        }
        let ghost actor = right.key();
        let tracked idle = state.1.1.0.0.finish_raw_pin(actor, lane, right, &mut state.1.1.1);
        let ghost after = Self::rejected_census(*state);
        assert(before.1.get(actor) == Some(lane));
        assert(before.1[actor].origin == key);
        assert(after.0 == before.0);
        assert(after.1 =~= before.1.remove(actor));
        assert(after.1.remove(actor) =~= before.1.remove(actor));
        update_rejected_lanes(before, after, key, Some(actor));
        Self::seal_rejected_census(*state);
        idle
    }

    /// While an actor holds the right of its raw lane, a sample of the backings counts the lane.
    pub(in crate::pool::banked_lifo) proof fn lane_sampled(tracked state: &BackingState, tracked right: &RawActorRight)
        requires
            Self::well_formed(*state, state.0.id()), right.instance_id() == state.0.catalog(), right.value().is_some(),
        ensures Self::rejected_census(*state).1.get(right.key()) == right.value(),
    {
        Self::project_rejected_census(*state);
        state.1.1.0.0.observed_raw_lane(right.key(), right.value(), right, &state.1.1.1);
    }

    /// A raw pin's final decrement: every sample before its slot is returned counts the lane,
    /// and the lane is gone once the slot is back.
    pub(in crate::pool::banked_lifo) proof fn final_decrement_sampled(
        tracked state: &mut BackingState, tracked right: RawActorRight, tracked clean: &CleanBirth,
    ) -> (tracked idle: RawActorRight)
        requires
            Self::well_formed(*old(state), old(state).0.id()), clean.well_formed(),
            right.instance_id() == old(state).0.catalog(), right.value().is_some(),
            right.value().unwrap().origin == (clean.model.id(), clean.birth()),
        ensures
            Self::rejected_census(*old(state)).1.get(right.key()) == right.value(),
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            idle.instance_id() == right.instance_id() && idle.key() == right.key() && idle.value().is_none(),
            !Self::rejected_census(*final(state)).1.dom().contains(right.key()),
    {
        Self::lane_sampled(state, &right);
        Self::finish_clean_lane(state, right, clean)
    }

    /// Moves an enrolled actor whose member counts no unit out of the counted members.
    pub(in crate::pool::banked_lifo) proof fn uncount(
        tracked state: &mut BackingState, tracked actor: SlotActor, tracked member: &MemberHandle,
    ) -> (tracked direct: SlotActor)
        requires
            Self::well_formed(*old(state), member.instance_id()), member.value().unit().is_none(),
            actor.instance_id() == old(state).0.catalog(), actor.value() == ActorPhase::for_member(member.key()),
        ensures
            Self::well_formed(*final(state), member.instance_id()), final(state).0 == old(state).0,
            direct.instance_id() == actor.instance_id() && direct.key() == actor.key(),
            direct.value() == ActorPhase::Direct(member.key()),
            final(state).1.1.1.value() == old(state).1.1.1.value(),
            final(state).1.1.0.1.value() == old(state).1.1.0.1.value().remove(actor.key()),
    {
        Self::project_rejected_census(*state);
        state.0.current_handle(member.key(), member.value(), &state.1.0, member);
        state.1.1.0.0.enrolled_at(actor.key(), member.key(), &actor, &state.1.1.0.1);
        let ghost before = state.1.1.0.1.value();
        let tracked direct = state.1.1.0.0.uncount(actor.key(), member.key(), actor, &mut state.1.1.0.1);
        assert(Self::covered(*state)) by {
            let ledger = state.1.0.value();
            let after = state.1.1.0.1.value();
            assert forall|key: MemberKey| #[trigger] ledger.members.dom().contains(key)
                && ledger.unit_of(key).is_some() && ledger.entering != Some(key)
                implies Self::enrolled_under(after, key) by {
                assert(key != member.key());
                let witness = choose|a: nat| #[trigger] before.dom().contains(a) && before[a] == key;
                assert(after.dom().contains(witness) && after[witness] == key);
            }
            assert forall|key: MemberKey| #[trigger] ledger.released.dom().contains(key)
                && ledger.released[key].record.is_some() && ledger.entering != Some(key)
                implies Self::enrolled_under(after, key) by {
                assert(key != member.key());
                let witness = choose|a: nat| #[trigger] before.dom().contains(a) && before[a] == key;
                assert(after.dom().contains(witness) && after[witness] == key);
            }
        }
        Self::seal_rejected_census(*state);
        direct
    }

    pub(in crate::pool::banked_lifo) proof fn complete(
        tracked state: &mut BackingState, tracked member: MemberTicket, tracked handle: MemberHandle,
    ) -> (tracked discharged: (MemberIssue, CompletedBacking))
        requires
            Self::well_formed(*old(state), member.instance_id()), !handle.value().departing(),
            handle.instance_id() == member.instance_id() && handle.key() == member.element(),
        ensures
            Self::awaiting_spent(*final(state), member.instance_id(), member.element()),
            final(state).0 == old(state).0,
            discharged.0.instance_id() == member.element().pending, discharged.0.element() == member.element().member,
            discharged.1.right.instance_id() == member.instance_id() && discharged.1.right.key() == handle.key(),
            discharged.1.right.value() == discharged.1.units,
            discharged.1.units == handle.value().record(),
            released_for((discharged.1.units, discharged.1.permit, discharged.1.right), handle),
            discharged.1.permit.is_some() == old(state).1.0.value().members[member.element()].direct.is_some(),
            discharged.1.permit.is_some() ==> {
                let permit = discharged.1.permit.unwrap();
                &&& permit.instance_id() == member.instance_id() && permit.value() == ChargeRole::Idle
                &&& Some(permit.key()) == old(state).1.0.value().members[member.element()].charge
            },
            final(state).1.0.value().released == old(state).1.0.value().released.insert(
                member.element(), old(state).1.0.value().members[member.element()]),
            final(state).1.0.value().spent == old(state).1.0.value().spent,
            final(state).1.0.value().members == old(state).1.0.value().members.remove(member.element()),
    {
        let key = member.element();
        state.0.current_member(key, &state.1.0, &member);
        state.0.unspent_member(key, &state.1.0, &member);
        state.0.current_handle(key, handle.value(), &state.1.0, &handle);
        let tracked (Tracked(right), Tracked(removed), Tracked(issue)) = state.0.remove_member(key, handle.value(), &mut state.1.0, member, handle);
        let tracked idle;
        if removed.direct.is_some() {
            let tracked direct = removed.direct.tracked_unwrap();
            state.0.current_charge(direct.key(), direct.value(), &state.1.0, &direct);
            state.0.direct_has_no_users(direct.key(), key, &state.1.0, &direct);
            idle = Some(state.0.free_charge(direct.key(), direct.value(), &mut state.1.0, direct));
        } else {
            idle = None;
        }
        (issue, CompletedBacking { units: removed.record, permit: idle, right })
    }

    /// Joins the spent proof of the key's issue to its completed row; only then may it settle.
    pub(in crate::pool::banked_lifo) proof fn join_spent(
        tracked state: &mut BackingState, tracked completed: CompletedBacking, tracked spent: MemberSpent,
        tracked model: PendingModel,
    ) -> (tracked released: ReleasedBacking)
        requires
            Self::awaiting_spent(*old(state), completed.right.instance_id(), completed.right.key()),
            completed.right.instance_id() == old(state).0.id(),
            spent.instance_id() == completed.right.key().pending, spent.element() == completed.right.key().member,
            model.id() == completed.right.key().pending,
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            released.2 == completed.right, released.0 == completed.units, released.1 == completed.permit,
    {
        let key = completed.right.key();
        let tracked CompletedBacking { units, permit, right } = completed;
        state.0.join_spent(key, spent, model, &mut state.1.0, (spent, model));
        (units, permit, right)
    }

    /// Settles a completed row and yields the persistent proof; the callers below say when that is allowed.
    proof fn settle_row(
        tracked state: &mut BackingState, tracked right: ReleaseRight,
    ) -> (tracked settled: SettledBacking)
        requires Self::well_formed(*old(state), right.instance_id()), right.instance_id() == old(state).0.id(),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            settled.instance_id() == old(state).0.id(), settled.element() == right.key(),
            final(state).1.0.value().members == old(state).1.0.value().members,
            final(state).1.0.value().released == old(state).1.0.value().released.remove(right.key()),
            final(state).1.1.0.1.value() == old(state).1.1.0.1.value(),
    {
        let key = right.key();
        let ghost record = right.value();
        state.0.released_row(key, record, &state.1.0, &right);
        state.0.settle(key, record, &mut state.1.0, right)
    }

    /// Settles the row whose unit was released: a completed row ends, a departing one counts nothing.
    proof fn settle_unit(tracked state: &mut BackingState, tracked row: UnitRow) -> (tracked settled: SettledRow)
        requires
            Self::well_formed(*old(state), row.registry()), row.registry() == old(state).0.id(), row.well_formed(),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            settled.settles(row), final(state).1.1.0.1.value() == old(state).1.1.0.1.value(),
    {
        match row {
            UnitRow::Completed(right) => SettledRow::Completed(Self::settle_row(state, right)),
            UnitRow::Departing(member) => {
                let ghost mode = member.value();
                state.0.current_handle(member.key(), mode, &state.1.0, &member);
                match mode {
                    MemberMode::Departing(unit, charge) =>
                        SettledRow::Direct(state.0.depart(member.key(), unit, charge, &mut state.1.0, member)),
                    _ => proof_from_false(),
                }
            },
        }
    }

    /// A decrement that leaves units behind accounts for the row's unit: the rest are held, and
    /// counted, elsewhere. `held` is the units the decrement consumed.
    pub(in crate::pool::banked_lifo) proof fn settle_decremented(
        tracked state: &mut BackingState, tracked row: UnitRow, held: ReferenceUnits, before: u64, refs: u64,
    ) -> (tracked settled: SettledRow)
        requires
            Self::well_formed(*old(state), row.registry()), row.registry() == old(state).0.id(), row.well_formed(),
            row.unit().is_some(), same_record_units(row.unit().unwrap(), held),
            before > refs,
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            settled.settles(row),
    {
        Self::settle_unit(state, row)
    }

    /// A final decrement accounts for the row's unit once the record's slot is returned, which the
    /// bitmap receipt shows.
    pub(in crate::pool::banked_lifo) proof fn settle_returned(
        tracked state: &mut BackingState, tracked row: UnitRow, held: ReferenceUnits, tracked returned: &bitmap_inventory::samples,
    ) -> (tracked settled: SettledRow)
        requires
            Self::well_formed(*old(state), row.registry()), row.registry() == old(state).0.id(), row.well_formed(),
            row.unit().is_some(), same_record_units(row.unit().unwrap(), held),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            settled.settles(row),
    {
        Self::settle_unit(state, row)
    }

    /// A row without a record holds no unit, so nothing charges it and it may settle at once.
    pub(in crate::pool::banked_lifo) proof fn settle_inert(
        tracked state: &mut BackingState, tracked right: ReleaseRight,
    ) -> (tracked settled: SettledBacking)
        requires
            Self::well_formed(*old(state), right.instance_id()), right.instance_id() == old(state).0.id(),
            right.value().is_none(),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            settled.instance_id() == old(state).0.id(), settled.element() == right.key(),
            final(state).1.0.value().members == old(state).1.0.value().members,
            final(state).1.0.value().released == old(state).1.0.value().released.remove(right.key()),
            final(state).1.1.0.1.value() == old(state).1.1.0.1.value(),
    {
        Self::settle_row(state, right)
    }

    /// A grant that only adds enrolled actors keeps every cover.
    pub(in crate::pool::banked_lifo) proof fn grant_keeps_cover(before: BackingState, after: BackingState, registry: InstanceId)
        requires
            Self::mid_formed(before, registry),
            after.0 == before.0, after.1.0 == before.1.0, after.1.1.1 == before.1.1.1,
            after.1.1.0.0 == before.1.1.0.0,
            after.1.1.0.1.instance_id() == before.1.1.0.1.instance_id(),
            forall|actor: nat| #[trigger] before.1.1.0.1.value().dom().contains(actor) ==> {
                &&& after.1.1.0.1.value().dom().contains(actor)
                &&& after.1.1.0.1.value()[actor] == before.1.1.0.1.value()[actor]
            },
        ensures Self::mid_formed(after, registry),
    {
        let ledger = after.1.0.value();
        let enrolled = after.1.1.0.1.value();
        let prior = before.1.1.0.1.value();
        assert(Self::accounts_rejected(after) == Self::accounts_rejected(before));
        assert(Self::covered(after)) by {
            assert forall|key: MemberKey| #[trigger] ledger.members.dom().contains(key)
                && ledger.unit_of(key).is_some() && ledger.entering != Some(key)
                implies Self::enrolled_under(enrolled, key) by {
                let witness = choose|a: nat| #[trigger] prior.dom().contains(a) && prior[a] == key;
                assert(enrolled.dom().contains(witness) && enrolled[witness] == key);
            }
            assert forall|key: MemberKey| #[trigger] ledger.released.dom().contains(key)
                && ledger.released[key].record.is_some() && ledger.entering != Some(key)
                implies Self::enrolled_under(enrolled, key) by {
                let witness = choose|a: nat| #[trigger] prior.dom().contains(a) && prior[a] == key;
                assert(enrolled.dom().contains(witness) && enrolled[witness] == key);
            }
        }
    }

    /// Closes the entry of the member installed by the comparison once an actor is enrolled under its key.
    pub(in crate::pool::banked_lifo) proof fn enroll_entered(tracked state: &mut BackingState, key: MemberKey)
        requires
            Self::mid_formed(*old(state), old(state).0.id()), old(state).1.0.value().entering == Some(key),
            Self::enrolled_under(old(state).1.1.0.1.value(), key),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            final(state).1.0.value().entering.is_none(),
    {
        Self::project_rejected_census(*state);
        state.0.enroll(key, &mut state.1.0);
        Self::seal_rejected_census(*state);
    }

    /// Sends an enrolled actor to its slot; only a settled member row lets it leave the census.
    pub(in crate::pool::banked_lifo) proof fn checkout_enrolled(
        tracked state: &mut BackingState, tracked catalog: &SlotActorCatalog, tracked actor: SlotActor,
        tracked settled: &SettledBacking, member: MemberKey, slot: u32,
    ) -> (tracked returning: SlotActor)
        requires
            Self::well_formed(*old(state), old(state).0.id()), settled.instance_id() == old(state).0.id(),
            settled.element() == member,
            actor.instance_id() == old(state).0.catalog(), actor.value() == ActorPhase::for_member(member),
            catalog.id() == old(state).0.catalog(), slot < catalog.capacity(),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            returning.instance_id() == actor.instance_id() && returning.key() == actor.key(),
            returning.value() == ActorPhase::Returning(slot),
            final(state).1.1.1.value() == old(state).1.1.1.value(),
            final(state).1.1.0.1.value() == old(state).1.1.0.1.value().remove(actor.key()),
    {
        Self::project_rejected_census(*state);
        state.0.settled_is_final(member, &state.1.0, settled);
        catalog.enrolled_at(actor.key(), member, &actor, &state.1.1.0.1);
        let ghost before = state.1.1.0.1.value();
        let tracked returning = catalog.checkout_enrolled(actor.key(), member, slot, actor, &mut state.1.1.0.1);
        assert(Self::covered(*state)) by {
            let ledger = state.1.0.value();
            let after = state.1.1.0.1.value();
            assert forall|key: MemberKey| #[trigger] ledger.members.dom().contains(key)
                && ledger.unit_of(key).is_some() && ledger.entering != Some(key)
                implies Self::enrolled_under(after, key) by {
                assert(key != member);
                let witness = choose|a: nat| #[trigger] before.dom().contains(a) && before[a] == key;
                assert(after.dom().contains(witness) && after[witness] == key);
            }
            assert forall|key: MemberKey| #[trigger] ledger.released.dom().contains(key)
                && ledger.released[key].record.is_some() && ledger.entering != Some(key)
                implies Self::enrolled_under(after, key) by {
                assert(key != member);
                let witness = choose|a: nat| #[trigger] before.dom().contains(a) && before[a] == key;
                assert(after.dom().contains(witness) && after[witness] == key);
            }
        }
        Self::seal_rejected_census(*state);
        returning
    }

    /// A Drain batch is one key and one row: once it settles, every actor enrolled under the key can reach its slot.
    pub(in crate::pool::banked_lifo) proof fn drain_batch_returns(
        tracked state: &mut BackingState, tracked catalog: &SlotActorCatalog, tracked right: ReleaseRight,
        tracked first: SlotActor, tracked second: SlotActor, slots: (u32, u32),
    ) -> (tracked returning: (SlotActor, SlotActor))
        requires
            Self::well_formed(*old(state), right.instance_id()), right.instance_id() == old(state).0.id(),
            right.value().is_none(),
            catalog.id() == old(state).0.catalog(), slots.0 < catalog.capacity(), slots.1 < catalog.capacity(),
            first.instance_id() == catalog.id(), second.instance_id() == catalog.id(), first.key() != second.key(),
            first.value() == ActorPhase::for_member(right.key()), second.value() == ActorPhase::for_member(right.key()),
        ensures
            Self::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
            returning.0.instance_id() == first.instance_id() && returning.0.key() == first.key(),
            returning.1.instance_id() == second.instance_id() && returning.1.key() == second.key(),
            returning.0.value() == ActorPhase::Returning(slots.0),
            returning.1.value() == ActorPhase::Returning(slots.1),
            final(state).1.1.0.1.value() == old(state).1.1.0.1.value().remove(first.key()).remove(second.key()),
    {
        let ghost member = right.key();
        let tracked settled = Self::settle_inert(state, right);
        let tracked one = Self::checkout_enrolled(state, catalog, first, &settled, member, slots.0);
        let tracked two = Self::checkout_enrolled(state, catalog, second, &settled, member, slots.1);
        (one, two)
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
