// verus: proven
//! Counted epoch charges and reference units backing pending work.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::debt_calls::DebtCommitted;
use super::epoch_refs::{EpochIdentity, epoch_refs};
use super::id_model::OccupationId;
use super::inventory::{Revision, bitmap_inventory};
use super::metadata::MetadataKey;
use super::pending::{MemberIssue, MemberSpent, PendingModel};
use super::refs_model::DebtAcknowledgment;
use super::refs_model::{
    CoverageUpdate, RecordPublication, ReferenceUnits, RejectedBirth, RejectedCoverage, ref_model,
};
use super::rejected_records::{RejectedKey, RejectedRecord};
use super::slot_actors::{
    ActorPhase, EnrolledActors, HeadActors, RawActorRight, RawLaneCensus, SlotActor,
    SlotActorCatalog, slot_actors,
};
use crate::pool::banked_lifo::custody::RootRetirement;
use crate::pool::banked_lifo::references::MemberDecrement;

euhedral_weak_memory::objective_tokens!(backings {
    Instance,
    state,
    charges,
    members,
    handles,
    releases,
    settled,
    roots,
    rejected_rows,
    rejected_retirements,
    rejected_handoffs,
    first_tickets,
    census,
    debt_start,
    debt_link,
    accounts,
    keepers,
    identities,
    fronts,
    debits
});

mod first_positions;
pub(in crate::pool::banked_lifo) use first_positions::RetiringRoot;
mod operations;

pub(in crate::pool::banked_lifo) use first_positions::{
    FirstPosition, FirstPositionKind, FirstPositionTicket,
};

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
    /// The record's unit left the row and its release is not accounted for yet.
    Departing(ReferenceUnits, Option<ChargeKey>),
    Direct(Option<ChargeKey>),
}

impl MemberMode {
    pub open spec fn record(self) -> Option<ReferenceUnits> {
        match self {
            Self::Record(unit) => Some(unit),
            Self::Departing(..) | Self::Direct(_) => None,
        }
    }

    /// The unit the row counts: held by the row, or on its way to its release.
    pub open spec fn unit(self) -> Option<ReferenceUnits> {
        match self {
            Self::Record(unit) | Self::Departing(unit, _) => Some(unit),
            Self::Direct(_) => None,
        }
    }

    pub open spec fn departing(self) -> bool { self is Departing }
}

pub ghost enum ChargeRole {
    Idle,
    Record(MetadataKey, nat),
    Direct(MemberKey),
}

pub closed spec fn record_role(record: ReferenceUnits) -> ChargeRole {
    ChargeRole::Record(record.publication.value().binding.key, record.birth)
}

/// Both units are of one publication and birth, so they count in one record.
pub(in crate::pool::banked_lifo) open spec fn same_record_units(first: ReferenceUnits, second: ReferenceUnits) -> bool {
    first.publication.instance_id() == second.publication.instance_id()
        && first.publication.value() == second.publication.value() && first.birth == second.birth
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

    /// The handle's value, given the unit that left the row and is not released yet.
    pub open spec fn mode(self, departing: Option<ReferenceUnits>) -> MemberMode {
        if self.record.is_some() {
            MemberMode::Record(self.record.unwrap())
        } else if departing.is_some() {
            MemberMode::Departing(departing.unwrap(), self.charge)
        } else {
            MemberMode::Direct(self.charge)
        }
    }

    pub closed spec fn supports_record(self, key: MetadataKey, birth: nat) -> bool {
        self.record.is_some() && positive_units(self.record.unwrap(), key, birth)
    }
}

/// One physical publication. The backing ledger mirrors its reference count
/// while live, and remembers the final release until bitmap retirement.
pub ghost struct RecordAccount {
    pub occupation: OccupationId,
    pub publication: (InstanceId, nat),
    pub initial: nat,
    pub count: nat,
    pub raw: Set<nat>,
    pub escrowed: bool,
}

impl RecordAccount {
    pub open spec fn of(id: InstanceId, state: super::refs_model::RefState) -> Self {
        Self {
            occupation: state.publication.unwrap().binding.occupation,
            publication: (id, state.region.first),
            initial: state.birth_count, count: state.count, raw: state.raw.dom(), escrowed: state.escrowed,
        }
    }

    pub open spec fn same_birth(self, next: Self) -> bool {
        &&& self.occupation == next.occupation
        &&& self.publication == next.publication
        &&& self.initial == next.initial
    }
}

/// The same decrement can retire a root and complete one admission.
/// Only ordinary references can pay either portion. A released raw pin
/// lowers the count and the raw balance together.
pub ghost struct CountDebit {
    pub publication: (InstanceId, nat),
    pub principal: nat,
    pub member: Option<(MemberKey, nat)>,
}

impl CountDebit {
    pub open spec fn structural(publication: (InstanceId, nat), principal: nat) -> Self {
        Self { publication, principal, member: None }
    }

    pub(in crate::pool::banked_lifo) open spec fn predecessor(units: ReferenceUnits) -> Self {
        Self::structural((units.publication.instance_id(), units.birth), units.token.multiset().len())
    }

    pub closed spec fn member_only(key: MemberKey, unit: ReferenceUnits) -> Self {
        Self {
            publication: (unit.publication.instance_id(), unit.birth),
            principal: 0,
            member: Some((key, unit.token.multiset().len())),
        }
    }

    pub(in crate::pool::banked_lifo) proof fn expose_member(key: MemberKey, unit: ReferenceUnits)
        ensures
            Self::member_only(key, unit).publication == (unit.publication.instance_id(), unit.birth),
            Self::member_only(key, unit).member == Some((key, unit.token.multiset().len())),
            Self::member_only(key, unit).principal == 0,
    {}

    pub open spec fn unchanged(row: RecordAccount) -> Self {
        Self { publication: row.publication, principal: 0, member: None }
    }

    pub(in crate::pool::banked_lifo) open spec fn for_release(publication: (InstanceId, nat), amount: u64, actor: Option<nat>, member: Option<&UnitRow>) -> Self {
        let raw = if actor.is_some() { 1nat } else { 0nat };
        let counted = if member.is_some() { member.unwrap().unit().unwrap().token.multiset().len() } else { 0nat };
        Self {
            publication,
            principal: (amount - raw - counted) as nat,
            member: if member.is_some() { Some((member.unwrap().key(), counted)) } else { None },
        }
    }

    pub open spec fn amount(self) -> nat {
        self.principal + if self.member.is_some() { self.member.unwrap().1 } else { 0nat }
    }

    pub open spec fn reflected(self, before: RecordAccount, after: RecordAccount) -> bool {
        &&& before.same_birth(after)
        &&& self.publication == before.publication
        &&& after.count + self.amount() + before.allowance() == before.count + after.allowance()
    }
}

impl RecordAccount {
    pub open spec fn allowance(self) -> nat {
        self.initial + self.raw.len() + if self.escrowed { 1nat } else { 0nat }
    }
}

/// Each pop holds one unit. The single drain closes the remaining row.
/// Keeping the greatest drain and structural debits suffices to bound
/// the amount that could have been paid.
pub ghost struct PaidUnits {
    pub popped: Set<MemberKey>,
    pub drained: nat,
    pub principal: nat,
}

impl PaidUnits {
    pub open spec fn empty() -> Self {
        Self { popped: Set::empty(), drained: 0, principal: 0 }
    }

    pub open spec fn amount(self) -> nat {
        self.popped.len() + self.drained + self.principal
    }

    pub open spec fn covers(self, debit: CountDebit) -> bool {
        &&& self.principal >= debit.principal
        &&& debit.member.is_some() ==> {
            let (key, amount) = debit.member.unwrap();
            if key.member == MemberId::Drain { self.drained >= amount }
            else { amount > 0 ==> self.popped.contains(key) }
        }
    }

    pub open spec fn pay(self, debit: CountDebit) -> Self {
        let paying = if debit.member.is_some() {
            let (key, amount) = debit.member.unwrap();
            if key.member == MemberId::Drain {
                Self { drained: if self.drained < amount { amount } else { self.drained }, ..self }
            } else if amount > 0 {
                Self { popped: self.popped.insert(key), ..self }
            } else { self }
        } else { self };
        Self { principal: if self.principal < debit.principal { debit.principal } else { self.principal }, ..paying }
    }

    proof fn bound(self, debit: CountDebit)
        ensures
            self.pay(debit).amount() <= self.amount() + debit.amount(),
            self.pay(debit).covers(debit),
            forall|old_debit: CountDebit| #[trigger] self.covers(old_debit) ==> self.pay(debit).covers(old_debit),
    {
        if debit.member.is_some() {
            let key = debit.member.unwrap().0;
            assert(self.popped.insert(key).len() <= self.popped.len() + 1);
        }
    }
}

impl AccountBook {
    pub open spec fn covered(self, debit: CountDebit) -> bool {
        self.paid.dom().contains(debit.publication) && self.paid[debit.publication].covers(debit)
    }
}

/// Units issued by one installed head. The physical publication starts
/// with one ordinary reference per available slot and one for the root.
/// A pop reserves one, a drain takes the rest. Replacing the head with
/// a push additionally converts the winning raw pin into an ordinary unit.
pub ghost struct RootAllocation {
    pub publication: (InstanceId, nat),
    pub occupation: OccupationId,
    pub initial: nat,
    pub available: nat,
    pub pops: Set<MemberKey>,
    pub drain: Option<(MemberKey, nat)>,
}

impl RootAllocation {
    pub open spec fn drained(self) -> nat {
        if self.drain.is_some() { self.drain.unwrap().1 } else { 0nat }
    }

    pub open spec fn valid(self) -> bool {
        &&& self.available + self.pops.len() + self.drained() + 1 == self.initial
        &&& forall|key: MemberKey| #[trigger] self.pops.contains(key) ==> key.member != MemberId::Drain
        &&& self.drain.is_some() ==> self.available == 0 && self.drain.unwrap().0.member == MemberId::Drain
            && self.drain.unwrap().1 > 0
    }

    pub open spec fn principal(self, extended: bool) -> nat {
        self.available + if extended { 2nat } else { 1nat }
    }

    pub open spec fn start(row: RecordAccount, available: nat) -> Self {
        Self {
            publication: row.publication, occupation: row.occupation, initial: row.initial,
            available, pops: Set::empty(), drain: None,
        }
    }

    pub open spec fn after_admission(self, key: MemberKey) -> Self {
        if key.member == MemberId::Drain {
            Self { available: 0, drain: Some((key, self.available)), ..self }
        } else {
            Self { available: (self.available - 1) as nat, pops: self.pops.insert(key), ..self }
        }
    }

    pub open spec fn recipients(self) -> Set<MemberKey> {
        if self.drain.is_some() { self.pops.insert(self.drain.unwrap().0) } else { self.pops }
    }

    pub open spec fn owed(self, key: MemberKey) -> CountDebit {
        let amount = if key.member == MemberId::Drain { self.drained() } else { 1nat };
        CountDebit { publication: self.publication, principal: 0, member: Some((key, amount)) }
    }

    pub proof fn installed(row: RecordAccount, available: nat)
        requires row.initial == available + 1,
        ensures Self::start(row, available).valid(), Self::start(row, available).recipients().is_empty(),
    {}

    pub proof fn issue(self, key: MemberKey)
        requires self.valid(), self.available > 0, !self.recipients().contains(key),
        ensures
            self.after_admission(key).valid(),
            self.after_admission(key).recipients() == self.recipients().insert(key),
            forall|member: MemberKey| #[trigger] self.recipients().contains(member)
                ==> self.after_admission(key).owed(member) == self.owed(member),
            self.after_admission(key).owed(key).member == Some((key,
                if key.member == MemberId::Drain { self.available } else { 1nat })),
    {
        assert(self.drain.is_none());
        assert(self.pops.insert(key).len() == self.pops.len() + 1);
    }

    /// Once the principal and every original assignment are paid, a
    /// positive count can only come from raw pins. The same bound holds
    /// for the last positive count frozen until the bitmap return.
    pub proof fn retained_by_raw(self, row: RecordAccount, paid: PaidUnits, extended: bool)
        requires
            self.valid(), row.publication == self.publication, row.occupation == self.occupation,
            row.initial == self.initial, row.escrowed ==> extended,
            row.count > 0, row.count + paid.amount() <= row.allowance(),
            paid.principal >= self.principal(extended),
            forall|key: MemberKey| #[trigger] self.recipients().contains(key) ==> paid.covers(self.owed(key)),
        ensures !row.raw.is_empty(),
    {
        assert(self.pops.subset_of(paid.popped)) by {
            assert forall|key: MemberKey| self.pops.contains(key) implies #[trigger] paid.popped.contains(key) by {
                assert(self.recipients().contains(key));
                assert(paid.covers(self.owed(key)));
            }
        }
        super::lemma_len_subset(self.pops, paid.popped);
        if self.drain.is_some() {
            let key = self.drain.unwrap().0;
            assert(self.recipients().contains(key));
            assert(paid.covers(self.owed(key)));
        }
        assert(paid.drained >= self.drained());
        assert(row.raw.len() > 0);
    }
}
/// One installation, including all the counted admissions from this root.
/// The serial is specific to this installation. The account itself follows
/// the physical count and is keyed by its allocation serial.
pub ghost struct RootPlan {
    pub owes: bool,
    pub account: nat,
    pub head: nat,
    pub allocation: RootAllocation,
}

impl RootPlan {
    /// If all original recipients have left the ledger and this occupation
    /// is still present, each departure must have paid its exact share.
    pub(in crate::pool::banked_lifo) proof fn retained(
        self, row: RecordAccount, paid: PaidUnits, extended: bool,
        ledger: BackingLedger, revision: Revision,
    )
        requires
            self.covers(row), self.enrolled(ledger.assigned),
            revision.has_occupation(row.occupation),
            row.escrowed ==> extended,
            row.count > 0, row.count + paid.amount() <= row.allowance(),
            paid.principal >= self.allocation.principal(extended),
            forall|key: MemberKey| #[trigger] ledger.assigned.dom().contains(key) ==> {
                let original = ledger.assigned[key];
                original.occupation() == row.occupation && (original.publication.instance_id(), original.birth) == row.publication ==> {
                    if ledger.unit_of(key).is_some() {
                        &&& ledger.counted_units().dom().contains(key)
                        &&& same_member_units(original, ledger.counted_units()[key])
                    } else {
                        paid.covers(CountDebit::member_only(key, original))
                    }
                }
            },
        ensures
            !row.raw.is_empty() || exists|key: MemberKey| #[trigger] ledger.counted_units().dom().contains(key)
                && ledger.counted_units()[key].occupation() == row.occupation,
    {
        if !(exists|key: MemberKey| #[trigger] ledger.counted_units().dom().contains(key)
                && ledger.counted_units()[key].occupation() == row.occupation) {
            assert forall|key: MemberKey| #[trigger] self.allocation.recipients().contains(key) implies
                paid.covers(self.allocation.owed(key)) by {
                let original = ledger.assigned[key];
                assert(self.assigns(key, original));
                CountDebit::expose_member(key, original);
                assert(original.occupation() == row.occupation);
                assert((original.publication.instance_id(), original.birth) == row.publication);
                if ledger.unit_of(key).is_some() {
                    let live = ledger.counted_units()[key];
                    assert(same_member_units(original, live));
                    original.project_occupation();
                    live.project_occupation();
                }
            }
            self.allocation.retained_by_raw(row, paid, extended);
        }
    }

    pub open spec fn starts(account: nat, row: RecordAccount, head: nat, available: nat, owes: bool) -> Self {
        Self { account, head, owes, allocation: RootAllocation::start(row, available) }
    }

    pub open spec fn covers(self, row: RecordAccount) -> bool {
        &&& self.allocation.valid()
        &&& self.allocation.publication == row.publication
        &&& self.allocation.occupation == row.occupation
        &&& self.allocation.initial == row.initial
    }

    pub open spec fn assigns(self, key: MemberKey, unit: ReferenceUnits) -> bool {
        &&& unit.occupation() == self.allocation.occupation
        &&& CountDebit::member_only(key, unit) == self.allocation.owed(key)
    }

    pub open spec fn enrolled(self, original: Map<MemberKey, ReferenceUnits>) -> bool {
        forall|key: MemberKey| #[trigger] self.allocation.recipients().contains(key)
            ==> original.dom().contains(key) && self.assigns(key, original[key])
    }

    pub(in crate::pool::banked_lifo) proof fn same_occupation(
        self, key: MemberKey, original: ReferenceUnits, live: ReferenceUnits,
    )
        requires self.assigns(key, original), same_member_units(original, live),
        ensures live.occupation() == self.allocation.occupation,
    {
        original.project_occupation();
        live.project_occupation();
    }

    pub open spec fn grant_member(self, key: MemberKey) -> Self {
        Self { allocation: self.allocation.after_admission(key), ..self }
    }

    pub proof fn issued(self, key: MemberKey, original: Map<MemberKey, ReferenceUnits>)
        requires
            self.allocation.valid(), self.allocation.available > 0,
            self.enrolled(original.remove(key)), original.dom().contains(key),
            self.grant_member(key).assigns(key, original[key]),
        ensures self.grant_member(key).allocation.valid(), self.grant_member(key).enrolled(original),
    {
        assert(!self.allocation.recipients().contains(key));
        self.allocation.issue(key);
        assert forall|id: MemberKey| #[trigger] self.grant_member(key).allocation.recipients().contains(id) implies
            original.dom().contains(id) && self.grant_member(key).assigns(id, original[id]) by {
            if id != key {
                assert(self.allocation.recipients().contains(id));
                assert(self.allocation.owed(id) == self.grant_member(key).allocation.owed(id));
            }
        }
    }
}

/// A positive head pledges its parked actors. A head closed by admission
/// keeps the matching custodian until a successful clear.
pub type HeadPledge = (HeadActors, Option<slot_actors::custodians>);

pub ghost struct SelectedRoot {
    pub serial: nat,
    pub plan: RootPlan,
    pub pledge: HeadPledge,
}

impl SelectedRoot {
    pub open spec fn bound(self, catalog: InstanceId, head: nat) -> bool {
        let (actors, closer) = self.pledge;
        &&& self.plan.head == head
        &&& self.plan.allocation.available == actors.dom().len()
        &&& closer.is_some() == actors.dom().is_empty()
        &&& closer.is_some() ==> {
            let right = closer.unwrap();
            let role = right.value();
            &&& right.instance_id() == catalog && right.key() == head
            &&& role.head == head && role.publication == self.plan.allocation.publication
            &&& role.index == self.plan.allocation.occupation.index
            &&& self.plan.allocation.recipients().contains(role.member)
        }
        &&& forall|id: nat| #[trigger] actors.dom().contains(id) ==> {
            let actor = actors[id].0;
            actor.instance_id() == catalog && actor.key() == id
                && actor.value() == ActorPhase::Available(head)
        }
    }
}

impl RootPlan {
    pub open spec fn charged(self, position: FirstPosition) -> bool {
        &&& position.occupation == self.allocation.occupation
        &&& position.kind == FirstPositionKind::Retiring(
            self.allocation.available + 1, self.allocation.publication)
    }

    pub open spec fn released(self, receipt: RootRetirement) -> bool {
        &&& receipt.publication() == self.allocation.publication
        &&& receipt.occupation() == self.allocation.occupation
        &&& receipt.principal() == CountDebit::structural(
            self.allocation.publication, self.allocation.available + 1)
    }

    pub open spec fn recorded(self, receipts: Map<nat, (RootRetirement, ref_model::escrow_rights)>) -> bool {
        exists|serial: nat| #[trigger] receipts.dom().contains(serial)
            && self.released(receipts[serial].0)
    }

    pub open spec fn withdrawn(self, id: nat, receipts: Map<nat, (RootRetirement, ref_model::escrow_rights)>, positions: Map<nat, FirstPosition>) -> bool {
        (positions.dom().contains(id) && self.charged(positions[id]))
            || self.recorded(receipts)
    }
}

/// Debt for an actual replacement with a counted predecessor. The extra
/// unit was converted from the extending operation's acquired pin.
pub ghost struct Replacement {
    pub plan: RootPlan,
    pub successor: nat,
    pub commit: DebtCommitted,
}

impl Replacement {
    pub open spec fn bills(self, following: RootPlan) -> bool {
        let old = self.plan.allocation;
        let origin = self.commit.value();
        &&& self.plan.head == following.head
        &&& following.owes
        &&& self.commit.key() == following.allocation.publication
        &&& origin.units.is_some()
        &&& origin.install.available == old.available
        &&& origin.install.previous_origin.is_some()
        &&& origin.install.previous_origin.unwrap().0 == old.publication
        &&& origin.install.previous_origin.unwrap().1.binding.occupation == old.occupation
        &&& origin.amount == old.available + 2
    }
}

impl AccountBook {
    pub open spec fn retirements_at(self, revision: Revision) -> bool {
        forall|key: nat| #[trigger] self.retired_roots.dom().contains(key) ==> {
            let receipt = self.retired_roots[key].0;
            revision.has_occupation(receipt.occupation()) ==>
                self.covered(receipt.principal()) && !self.conversions.dom().contains(receipt.publication())
        }
    }

    pub open spec fn confirmed(self, plan: RootPlan) -> bool {
        plan.owes ==> self.winners.dom().contains(plan.allocation.publication)
    }
}

pub ghost struct AccountBook {
    pub replacements: Map<nat, Replacement>,
    pub winners: Map<(InstanceId, nat), DebtAcknowledgment>,
    pub departures: Map<nat, (RootPlan, nat)>,
    pub next_plan: nat,
    pub plans: Map<nat, RootPlan>,
    pub paid: Map<(InstanceId, nat), PaidUnits>,
    pub moving: Map<nat, RootPlan>,
    pub selected: Map<nat, SelectedRoot>,
    pub next_account: nat,
    pub serials: Map<(InstanceId, nat), nat>,
    pub originals: Map<(InstanceId, nat), ref_model::account_births>,
    pub conversions: Map<(InstanceId, nat), (ref_model::Instance, ref_model::converted)>,
    pub next_retirement: nat,
    pub retired_roots: Map<nat, (RootRetirement, ref_model::escrow_rights)>,
    pub accounts: Map<nat, RecordAccount>,
}

impl AccountBook {
    pub open spec fn selected_at(self, id: nat) -> bool {
        let plan = self.plans[id];
        self.selected.dom().contains(plan.head) && self.selected[plan.head].serial == id
            && self.selected[plan.head].plan == plan
    }

    pub open spec fn accounted_for(self, id: nat) -> bool {
        self.moving.dom().contains(id) || self.selected_at(id)
            || self.departures.dom().contains(id) || self.replacements.dom().contains(id)
    }

    pub open spec fn identifies(self, identity: AccountIdentity) -> bool {
        let plan = self.plans[identity.key()];
        &&& self.plans.dom().contains(identity.key())
        &&& plan.account == identity.value().2
        &&& plan.allocation.occupation == identity.value().0
        &&& plan.allocation.publication == identity.value().1
    }

    pub open spec fn traces(self, id: nat, ledger: BackingLedger) -> bool {
        let plan = self.plans[id];
        let row = self.accounts[plan.account];
        &&& self.accounted_for(id)
        &&& self.accounts.dom().contains(plan.account)
        &&& row.escrowed ==> self.conversions.dom().contains(row.publication)
        &&& plan.covers(row) && plan.enrolled(ledger.assigned)
        &&& self.paid.dom().contains(row.publication)
        &&& row.count > 0 && row.count + self.paid[row.publication].amount() <= row.allowance()
        &&& if self.departures.dom().contains(id) {
            let (retired, actor) = self.departures[id];
            &&& retired == plan
            &&& self.confirmed(plan)
            &&& plan.withdrawn(actor, self.retired_roots, ledger.first_positions)
        } else if self.replacements.dom().contains(id) {
            let swap = self.replacements[id];
            &&& swap.plan == plan && self.confirmed(plan)
            &&& self.plans.dom().contains(swap.successor)
            &&& swap.bills(self.plans[swap.successor])
        } else {
            self.moving.dom().contains(id) || self.selected_at(id)
        }
    }
}

pub ghost struct BackingLedger {
    /// A change of custody preserves the original publication and quantity.
    pub assigned: Map<MemberKey, ReferenceUnits>,
    pub retired: Map<MemberKey, MemberReceipt>,
    pub rights: Map<ChargeKey, epoch_refs::release_rights>,
    pub roles: Map<ChargeKey, ChargeRole>,
    pub members: Map<MemberKey, MemberSupport>,
    /// Units that left their member's row and are not released yet.
    pub departing: Map<MemberKey, ReferenceUnits>,
    pub issues: Map<MemberKey, MemberIssue>,
    pub roots: Map<RootKey, ReferenceUnits>,
    pub editing: Option<MemberKey>,
    /// The member installed by the comparison in flight whose actors are not granted yet.
    pub entering: Option<MemberKey>,
    pub rejected: Map<RejectedKey, RejectedRecord>,
    pub rejected_origins: Map<RejectedKey, RejectedBirth>,
    pub rejected_edits: Map<(RejectedKey, nat), CoverageUpdate>,
    pub retiring_raw: Map<RejectedKey, RawActorRight>,
    pub retired_rejections: Map<RejectedKey, (bitmap_inventory::samples, nat)>,
    pub first_positions: Map<nat, FirstPosition>,
    /// Completed members whose units are still live, kept as ghost rows until settled.
    pub released: Map<MemberKey, MemberSupport>,
    /// The spent proof joined to each completed key, kept for good.
    pub spent: Map<MemberKey, (MemberSpent, PendingModel)>,
}

impl BackingLedger {
    /// The unit the key's row counts: a live member's, a departing one, or a completed member's.
    pub open spec fn unit_of(self, key: MemberKey) -> Option<ReferenceUnits> {
        if self.departing.dom().contains(key) {
            Some(self.departing[key])
        } else if self.members.dom().contains(key) {
            self.members[key].record
        } else if self.released.dom().contains(key) {
            self.released[key].record
        } else {
            None
        }
    }

    /// Every unit a row counts, live, departing or completed.
    pub open spec fn counted_units(self) -> Map<MemberKey, ReferenceUnits> {
        let rows = self.released.dom().union(self.members.dom()).union(self.departing.dom());
        Map::new(rows.filter(|key: MemberKey| self.unit_of(key).is_some()), |key: MemberKey| self.unit_of(key).unwrap())
    }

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

pub type AccountRight = backings::accounts;
pub type DebitToken = backings::debits;
pub type AccountIdentity = backings::identities;
pub type FrontAllocation = backings::fronts;
pub type MemberTicket = backings::members;
pub type MemberHandle = backings::handles;
pub type ChargeTicket = backings::charges;
pub type RootHold = backings::roots;
pub type ReleaseRight = backings::releases;
pub type SettledBacking = backings::settled;

/// The ledger row whose unit one release gives back.
pub tracked struct UnitRow {
    pub tracked release: Option<ReleaseRight>,
    pub tracked departing: Option<MemberHandle>,
}

impl UnitRow {
    pub open spec fn well_formed(self) -> bool {
        &&& self.release.is_some() != self.departing.is_some()
        &&& self.departing.is_some() ==> self.departing.unwrap().value().departing()
    }

    pub open spec fn key(self) -> MemberKey {
        if self.release.is_some() { self.release.unwrap().key() } else { self.departing.unwrap().key() }
    }

    pub(in crate::pool::banked_lifo) open spec fn included_in(self, held: ReferenceUnits) -> bool {
        &&& self.well_formed() && self.unit().is_some()
        &&& same_record_units(self.unit().unwrap(), held)
        &&& self.unit().unwrap().token.multiset().subset_of(held.token.multiset())
    }

    pub open spec fn registry(self) -> InstanceId {
        if self.release.is_some() { self.release.unwrap().instance_id() } else { self.departing.unwrap().instance_id() }
    }

    pub open spec fn unit(self) -> Option<ReferenceUnits> {
        if self.release.is_some() { self.release.unwrap().value() } else { self.departing.unwrap().value().unit() }
    }

    pub(in crate::pool::banked_lifo) proof fn completed(tracked right: Option<ReleaseRight>) -> (tracked row: Option<Self>)
        ensures
            row.is_some() == right.is_some(),
            right.is_some() ==> row == Some(Self { release: right, departing: None }),
    {
        if right.is_some() { Some(Self { release: right, departing: None }) } else { None }
    }
}

pub type MemberReceipt = (MemberDecrement, Option<bitmap_inventory::samples>);

pub open spec fn accounts_for(
    receipt: MemberReceipt, key: MemberKey, units: ReferenceUnits, departing: bool,
) -> bool {
    &&& receipt.0.covers(key, units, departing)
    &&& receipt.0.decrement().zero.is_some() == receipt.1.is_some()
    &&& receipt.1.is_some() ==> units.occupation().returned_by(receipt.1.unwrap())
}

/// The row after its unit is accounted for.
pub tracked struct SettledRow {
    pub tracked settled: Option<SettledBacking>,
    pub tracked direct: Option<MemberHandle>,
}

impl SettledRow {
    pub open spec fn settles(self, row: UnitRow) -> bool {
        &&& row.well_formed()
        &&& self.settled.is_some() == row.release.is_some()
        &&& self.direct.is_some() == row.departing.is_some()
        &&& self.settled.is_some() ==> {
            let right = row.release.unwrap();
            let settled = self.settled.unwrap();
            settled.instance_id() == right.instance_id() && settled.element() == right.key()
        }
        &&& self.direct.is_some() ==> {
            let before = row.departing.unwrap();
            let after = self.direct.unwrap();
            &&& after.instance_id() == before.instance_id() && after.key() == before.key()
            &&& before.value() matches MemberMode::Departing(_, charge) && after.value() == MemberMode::Direct(charge)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn into_completed(tracked row: Option<Self>, right: Option<ReleaseRight>)
        -> (tracked settled: Option<SettledBacking>)
        requires
            row.is_some() == right.is_some(),
            right.is_some() ==> row.unwrap().settles(UnitRow { release: right, departing: None }),
        ensures
            settled.is_some() == right.is_some(),
            right.is_some() ==> settled.unwrap().instance_id() == right.unwrap().instance_id()
                && settled.unwrap().element() == right.unwrap().key(),
    {
        if row.is_some() {
            row.tracked_unwrap().settled
        } else { None }
    }
}
/// A completed member's units and permit, and the right to settle its row once its spent proof is joined.
pub type ReleasedBacking = (Option<ReferenceUnits>, Option<ChargeTicket>, ReleaseRight);
/// A completed member before its issue is spent: it cannot settle anything.
pub tracked struct CompletedBacking {
    pub tracked units: Option<ReferenceUnits>,
    pub tracked permit: Option<ChargeTicket>,
    pub tracked right: ReleaseRight,
}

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
    &&& released.2.instance_id() == handle.instance_id() && released.2.key() == handle.key()
    &&& released.2.value() == released.0
    &&& released.0 == handle.value().record()
    &&& match handle.value() {
        MemberMode::Record(_) => released.1.is_none(),
        MemberMode::Departing(..) => false,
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

pub type BackingState = (backings::Instance, (backings::state, ((SlotActorCatalog, EnrolledActors), (RawLaneCensus, (backings::census, Map<Ghost<OccupationId>, bitmap_inventory::samples>)))));
pub type BackingKey = (InstanceId, InstanceId, InstanceId);

pub struct BackingPred;

pub type DebtStart = (backings::Instance, backings::debt_start);
pub type DebtLink = backings::debt_link;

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
        tracked enrolled: EnrolledActors,
    ) -> (tracked created: (BackingInvariant, DebtStart))
        requires raw.instance_id() == catalog.id(), raw.value().is_empty(),
            enrolled.instance_id() == catalog.id(), enrolled.value().is_empty(),
        ensures created.0.constant().0 == budget, created.0.constant().2 == catalog.id(), created.0.namespace() == namespace,
            created.1.0.id() == created.0.constant().1, created.1.1.instance_id() == created.1.0.id(),
    {
        let tracked (Tracked(instance), Tracked(ledger), Tracked(census), Tracked(start), _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) =
            backings::Instance::new(budget, catalog.id(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(),
                Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(),
                Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty());
        let ghost id = instance.id();
        let tracked right = (instance.clone(), start.tracked_unwrap());
        let tracked state = (instance, (ledger, ((catalog, enrolled), (raw, (census, Map::tracked_empty())))));
        Self::seal_rejected_census(state);
        Self::restore_raw(state);
        (ObjectiveInvariant::new((budget, id, catalog.id()), state, namespace), right)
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
            #[sharding(variable)]
            pub census: AccountBook,
            #[sharding(storage_map)]
            pub replacements: Map<nat, DebtCommitted>,
            #[sharding(storage_map)]
            pub winners: Map<(InstanceId, nat), DebtAcknowledgment>,
            #[sharding(option)]
            pub debt_start: Option<()>,
            #[sharding(persistent_option)]
            pub debt_link: Option<InstanceId>,
            #[sharding(map)]
            pub accounts: Map<nat, RecordAccount>,
            #[sharding(map)]
            pub keepers: Map<nat, SelectedRoot>,
            #[sharding(storage_map)]
            pub rosters: Map<nat, HeadPledge>,
            #[sharding(storage_map)]
            pub births: Map<(InstanceId, nat), ref_model::account_births>,
            #[sharding(storage_map)]
            pub conversions: Map<(InstanceId, nat), (ref_model::Instance, ref_model::converted)>,
            #[sharding(persistent_map)]
            pub identities: Map<nat, (OccupationId, (InstanceId, nat), nat)>,
            #[sharding(map)]
            pub fronts: Map<nat, RootPlan>,
            #[sharding(persistent_set)]
            pub debits: Set<CountDebit>,
            #[sharding(map)]
            pub charges: Map<ChargeKey, ChargeRole>,
            #[sharding(set)]
            pub members: Set<MemberKey>,
            #[sharding(map)]
            pub handles: Map<MemberKey, MemberMode>,
            #[sharding(map)]
            pub releases: Map<MemberKey, Option<ReferenceUnits>>,
            #[sharding(persistent_set)]
            pub settled: Set<MemberKey>,
            #[sharding(set)]
            pub roots: Set<RootKey>,
            #[sharding(storage_map)]
            pub stored_spent: Map<MemberKey, (MemberSpent, PendingModel)>,
            #[sharding(storage_map)]
            pub stored_charges: Map<ChargeKey, epoch_refs::release_rights>,
            #[sharding(storage_map)]
            pub stored_members: Map<MemberKey, MemberSupport>,
            #[sharding(storage_map)]
            pub stored_issues: Map<MemberKey, MemberIssue>,
            #[sharding(storage_map)]
            pub stored_roots: Map<RootKey, ReferenceUnits>,
            #[sharding(storage_map)]
            pub receipts: Map<MemberKey, MemberReceipt>,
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
            #[sharding(map)]
            pub first_tickets: Map<nat, FirstPosition>,
            #[sharding(storage_map)]
            pub first_actors: Map<nat, SlotActor>,
            #[sharding(storage_map)]
            pub retired_roots: Map<nat, (RootRetirement, ref_model::escrow_rights)>,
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
        pub fn departing_rows(&self) -> bool {
            forall|key: MemberKey| #[trigger] self.state.departing.dom().contains(key) ==> {
                &&& key.member != MemberId::Drain
                &&& self.state.members.dom().contains(key) && self.state.members[key].record.is_none()
                &&& self.state.editing != Some(key)
            }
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
                &&& self.state.editing != Some(key) ==> self.handles[key] == support.mode(self.state.departing.get(key))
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
                init debt_start = Some(());
                init debt_link = None;
                init catalog = catalog;
                init accounts = Map::empty();
                init keepers = Map::empty();
                init rosters = Map::empty();
                init births = Map::empty();
                init conversions = Map::empty();
                init identities = Map::empty();
                init fronts = Map::empty();
                init debits = Set::empty();
                init replacements = Map::empty();
                init winners = Map::empty();
                init census = AccountBook { replacements: Map::empty(), winners: Map::empty(), departures: Map::empty(), next_plan: 0, moving: Map::empty(), selected: Map::empty(), plans: Map::empty(), next_account: 0, next_retirement: 0, retired_roots: Map::empty(), conversions: Map::empty(), paid: Map::empty(), serials: Map::empty(), originals: Map::empty(), accounts: Map::empty() };
                init state = BackingLedger { assigned: Map::empty(), retired: Map::empty(), rights: Map::empty(), roles: Map::empty(), members: Map::empty(), departing: Map::empty(), issues: Map::empty(), roots: Map::empty(), editing: None, entering: None, rejected: Map::empty(),
                    rejected_origins: Map::empty(), rejected_edits: Map::empty(), retiring_raw: Map::empty(),
                    retired_rejections: Map::empty(), first_positions: Map::empty(),
                    released: Map::empty(), spent: Map::empty() };
                init charges = Map::empty();
                init members = Set::empty();
                init handles = Map::empty();
                init roots = Set::empty();
                init releases = Map::empty();
                init settled = Set::empty();
                init stored_spent = Map::empty();
                init stored_charges = Map::empty();
                init stored_members = Map::empty();
                init stored_issues = Map::empty();
                init stored_roots = Map::empty();
                init receipts = Map::empty();
                init rejected_rows = Map::empty();
                init rejected_handoffs = Map::empty();
                init rejected_births = Map::empty();
                init rejected_updates = Map::empty();
                init rejected_returns = Map::empty();
                init rejected_raw_rights = Map::empty();
                init rejected_retirements = Map::empty();
                init first_tickets = Map::empty();
                init first_actors = Map::empty();
                init retired_roots = Map::empty();
            }
        }

        #[invariant]
        pub fn one_registry(&self) -> bool {
            self.debt_start.is_some() == self.debt_link.is_none()
        }

        transition! {
            register_debt(registry: InstanceId) {
                remove debt_start -= Some(());
                add debt_link (union)= Some(registry);
            }
        }

        #[inductive(register_debt)]
        fn register_debt_inductive(pre: Self, post: Self, registry: InstanceId) {}

        property! {
            same_registry(a: InstanceId, b: InstanceId) {
                have debt_link >= Some(a);
                have debt_link >= Some(b);
                assert(a == b);
            }
        }

        #[invariant]
        pub fn counted_records(&self) -> bool {
            &&& self.accounts == self.census.accounts
            &&& forall|serial: nat| #[trigger] self.accounts.dom().contains(serial) ==>
                serial < self.census.next_account
        }

        #[invariant]
        pub fn selected_allocations(&self) -> bool {
            &&& forall|serial: nat| #[trigger] self.fronts.dom().contains(serial)
                ==> self.census.plans.get(serial) == Some(self.fronts[serial])
            &&& forall|key: MemberKey| #[trigger] self.state.members.dom().contains(key)
                && self.state.members[key].record.is_some() ==> self.state.assigned.dom().contains(key)
            &&& self.state.entering.is_some() ==> {
                let key = self.state.entering.unwrap();
                forall|serial: nat| #[trigger] self.census.plans.dom().contains(serial)
                    ==> !self.census.plans[serial].allocation.recipients().contains(key)
            }
        }

        /// The grant consumes one place for a pop and every remaining
        /// place for a drain, using the actual row issued by the comparison.
        transition! {
            enroll_root(key: MemberKey, unit: ReferenceUnits, serial: nat, plan: RootPlan) {
                require(pre.state.entering == Some(key));
                require(plan.allocation.available > 0);
                require(plan.grant_member(key).assigns(key, unit));
                have handles >= [key => MemberMode::Record(unit)];
                remove fronts -= [serial => plan];
                add fronts += [serial => plan.grant_member(key)];
                update census = AccountBook {
                    plans: pre.census.plans.insert(serial, plan.grant_member(key)),
                    moving: pre.census.moving.insert(serial, plan.grant_member(key)), ..pre.census
                };
                update state = BackingLedger { entering: None, ..pre.state };
            }
        }

        #[inductive(enroll_root)]
        fn enroll_root_inductive(
            pre: Self, post: Self, key: MemberKey, unit: ReferenceUnits, serial: nat, plan: RootPlan,
        ) {
            assert(pre.census.plans.dom().contains(serial));
            assert(pre.census.plans[serial] == plan);
            assert(pre.state.members.dom().contains(key));
            assert(pre.state.members[key].record == Some(unit));
            assert(pre.state.assigned.dom().contains(key));
            assert(pre.state.unit_of(key) == Some(unit));
            let original = pre.state.assigned[key];
            assert(same_member_units(original, unit));
            unit.project_occupation();
            original.project_occupation();
            assert(plan.grant_member(key).assigns(key, original));
            assert(plan.enrolled(pre.state.assigned.remove(key))) by {
                assert(!plan.allocation.recipients().contains(key));
                assert forall|id: MemberKey| #[trigger] plan.allocation.recipients().contains(id)
                    implies pre.state.assigned.remove(key).dom().contains(id)
                        && plan.assigns(id, pre.state.assigned.remove(key)[id]) by {
                    assert(id != key);
                    assert(pre.state.assigned.dom().contains(id));
                }
            }
            plan.issued(key, pre.state.assigned);
            assert(pre.census.plans.dom() =~= post.census.plans.dom());
            assert(pre.fronts.dom() =~= post.fronts.dom());
            assert(post.census.moving =~= post.fronts);
        }

        #[invariant]
        pub fn record_identities(&self) -> bool {
            &&& self.identities.dom() == self.census.plans.dom()
            &&& forall|serial: nat| #[trigger] self.census.plans.dom().contains(serial) ==> {
                let plan = self.census.plans[serial];
                let id = plan.account;
                let row = self.census.accounts[id];
                &&& serial < self.census.next_plan
                &&& self.census.accounts.dom().contains(id)
                &&& self.identities[serial] == (row.occupation, row.publication, id)
                &&& plan.covers(row)
                &&& plan.enrolled(self.state.assigned)
            }
        }

        transition! {
            identify_account(id: nat, row: RecordAccount, head: nat, available: nat, owes: bool) {
                have accounts >= [id => row];
                require(row.initial == available + 1);
                let serial = pre.census.next_plan;
                let plan = RootPlan::starts(id, row, head, available, owes);
                assert(!pre.census.plans.dom().contains(serial));
                assert(!pre.census.moving.dom().contains(serial));
                add identities (union)= [serial => (row.occupation, row.publication, id)];
                add fronts += [serial => plan];
                update census = AccountBook {
                    next_plan: serial + 1,
                    plans: pre.census.plans.insert(serial, plan),
                    moving: pre.census.moving.insert(serial, plan), ..pre.census
                };
            }
        }

        property! {
            account_at(serial: nat, origin: (OccupationId, (InstanceId, nat), nat)) {
                have identities >= [serial => origin];
                let plan = pre.census.plans[serial];
                let id = origin.2;
                assert(pre.census.plans.dom().contains(serial));
                assert(plan.account == id && plan.covers(pre.census.accounts[id]));
                assert(plan.allocation.occupation == origin.0 && plan.allocation.publication == origin.1);
                assert(plan.enrolled(pre.state.assigned));
                assert(pre.census.accounts.dom().contains(id));
                assert(origin == (pre.census.accounts[id].occupation, pre.census.accounts[id].publication, id));
                assert(pre.census.paid.dom().contains(origin.1));
                assert(pre.census.accounts[id].count > 0);
                assert(pre.census.accounts[id].escrowed ==> pre.census.conversions.dom().contains(origin.1));
                assert(pre.census.accounts[id].count + pre.census.paid[origin.1].amount() <= pre.census.accounts[id].allowance());
            }
        }

        #[inductive(identify_account)]
        fn identify_account_inductive(pre: Self, post: Self, id: nat, row: RecordAccount, head: nat, available: nat, owes: bool) {
            RootAllocation::installed(row, available);
            assert(post.identities.dom() =~= post.census.plans.dom());
            assert(!pre.fronts.dom().contains(pre.census.next_plan));
            assert(post.census.moving =~= post.fronts);
        }

        #[invariant]
        pub fn actual_conversions(&self) -> bool {
            &&& self.census.conversions == self.conversions
            &&& forall|key: (InstanceId, nat)| #[trigger] self.conversions.dom().contains(key) ==> {
                let (model, receipt) = self.conversions[key];
                model.id() == key.0 && receipt.instance_id() == key.0 && receipt.element() == key.1
            }
            &&& forall|id: nat| #[trigger] self.accounts.dom().contains(id)
                && self.accounts[id].escrowed ==> self.conversions.dom().contains(self.accounts[id].publication)
        }

        property! {
            hold_conversion(key: (InstanceId, nat)) {
                require(pre.census.conversions.dom().contains(key));
                let pair = pre.census.conversions[key];
                guard conversions >= [key => pair];
                assert(pair.0.id() == key.0 && pair.1.instance_id() == key.0 && pair.1.element() == key.1);
            }
        }

        transition! {
            record_conversion(key: (InstanceId, nat), pair: (ref_model::Instance, ref_model::converted)) {
                require(!pre.census.conversions.dom().contains(key));
                require(pair.0.id() == key.0 && pair.1.instance_id() == key.0 && pair.1.element() == key.1);
                deposit conversions += [key => pair];
                update census = AccountBook { conversions: pre.census.conversions.insert(key, pair), ..pre.census };
            }
        }

        #[inductive(record_conversion)]
        fn record_conversion_inductive(pre: Self, post: Self, key: (InstanceId, nat), pair: (ref_model::Instance, ref_model::converted)) {
            assert(post.census.conversions =~= post.conversions);
        }

        /// A comparison takes the previous front and grants the new one
        /// while holding the same backing invariant as any census sample.
        #[invariant]
        pub fn held_rosters(&self) -> bool {
            &&& self.census.moving == self.fronts
            &&& self.census.selected == self.keepers
            &&& self.rosters.dom() == self.keepers.dom()
            &&& forall|head: nat| #[trigger] self.keepers.dom().contains(head) ==> {
                let selected = self.keepers[head];
                &&& self.rosters[head] == selected.pledge
                &&& selected.bound(self.catalog, head)
                &&& self.census.plans.get(selected.serial) == Some(selected.plan)
                &&& !self.fronts.dom().contains(selected.serial)
            }
        }

        transition! {
            lend(head: nat, selected: SelectedRoot) {
                require(!pre.census.selected.dom().contains(head));
                require(selected.bound(pre.catalog, head));
                remove fronts -= [selected.serial => selected.plan];
                deposit rosters += [head => selected.pledge];
                add keepers += [head => selected];
                update census = AccountBook {
                    moving: pre.census.moving.remove(selected.serial),
                    selected: pre.census.selected.insert(head, selected), ..pre.census
                };
            }
        }

        #[inductive(lend)]
        fn lend_inductive(pre: Self, post: Self, head: nat, selected: SelectedRoot) {
            assert(pre.census.plans.get(selected.serial) == Some(selected.plan));
            assert(post.census.selected =~= post.keepers);
            assert(post.census.moving =~= post.fronts);
            assert(post.rosters.dom() =~= post.keepers.dom());
        }

        transition! {
            reclaim(head: nat, selected: SelectedRoot) {
                remove keepers -= [head => selected];
                withdraw rosters -= [head => selected.pledge];
                add fronts += [selected.serial => selected.plan];
                update census = AccountBook {
                    moving: pre.census.moving.insert(selected.serial, selected.plan),
                    selected: pre.census.selected.remove(head), ..pre.census
                };
            }
        }

        #[inductive(reclaim)]
        fn reclaim_inductive(pre: Self, post: Self, head: nat, selected: SelectedRoot) {
            assert(pre.keepers.dom().contains(head));
            assert(selected.bound(pre.catalog, head));
            assert(!pre.fronts.dom().contains(selected.serial));
            assert(post.census.selected =~= post.keepers);
            assert(post.census.moving =~= post.fronts);
            assert(post.rosters.dom() =~= post.keepers.dom());
            assert forall|other: nat| #[trigger] post.keepers.dom().contains(other)
                implies post.keepers[other].serial != selected.serial by {
                assert(other != head);
                assert(pre.keepers.dom().contains(other));
                if pre.keepers[other].serial == selected.serial {
                    assert(pre.census.plans.get(selected.serial) == Some(pre.keepers[other].plan));
                    assert(pre.keepers[other].plan.head == other);
                    assert(false);
                }
            }
        }

        property! {
            selected_at(head: nat, selected: SelectedRoot) {
                have keepers >= [head => selected];
                assert(pre.census.selected.get(head) == Some(selected));
                assert(selected.bound(pre.catalog, head));
            }
        }

        property! {
            inspect_roster(head: nat) {
                require(pre.census.selected.dom().contains(head));
                let selected = pre.census.selected[head];
                guard rosters >= [head => selected.pledge];
                assert(selected.bound(pre.catalog, head));
                assert(pre.census.plans.get(selected.serial) == Some(selected.plan));
            }
        }

        #[invariant]
        pub fn one_account_per_publication(&self) -> bool {
            &&& self.census.originals == self.births
            &&& self.census.serials.dom() == self.births.dom()
            &&& forall|key: (InstanceId, nat)| #[trigger] self.births.dom().contains(key) ==> {
                &&& self.births[key].instance_id() == key.0
                &&& self.births[key].element() == key.1
            }
            &&& forall|id: nat| #[trigger] self.accounts.dom().contains(id)
                ==> self.census.serials.get(self.accounts[id].publication) == Some(id)
        }

        property! {
            borrow_birth(key: (InstanceId, nat)) {
                require(pre.census.serials.dom().contains(key));
                let origin = pre.census.originals[key];
                guard births >= [key => origin];
                assert(origin.instance_id() == key.0 && origin.element() == key.1);
            }
        }

        transition! {
            issue_account(row: RecordAccount, origin: ref_model::account_births) {
                require(origin.instance_id() == row.publication.0 && origin.element() == row.publication.1);
                require(!pre.census.serials.dom().contains(row.publication));
                deposit births += [row.publication => origin];
                let id = pre.census.next_account;
                require(row.count == row.initial && row.count > 0);
                require(row.raw.is_empty() && !row.escrowed);
                assert(!pre.census.accounts.dom().contains(id));
                add accounts += [id => row];
                update census = AccountBook {
                    next_account: id + 1, accounts: pre.census.accounts.insert(id, row),
                    serials: pre.census.serials.insert(row.publication, id),
                    originals: pre.census.originals.insert(row.publication, origin),
                    paid: pre.census.paid.insert(row.publication, PaidUnits::empty()), ..pre.census
                };
            }
        }

        #[invariant]
        pub fn debit_accounting(&self) -> bool {
            &&& self.census.paid.dom() == self.census.serials.dom()
            &&& forall|id: nat| #[trigger] self.accounts.dom().contains(id) ==> {
                let row = self.accounts[id];
                &&& row.count > 0
                &&& row.count + self.census.paid[row.publication].amount() <= row.allowance()
            }
            &&& forall|debit: CountDebit| #[trigger] self.debits.contains(debit) ==> self.census.covered(debit)
        }

        property! {
            recorded_debit(debit: CountDebit) {
                have debits >= set { debit };
                assert(pre.census.covered(debit));
            }
        }

        transition! {
            count_changed(id: nat, row: RecordAccount, next: RecordAccount, debit: CountDebit) {
                require(debit.reflected(row, next));
                require(next.escrowed && !row.escrowed ==> pre.census.conversions.dom().contains(row.publication));
                require(row.same_birth(next) && row.count > 0 && next.count > 0);
                remove accounts -= [id => row];
                add accounts += [id => next];
                add debits (union)= set { debit };
                let paid = pre.census.paid[row.publication].pay(debit);
                update census = AccountBook {
                    accounts: pre.census.accounts.insert(id, next),
                    paid: pre.census.paid.insert(row.publication, paid), ..pre.census
                };
            }
        }

        property! {
            current_account(id: nat, row: RecordAccount) {
                have accounts >= [id => row];
                assert(pre.census.accounts.get(id) == Some(row));
            }
        }

        #[inductive(issue_account)]
        fn issue_account_inductive(pre: Self, post: Self, row: RecordAccount, origin: ref_model::account_births) {
            assert(post.census.serials.dom() =~= post.births.dom());
            assert(post.census.paid.dom() =~= post.census.serials.dom());
            assert(!pre.census.paid.dom().contains(row.publication));
        }

        #[inductive(count_changed)]
        fn count_changed_inductive(pre: Self, post: Self, id: nat, row: RecordAccount, next: RecordAccount, debit: CountDebit) {
            pre.census.paid[row.publication].bound(debit);
            assert(pre.census.serials.get(row.publication) == Some(id));
            assert(pre.census.paid.dom().contains(row.publication));
            assert(post.census.paid.dom() =~= post.census.serials.dom());
            assert forall|key: nat| #[trigger] post.accounts.dom().contains(key) implies {
                let actual = post.accounts[key];
                &&& actual.count > 0
                &&& actual.count + post.census.paid[actual.publication].amount() <= actual.allowance()
            } by {
                if key != id {
                    assert(pre.accounts.dom().contains(key));
                    assert(pre.census.serials.get(pre.accounts[key].publication) == Some(key));
                    assert(pre.accounts[key].publication != row.publication);
                }
            }
            assert forall|paid: CountDebit| #[trigger] post.debits.contains(paid) implies post.census.covered(paid) by {
                if paid != debit {
                    assert(pre.debits.contains(paid));
                    assert(pre.census.covered(paid));
                }
            }
            assert(post.accounts =~= post.census.accounts);
            assert(pre.accounts.dom().contains(id));
        }

        #[invariant]
        pub fn released_rows(&self) -> bool {
            &&& self.releases.dom() == self.state.released.dom()
            &&& forall|key: MemberKey| #[trigger] self.releases.dom().contains(key)
                ==> self.releases[key] == self.state.released[key].record
            &&& self.state.released.dom().disjoint(self.state.members.dom())
            &&& self.stored_spent == self.state.spent
            &&& self.state.spent.dom().disjoint(self.state.members.dom())
            &&& self.settled.subset_of(self.state.spent.dom())
            &&& self.settled.disjoint(self.state.released.dom())
            &&& forall|key: MemberKey| #[trigger] self.state.spent.dom().contains(key) ==> {
                let joined = self.state.spent[key];
                &&& joined.0.instance_id() == key.pending && joined.0.element() == key.member
                &&& joined.1.id() == key.pending
            }
        }

        #[invariant]
        pub fn issued_units(&self) -> bool {
            &&& self.receipts == self.state.retired
            &&& forall|key: MemberKey| #[trigger] self.state.assigned.dom().contains(key) ==> {
                let original = self.state.assigned[key];
                if self.state.unit_of(key).is_some() {
                    same_member_units(original, self.state.unit_of(key).unwrap())
                } else {
                    let receipt = self.state.retired[key];
                    &&& self.state.retired.dom().contains(key)
                    &&& receipt.1.is_some() ==> original.occupation().returned_by(receipt.1.unwrap())
                    &&& receipt.1.is_none() ==> self.census.covered(CountDebit::member_only(key, original))
                }
            }
        }

        property! {
            assignment_at(key: MemberKey) {
                require(pre.state.assigned.dom().contains(key));
                let original = pre.state.assigned[key];
                assert(pre.state.unit_of(key).is_some()
                    ==> same_member_units(original, pre.state.unit_of(key).unwrap()));
                assert(pre.state.unit_of(key).is_none() ==> pre.state.retired.dom().contains(key));
                assert(pre.state.unit_of(key).is_none() && pre.state.retired[key].1.is_none()
                    ==> pre.census.covered(CountDebit::member_only(key, original)));
            }
        }

        property! {
            returned_assignment(key: MemberKey) {
                require(pre.state.assigned.dom().contains(key) && pre.state.unit_of(key).is_none());
                let receipt = pre.state.retired[key];
                require(receipt.1.is_some());
                guard receipts >= [key => receipt];
                assert(pre.state.assigned[key].occupation().returned_by(receipt.1.unwrap()));
            }
        }

        #[invariant]
        pub fn retired_members(&self) -> bool {
            forall|key: MemberKey| #[trigger] self.receipts.dom().contains(key) ==> {
                &&& self.state.unit_of(key).is_none()
                &&& self.state.members.dom().contains(key) || self.state.released.dom().contains(key)
                    || self.state.spent.dom().contains(key)
            }
        }

        #[invariant]
        pub fn first_positions_match(&self) -> bool {
            &&& self.state.first_positions == self.first_tickets
            &&& self.first_actors.dom() == self.first_tickets.dom()
            &&& forall|id: nat| #[trigger] self.first_tickets.dom().contains(id) ==> {
                let position = self.first_tickets[id];
                &&& self.first_actors[id] == position.actor
                &&& position.actor.key() == id && position.actor.instance_id() == self.catalog
                &&& position.permits()
            }
        }

        transition! {
            lodge_first(id: nat, position: FirstPosition) {
                require(!pre.state.first_positions.dom().contains(id));
                require(position.actor.key() == id && position.actor.instance_id() == pre.catalog);
                require(position.permits());
                add first_tickets += [id => position];
                deposit first_actors += [id => position.actor];
                update state = BackingLedger { first_positions: pre.state.first_positions.insert(id, position), ..pre.state };
            }
        }

        transition! {
            collect_first(id: nat, position: FirstPosition) {
                require(!(position.kind is Retiring));
                remove first_tickets -= [id => position];
                withdraw first_actors -= [id => position.actor];
                assert(position.actor.key() == id && position.actor.instance_id() == pre.catalog);
                assert(position.permits());
                update state = BackingLedger { first_positions: pre.state.first_positions.remove(id), ..pre.state };
            }
        }

        property! {
            borrow_first_actor(id: nat) {
                require(pre.state.first_positions.dom().contains(id));
                let position = pre.state.first_positions[id];
                guard first_actors >= [id => position.actor];
                assert(position.permits());
                assert(position.actor.key() == id && position.actor.instance_id() == pre.catalog);
            }
        }

        property! {
            check_first_ticket(id: nat, position: FirstPosition) {
                have first_tickets >= [id => position];
                assert(pre.state.first_positions.get(id) == Some(position));
            }
        }

        #[invariant]
        pub fn accounted_allocations(&self) -> bool {
            forall|id: nat| #[trigger] self.census.plans.dom().contains(id)
                ==> self.census.accounted_for(id)
        }

        property! {
            trace_allocation(id: nat) {
                require(pre.census.plans.dom().contains(id));
                assert(pre.census.traces(id, pre.state));
            }
        }

        #[invariant]
        pub fn acknowledged_exchanges(&self) -> bool {
            &&& self.census.winners == self.winners
            &&& forall|publication: (InstanceId, nat)| #[trigger] self.winners.dom().contains(publication)
                ==> self.winners[publication].matches(publication)
            &&& forall|id: nat| #[trigger] self.census.departures.dom().contains(id)
                ==> self.census.confirmed(self.census.departures[id].0)
        }

        #[invariant]
        pub fn actual_replacements(&self) -> bool {
            &&& self.replacements.dom() == self.census.replacements.dom()
            &&& forall|serial: nat| #[trigger] self.census.replacements.dom().contains(serial) ==> {
                let swap = self.census.replacements[serial];
                let plan = swap.plan;
                &&& self.replacements[serial] == swap.commit
                &&& self.debt_link == Some(swap.commit.instance_id())
                &&& self.census.plans.get(serial) == Some(plan)
                &&& self.census.confirmed(plan)
                &&& !self.census.moving.dom().contains(serial)
                &&& !self.census.departures.dom().contains(serial)
                &&& self.census.selected.dom().contains(plan.head)
                    ==> self.census.selected[plan.head].serial != serial
                &&& self.census.plans.dom().contains(swap.successor)
                &&& swap.bills(self.census.plans[swap.successor])
            }
        }

        transition! {
            observe_winner(key: (InstanceId, nat), receipt: DebtAcknowledgment) {
                require(!pre.census.winners.dom().contains(key));
                require(receipt.matches(key));
                deposit winners += [key => receipt];
                update census = AccountBook {
                    winners: pre.census.winners.insert(key, receipt), ..pre.census
                };
            }
        }

        #[inductive(observe_winner)]
        fn observe_winner_inductive(pre: Self, post: Self, key: (InstanceId, nat), receipt: DebtAcknowledgment) {}

        transition! {
            replace_root(serial: nat, swap: Replacement, following: RootPlan) {
                require(swap.bills(following));
                require(pre.census.confirmed(swap.plan));
                have debt_link >= Some(swap.commit.instance_id());
                require(serial != swap.successor);
                remove fronts -= [serial => swap.plan];
                have fronts >= [swap.successor => following];
                assert(!pre.census.replacements.dom().contains(serial));
                deposit replacements += [serial => swap.commit];
                update census = AccountBook {
                    replacements: pre.census.replacements.insert(serial, swap),
                    moving: pre.census.moving.remove(serial), ..pre.census
                };
            }
        }

        #[inductive(replace_root)]
        fn replace_root_inductive(pre: Self, post: Self, serial: nat, swap: Replacement, following: RootPlan) {
            assert(pre.fronts.dom().contains(serial));
            assert(pre.census.plans.get(serial) == Some(swap.plan));
            assert(pre.census.plans.get(swap.successor) == Some(following));
            assert(post.census.moving =~= post.fronts);
            assert(post.census.replacements.dom() =~= post.replacements.dom());
        }

        property! {
            replacement_at(serial: nat, registry: InstanceId) {
                require(pre.census.replacements.dom().contains(serial));
                have debt_link >= Some(registry);
                let swap = pre.census.replacements[serial];
                guard replacements >= [serial => swap.commit];
                assert(swap.commit.instance_id() == registry);
                assert(pre.census.plans.dom().contains(swap.successor));
                assert(swap.bills(pre.census.plans[swap.successor]));
            }
        }

        property! {
            winner_at(key: (InstanceId, nat)) {
                require(pre.census.winners.dom().contains(key));
                let receipt = pre.census.winners[key];
                guard winners >= [key => receipt];
                assert(receipt.matches(key));
            }
        }

        #[invariant]
        pub fn withdrawn_allocations(&self) -> bool {
            forall|serial: nat| #[trigger] self.census.departures.dom().contains(serial) ==> {
                let (plan, actor) = self.census.departures[serial];
                &&& self.census.plans.get(serial) == Some(plan)
                &&& !self.census.moving.dom().contains(serial)
                &&& self.census.selected.dom().contains(plan.head)
                    ==> self.census.selected[plan.head].serial != serial
                &&& plan.withdrawn(actor, self.census.retired_roots, self.state.first_positions)
            }
        }

        transition! {
            withdraw_root(serial: nat, plan: RootPlan, id: nat, position: FirstPosition) {
                require(plan.charged(position));
                require(pre.census.confirmed(plan));
                have first_tickets >= [id => position];
                remove fronts -= [serial => plan];
                update census = AccountBook {
                    departures: pre.census.departures.insert(serial, (plan, id)),
                    moving: pre.census.moving.remove(serial), ..pre.census
                };
            }
        }

        #[inductive(withdraw_root)]
        fn withdraw_root_inductive(pre: Self, post: Self, serial: nat, plan: RootPlan, id: nat, position: FirstPosition) {
            assert(pre.fronts.dom().contains(serial));
            assert(pre.census.plans.get(serial) == Some(plan));
            assert(pre.state.first_positions.get(id) == Some(position));
            assert(post.census.moving =~= post.fronts);
            assert(plan.withdrawn(id, post.census.retired_roots, post.state.first_positions));
        }

        #[invariant]
        pub fn retired_receipts(&self) -> bool {
            &&& self.census.retired_roots == self.retired_roots
            &&& forall|key: nat| #[trigger] self.census.retired_roots.dom().contains(key) ==> {
                let (receipt, right) = self.census.retired_roots[key];
                &&& key < self.census.next_retirement
                &&& receipt.debited()
                &&& (right.instance_id(), right.key()) == receipt.publication()
                &&& if receipt.returned_at().is_some() {
                    receipt.occupation().returned_by(receipt.returned_at().unwrap())
                } else { self.census.covered(receipt.principal()) }
            }
        }

        transition! {
            collect_retirement(id: nat, position: FirstPosition, pair: (RootRetirement, ref_model::escrow_rights)) {
                let receipt = pair.0;
                let right = pair.1;
                require((right.instance_id(), right.key()) == receipt.publication());
                require(receipt.returned_at().is_some()
                    ==> receipt.occupation().returned_by(receipt.returned_at().unwrap()));
                require(receipt.returned_at().is_none() ==> pre.census.covered(receipt.principal()));
                require(position.kind is Retiring);
                require(receipt.matches_position(position));
                require(receipt.debited());
                require(position.occupation == receipt.occupation());
                require(position.kind == FirstPositionKind::Retiring(receipt.amount(), receipt.publication()));
                require(receipt.principal() == CountDebit::structural(receipt.publication(), receipt.amount()));
                remove first_tickets -= [id => position];
                withdraw first_actors -= [id => position.actor];
                let serial = pre.census.next_retirement;
                assert(!pre.census.retired_roots.dom().contains(serial));
                deposit retired_roots += [serial => pair];
                update state = BackingLedger { first_positions: pre.state.first_positions.remove(id), ..pre.state };
                update census = AccountBook {
                    retired_roots: pre.census.retired_roots.insert(serial, pair),
                    next_retirement: serial + 1, ..pre.census
                };
            }
        }

        property! {
            retirement_at(serial: nat) {
                require(pre.census.retired_roots.dom().contains(serial));
                let pair = pre.census.retired_roots[serial];
                guard retired_roots >= [serial => pair];
                let receipt = pair.0;
                let right = pair.1;
                assert(receipt.debited());
                assert((right.instance_id(), right.key()) == receipt.publication());
                assert(receipt.returned_at().is_some()
                    ==> receipt.occupation().returned_by(receipt.returned_at().unwrap()));
                assert(receipt.returned_at().is_none() ==> pre.census.covered(receipt.principal()));
            }
        }

        #[inductive(collect_retirement)]
        fn collect_retirement_inductive(pre: Self, post: Self, id: nat, position: FirstPosition, pair: (RootRetirement, ref_model::escrow_rights)) {
            assert forall|serial: nat| #[trigger] post.census.departures.dom().contains(serial) implies {
                let (plan, actor) = post.census.departures[serial];
                plan.withdrawn(actor, post.census.retired_roots, post.state.first_positions)
            } by {
                let (plan, actor) = pre.census.departures[serial];
                assert(plan.withdrawn(actor, pre.census.retired_roots, pre.state.first_positions));
                if plan.recorded(pre.census.retired_roots) {
                    let prior = choose|key: nat| #[trigger] pre.census.retired_roots.dom().contains(key)
                        && plan.released(pre.census.retired_roots[key].0);
                    assert(prior < pre.census.next_retirement);
                    assert(post.census.retired_roots.dom().contains(prior));
                    assert(plan.released(post.census.retired_roots[prior].0));
                } else if actor == id {
                    let latest = pre.census.next_retirement;
                    assert(plan.charged(position));
                    assert(plan.released(pair.0));
                    assert(post.census.retired_roots.dom().contains(latest));
                    assert(plan.released(post.census.retired_roots[latest].0));
                }
            }
            assert(post.first_actors.dom() =~= post.first_tickets.dom());
        }

        #[inductive(lodge_first)]
        fn lodge_first_inductive(pre: Self, post: Self, id: nat, position: FirstPosition) {
            assert(post.first_actors.dom() =~= post.first_tickets.dom());
        }

        #[inductive(collect_first)]
        fn collect_first_inductive(pre: Self, post: Self, id: nat, position: FirstPosition) {
            assert(post.first_actors.dom() =~= post.first_tickets.dom());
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
                &&& birth.instance_id() == key.0 && birth.key() == key.1
                &&& self.state.rejected.dom().contains(key) || self.state.retired_rejections.dom().contains(key)
            }
            &&& forall|edit: (RejectedKey, nat)| #[trigger] self.state.rejected_edits.dom().contains(edit) ==> {
                &&& self.state.rejected_origins.dom().contains(edit.0)
                &&& self.state.rejected.dom().contains(edit.0) ==> edit.1 <= self.state.rejected[edit.0].at
            }
            &&& forall|key: RejectedKey| #[trigger] self.state.retired_rejections.dom().contains(key) ==> {
                &&& self.state.rejected_origins.dom().contains(key)
                &&& self.state.retired_rejections[key].0 == self.rejected_returns[key]
                &&& {
                    let occupation = self.state.rejected_origins[key].value().binding.occupation;
                    let sample = self.rejected_returns[key];
                    &&& sample.instance_id() == occupation.inventory && sample.value().valid()
                    &&& sample.value().changed_birth == Some(occupation.birth)
                    &&& sample.value().change.is_some() && sample.value().change.unwrap().available
                    &&& sample.value().change.unwrap().index() == occupation.index
                }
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
            handoff_position(key: RejectedKey, origin: RejectedCoverage) {
                have rejected_handoffs >= [key => origin];
                assert(pre.state.rejected_origins.dom().contains(key));
                assert(pre.state.rejected_origins[key].value() == origin);
                assert(pre.state.rejected.dom().contains(key) || pre.state.retired_rejections.dom().contains(key));
                assert(pre.state.rejected.dom().contains(key) ==> pre.state.rejected[key].binding == origin.binding);
            }
        }

        property! {
            retired_handoff(key: RejectedKey) {
                require(pre.state.retired_rejections.dom().contains(key));
                let sample = pre.state.retired_rejections[key].0;
                let occupation = pre.state.rejected_origins[key].value().binding.occupation;
                assert(sample.instance_id() == occupation.inventory && sample.value().valid());
                assert(sample.value().changed_birth == Some(occupation.birth));
                assert(sample.value().change.is_some() && sample.value().change.unwrap().available);
                assert(sample.value().change.unwrap().index() == occupation.index);
                guard rejected_returns >= [key => sample];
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
                require pre.state.entering.is_none();
                require !pre.state.members.dom().contains(key) && support.matches(key) && support.direct.is_none();
                require !pre.state.spent.dom().contains(key) && !pre.state.released.dom().contains(key);
                require support.record.is_some() || key.epoch.birth.is_none();
                require issue.instance_id() == key.pending && issue.element() == key.member;
                require support.charge.is_some() ==> {
                    let record = support.record.unwrap();
                    &&& support.record.is_some()
                    &&& pre.state.roles.get(support.charge.unwrap())
                        == Some(record_role(record))
                };
                add members += set { key };
                add handles += [key => support.mode(None)];
                deposit stored_members += [key => support];
                deposit stored_issues += [key => issue];
                update state = BackingLedger { members: pre.state.members.insert(key, support),
                    assigned: if support.record.is_some() {
                        pre.state.assigned.insert(key, support.record.unwrap())
                    } else { pre.state.assigned },
                    issues: pre.state.issues.insert(key, issue), entering: Some(key), ..pre.state };
            }
        }

        transition! {
            enroll(key: MemberKey) {
                require pre.state.entering == Some(key);
                update state = BackingLedger { entering: None, ..pre.state };
            }
        }

        transition! {
            remove_member(key: MemberKey, mode: MemberMode) {
                require(pre.state.editing.is_none());
                remove members -= set { key };
                remove handles -= [key => mode];
                require !mode.departing();
                withdraw stored_members -= [key => pre.state.members[key]];
                withdraw stored_issues -= [key => pre.state.issues[key]];
                add releases += [key => pre.state.members[key].record];
                update state = BackingLedger { members: pre.state.members.remove(key),
                    issues: pre.state.issues.remove(key),
                    released: pre.state.released.insert(key, pre.state.members[key]), ..pre.state };
            }
        }

        transition! {
            join_spent(key: MemberKey, spent: MemberSpent, model: PendingModel) {
                require pre.state.released.dom().contains(key) && !pre.state.spent.dom().contains(key);
                require spent.instance_id() == key.pending && spent.element() == key.member && model.id() == key.pending;
                deposit stored_spent += [key => (spent, model)];
                update state = BackingLedger { spent: pre.state.spent.insert(key, (spent, model)), ..pre.state };
            }
        }

        transition! {
            settle(key: MemberKey, record: Option<ReferenceUnits>, evidence: Map<MemberKey, MemberReceipt>) {
                require(evidence.dom() == if record.is_some() { Set::empty().insert(key) } else { Set::empty() });
                require(record.is_some() ==> accounts_for(evidence[key], key, record.unwrap(), false));
                require(record.is_some() && evidence[key].1.is_none()
                    ==> pre.census.covered(CountDebit::member_only(key, record.unwrap())));
                remove releases -= [key => record];
                deposit receipts += (evidence);
                require pre.state.spent.dom().contains(key);
                add settled (union)= set { key };
                update state = BackingLedger {
                    released: pre.state.released.remove(key),
                    retired: if record.is_some() { pre.state.retired.insert(key, evidence[key]) } else { pre.state.retired },
                    ..pre.state
                };
            }
        }

        property! {
            unspent_member(key: MemberKey) {
                have members >= set { key };
                assert(!pre.state.spent.dom().contains(key) && !pre.state.released.dom().contains(key));
            }
        }

        property! {
            counted_rows() {
                assert(pre.state.departing.dom().subset_of(pre.state.members.dom()));
            }
        }

        property! {
            released_row(key: MemberKey, record: Option<ReferenceUnits>) {
                have releases >= [key => record];
                assert(pre.state.released.dom().contains(key) && pre.state.released[key].record == record);
                assert(pre.state.unit_of(key) == record);
            }
        }

        property! {
            guard_spent(key: MemberKey, joined: (MemberSpent, PendingModel)) {
                require pre.state.spent.get(key) == Some(joined);
                guard stored_spent >= [key => joined];
                assert(joined.0.instance_id() == key.pending && joined.0.element() == key.member && joined.1.id() == key.pending);
            }
        }

        property! {
            settled_is_final(key: MemberKey) {
                have settled >= set { key };
                assert(!pre.state.released.dom().contains(key) && !pre.state.members.dom().contains(key));
            }
        }

        transition! {
            transfer(key: MemberKey, record: ReferenceUnits, next: MemberSupport) {
                require(key.member != MemberId::Drain);
                require(pre.state.editing.is_none());
                remove handles -= [key => MemberMode::Record(record)];
                add handles += [key => next.mode(Some(record))];
                require next.matches(key) && next.record.is_none();
                require next.charge.is_some() ==> pre.state.roles.get(next.charge.unwrap()) == Some(ChargeRole::Direct(key));
                withdraw stored_members -= [key => pre.state.members[key]];
                deposit stored_members += [key => next];
                update state = BackingLedger { members: pre.state.members.insert(key, next),
                    departing: pre.state.departing.insert(key, record), ..pre.state };
            }
        }

        /// The departing unit is released: the row counts nothing from here.
        transition! {
            depart(key: MemberKey, unit: ReferenceUnits, charge: Option<ChargeKey>, receipt: MemberReceipt) {
                require(accounts_for(receipt, key, unit, true));
                require(receipt.1.is_none() ==> pre.census.covered(CountDebit::member_only(key, unit)));
                require(pre.state.editing.is_none());
                remove handles -= [key => MemberMode::Departing(unit, charge)];
                deposit receipts += [key => receipt];
                add handles += [key => MemberMode::Direct(charge)];
                update state = BackingLedger { departing: pre.state.departing.remove(key),
                    retired: pre.state.retired.insert(key, receipt), ..pre.state };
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
                add handles += [key => support.mode(None)];
                deposit stored_members += [key => support];
                update state = BackingLedger { members: pre.state.members.insert(key, support), editing: None, ..pre.state };
            }
        }

        property! {
            current_handle(key: MemberKey, mode: MemberMode) {
                have handles >= [key => mode];
                assert(pre.state.members.dom().contains(key));
                assert(pre.state.members[key].mode(pre.state.departing.get(key)) == mode);
                assert(pre.state.members[key].matches(key));
                assert(pre.state.members[key].record == mode.record());
                assert(pre.state.unit_of(key) == mode.unit());
                assert(mode.departing() ==> key.member != MemberId::Drain);
                assert(!pre.state.released.dom().contains(key));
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
        fn issue_inductive(pre: Self, post: Self, key: MemberKey, support: MemberSupport, issue: MemberIssue) {
            assert(!pre.state.assigned.dom().contains(key)) by {
                if pre.state.assigned.dom().contains(key) {
                    assert(pre.state.unit_of(key).is_none());
                    assert(pre.receipts.dom().contains(key));
                }
            }
            assert forall|serial: nat| #[trigger] post.census.plans.dom().contains(serial) implies
                !post.census.plans[serial].allocation.recipients().contains(key) by {
                if pre.census.plans[serial].allocation.recipients().contains(key) {
                    assert(pre.state.assigned.dom().contains(key));
                }
            }
            assert forall|serial: nat| #[trigger] post.census.plans.dom().contains(serial) implies
                post.census.plans[serial].enrolled(post.state.assigned) by {
                let plan = pre.census.plans[serial];
                assert(plan.enrolled(pre.state.assigned));
                assert(!plan.allocation.recipients().contains(key));
                assert forall|member: MemberKey| #[trigger] plan.allocation.recipients().contains(member) implies
                    post.state.assigned.dom().contains(member) && plan.assigns(member, post.state.assigned[member]) by {
                    assert(pre.state.assigned.dom().contains(member));
                    assert(member != key);
                }
            }
        }

        #[inductive(join_spent)]
        fn join_spent_inductive(pre: Self, post: Self, key: MemberKey, spent: MemberSpent, model: PendingModel) {}

        #[inductive(settle)]
        fn settle_inductive(pre: Self, post: Self, key: MemberKey, record: Option<ReferenceUnits>, evidence: Map<MemberKey, MemberReceipt>) {
            if record.is_some() {
                assert(pre.state.unit_of(key) == record);
                assert(!pre.receipts.dom().contains(key));
                record.unwrap().project_occupation();
                pre.state.assigned[key].project_occupation();
            }
            assert(post.receipts =~= post.state.retired);
        }

        #[inductive(enroll)]
        fn enroll_inductive(pre: Self, post: Self, key: MemberKey) {}

        #[inductive(remove_member)]
        fn remove_member_inductive(pre: Self, post: Self, key: MemberKey, mode: MemberMode) {}

        #[inductive(depart)]
        fn depart_inductive(pre: Self, post: Self, key: MemberKey, unit: ReferenceUnits, charge: Option<ChargeKey>, receipt: MemberReceipt) {
            assert(post.handles.dom() =~= pre.handles.dom());
            unit.project_occupation();
            pre.state.assigned[key].project_occupation();
            assert(post.receipts =~= post.state.retired);
        }

        #[inductive(transfer)]
        fn transfer_inductive(pre: Self, post: Self, key: MemberKey, record: ReferenceUnits, next: MemberSupport) {
            assert(post.stored_members =~= post.state.members);
            assert(post.state.members.dom() =~= pre.state.members.dom());
            assert(post.handles.dom() =~= pre.handles.dom());
        }
    }
}
