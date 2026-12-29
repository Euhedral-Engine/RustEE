// verus: proven
//! Shared occupancy coverage for a rejected proposal held by raw pins.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::UniqueKeyValueToken;
use super::backings::{BackingLedger, backings};
use super::inventory::bitmap_inventory;
use super::metadata::MetadataBinding;
use super::refs_model::{
    CoverageUpdate, RawRetainer, RecordDecrement, RejectedBirth, RejectedCoverage, ref_model,
};
use super::slot_actors::{RawActorRight, RawLane, RawLaneCensus, SlotActorCatalog};

verus! {

pub ghost struct RejectedRecord {
    pub catalog: InstanceId,
    pub binding: MetadataBinding,
    pub birth: nat,
    pub at: nat,
    // An absent raw map means the last decrement has occurred and the bitmap
    // still owns the occupation until its release.
    pub raw: Option<Set<nat>>,
    pub retiring_actor: Option<nat>,
}

pub type RejectedKey = (InstanceId, nat);
pub type RejectedRow = backings::rejected_rows;
pub type RejectedHandoff = backings::rejected_handoffs;

pub(in crate::pool::banked_lifo) open spec fn covers_handoff(
    handoff: RejectedHandoff, registry: InstanceId, decrement: RecordDecrement, retained: RawRetainer,
) -> bool {
    let recorded = handoff.value();
    &&& handoff.instance_id() == registry
    &&& handoff.key() == decrement.subject.0
    &&& recorded.binding == decrement.subject.1.binding && recorded.birth == decrement.subject.0.1
    &&& recorded.at == decrement.event.load_timestamp + 1
    &&& recorded.raw == Some(retained.raw_units().dom())
    &&& !recorded.raw.unwrap().is_empty()
}
pub type RejectedRetirement = backings::rejected_retirements;

impl RejectedRecord {
    pub open spec fn from_update(update: RejectedCoverage) -> Self {
        Self { catalog: update.catalog, binding: update.binding, birth: update.birth, at: update.at, raw: update.raw,
            retiring_actor: update.retiring_actor }
    }

    pub open spec fn valid(self, key: RejectedKey) -> bool {
        &&& self.binding.key.refs.1 == key.0 && self.birth == key.1
        &&& !self.binding.key.is_epoch
        &&& self.binding.key.index == self.binding.occupation.index
        &&& self.raw.is_some() != self.retiring_actor.is_some()
        &&& self.raw.is_some() ==> {
            !self.raw.unwrap().is_empty()
        }
    }

    pub open spec fn payers(self) -> Set<nat> {
        if self.raw.is_some() {
            self.raw.unwrap()
        } else if self.retiring_actor.is_some() {
            Set::empty().insert(self.retiring_actor.unwrap())
        } else {
            Set::empty()
        }
    }

    pub(in crate::pool::banked_lifo) proof fn payer(self, key: RejectedKey) -> (actor: nat)
        requires self.valid(key),
        ensures self.payers().contains(actor),
    {
        if self.raw.is_some() {
            self.raw.unwrap().choose()
        } else {
            self.retiring_actor.unwrap()
        }
    }

    pub open spec fn describes(self, update: RejectedCoverage) -> bool {
        &&& self.catalog == update.catalog && self.binding == update.binding && self.birth == update.birth
        &&& self.at == update.at && self.raw == update.raw && self.retiring_actor == update.retiring_actor
    }

    pub open spec fn owns_actor_right(self, right: RawActorRight) -> bool {
        self.retiring_actor.is_some() && right.instance_id() == self.catalog && Some(right.key()) == self.retiring_actor
    }

    pub open spec fn lane(self) -> RawLane {
        RawLane::of(self.binding, self.birth)
    }

    pub open spec fn holds_final_right(self, right: RawActorRight) -> bool {
        self.owns_actor_right(right) && right.value() == Some(self.lane())
    }

    pub open spec fn returned_by(self, returned: bitmap_inventory::samples) -> bool {
        let id = self.binding.occupation;
        &&& returned.instance_id() == id.inventory && returned.value().valid()
        &&& returned.value().changed_birth == Some(id.birth)
        &&& returned.value().change.is_some() && returned.value().change.unwrap().available
        &&& returned.value().change.unwrap().index() == id.index
    }

}

pub open spec fn rejected_lanes_match(
    rows: Map<RejectedKey, RejectedRecord>, lanes: Map<nat, RawLane>,
) -> bool {
    forall|key: RejectedKey, actor: nat|
        rows.dom().contains(key) && #[trigger] rows[key].payers().contains(actor) ==> {
            &&& rows[key].lane().origin == key
            &&& lanes.get(actor) == Some(rows[key].lane())
        }
}

pub(in crate::pool::banked_lifo) proof fn update_rejected_lanes(
    before: (Map<RejectedKey, RejectedRecord>, Map<nat, RawLane>),
    after: (Map<RejectedKey, RejectedRecord>, Map<nat, RawLane>),
    key: RejectedKey, actor: Option<nat>,
)
    requires
        rejected_lanes_match(before.0, before.1),
        after.0.remove(key) == before.0.remove(key),
        if actor.is_some() {
            &&& before.1.dom().contains(actor.unwrap()) ==> before.1[actor.unwrap()].origin == key
            &&& after.1.remove(actor.unwrap()) == before.1.remove(actor.unwrap())
        } else {
            after.1 == before.1
        },
        forall|payer: nat| after.0.dom().contains(key) && #[trigger] after.0[key].payers().contains(payer)
            ==> {
                &&& after.0[key].lane().origin == key
                &&& after.1.get(payer) == Some(after.0[key].lane())
            },
    ensures rejected_lanes_match(after.0, after.1),
{
    assert forall|current: RejectedKey, payer: nat| after.0.dom().contains(current)
        && #[trigger] after.0[current].payers().contains(payer) implies {
            &&& after.0[current].lane().origin == current
            &&& after.1.get(payer) == Some(after.0[current].lane())
        } by {
        if current == key {
            assert(after.0[key].payers().contains(payer));
        } else {
            assert(after.0.remove(key).dom().contains(current));
            assert(before.0.remove(key).dom().contains(current));
            assert(before.0.dom().contains(current));
            assert(before.0[current] == before.0.remove(key)[current]);
            assert(after.0[current] == after.0.remove(key)[current]);
            assert(before.0[current].payers().contains(payer));
            assert(before.1.get(payer) == Some(before.0[current].lane()));
            assert(before.0[current].lane().origin == current);
            if actor.is_some() {
                let changed = actor.unwrap();
                assert(payer != changed);
                assert(before.1.dom().contains(payer));
                assert(before.1.remove(changed).dom().contains(payer));
                assert(after.1.remove(changed).dom().contains(payer));
                assert(after.1.dom().contains(payer));
                assert(after.1[payer] == after.1.remove(changed)[payer]);
                assert(before.1[payer] == before.1.remove(changed)[payer]);
            }
        }
    }
}

/// Match every live actor of this record against the authoritative catalog,
/// using its actual raw rights while the count and backing invariants are open.
pub(in crate::pool::banked_lifo) proof fn project_live_raw_lanes(
    tracked catalog: &SlotActorCatalog, tracked lanes: &RawLaneCensus,
    tracked model: &ref_model::Instance, tracked refs: &ref_model::state, actors: Set<nat>,
)
    requires
        lanes.instance_id() == catalog.id(), model.slot_catalog().0 == catalog.id(),
        refs.instance_id() == model.id(),
        refs.value().publication.is_some(), refs.value().publication.unwrap().binding.key.refs.1 == model.id(),
        actors.subset_of(refs.value().raw.dom()),
    ensures
        forall|actor: nat| #[trigger] actors.contains(actor)
            ==> lanes.value().get(actor) == Some(RawLane::of(refs.value().publication.unwrap().binding, refs.value().region.first)),
    decreases actors.len(),
{
    let lane = Some(RawLane::of(refs.value().publication.unwrap().binding, refs.value().region.first));
    if !actors.is_empty() {
        let actor = actors.choose();
        model.observe_raw_pins(refs);
        assert(refs.value().raw.dom().contains(actor));
        let tracked right = model.guard_raw(actor, refs);
        assert(*right == refs.value().raw[actor]);
        assert(right.key() == actor && right.value() == lane);
        catalog.observed_raw_lane(actor, lane, right, lanes);
        let remaining = actors.remove(actor);
        project_live_raw_lanes(catalog, lanes, model, refs, remaining);
        assert forall|payer: nat| #[trigger] actors.contains(payer) implies lanes.value().get(payer) == lane by {
            if payer != actor {
                assert(remaining.contains(payer));
            }
        }
    }
}

impl backings::Instance {
    /// A shared row for a positive generation must have its authenticated
    /// rejection in the same reference-count model.
    pub(in crate::pool::banked_lifo) proof fn no_live_rejected_row(
        tracked &self, tracked ledger: &backings::state,
        tracked model: &ref_model::Instance, tracked refs: &ref_model::state,
    )
        requires
            ledger.instance_id() == self.id(), refs.instance_id() == model.id(),
            refs.value().count > 0, !refs.value().rejected,
        ensures !ledger.value().rejected.dom().contains((model.id(), refs.value().region.first)),
    {
        let key = (model.id(), refs.value().region.first);
        if ledger.value().rejected.dom().contains(key) {
            self.live_rejection_has_origin(key, ledger);
            let tracked rejected = self.borrow_rejection(key, ledger);
            assert(rejected.instance_id() == model.id() && rejected.key() == refs.value().region.first);
            model.observe_current_rejection(rejected.key(), rejected.value(), refs, rejected);
            assert(false);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn apply_coverage(
        tracked &self, tracked state: &mut backings::state, tracked row: RejectedRow,
        tracked update: CoverageUpdate, tracked retiring: Option<RawActorRight>,
    ) -> (tracked next: RejectedRow)
        requires
            old(state).instance_id() == self.id(), row.instance_id() == self.id(),
            row.value().raw.is_some() && row.value().binding == update.value().binding,
            row.value().catalog == update.value().catalog,
            retiring.is_some() == update.value().retiring_actor.is_some(),
            retiring.is_some() ==> RejectedRecord::from_update(update.value()).holds_final_right(retiring.unwrap()),
            row.key() == (update.instance_id(), update.value().birth),
            row.value().at < update.value().at && update.key() == update.value().at,
            RejectedRecord::from_update(update.value()).valid(row.key()),
        ensures
            final(state).instance_id() == self.id(), next.instance_id() == self.id(),
            next.key() == row.key() && next.value() == RejectedRecord::from_update(update.value()),
            final(state).value() == (BackingLedger {
                rejected: old(state).value().rejected.insert(row.key(), next.value()),
                rejected_edits: old(state).value().rejected_edits.insert((row.key(), update.key()), update),
                retiring_raw: if retiring.is_some() { old(state).value().retiring_raw.insert(row.key(), retiring.unwrap()) }
                    else { old(state).value().retiring_raw },
                ..old(state).value()
            }),
    {
        let prior = state.value().retiring_raw;
        let tracked mut rights = Map::tracked_empty();
        if retiring.is_some() {
            rights.tracked_insert(row.key(), retiring.tracked_unwrap());
        }
        let tracked next = self.update_rejected_raw(
            row.key(), row.value(), RejectedRecord::from_update(update.value()), update, rights, state, row, update, rights,
        );
        let expected = if retiring.is_some() { prior.insert(row.key(), retiring.unwrap()) } else { prior };
        assert(state.value().retiring_raw =~= expected);
        next
    }

    pub(in crate::pool::banked_lifo) proof fn hand_off(
        tracked &self, tracked current: &mut backings::state,
        tracked mut birth: RejectedBirth,
        tracked model: &ref_model::Instance, tracked refs: &ref_model::state,
    ) -> (tracked outcome: (RejectedRow, RejectedHandoff))
        requires
            old(current).instance_id() == self.id(),
            model.id() == birth.instance_id() && refs.instance_id() == model.id(), self.catalog() == model.slot_catalog().0,
            refs.value().rejected && refs.value().region.first == birth.key(),
            refs.value().publication.is_some() && refs.value().publication.unwrap().binding == birth.value().binding,
            birth.value().birth == birth.key(), birth.value().at == refs.value().region.last,
            birth.value().raw == Some(refs.value().raw_units.dom()), birth.value().retiring_actor.is_none(),
            birth.value().binding.key.refs.1 == model.id(), !birth.value().binding.key.is_epoch,
            birth.value().binding.key.index == birth.value().binding.occupation.index,
            birth.value().binding.key.budget.0 == self.budget(),
            birth.value().catalog == self.catalog(),
        ensures
            final(current).instance_id() == self.id(), outcome.0.instance_id() == self.id(),
            outcome.0.key() == (birth.instance_id(), birth.key()),
            outcome.0.value().describes(birth.value()), outcome.0.value().raw == Some(refs.value().raw.dom()),
            outcome.1.instance_id() == self.id() && outcome.1.key() == outcome.0.key(),
            outcome.1.value() == birth.value(),
            final(current).value() == (BackingLedger {
                rejected: old(current).value().rejected.insert(outcome.0.key(), outcome.0.value()),
                rejected_origins: old(current).value().rejected_origins.insert(outcome.0.key(), birth),
                ..old(current).value()
            }),
    {
        let key = (birth.instance_id(), birth.key());
        if current.value().rejected_origins.dom().contains(key) {
            let tracked prior = self.borrow_rejection(key, current);
            birth.unique(prior);
            assert(false);
        }
        model.observe_rejected_raw(refs);
        let update = birth.value();
        let record = RejectedRecord::from_update(update);
        let tracked (Tracked(row), Tracked(handoff)) = self.transfer_rejected(key, record, birth, current, birth);
        (row, handoff)
    }
}

} // verus!
