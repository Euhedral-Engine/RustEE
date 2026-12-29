// verus: proven
//! Exact candidate custody inside a winning root comparison.

use super::{Key, cohort_encoding};
use crate::pool::banked_lifo::free_ids::CandidateLoan;
use crate::pool::banked_lifo::references::ReferenceCount;
use crate::pool::banked_lifo::tagged::TaggedHead;
use crate::pool::banked_lifo::trusted::active_chain::{RootChain, RootEffect};
use crate::pool::banked_lifo::trusted::backings::{
    BackingKey, BackingPred, BackingState, CountDebit, DebtLink, FrontAllocation, MemberId,
    Replacement, RetiringRoot, SelectedRoot,
};
use crate::pool::banked_lifo::trusted::cohort_actors::{
    CohortActorEdit, CohortActorEffect, move_cohort_actors,
};
use crate::pool::banked_lifo::trusted::debt_calls::DebtCommitted;
use crate::pool::banked_lifo::trusted::refs_model::{
    DebtAcknowledgment, EscrowRight, ReferenceUnits,
};
use crate::pool::banked_lifo::trusted::root_records::{
    CohortAction, CohortCas, CohortMessage, has_predecessor, matches_admission,
};
use crate::pool::banked_lifo::trusted::slot_actor_custody::HeldActors;
use crate::pool::banked_lifo::trusted::slot_actors::{
    records_order, registered_roster, slot_actors,
};
use crate::pool::banked_lifo::trusted::{CohortRoots, Inventory, RawActorRight, SlotActor};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

/// Decodes a published message at the pair used by the physical comparison.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn project_compared_root(key: Key, message: CohortMessage, pair: (u32, usize))
    requires
        cohort_encoding(key.2).wf(),
        cohort_encoding(key.2).valid(pair.0, pair.1),
        message.word == cohort_encoding(key.2).word(pair.0, pair.1),
        message.decoded(cohort_encoding(key.2), key.10.0),
        message.decoded_closure(cohort_encoding(key.2), key.9),
        message.decoded_tip(cohort_encoding(key.2), key.9.domain),
    ensures
        message.describes(cohort_encoding(key.2), key.10.0, pair),
        message.closure_describes(cohort_encoding(key.2), key.9, pair),
        message.tip_describes(cohort_encoding(key.2), key.9.domain, pair),
{
    let encoding = cohort_encoding(key.2);
    message.decode(encoding, key.10.0, pair);
    message.decode_closure(encoding, key.9, pair);
    message.decode_tip(encoding, key.9.domain, pair);
}

/// Settles a winning proposal and applies the comparison's actor transition.
pub(in crate::pool::banked_lifo::tagged::cohort) proof fn settle_compared_actors(
    tracked loan: Option<(&Inventory, CandidateLoan, &ReferenceCount)>, tracked edit: CohortActorEdit<'_>,
    tracked roots: &CohortRoots::Instance, tracked records: &CohortRoots::state,
    tracked backing: &mut BackingState, tracked census_credit: OpenInvariantCredit,
    tracked count_credit: OpenInvariantCredit, head: &TaggedHead, cas: CohortCas,
    entered: ThreadView, returned: ThreadView, action: CohortAction,
    key: Key, previous: (u32, usize), next: (u32, usize), slot: u32,
    raw: Option<nat>, backing_key: BackingKey, backing_ns: int, effect: RootEffect,
    prior_chain: RootChain, updated: RootChain,
    tracked actors: HeldActors, tracked ready_actor: Option<RawActorRight>,
    tracked actor_credit: OpenInvariantCredit, tracked clearing: Option<SlotActor>, retired: Option<ReferenceUnits>, tracked escrow: Option<EscrowRight>,
    tracked current: (Option<FrontAllocation>, Option<slot_actors::custodians>), tracked granted_effect: &RootEffect,
    tracked successor: Option<(DebtCommitted, DebtLink)>, tracked winner: Option<&DebtAcknowledgment>,
) -> (tracked moved: (HeldActors, CohortActorEffect, Option<RetiringRoot>))
    requires
        edit.actor.is_none(), BackingPred::carries(*old(backing), current.0),
        *granted_effect == effect, backing_key.2 == key.16.0, backing_key.1 == key.13,
        actors.1.closure().instance_id() == key.16.0 && actors.1.closure().key() == key.16.1,
        actors.1.closure().value() == if current.1.is_some() { Some(current.1.unwrap().value()) } else { None },
        cas.roots.is_some(),
        cas.roots.unwrap().0.value().describes(cohort_encoding(key.2), key.10.0, previous),
        cas.roots.unwrap().1.value().describes(cohort_encoding(key.2), key.10.0, next),
        cas.roots.unwrap().1.value().view == returned,
        cas.roots.unwrap().1.key() == cas.event.load_timestamp + 1,
        cas.roots.unwrap().1.value().identity == records.value().root,
        cas.roots.unwrap().1.value().publication == records.value().publication(),
        current.0.is_some() == cas.roots.unwrap().0.value().identity.is_some(),
        current.0.is_none() ==> current.1.is_none(),
        current.0.is_some() ==> {
            let front = current.0.unwrap();
            let prior = cas.roots.unwrap().0.value();
            &&& front.instance_id() == backing_key.1
            &&& front.value().allocation.publication == prior.identity.unwrap()
            &&& front.value().owes == has_predecessor(prior.publication.unwrap())
            &&& matches!(action, CohortAction::Push | CohortAction::Clear | CohortAction::Remove)
                && front.value().owes ==> winner.is_some() && winner.unwrap().matches(prior.identity.unwrap())
            &&& front.value().allocation.occupation == prior.publication.unwrap().binding.occupation
            &&& (SelectedRoot {
                serial: front.key(), plan: front.value(), pledge: (actors.1.roster().unwrap().1, current.1),
            }).bound(key.16.0, key.16.1)
        },
        action == CohortAction::Admit || action == CohortAction::Drain ==> {
            let member = if action == CohortAction::Admit { effect.pop.unwrap().1 } else { effect.drain.unwrap().1 };
            let amount = if action == CohortAction::Admit { 1u64 } else { previous.0 as u64 };
            let prior = cas.roots.unwrap().0.value();
            &&& records.value().root == prior.identity && records.value().publication() == prior.publication
            &&& member.instance_id() == backing_key.1 && matches_admission(member, prior, returned, amount)
            &&& prior.publication.is_some() ==> prior.publication.unwrap().binding.occupation.index == previous.1
        },
        clearing.is_some() ==> clearing.unwrap().clearable(key.16.1, previous.1,
            cas.roots.unwrap().0.value().identity, entered),

        retired.is_some() == (current.0.is_some() && matches!(action, CohortAction::Clear | CohortAction::Remove)),
        retired.is_some() ==> {
            let prior = cas.roots.unwrap().0.value();
            &&& prior.identity == Some((retired.unwrap().publication.instance_id(), retired.unwrap().birth))
            &&& prior.publication == Some(retired.unwrap().publication.value())
        },
        action == CohortAction::Push && current.0.is_some() ==> {
            let (commit, link) = successor.unwrap();
            let prior = cas.roots.unwrap().0.value();
            &&& successor.is_some()
            &&& commit.instance_id() == link.value() && link.instance_id() == backing_key.1
            &&& Some(commit.key()) == records.value().root
            &&& Some(commit.value().candidate) == records.value().publication()
            &&& commit.value().installed()
            &&& commit.value().install.available == previous.0
            &&& commit.value().install.previous_origin == Some((prior.identity.unwrap(), prior.publication.unwrap()))
        },
        escrow.is_some() == retired.is_some(),
        retired.is_some() ==> {
            &&& escrow.unwrap().instance_id() == retired.unwrap().publication.instance_id()
            &&& escrow.unwrap().key() == retired.unwrap().birth
        },
        clearing.is_some() == (action == CohortAction::Clear),
        clearing.is_some() ==> clearing.unwrap().instance_id() == backing_key.2 ,
        BackingPred::moving_mid(*old(backing), backing_key.1),
        old(backing).0.budget() == backing_key.0 && old(backing).0.catalog() == backing_key.2,
        match action {
            CohortAction::Admit => old(backing).1.0.value().entering == Some(effect.pop.unwrap().1.key()),
            CohortAction::Drain => old(backing).1.0.value().entering == Some(effect.drain.unwrap().1.key()),
            _ => old(backing).1.0.value().entering.is_none(),
        },
        loan.is_some() == matches!(action, CohortAction::Push | CohortAction::Remove),
        cohort_encoding(key.2).wf(), cohort_encoding(key.2).capacity() == key.2,
        action.allows(cohort_encoding(key.2), previous, next),
        prior_chain.applied(action, updated),
        action == CohortAction::Push ==> updated.tip().0 == slot,
        action == CohortAction::Drain ==> effect.drain.unwrap().0.order() == prior_chain.available_order(),
        prior_chain.available_order().len() == previous.0,
        updated.available_order().len() == next.0,
        edit.with_actor(if action == CohortAction::Push { Some(loan.unwrap().1.actor()) } else { None })
            .accepts(action, key.16.0, key.2, slot, raw, head.namespace(), backing_ns),
        actors.0.id() == key.16.2 && actors.1.instance_id() == key.16.2,
        actors.1.roster().is_some(), actors.1.lease().is_none(),
        {
            let held = actors.1.roster().unwrap();
            &&& held.0.id() == key.16.0 && held.0.capacity() == key.2
            &&& registered_roster(held.0, key.16.1, key.4, held.1, held.2)
            &&& records_order(held, key.16.1, prior_chain.available_order())
            &&& held.1.dom().len() == previous.0
        },
        matches!(action, CohortAction::Admit | CohortAction::Drain) ==> backing_key.2 == key.16.0,
        action == CohortAction::Admit ==> effect.pop.is_some()
            && effect.pop.unwrap().1.key().pending == effect.pop.unwrap().0.instance()
            && effect.pop.unwrap().1.key().member == MemberId::Pop(effect.pop.unwrap().0.id()),
        action == CohortAction::Drain ==> effect.drain.is_some()
            && effect.drain.unwrap().1.key().pending == effect.drain.unwrap().0.instance()
            && effect.drain.unwrap().1.key().member == MemberId::Drain,
        ready_actor.is_some() == raw.is_some(),
        ready_actor.is_some() ==> {
            let right = ready_actor.unwrap();
            &&& right.instance_id() == key.16.0 && right.key() == raw.unwrap() && right.value().is_none()
        },
        loan.is_some() ==> {
            let (inventory, candidate, count) = loan.unwrap();
            let record = records.value();
            let published = record.publication();
            let committed = cas.event.store_message_view;
            &&& inventory.valid() && candidate.belongs_to(inventory.id(), inventory.proposal_registry())
            &&& count.wf() && count.namespace() != inventory.namespace()
            &&& published.is_some()
            &&& published.unwrap().initial_references() == next.0 as nat + 1
            &&& count.key() == published.unwrap().binding.key && count.backing_id() == record.backing
            &&& records.instance_id() == roots.id() && record.root.is_some()
            &&& record.root.unwrap().0 == count.id()
            &&& cas.roots.unwrap().1.value().identity == record.root
            &&& record.budget.is_some()
            &&& record.budget.unwrap().describes(published.unwrap(), record.root.unwrap().1, record.backing, next.0, committed)
            &&& BackingPred::moving_well(*old(backing), record.backing) && returned.contains(committed)
            &&& inventory.proposal_registry().unwrap().1 == record.backing
            &&& published.unwrap().binding.occupation == candidate.occupation()
            &&& CandidateLoan::installed_occupation(candidate.occupation(), head, cas, entered, returned)
        },
    ensures
        BackingPred::inv(backing_key, *final(backing)),
        moved.0.0 == actors.0 && moved.0.1.instance_id() == key.16.2,
        ({
            let before = actors.1.roster().unwrap().2.value().transfers;
            let after = moved.0.1.roster().unwrap().2.value().transfers;
            if matches!(action, CohortAction::Remove | CohortAction::Clear) { before == after }
            else { before < after }
        }),
        moved.0.1.roster().is_some(), moved.0.1.covers(key.13, key.16.1, records.value().root, records.value().publication()),
        moved.0.1.closure().value().is_some() ==> {
            let role = moved.0.1.closure().value().unwrap();
            &&& role.clock == (cas.event.load_timestamp + 1, returned)
            &&& role.index == next.1 && next.0 == 0
        },
        {
            let held = moved.0.1.roster().unwrap();
            &&& held.0.id() == key.16.0 && held.0.capacity() == key.2
            &&& registered_roster(held.0, key.16.1, key.4, held.1, held.2)
            &&& records_order(held, key.16.1, updated.available_order())
            &&& held.1.dom().len() == next.0
        },
        moved.1.for_appointment(action, key.16.0, key.2, key.16.1, effect, previous.0 as nat, edit.access, slot,
            if next.0 == 0 && records.value().root.is_some() {
                Some((records.value().root.unwrap(), next.1, (cas.event.load_timestamp + 1, returned)))
            } else { None }),
        moved.2.is_some() == (clearing.is_some() || action == CohortAction::Remove),
        moved.2.is_some() ==> {
            let hold = moved.2.unwrap();
            &&& if clearing.is_some() { clearing.unwrap().after_clear(hold.actor()) } else { hold.actor() == loan.unwrap().1.actor() }
            &&& hold.protects(backing_key.1, retired, previous.0 as nat + 1)
        },
        loan.is_some() ==> CandidateLoan::installation_witness(loan.unwrap().1.occupation(), head, cas, entered, returned),
    opens_invariants edit.namespaces().union(
        if loan.is_some() { iset![loan.unwrap().0.namespace(), loan.unwrap().2.namespace()] } else { iset![] })
{
    let tracked (actor, fresh) = if loan.is_some() {
        let tracked (inventory, candidate, count) = loan.tracked_unwrap();
        let row = records.value();
        let published = row.publication().unwrap();
        let birth = row.root.unwrap().1;
        let committed = cas.event.store_message_view;
        let tracked budget = roots.live_budget(row.budget.unwrap(), records);
        let tracked (live, Ghost(amount)) = budget.live(backing, published, birth, row.backing, next.0, committed);
        live.forward_for(count.key(), committed, returned, amount);
        let tracked invariant = count.proof_invariant();
        let tracked actor;
        let tracked selected;
        open_atomic_invariant_in_proof!(count_credit => invariant.inner() => state => {
            let tracked lease = count.live_record(&state, live, returned, amount);
            let tracked occupation = lease.borrow_census();
            let tracked (identity, _front) = count.identify(&state, backing, key.16.1, next.0 as nat, *live);
            selected = _front;
            actor = candidate.installed(inventory, census_credit, backing, occupation, identity, head, cas, entered, returned);
        });
        (Some(actor), Some(selected))
    } else { (None, None) };
    let tracked mut edit = edit;
    let tracked installed = if action == CohortAction::Push {
        edit.actor = actor;
        None
    } else {
        actor
    };
    let ghost before = *backing;
    let ghost prior_access = edit.access;
    BackingPred::project_rejected_census(*backing);
    let tracked (actors, moved) = move_cohort_actors(action, (key.16.0, key.16.1, key.16.2), key.4, cohort_encoding(key.2), previous, next,
        slot, raw, head.namespace(), backing_ns, effect, prior_chain, updated, actors, edit, ready_actor, actor_credit, &mut backing.1.1.0.1);
    BackingPred::seal_rejected_census(*backing);
    moved.project_transition(action, key.16.0, key.2, key.16.1, effect, previous.0 as nat, prior_access, slot);
    let prior = before.1.1.0.1.value();
    let after = backing.1.1.0.1.value();
    if moved.enrolled.is_some() {
        assert(moved.enrolled == Some((prior, after)));
    } else {
        assert(after == prior);
    }
    BackingPred::grant_keeps_cover(before, *backing, backing_key.1);
    if action == CohortAction::Admit {
        let (actor, _) = moved.member.unwrap();
        assert(after.dom().contains(actor.key()) && after[actor.key()] == effect.pop.unwrap().1.key());
        assert(BackingPred::enrolled_under(after, effect.pop.unwrap().1.key()));
    } else if action == CohortAction::Drain {
        let ids = moved.drain.unwrap().dom();
        assert(ids.len() == previous.0 as nat);
        assert(!ids.is_empty());
        let id = ids.choose();
        assert(after.dom().contains(id) && after[id] == effect.drain.unwrap().1.key());
        assert(BackingPred::enrolled_under(after, effect.drain.unwrap().1.key()));
    }
    let tracked (storage, mut roster) = actors;
    let tracked (held, closure) = storage.take(&mut roster);
    let tracked (catalog, slots, right, order) = held;
    let ghost grant = action == CohortAction::Admit || action == CohortAction::Drain;
    let tracked (next_front, ending) = if grant {
        let tracked member = if action == CohortAction::Admit {
            &granted_effect.pop.tracked_borrow().1
        } else {
            &granted_effect.drain.tracked_borrow().1
        };
        let key = member.key();
        if current.0.is_some() {
            let tracked front = current.0.tracked_unwrap();
            let unit = member.value().record().unwrap();
            unit.project_occupation();
            CountDebit::expose_member(key, unit);
            assert(front.value().grant_member(key).assigns(key, unit));
            let tracked reduced = BackingPred::enroll_counted(backing, member, front);
            assert(reduced.value().allocation.recipients().contains(key));
            (Some(reduced), None)
        } else {
            BackingPred::enroll_entered(backing, key);
            (None, None)
        }
    } else {
        (fresh, current.0)
    };
    let tracked closure = if current.1.is_some() {
        let tracked marked = current.1.tracked_unwrap();
        assert(actors.1.roster().unwrap().1.dom().is_empty());
        assert(previous.0 == 0);
        assert(previous.1 != cohort_encoding(key.2).empty_id());
        assert(action == CohortAction::Clear);
        catalog.vacate(marked.value(), closure, marked)
    } else {
        closure
    };
    assert(closure.value().is_none());
    let tracked sponsor = if clearing.is_some() {
        Some(clearing.tracked_unwrap().resume_after_clear(&catalog, &closure))
    } else { installed };
    if ending.is_some() {
        BackingPred::confirm_departure(backing, ending.unwrap().value(), winner);
    }
    let tracked hold = if sponsor.is_some() {
        Some(RetiringRoot::reserve(backing, sponsor.tracked_unwrap(), retired,
            previous.0 as nat + 1, backing_key, escrow, ending))
    } else {
        if ending.is_some() {
            assert(action == CohortAction::Push);
            let tracked prior = ending.tracked_unwrap();
            let tracked following = next_front.tracked_borrow();
            let tracked (commit, link) = successor.tracked_unwrap();
            commit.value().project_install();
            assert(has_predecessor(commit.value().candidate));
            assert((Replacement { plan: prior.value(), successor: following.key(), commit }).bills(following.value()));
            BackingPred::replace(backing, prior, following, &link, commit);
        }
        None
    };
    assert(BackingPred::carries(*backing, next_front)) by {
        let moving = backing.1.1.1.1.0.value().moving;
        if next_front.is_some() {
            let id = next_front.unwrap().key();
            assert(moving.remove(id) =~= Map::empty());
        } else {
            assert(moving =~= Map::empty());
        }
    }
    let tracked (grant_effect, mark, custodian) = if next.0 == 0 && next_front.is_some() {
        assert(grant);
        let tracked (granted, mark, custodian) = moved.appoint(&catalog, closure, action, effect, previous.0 as nat,
            prior_access, slot, records.value().root.unwrap(), next.1, (cas.event.load_timestamp + 1, returned));
        (granted, mark, Some(custodian))
    } else {
        moved.ordinary(action, key.16.0, key.2, key.16.1, effect, previous.0 as nat, prior_access, slot);
        (moved, closure, None)
    };
    storage.put(&mut roster, (catalog, slots, right, order), mark);
    if action == CohortAction::Clear {
        assert(!cohort_encoding(key.2).record_id(next.1));
    }
    assert(next_front.is_some() == records.value().root.is_some());
    storage.bind_current(&mut roster, backing, backing_key, key.16.1, key.4,
        records.value().root, records.value().publication(), next_front, custodian);
    ((storage, roster), grant_effect, hold)

}

} // verus!
