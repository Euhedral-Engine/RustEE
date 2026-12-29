// verus: proven
#![cfg(verus_keep_ghost)]
//! Removal on admission and after retaining the epoch for a retry.

use super::encoding::FIRST_EPOCH;
use super::references::ReferenceCount;
use super::tagged::tag;
use super::trusted::active_chain::{EpochRegistration, root_epoch};
use super::trusted::backings::{
    BackingPred, MemberId, MemberKey, MemberMode, RecordSupport, UnitRow,
};
use super::trusted::debt_calls::DebtCommitted;
use super::trusted::epoch_refs::EpochLifetime;
use super::trusted::pending::BackedPop;
use super::trusted::refs_model::{ReferenceUnits, carries_raw};
use super::trusted::root_records::{CohortRemoval, registered_epoch};
use super::trusted::slot_actors::DirectRight;
use super::trusted::tags::{CohortReady, MarkObservation};
use super::trusted::{
    ActorPhase, BankedReady, CohortRoots, LinkOwner, RawActorRight, RosterInvariant, SlotActor,
    create_open_invariant_credit, owns_write,
};
use super::word::{COHORT, UNINITIALIZED};
use super::{BankedLifo, LifoHead};
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {
broadcast use group_thread_view_axioms;
} // verus!

#[verus_verify]
#[verus_spec(slot =>
    with Tracked(birth): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
        Tracked(grant): Tracked<&mut crate::pool::banked_lifo::trusted::slot_actors::RecordGrant>,
        Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
        Tracked(roster): Tracked<&RosterInvariant>,
        Tracked(mark): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
        Tracked(member): Tracked<BackedPop>, Tracked(raw): Tracked<Option<ReferenceUnits>>,
        Tracked(counter): Tracked<Option<&ReferenceCount>>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
        Ghost(actor): Ghost<Option<nat>>, Tracked(sponsor): Tracked<SlotActor>, Ghost(link_ns): Ghost<int>
        -> owner: Tracked<Option<LinkOwner>>
    requires
        birth.instance_id() == pool.slot_actor_id(), birth.count() == 1,
        old(grant).instance_id() == pool.slot_actor_id(), old(grant).count() == 1,
        head.uses(pool, link_ns), pool.record_allocation_shape(), pool.owns_debt_registry(),
        pool.epoch_storage_started(*ready), pool.free_records.started(ready.record_registration().0),
        available > 0 && pool.encoding.valid(available, id),
        expected == pool.encoding.word(available, id), expected != UNINITIALIZED,
        observed.instance_id() == head.fast.tagged.record_log_id(),
        observed.value().describes(pool.encoding, pool.free_records.start_id(), (available, id)),
        observed.value().tip_describes(pool.encoding, (pool.link_directory(), pool.capacity()), (available, id)),
        old(view)@.contains(observed.value().view),
        tag(mark.element().1.word) == COHORT,
        head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
        head.record_operations_ready(pool, *ready), head.census_ready(pool, *roster),
        counter.is_some() == (id != FIRST_EPOCH),
        sponsor.instance_id() == pool.slot_actor_id(),
        sponsor.value() == ActorPhase::for_member(member.1.key()),
        id == FIRST_EPOCH, raw.is_none(), member.1.value() == MemberMode::Direct(None),
        pool.backing_catalog() == pool.slot_actor_id(),
        actor.is_some() ==> actor.unwrap() == sponsor.key(),
        raw.is_some() == actor.is_some(), raw.is_some() ==> counter.is_some(),
        id == FIRST_EPOCH ==> epoch == FIRST_EPOCH,
        {
            let selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
            &&& pool.epoch_at(epoch, selected.identity)
            &&& member.0.epoch() == selected.identity && member.0.instance() == selected.pending
            &&& member.0.domain() == selected.domain
            &&& member.1.instance_id() == pool.backing_id()
            &&& member.1.key() == (MemberKey {
                epoch: selected.identity, pending: selected.pending, member: MemberId::Pop(member.0.id()),
            })
            &&& if epoch == FIRST_EPOCH {
                head.initial_epoch.initial_seen(old(view)@)
            } else {
                &&& epoch < pool.epochs@.len()
                &&& counter.is_some()
                &&& counter.unwrap().namespace() != pool.epochs@[epoch as int].ref_count().namespace()
            }
        },
        {
            let held = RecordSupport { raw, member: if raw.is_some() { None } else { Some(member.1) } };
            &&& pool.debt_settlement_input(id, held, 1, commit, old(view)@)
            &&& raw.is_some() ==> {
                &&& member.1.value() is Direct
                &&& carries_raw(raw.unwrap().token.multiset(), actor)
            }
            &&& raw.is_none() && counter.is_some() ==> held.snapshot().unwrap().ordinary()
            &&& counter.is_some() ==> {
                let publication = held.snapshot().unwrap();
                &&& pool.record_at(id) && id < pool.records@.len()
                &&& counter.unwrap() == pool.records@[id as int].ref_count()
                &&& counter.unwrap().namespace() != head.fast.tagged.namespace()
                &&& Some(publication.publication.value()) == observed.value().publication
                &&& Some((publication.publication.instance_id(), publication.birth)) == observed.value().identity
                &&& publication.publication.value().binding.matches(&pool.free_records, id)
                &&& EpochRegistration::described_by(publication.publication.value())
                &&& registered_epoch(publication.publication.value(), pool.free_epochs.keys(), head.fast.tagged.inline_registration())
            }
        },
    ensures
        slot.is_some() == owner@.is_some(),
        slot.is_some() ==> {
            &&& slot.unwrap() == observed.value().tip.0
            &&& owner@.unwrap().publication() == observed.value().tip.1.unwrap()
            &&& owns_write(pool.link_directory(), slot.unwrap() as nat, owner@.unwrap(), final(view)@)
        },
)]
pub(in crate::pool::banked_lifo) fn retry_inline_removal(
    pool: &BankedLifo,
    head: &LifoHead,
    expected: u64,
    available: u32,
    id: usize,
    epoch: usize,
) -> Option<u32> {
    proof_decl! {
        head.project_cohort(pool, link_ns);
        head.project_inline_backing(pool, link_ns);
        let ghost entered = view@;
        let tracked (ticket, handle) = member;
        let ghost selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
        pool.project_epoch_identity(epoch, selected.identity);
        pool.confirm_direct_pop_charge(*ready, id, selected.identity, None);
        let tracked inline = EpochLifetime::inline(&head.initial_epoch, view@);
        let tracked retained;
    }
    proof_with! { Tracked(&mut *view), Tracked(Some(&inline)), Tracked(handle), Tracked(None), Tracked(None) => Tracked(retained) }
    pool.retain_epoch_from_record(id, epoch);
    proof_decl! {
        head.initial_epoch.forward_initial(entered, view@);
        mark.element().1.preserve_links(entered, view@);
        let tracked (_lifetime, _units, handle, _) = retained;
        ActorPhase::holds_own_member(handle.key());
        let tracked uncount_credit = create_open_invariant_credit();
        let tracked direct = pool.uncount_released(sponsor, &handle, uncount_credit);
        let tracked mut journal = crate::pool::banked_lifo::pin::growth::PopJournal::new(pool);
        let tracked removal;
    }
    let result = {
        proof_with! { Tracked(birth), Tracked(grant), Tracked(view), Tracked(ready), Tracked(mark), Tracked(observed), Tracked((ticket, handle)), Tracked(None),
        Tracked(None), Tracked(commit), Ghost(None), Tracked(direct), Tracked(roster), Ghost(link_ns), Tracked(None), Tracked(&mut journal) => Tracked(removal) }
        pool.remove_pinned(head, expected, available, id, epoch)
    };
    proof_decl! { let tracked owner = removal.owner; }
    proof_with! { |= Tracked(owner) }
    result
}

/// The first loop of a counted Pop that has not pinned: a winning removal lets the enrolled actor reach its slot.
#[verus_verify]
#[verus_spec(slot =>
    with Tracked(birth): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
        Tracked(grant): Tracked<&mut crate::pool::banked_lifo::trusted::slot_actors::RecordGrant>,
        Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
        Tracked(roster): Tracked<&RosterInvariant>,
        Tracked(mark): Tracked<&MarkObservation>, Tracked(observed): Tracked<&CohortRoots::messages>,
        Tracked(member): Tracked<BackedPop>, Tracked(raw): Tracked<Option<ReferenceUnits>>,
        Tracked(counter): Tracked<Option<&ReferenceCount>>, Tracked(commit): Tracked<Option<&DebtCommitted>>,
        Ghost(actor): Ghost<Option<nat>>, Tracked(sponsor): Tracked<SlotActor>,
        Tracked(direct): Tracked<DirectRight>, Ghost(link_ns): Ghost<int>
        -> returning: Tracked<(Option<SlotActor>, Option<LinkOwner>)>
    requires
        birth.instance_id() == pool.slot_actor_id(), birth.count() == 1,
        old(grant).instance_id() == pool.slot_actor_id(), old(grant).count() == 1,
        direct.instance_id() == sponsor.instance_id() && direct.element() == sponsor.key(),
        head.uses(pool, link_ns), pool.record_allocation_shape(), pool.owns_debt_registry(),
        pool.epoch_storage_started(*ready), pool.free_records.started(ready.record_registration().0),
        available > 0 && pool.encoding.valid(available, id),
        expected == pool.encoding.word(available, id), expected != UNINITIALIZED,
        observed.instance_id() == head.fast.tagged.record_log_id(),
        observed.value().describes(pool.encoding, pool.free_records.start_id(), (available, id)),
        observed.value().tip_describes(pool.encoding, (pool.link_directory(), pool.capacity()), (available, id)),
        old(view)@.contains(observed.value().view),
        tag(mark.element().1.word) == COHORT,
        head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
        head.record_operations_ready(pool, *ready), head.census_ready(pool, *roster),
        counter.is_some() == (id != FIRST_EPOCH),
        sponsor.instance_id() == pool.slot_actor_id(),
        sponsor.value() == ActorPhase::for_member(member.1.key()),
        raw.is_none(), id != FIRST_EPOCH, pool.backing_catalog() == pool.slot_actor_id(),
        pool.slot_actor_capacity() == pool.capacity(),
        actor.is_some() ==> actor.unwrap() == sponsor.key(),
        raw.is_some() == actor.is_some(), raw.is_some() ==> counter.is_some(),
        id == FIRST_EPOCH ==> epoch == FIRST_EPOCH,
        {
            let selected = root_epoch(head.fast.tagged.inline_registration(), observed.value().publication);
            &&& pool.epoch_at(epoch, selected.identity)
            &&& member.0.epoch() == selected.identity && member.0.instance() == selected.pending
            &&& member.0.domain() == selected.domain
            &&& member.1.instance_id() == pool.backing_id()
            &&& member.1.key() == (MemberKey {
                epoch: selected.identity, pending: selected.pending, member: MemberId::Pop(member.0.id()),
            })
            &&& if epoch == FIRST_EPOCH {
                head.initial_epoch.initial_seen(old(view)@)
            } else {
                &&& epoch < pool.epochs@.len()
                &&& counter.is_some()
                &&& counter.unwrap().namespace() != pool.epochs@[epoch as int].ref_count().namespace()
            }
        },
        {
            let held = RecordSupport { raw, member: if raw.is_some() { None } else { Some(member.1) } };
            &&& pool.debt_settlement_input(id, held, 1, commit, old(view)@)
            &&& raw.is_some() ==> {
                &&& member.1.value() is Direct
                &&& carries_raw(raw.unwrap().token.multiset(), actor)
            }
            &&& raw.is_none() && counter.is_some() ==> held.snapshot().unwrap().ordinary()
            &&& counter.is_some() ==> {
                let publication = held.snapshot().unwrap();
                &&& pool.record_at(id) && id < pool.records@.len()
                &&& counter.unwrap() == pool.records@[id as int].ref_count()
                &&& counter.unwrap().namespace() != head.fast.tagged.namespace()
                &&& Some(publication.publication.value()) == observed.value().publication
                &&& Some((publication.publication.instance_id(), publication.birth)) == observed.value().identity
                &&& publication.publication.value().binding.matches(&pool.free_records, id)
                &&& EpochRegistration::described_by(publication.publication.value())
                &&& registered_epoch(publication.publication.value(), pool.free_epochs.keys(), head.fast.tagged.inline_registration())
            }
        },
    ensures
        slot.is_some() == returning@.1.is_some(),
        slot.is_some() ==> {
            &&& slot.unwrap() == observed.value().tip.0
            &&& returning@.1.unwrap().publication() == observed.value().tip.1.unwrap()
            &&& owns_write(pool.link_directory(), slot.unwrap() as nat, returning@.1.unwrap(), final(view)@)
        },
        returning@.0.is_some() == slot.is_some(),
        returning@.0.is_some() ==> {
            &&& returning@.0.unwrap().instance_id() == sponsor.instance_id()
            &&& returning@.0.unwrap().key() == sponsor.key()
            &&& returning@.0.unwrap().value() == ActorPhase::Returning(slot.unwrap())
        },
)]
pub(in crate::pool::banked_lifo) fn first_loop_removal(
    pool: &BankedLifo,
    head: &LifoHead,
    expected: u64,
    available: u32,
    id: usize,
    epoch: usize,
) -> Option<u32> {
    proof_decl! {
        let ghost key = member.1.key();
        let tracked mut journal = crate::pool::banked_lifo::pin::growth::PopJournal::new(pool);
        let tracked removal;
    }
    let result = {
        proof_with! { Tracked(birth), Tracked(grant), Tracked(view), Tracked(ready), Tracked(mark), Tracked(observed), Tracked(member), Tracked(raw),
        Tracked(counter), Tracked(commit), Ghost(actor), Tracked(sponsor), Tracked(roster), Ghost(link_ns), Tracked(None), Tracked(&mut journal) => Tracked(removal) }
        pool.remove_pinned(head, expected, available, id, epoch)
    };
    proof_decl! {
        let tracked mut returning = None;
        if result.is_some() {
            let tracked credit = create_open_invariant_credit();
            let tracked backing = pool.allocator_backing();
            let tracked catalog = pool.slot_actor_catalog();
            let tracked settled = removal.settled.tracked_unwrap();
            let tracked enrolled = removal.actor.tracked_unwrap();
            let tracked moved;
            open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                BackingPred::opened(backing.constant(), &registered);
                moved = BackingPred::checkout_enrolled(&mut registered, catalog, enrolled, &settled, key, result.unwrap(), Some(direct));
            });
            returning = Some(moved);
        }
    }
    proof_decl! { let tracked checkout = (returning, removal.owner); }
    proof_with! { |= Tracked(checkout) }
    result
}

/// One counted retry, from an enrolled member through a freshly revalidated head.
#[verus_verify]
#[verus_spec(slot =>
    with Tracked(pin_grant): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
        Tracked(birth): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
        Tracked(grant): Tracked<&mut crate::pool::banked_lifo::trusted::slot_actors::RecordGrant>,
        Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
        Tracked(roster): Tracked<&RosterInvariant>,
        Tracked(mark): Tracked<&MarkObservation>, Tracked(cohort): Tracked<&CohortReady>,
        Tracked(member): Tracked<BackedPop>, Tracked(sponsor): Tracked<SlotActor>,
        Tracked(idle): Tracked<RawActorRight>, Tracked(reserved): Tracked<DirectRight>,
        Ghost(link_ns): Ghost<int> -> attempt: Tracked<Option<CohortRemoval>>
    requires
        pin_grant.instance_id() == pool.slot_actor_id(), pin_grant.count() == 1,
        birth.instance_id() == pool.slot_actor_id(), birth.count() == 1,
        old(grant).instance_id() == pool.slot_actor_id(), old(grant).count() == 1,
        head.uses(pool, link_ns), head.record_operations_ready(pool, *ready), head.census_ready(pool, *roster),
        pool.epoch_storage_started(*ready), pool.owns_debt_registry(),
        ready.record_registration().1.1 != ready.epoch_registration().1.1,
        ready.record_registration().1.0 != pool.backing_namespace(),
        ready.record_registration().1.2 != pool.backing_namespace(),
        ready.record_registration().1.0 != pool.debt_namespace(),
        ready.record_registration().1.1 != pool.debt_namespace(),
        tag(mark.element().1.word) == COHORT,
        head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
        cohort.instance_id() == head.fast.tagged.history_id(),
        sponsor.instance_id() == pool.slot_actor_id(),
        sponsor.value() == ActorPhase::for_member(member.1.key()),
        idle.instance_id() == sponsor.instance_id(), idle.key() == sponsor.key(), idle.value().is_none(),
        epoch != FIRST_EPOCH, pool.record_at(record), record < pool.records@.len(), member.1.value().record().is_some(),
        member.1.value().record().unwrap().acquired(pool.records@[record as int].ref_count(), old(view)@, 1),
        member.1.value().record().unwrap().ordinary(),
        reserved.instance_id() == pool.slot_actor_id(), reserved.element() == sponsor.key(),
        sponsor.key() < pool.capacity(),
        {
            let publication = member.1.value().record().unwrap().publication.value();
            let selected = EpochRegistration::from_record(publication);
            &&& pool.epoch_at(epoch, selected.identity)
            &&& member.0.epoch() == selected.identity && member.0.instance() == selected.pending
            &&& member.0.domain() == selected.domain
            &&& member.1.instance_id() == pool.backing_id()
            &&& member.1.key() == (MemberKey {
                epoch: selected.identity, pending: selected.pending, member: MemberId::Pop(member.0.id()),
            })
        },
    ensures
        slot.is_some() ==> attempt@.is_some(),
        attempt@.is_some() ==> {
            let receipt = attempt@.unwrap();
            &&& receipt.owner.is_some() == slot.is_some()
            &&& slot.is_some() ==> owns_write(pool.link_directory(), slot.unwrap() as nat, receipt.owner.unwrap(), final(view)@)
            &&& receipt.settled.is_some() == slot.is_some()
            &&& slot.is_some() ==> receipt.settled.unwrap().element() == member.1.key()
            &&& receipt.actor.is_some() && receipt.actor.unwrap().key() == sponsor.key()
            &&& slot.is_none() ==> receipt.retry.is_some() && receipt.retry.unwrap().1.is_some()
        },
)]
pub(in crate::pool::banked_lifo) fn retry_counted_removal(
    pool: &BankedLifo,
    head: &LifoHead,
    epoch: usize,
    record: usize,
) -> Option<u32> {
    proof_decl! {
        head.project_cohort(pool, link_ns);
        head.project_record_operations(pool, *ready);
        pool.project_record_storage(*ready);
        let ghost entered = view@;
        let tracked (ticket, handle) = member;
        pool.project_counted_epoch(epoch, handle.key().epoch);
        pool.epoch_allocation_entry(*ready, epoch);
        pool.project_record_at(record);
        pool.record_startup_namespaces(*ready, record);
        pool.epoch_allocation_range(*ready);
        let tracked epochs = ready.borrow_epochs();
        let tracked charge = pool.take_epoch_charge(ready, reserved, create_open_invariant_credit());
        pool.confirm_direct_pop_charge(*ready, epoch, handle.key().epoch, Some(charge));
        let tracked retained;
    }
    proof_with! { Tracked(&mut *view), Tracked(None), Tracked(handle), Tracked(Some(charge)), Tracked(Some(epochs)) => Tracked(retained) }
    pool.retain_epoch_from_record(record, epoch);
    proof_decl! {
        let tracked (lifetime, units, handle, _) = retained;
        let ghost retained_at = view@;
        let tracked records = ready.borrow_records();
        let tracked released;
    }
    proof_with! { Tracked(&mut *view), Tracked(units), Tracked(records), Tracked(epochs), Ghost(None), Tracked(None), Tracked(None),
    Tracked(Some(UnitRow { release: None, departing: Some(handle) })), Tracked(None) => Tracked(released) }
    pool.release_record(record, 1);
    proof_decl! {
        let tracked handle = released.7.tracked_unwrap().direct.tracked_unwrap();
        ActorPhase::holds_own_member(handle.key());
        let tracked direct = pool.uncount_released(sponsor, &handle, create_open_invariant_credit());
        let tracked initial;
    }
    let expected = {
        proof_with! { Tracked(&mut *view), Tracked(cohort), Tracked(None), Tracked(None), Ghost((0, 0)), Tracked(None), Tracked(&mut None), Tracked(None) => Tracked(initial) }
        head.fast.tagged.current()
    };
    let (available, id) = pool.encoding.unpack(expected);
    if available == 0 || id == FIRST_EPOCH {
        return {
            proof_with! { |= Tracked(None) }
            None
        };
    }
    proof_decl! {
        initial.message.value().decode(pool.encoding, pool.free_records.start_id(), (available, id));
        pool.project_record_at(id);
        pool.record_startup_namespaces(*ready, id);
        let tracked mut journal = crate::pool::banked_lifo::pin::growth::PopJournal::new(pool);
        let tracked confirmed;
    }
    let pinned = {
        proof_with! { Tracked(pin_grant), Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(&initial), Tracked(None), Tracked(&direct),
        Tracked(idle), Ghost(link_ns), Ghost(available), Tracked(&mut journal) => Tracked(confirmed) }
        pool.pin(head, expected, id)
    };
    if !pinned {
        return {
            proof_with! { |= Tracked(None) }
            None
        };
    }
    proof_decl! {
        let ghost pinned_at = view@;
        let tracked pin = confirmed.pin.tracked_unwrap();
        let tracked sample = confirmed.sample.tracked_unwrap();
        let tracked held = RecordSupport { raw: pin.units, member: None };
        let tracked read;
    }
    let found = {
        proof_with! { Tracked(&mut *view), Tracked(Some(&held)), Ghost(1u64) => Tracked(read) }
        pool.record_epoch(id)
    };
    if found != epoch {
        return {
            proof_with! { |= Tracked(None) }
            None
        };
    }
    let cell = pool.epoch(head, epoch);
    proof_decl! {
        let tracked raw = held.raw.tracked_unwrap();
        raw.forward(pin.count, pinned_at, view@, 1);
        lifetime.forward(retained_at, view@);
        mark.element().1.preserve_links(entered, view@);
        pool.published_epoch_at(ready, &raw);
        pool.project_counted_epoch(epoch, raw.publication.value().epoch);
        cell.agree_retained_record_epoch(pin.count, &raw, &lifetime, view@, 1, create_open_invariant_credit(), create_open_invariant_credit());
        let tracked observed = sample.message;
        observed.value().decode(pool.encoding, pool.free_records.start_id(), (available, id));
        observed.value().decode_tip(pool.encoding, (pool.link_directory(), pool.capacity()), (available, id));
        raw.publication.value().binding.matches_directory(&pool.free_records, id, &raw.registry, records);
        if sample.debt.is_some() {
            let debt = sample.debt.unwrap().value();
            debt.project_install();
            if debt.units.is_some() {
                let prior = debt.units.unwrap().publication.value();
                let index = prior.binding.key.index;
                pool.free_records.registered_key(index);
                pool.project_record_at(index);
                if prior.epoch.birth.is_some() {
                    pool.confirm_counted_epoch_at(*ready, prior.epoch);
                } else {
                    pool.permanent_epoch_at(prior.epoch);
                }
            }
        }
        let tracked commit = if sample.debt.is_some() { Some(sample.debt.tracked_borrow()) } else { None };
        assert(pool.debt_settlement_input(id, RecordSupport { raw: Some(raw), member: None }, 1, commit, view@));
        let tracked removal;
    }
    let result = {
        proof_with! { Tracked(birth), Tracked(grant), Tracked(view), Tracked(ready), Tracked(mark), Tracked(&observed), Tracked((ticket, handle)), Tracked(Some(raw)),
        Tracked(Some(pin.count)), Tracked(commit), Ghost(Some(sponsor.key())), Tracked(direct), Tracked(roster), Ghost(link_ns), Tracked(None), Tracked(&mut journal) => Tracked(removal) }
        pool.remove_pinned(head, expected, available, id, epoch)
    };
    proof_with! { |= Tracked(Some(removal)) }
    result
}
