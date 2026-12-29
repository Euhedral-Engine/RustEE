// verus: proven
//! The ends of a detached cohort: the pop's checkout and the drain's release of its root record.

#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::epoch::CursorObservation;
use super::super::epoch::Epoch;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{
    MemberId, MemberKey, MemberMode, SettledBacking, SettledRow, UnitRow,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::chain::OwnedChain;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_refs::EpochLifetime;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_word::EpochAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::link_model::describes_links;
#[cfg(verus_keep_ghost)]
use super::super::trusted::pending::{BackedDrain, BackedPop};
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::DirectRight;
#[cfg(verus_keep_ghost)]
use super::super::trusted::tagged_actors::SlotActors;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{
    ActorPhase, BankedReady, CohortRoots, UniqueKeyValueToken, create_open_invariant_credit,
};
#[cfg(verus_keep_ghost)]
use super::super::word::END;
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use super::proof::{DetachedCheckout, DetachedPop, InstalledSuffix};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(slot =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(lifetime): Tracked<EpochLifetime>, Tracked(pop): Tracked<BackedPop>,
            Tracked(actors): Tracked<SlotActors>, Ghost(link_ns): Ghost<int>,
            Tracked(direct): Tracked<Option<DirectRight>>, Tracked(floor): Tracked<&CohortRoots::messages>
            -> result: Tracked<DetachedCheckout>
        requires
            head.uses(self, link_ns), self.epoch_storage_started(*ready),
            floor.instance_id() == head.fast.tagged.record_log_id(),
            floor.value().rooted_epoch(head.fast.tagged.inline_registration()).is_some(),
            floor.value().rooted_epoch(head.fast.tagged.inline_registration()).unwrap().pending == pop.0.instance(),
            self.slot_actor_capacity() == self.capacity(), self.backing_catalog() == self.slot_actor_id(),
            lifetime.seen(old(vs)@), self.epoch_at(id, lifetime.identity()),
            {
                let epoch = self.detached_epoch(head, id);
                let reset = lifetime.reset();
                &&& pop.0.epoch() == lifetime.identity() && lifetime.identity().key == epoch.key()
                &&& Some(pop.0.instance()) == lifetime.pending_id()
                &&& Some(pop.0.domain()) == lifetime.domain()
                &&& reset.cursor.point.loc() == epoch.cursor_loc()
                &&& reset.cursor.point.get_timestamp(old(vs)@).is_some()
                &&& reset.cursor.point.get_timestamp(old(vs)@).unwrap() > reset.cursor.last
                &&& id == FIRST_EPOCH ==> epoch.initial_seen(old(vs)@) && reset == epoch.access_reset(EpochAccess::Permanent)
            },
            pop.0.domain() == (self.link_directory(), self.capacity()),
            pop.1.instance_id() == self.backing_id(),
            pop.1.key() == (MemberKey { epoch: pop.0.epoch(), pending: pop.0.instance(), member: MemberId::Pop(pop.0.id()) }),
            if id == FIRST_EPOCH {
                &&& lifetime.backing().is_none() && pop.1.value() == MemberMode::Direct(None)
            } else {
                &&& lifetime.pin().is_some() && lifetime.pin().unwrap().permit.is_none()
                &&& lifetime.backing() == Some(self.backing_id())
                &&& pop.1.value() == MemberMode::Direct(Some(lifetime.pin().unwrap().charge_key()))
            },
            direct.is_some() == (id == FIRST_EPOCH),
            direct.is_some() ==> direct.unwrap().instance_id() == self.slot_actor_id() && direct.unwrap().element() == actors.0.key(),
            id != FIRST_EPOCH ==> lifetime.charge() == Some(2 * self.capacity() + actors.0.key()),
            actors.0.instance_id() == self.slot_actor_id(),
            actors.0.value() == ActorPhase::Direct(pop.1.key()),
            actors.1.instance_id() == self.slot_actor_id(),
            actors.1.key() == actors.0.key() && actors.1.value().is_none(),
        ensures
            result@.witnessed(self, head, id, lifetime, pop, actors, slot, old(vs)@, final(vs)@),
    )]
    pub(in crate::pool::banked_lifo) fn finish_detached_pop(
        &self,
        head: &LifoHead,
        id: usize,
    ) -> u32 {
        proof_decl! {
            head.project_cohort(self, link_ns);
            self.epoch_allocation_range(*ready);
            self.project_epoch_identity(id, lifetime.identity());
            if id != FIRST_EPOCH {
                self.project_counted_epoch(id, lifetime.identity());
                self.confirm_counted_epoch_at(*ready, lifetime.identity());
            }
            let tracked registry = ready.borrow_epochs();
            let ghost epoch = self.detached_epoch(head, id);
            let ghost entered = vs@;
            let tracked removed;
            let tracked mut retained = lifetime;
        }
        let slot = {
            proof_decl! {
                let tracked access = if id == FIRST_EPOCH {
                    EpochAccess::Permanent
                } else {
                    let tracked pin = retained.borrow_pin(vs@);
                    epoch.project_counted_reset(pin);
                    EpochAccess::Counted(pin)
                };
                assert(epoch.can_access(access, vs@) && epoch.cursor_published(access, vs@));
                assert(DetachedPop::direct(access, pop, id == FIRST_EPOCH));
            }
            proof_with! { Tracked(&mut *vs), Tracked(&access), Tracked(pop), Ghost(link_ns) => Tracked(removed) }
            self.pop_detached(head, id)
        };
        proof_decl! {
            let ghost checkout = vs@;
            head.project_actor_ordinal();
            head.fast.tagged.confirm_adopted_binding(
                floor, &removed.observed.binding, create_open_invariant_credit(),
            );
            retained.forward(entered, checkout);
            let ghost cursor = removed.compare;
            let ghost before_word = removed.observed.word;
            let ghost after_word = removed.next;
            let tracked (actor, idle) = actors;
            let tracked catalog = self.slot_actor_catalog();
            catalog.expose(&actor);
            assert(slot < catalog.capacity());
            let tracked credit = create_open_invariant_credit();
        }
        proof_decl! {
            let tracked owner = removed.owner;
            if id != FIRST_EPOCH {
                let tracked prior = retained.replace_permit(removed.backing.1, checkout);
                assert(prior.is_none());
            }
            assert(retained.idle());
            let tracked released;
        }
        proof_with! { Tracked(&mut *vs), Tracked(retained), Tracked(registry) => Tracked(released) }
        self.release_epoch(id);
        proof_decl! {
            let ghost retired = released;
            let tracked right = if id == FIRST_EPOCH {
                direct.tracked_unwrap()
            } else {
                let tracked charge = released.tracked_unwrap().into_charge();
                self.restore_epoch_charge(ready, charge, actor.key(), credit)
            };
            let tracked returning = catalog.checkout(actor.key(), pop.1.key(), slot, actor, right);
            owner.point.get_timestamp_monotonic(vs@, checkout);
            owner.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), checkout, vs@);
            let tracked result = DetachedCheckout {
                owner, actors: (returning, idle), retired,
                cursor, before_word, after_word,
            };
        }
        proof_with! { |= Tracked(result) }
        slot
    }

    /// Installs the drained suffix and gives back the root units the drain held. The drain's row
    /// counts its record until this release accounts for them.
    #[inline]
    #[verus_spec(first =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(access): Tracked<&EpochAccess>, Tracked(observed): Tracked<&CursorObservation>,
            Tracked(drain): Tracked<BackedDrain>, Ghost(link_ns): Ghost<int>
            -> finished: Tracked<(OwnedChain, SettledBacking, Ghost<(InstalledSuffix, ThreadView)>)>
        requires
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            epoch.wf(), epoch.can_access(*access, old(vs)@), epoch.cursor_published(*access, old(vs)@),
            matches!(*access, EpochAccess::DrainRecord { .. }) ==> access.drain_handle() == Some(drain.1),
            epoch.ref_count().owns_backing(self.backing@), self.backing_namespace() != epoch.namespace(),
            observed.ready(epoch, *access, old(vs)@), observed.word == sealed, (sealed >> 32) as u32 > 0,
            observed.binding.value().directory == self.link_directory(),
            self.links@.len() == observed.binding.value().limit < END,
            describes_links(self.link_directory(), self.links@),
            forall|index: int| 0 <= index < self.links@.len() ==> {
                let link = #[trigger] self.links@[index];
                link.wf() && link.namespace() == link_ns
            },
            drain.0.epoch() == epoch.access_identity(*access),
            drain.0.instance() == observed.binding.instance_id(),
            Some(drain.0.domain()) == epoch.access_domain(*access),
            drain.1.instance_id() == self.backing_id(),
            drain.1.key() == (MemberKey { epoch: drain.0.epoch(), pending: drain.0.instance(), member: MemberId::Drain }),
            drain.1.value().record().is_some() == (id != FIRST_EPOCH),
            drain.1.value().record().is_some() ==> {
                let units = drain.1.value().record().unwrap();
                &&& self.record_at(id) && units.ordinary()
                &&& units.acquired(self.records@[id as int].ref_count(), old(vs)@, available as u64)
                &&& self.epoch_at(units.publication.value().epoch.index(), units.publication.value().epoch)
            },
        ensures
            final(vs)@.contains(finished@.2@.1) && finished@.2@.1.contains(old(vs)@),
            finished@.2@.0.witnessed(epoch, *access, *observed, Some(drain), first, old(vs)@, finished@.2@.1),
            finished@.2@.0.chain == Some(finished@.0),
            finished@.1.instance_id() == self.backing_id(), finished@.1.element() == drain.1.key(),
    )]
    pub(in crate::pool::banked_lifo) fn finish_drain(
        &self,
        epoch: &Epoch,
        id: usize,
        sealed: u64,
        available: u32,
    ) -> u32 {
        proof_decl! {
            self.epoch_allocation_range(*ready);
            let ghost entered = vs@;
            let tracked installed;
        }
        let first = {
            proof_with! {
                Tracked(&mut *vs), Tracked(access), Tracked(observed), Tracked(Some(drain)), Ghost(link_ns)
                    => Tracked(installed)
            }
            self.install_suffix(epoch, sealed)
        };
        proof_decl! {
            let ghost suffix = (installed, vs@);
            let tracked (units, _, right) = installed.released.tracked_unwrap();
            if units.is_some() {
                self.project_record_at(id);
                let tracked held = units.tracked_borrow();
                held.forward(
                    self.records@[id as int].ref_count(), entered, vs@, available as u64);
            }
            let ghost completed = right;
            let tracked released;
        }
        proof_with! {
            Tracked(&mut *vs), Tracked(units), Tracked(ready.borrow_records()), Tracked(ready.borrow_epochs()),
            Ghost(None), Tracked(None), Tracked(None), Tracked(Some(UnitRow { release: Some(right), departing: None })), Tracked(None) => Tracked(released)
        }
        self.release_record(id, available as u64);
        proof_decl! {
            let tracked settled = SettledRow::into_completed(released.7, Some(completed)).tracked_unwrap();
            let tracked finished = (installed.chain.tracked_unwrap(), settled, Ghost(suffix));
        }
        proof_with! { |= Tracked(finished) }
        first
    }
}
