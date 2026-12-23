// verus: proven
//! Detached pop checkout and release of its epoch lifetime.

#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{BackingPred, MemberId, MemberKey, MemberMode};
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_refs::EpochLifetime;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_word::EpochAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::pending::BackedPop;
#[cfg(verus_keep_ghost)]
use super::super::trusted::tagged_actors::SlotActors;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{ActorPhase, BankedReady, UniqueKeyValueToken};
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use super::proof::{DetachedCheckout, DetachedPop};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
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
            Tracked(actors): Tracked<SlotActors>, Ghost(link_ns): Ghost<int>
            -> result: Tracked<DetachedCheckout>
        requires
            head.uses(self, link_ns), self.epoch_storage_started(*ready),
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
            actors.0.instance_id() == self.slot_actor_id(),
            actors.0.value() == ActorPhase::Admitted(pop.0.instance(), MemberId::Pop(pop.0.id())),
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
            retained.forward(entered, checkout);
            let ghost cursor = removed.compare;
            let ghost before_word = removed.observed.word;
            let ghost after_word = removed.next;
            let tracked (actor, idle) = actors;
            let tracked catalog = self.slot_actor_catalog();
            catalog.expose(&actor);
            assert(slot < catalog.capacity());
            let tracked backing = self.allocator_backing();
            let tracked credit = super::super::trusted::create_open_invariant_credit();
            let tracked returning;
        }
        proof! {
            open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                BackingPred::opened(backing.constant(), &registered);
                BackingPred::project_rejected_census(registered);
                returning = catalog.checkout(actor.key(), pop.0.instance(), MemberId::Pop(pop.0.id()), slot, actor,
                    &mut registered.1.1.0.1);
                BackingPred::seal_rejected_census(registered);
            });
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
            owner.point.get_timestamp_monotonic(vs@, checkout);
            let tracked result = DetachedCheckout {
                owner, actors: (returning, idle), retired: released,
                cursor, before_word, after_word,
            };
        }
        proof_with! { |= Tracked(result) }
        slot
    }
}
